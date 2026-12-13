#!/usr/bin/env python3
"""Build a Metamath proof step by step with Rumm, then export and verify it.

    prover.py init <label>            start the proof: hypotheses h1.. and goal qed
    prover.py apply <label> <goal> '<tactic>'   apply a tactic to an open goal; prints the new state
    prover.py show <label>            the state: worksheet, OPEN goals, UNBOUND metavariables
    prover.py undo <label>            go back one apply
    prover.py proof <label>           once PROVED: write the proof and verify it (mm.py check)
    prover.py stop                    stop the background servers

Look statements up with mm.py frame and mm.py search. One `rumm serve` per mission runs in the
background, so set.mm is loaded once. Fetch the lemma first (collab.py get). Set RUMM_LIBRARY to a
.rmm file to use its tactics with { use ... }.

Adapted from rumm/examples/agentic-poc/prover.py (https://github.com/jorge-agra/rumm, commit
5262042, Apache-2.0). Changes: works on fetched mission lemmas, shows $d, looks up through mm.py,
and exports the proof from the saved state instead of replaying a tactic.
"""
import json, os, re, subprocess, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mm, mmdb
from mmdb import ROOT, die


# ---------- server ----------

class Server:
    """One `rumm serve` for one mission, reached through a named pipe."""

    def __init__(self, area):
        self.base, self.collector = mmdb.area_files(area)
        self.dir = os.path.join(mmdb.WORK, ".rumm", area)
        self.fifo, self.out, self.pid, self.stamp = \
            (os.path.join(self.dir, n) for n in ("rq", "rs", "pid", "stamp"))

    def running(self):
        try:
            os.kill(int(open(self.pid).read()), 0)
            return True
        except (OSError, ValueError):
            return False

    def files(self):
        return json.dumps([[os.stat(p).st_size, os.stat(p).st_mtime_ns] for p in (self.base, self.collector)])

    def start(self):
        if self.running():
            if os.path.isfile(self.stamp) and open(self.stamp).read() == self.files():
                return
            self.stop()              # the mission's files were downloaded again
        exe = mm.tool("rumm")
        with open(self.collector, encoding="utf-8") as f:
            mm.private_copy(self.dir, f.read(), self.base)
        for p in (self.fifo, self.out):
            if os.path.lexists(p):
                os.remove(p)
        os.mkfifo(self.fifo, 0o600)
        open(self.out, "w").close()
        # `tail -f` keeps the fifo open between requests; own process group, so `stop` ends both.
        proc = subprocess.Popen(["sh", "-c", 'tail -f rq | "$1" serve --db check.mm >> rs 2>/dev/null', "sh", exe],
                                start_new_session=True, cwd=self.dir, stdin=subprocess.DEVNULL,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        with open(self.pid, "w") as f:
            f.write(str(proc.pid))
        with open(self.stamp, "w") as f:
            f.write(self.files())
        print("starting rumm ...", file=sys.stderr)
        if not self.request({"method": "ping"}).get("ok"):
            die("rumm failed to start")

    def stop(self):
        if self.running():
            try:
                os.killpg(int(open(self.pid).read()), 15)
            except (OSError, ValueError):
                pass
        for p in (self.fifo, self.pid):
            if os.path.lexists(p):
                os.remove(p)

    def request(self, req, timeout=120):
        req["id"] = rid = str(time.time_ns())
        with open(self.fifo, "w") as f:
            f.write(json.dumps(req) + "\n")
        t0 = time.time()
        while time.time() - t0 < timeout:
            with open(self.out) as f:
                for line in f:
                    if rid in line and line.endswith("\n"):
                        r = json.loads(line)
                        if r.get("id") == rid:
                            return r
            if not self.running():
                die("rumm stopped (did the mission's files fail to load?)")
            time.sleep(0.05)
        self.stop()
        die(f"no answer from rumm in {timeout} s; it has been stopped and the state is unchanged")


def stop_all():
    folder = os.path.join(mmdb.WORK, ".rumm")
    for area in sorted(os.listdir(folder)) if os.path.isdir(folder) else []:
        Server(area).stop()
    print("stopped")


# ---------- proof state ----------

def path(label, name):
    return os.path.join(mmdb.work_dir(label), name)


def load(label):
    if not os.path.exists(path(label, "state.json")):
        die(f"no proof state: prover.py init {label}")
    with open(path(label, "state.json")) as f:
        return json.load(f)


def history(label):
    if not os.path.exists(path(label, "history.json")):
        return []
    with open(path(label, "history.json")) as f:
        return json.load(f)


def write(label, name, value):
    tmp = path(label, name + ".tmp")
    with open(tmp, "w") as f:
        json.dump(value, f)
    os.replace(tmp, path(label, name))


def init(label):
    area = mmdb.statement(label)["area"]
    db = mmdb.load_area(area)
    s = db.stmts.get(label)
    if not s or s.kind != "$p":
        die(f"{label}: no $p with that label in the mission")
    steps = [{"label": f"h{n}", "expr": db.stmts[h].text(), "ref": h, "hyps": []} for n, h in enumerate(s.hyps, 1)]
    steps.append({"label": "qed", "expr": s.text(), "ref": None, "hyps": []})
    if os.path.exists(path(label, "state.json")):
        os.replace(path(label, "state.json"), path(label, "state.old.json"))
        print(f"the previous state is kept in work/{label}/state.old.json")
    write(label, "history.json", [])
    write(label, "state.json", {"theorem": label, "steps": steps, "dv": []})
    print(mm.frame_text(db, label))
    Server(area).start()
    show(load(label))


def finished(state):
    return not any(s["ref"] is None for s in state["steps"]) and not unbound(state)


def unbound(state):
    return sorted(set(re.findall(r"&[A-Z]\d+", " ".join(s["expr"] for s in state["steps"]))))


def show(state):
    for s in state["steps"]:
        print(f"{s['label']}:{','.join(s['hyps'])}:{s['ref'] or '?'} {s['expr']}")
    if state["dv"]:
        print("$d used:", " ".join(f"{a},{b}" for a, b in state["dv"]))
    goals = [s["label"] for s in state["steps"] if s["ref"] is None]
    print("OPEN:", ", ".join(goals) or "none", "| UNBOUND:", " ".join(unbound(state)) or "none")
    if finished(state):
        print(f"PROVED (next: prover.py proof {state['theorem']})")


def apply(label, goal, tactic):
    state, server = load(label), Server(mmdb.statement(label)["area"])
    server.start()
    req = {"method": "apply", "state": state, "goal": goal, "tactic": tactic}
    if os.environ.get("RUMM_LIBRARY"):
        req["library"] = os.path.abspath(os.path.expanduser(os.environ["RUMM_LIBRARY"]))
    r = server.request(req)
    for w in r.get("warnings", []):
        print("warning:", w)
    if not r["ok"]:
        print(f"FAILED ({r['error']['kind']}): {r['error']['message']}")
        sys.exit(2)
    write(label, "history.json", history(label) + [state])
    write(label, "state.json", r["state"])
    print("produced:", " ".join(r["produced"]) or "none", "| updated:", " ".join(r["updated"]) or "none",
          "| removed:", " ".join(r["removed"]) or "none")
    show(r["state"])


def undo(label):
    hist = history(label)
    if not hist:
        die("nothing to undo")
    write(label, "state.json", hist.pop())
    write(label, "history.json", hist)
    show(load(label))


def proof(label):
    state = load(label)
    if not finished(state):
        die("the state still has open goals or unbound metavariables")
    try:
        text = mmdb.compressed_proof(mmdb.load_area(mmdb.statement(label)["area"]), label, state["steps"])
    except ValueError as e:
        die(f"could not export the proof: {e}")
    with open(path(label, "prover.proof"), "w") as f:
        f.write(text + "\n")
    print(text)
    mm.check(label, path(label, "prover.proof"))


def main(a):
    cmds = {"init": (init, 1), "apply": (apply, 3), "show": (lambda l: show(load(l)), 1), "undo": (undo, 1),
            "proof": (proof, 1), "stop": (stop_all, 0)}
    if not a or a[0] not in cmds or len(a) - 1 != cmds[a[0]][1]:
        print(__doc__)
        sys.exit(1)
    cmds[a[0]][0](*a[1:])


if __name__ == "__main__":
    main(sys.argv[1:])
