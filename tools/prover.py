#!/usr/bin/env python3
"""Build a Metamath proof step by step with Rumm, then export and verify it.

    prover.py init <label>            start the proof: hypotheses h1.. and goal qed
    prover.py apply <label> <goal> '<tactic>'   apply a tactic to an open goal; prints the new state
    prover.py show <label>            the state: worksheet, OPEN goals, UNBOUND metavariables
    prover.py undo <label>            go back one apply
    prover.py proof <label>           once PROVED: write the proof and verify it (mm.py check)

With --open, apply and show leave out the steps that are done.

Look statements up with mm.py frame and mm.py search. Fetch the lemma first (collab.py get). Set
RUMM_LIBRARY to a .rmm file to use its tactics with { use ... }.

Adapted from rumm/examples/agentic-poc/prover.py (https://github.com/jorge-agra/rumm, commit
5262042, Apache-2.0). Changes: works on fetched mission lemmas, shows $d, looks up through mm.py,
runs rumm once per step instead of keeping a server behind a named pipe, and exports the proof from
the saved state instead of replaying a tactic.
"""
import json, os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mm, mmdb
from mmdb import ROOT, die


# ---------- rumm ----------

def rumm(area, req, timeout=120):
    """Send one request to `rumm serve` and return its answer.

    Each call starts rumm anew, which takes about half a second with set.mm. Nothing stays running,
    and requests of any size go through its standard input."""
    base, collector = mmdb.area_files(area)
    folder = os.path.join(mmdb.WORK, ".rumm", area)
    with open(collector, encoding="utf-8") as f:
        mm.private_copy(folder, f.read(), base)
    try:
        done = subprocess.run([mm.tool("rumm"), "serve", "--db", "check.mm"], cwd=folder, text=True,
                              input=json.dumps({**req, "id": 1}) + "\n", capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        die(f"rumm did not finish this tactic in {timeout} s; the state is unchanged. Try a smaller step")
    try:
        return json.loads(done.stdout)
    except ValueError:
        die(f"rumm failed (exit code {done.returncode}); the state is unchanged\n{done.stderr[-2000:]}")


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
    if not s.dummy_dv:
        print("note: the statement has no $d for variables used only in the proof, so the proof cannot use a new\n"
              "variable that must be distinct from others (references/rumm.md, \"No spare variable\")")
    show(load(label))


def finished(state):
    return not any(s["ref"] is None for s in state["steps"]) and not unbound(state)


def unbound(state):
    return sorted(set(re.findall(r"&[A-Z]\d+", " ".join(s["expr"] for s in state["steps"]))))


def show(state, only_open=False):
    for s in state["steps"]:
        if only_open and s["ref"] is not None:
            continue
        print(f"{s['label']}:{','.join(s['hyps'])}:{s['ref'] or '?'} {s['expr']}")
    if state["dv"]:
        print("$d used:", " ".join(f"{a},{b}" for a, b in state["dv"]))
    goals = [s["label"] for s in state["steps"] if s["ref"] is None]
    print("OPEN:", ", ".join(goals) or "none", "| UNBOUND:", " ".join(unbound(state)) or "none")
    if finished(state):
        print(f"PROVED (next: prover.py proof {state['theorem']})")


def apply(label, goal, tactic, only_open=False):
    state = load(label)
    req = {"method": "apply", "state": state, "goal": goal, "tactic": tactic}
    if os.environ.get("RUMM_LIBRARY"):
        req["library"] = os.path.abspath(os.path.expanduser(os.environ["RUMM_LIBRARY"]))
    r = rumm(mmdb.statement(label)["area"], req)
    for w in r.get("warnings", []):
        print("warning:", w)
    if not r["ok"]:
        print(f"FAILED ({r['error']['kind']}): {r['error']['message']}")
        sys.exit(2)
    write(label, "history.json", history(label) + [state])
    write(label, "state.json", r["state"])
    print("produced:", " ".join(r["produced"]) or "none", "| updated:", " ".join(r["updated"]) or "none",
          "| removed:", " ".join(r["removed"]) or "none")
    show(r["state"], only_open)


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
    flags = {"only_open": True} if "--open" in a and a[0] in ("apply", "show") else {}
    if flags:
        a = [x for x in a if x != "--open"]
    cmds = {"init": (init, 1), "apply": (apply, 3), "show": (lambda l, **k: show(load(l), **k), 1), "undo": (undo, 1),
            "proof": (proof, 1)}
    if not a or a[0] not in cmds or len(a) - 1 != cmds[a[0]][1]:
        print(__doc__)
        sys.exit(1)
    cmds[a[0]][0](*a[1:], **flags)


if __name__ == "__main__":
    main(sys.argv[1:])
