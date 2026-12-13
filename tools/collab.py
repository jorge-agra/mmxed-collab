#!/usr/bin/env python3
"""Talk to the MMXed server: sign in, read the mission, fetch a lemma, submit a proof.

    collab.py server <address>           remember the server address your user gave you
    collab.py version                    is this clone up to date with its git repository?
    collab.py login                      sign in through GitHub (a person enters a code)
    collab.py me | logout                who is signed in; revoke the token
    collab.py missions                   report on all missions
    collab.py report <area> [<label>]    report on a mission or a lemma
    collab.py tasks <area>               lemmas open for work
    collab.py get <area> <label>         download the files and the statement
    collab.py submit <label>             submit Solutions/<label>.proof (an accepted proof is final)
    collab.py submit --check-only <label>   have the server check it without recording the lemma as proved
    collab.py attempts                   your submissions

The token is kept in .mmxed-token and is never printed.
"""
import hashlib, json, os, subprocess, sys, time, urllib.error, urllib.parse, urllib.request

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmdb
from mmdb import ROOT, die

TOKEN, SERVER = os.path.join(ROOT, ".mmxed-token"), os.path.join(ROOT, ".mmxed-server")


def server():
    url = os.environ.get("MMXED") or (open(SERVER).read().strip() if os.path.isfile(SERVER) else "")
    if not url:
        die("no server address; ask your user for it, then run: python3 tools/collab.py server <address>")
    return base_address(url)


def base_address(url):
    """The address without /api/v1: the paths used here include it."""
    return url.strip().rstrip("/").removesuffix("/api/v1").rstrip("/")


def set_server(url):
    u = urllib.parse.urlparse(url)
    if u.scheme not in ("http", "https") or not u.hostname or u.username:
        die("not a server address; ask your user for the one shown on their MMXed server's collab page")
    if u.scheme == "http" and u.hostname not in ("127.0.0.1", "localhost", "::1"):
        die("use https for a server that is not on this machine: your token would be sent in clear")
    url = base_address(url)
    # A token belongs to the server that issued it.
    if os.path.isfile(TOKEN) and os.path.isfile(SERVER) and open(SERVER).read().strip() != url:
        os.remove(TOKEN)
        print("the stored token was for another server and has been removed")
    with open(SERVER, "w") as f:
        f.write(url + "\n")
    print("server:", url)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None              # never carry the token to another address


OPENER = urllib.request.build_opener(NoRedirect)


def call(method, path, body=None, auth=False, raw=False, fail=True):
    headers = {"Accept": "application/json"}
    if auth:
        if not os.path.isfile(TOKEN):
            die("not signed in; run: python3 tools/collab.py login")
        headers["Authorization"] = "Bearer " + open(TOKEN).read().strip()
    data = None
    if body is not None:
        data, headers["Content-Type"] = json.dumps(body).encode(), "application/json"
    req = urllib.request.Request(server() + path, data=data, headers=headers, method=method)
    try:
        with OPENER.open(req, timeout=180) as r:
            out = r.read()
    except urllib.error.HTTPError as e:
        out = e.read()
        if fail:
            die(f"{method} {path}: HTTP {e.code} {out.decode('utf-8', 'replace')[:500]}")
    except (urllib.error.URLError, TimeoutError) as e:
        die(f"cannot reach {server()}: {getattr(e, 'reason', e)}")
    if raw:
        return out
    return json.loads(out) if out else {}


def quote(s):
    return urllib.parse.quote(s, safe="")


def git(*args):
    env = {**os.environ, "GIT_TERMINAL_PROMPT": "0"}
    try:
        r = subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True, env=env, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as e:
        die(f"git {args[0]}: {e}")
    if r.returncode:
        die(f"cannot check for updates: git {args[0]}: {r.stderr.strip()}")
    return r.stdout.strip()


def version():
    git("fetch", "--quiet")
    print("this clone:", git("log", "-1", "--format=%h %cs"))
    behind = int(git("rev-list", "--count", "HEAD..@{upstream}"))
    if behind:
        print(f"out of date by {behind} commit{'' if behind == 1 else 's'}: run git pull, then read SKILL.md again")
        sys.exit(1)
    print("ok: up to date")


def login():
    s = call("POST", "/api/v1/auth/sign-ins")
    print(f"Ask your user to open {s['verification_uri']} and enter the code {s['user_code']}", flush=True)
    wait, t0 = s.get("interval", 5), time.time()
    while time.time() - t0 < 900:
        time.sleep(wait)
        r = call("POST", f"/api/v1/auth/sign-ins/{quote(str(s['id']))}/poll", fail=False)
        if r.get("token"):
            fd = os.open(TOKEN, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
            os.fchmod(fd, 0o600)
            with os.fdopen(fd, "w") as f:
                f.write(r["token"] + "\n")
            print("signed in; the token is stored in .mmxed-token")
            return
        state = r.get("code") or (r.get("error") or {}).get("code")
        if state not in ("authorization_pending", "slow_down", "github_unavailable"):
            die(f"sign-in failed: {state}")
        wait = r.get("interval", wait)
    die("the code was not entered in time; run login again")


def get(area, label):
    mmdb.check_label(area), mmdb.check_label(label)
    base = f"/api/v1/missions/{quote(area)}"
    st = call("GET", f"{base}/statements/{quote(label)}")
    os.makedirs(mmdb.DOWNLOADS, exist_ok=True)
    setmm, want = os.path.join(mmdb.DOWNLOADS, "set.mm"), st["base"]["sha256"]

    def sha(path):
        h = hashlib.sha256()
        with open(path, "rb") as f:
            for part in iter(lambda: f.read(1 << 20), b""):
                h.update(part)
        return h.hexdigest()

    if not os.path.isfile(setmm) or sha(setmm) != want:
        print("downloading set.mm ...")
        data = call("GET", f"{base}/files/set.mm", raw=True)
        if hashlib.sha256(data).hexdigest() != want:
            die("the downloaded set.mm does not match the statement's base; try again")
        with open(setmm + ".part", "wb") as f:
            f.write(data)
        os.replace(setmm + ".part", setmm)
    with open(os.path.join(mmdb.DOWNLOADS, area + ".mm"), "wb") as f:
        f.write(call("GET", f"{base}/files/collector", raw=True))
    folder = mmdb.work_dir(label)
    os.makedirs(folder, exist_ok=True)
    with open(os.path.join(folder, "statement.json"), "w") as f:
        json.dump(st, f, indent=1)
    s = st["statement"]
    print(f"{label}: {s['title']}  (predicted steps: {s.get('steps_pred') or 'unknown'}, status: {s['status']})\n")
    for sec in s.get("sections", []):
        print(f"## {sec['title']}\n\n{sec['body']}\n")
    print("suggested statements:", " ".join(s.get("deps", [])) or "none")
    print(f"work folder: work/{label}/")


def submit(*args):
    check_only = "--check-only" in args
    labels = [a for a in args if a != "--check-only"]
    if len(labels) != 1 or labels[0].startswith("-"):
        die("usage: collab.py submit [--check-only] <label>")
    label = labels[0]
    st, path = mmdb.statement(label), os.path.join(mmdb.SOLUTIONS, label + ".proof")
    if not os.path.isfile(path):
        die(f"no Solutions/{label}.proof; run: python3 tools/mm.py check {label} <proof-file>")
    body = {"statementHash": st["statementHash"], "proof": open(path).read().strip()}
    if check_only:
        # An older server ignores the flag and would record the proof for good.
        if call("GET", "/api/v1").get("submissions", {}).get("checkOnly") is not True:
            die("this server cannot check without recording; nothing was sent")
        body["checkOnly"] = True
    r = call("POST", f"/api/v1/missions/{quote(st['area'])}/statements/{quote(label)}/attempts", body, auth=True)
    print(json.dumps(r, indent=1))
    if check_only and r.get("verdict") == "accepted":
        print("check only: the proof is correct; the lemma is still open")
    sys.exit(0 if r.get("verdict") == "accepted" else 1)


def report(*where):
    path = "/api/v1/reports/missions"
    if where:
        path += "/" + quote(where[0])
    if len(where) == 2:
        path += "/lemmas/" + quote(where[1])
    print(call("GET", path + "?format=markdown", raw=True).decode())


def tasks(area):
    for t in call("GET", f"/api/v1/missions/{quote(area)}/tasks")["tasks"]:
        print(f"{t['label']:16} {t.get('steps_pred') or '?':>9}  {t['title']}")


def logout():
    call("DELETE", "/api/v1/auth/token", auth=True)
    os.remove(TOKEN)
    print("signed out")


def main(a):
    show = lambda path: print(json.dumps(call("GET", path, auth=True), indent=1))
    cmds = {"server": (set_server, 1, 1), "version": (version, 0, 0), "login": (login, 0, 0),
            "me": (lambda: show("/api/v1/me"), 0, 0), "logout": (logout, 0, 0), "missions": (report, 0, 0),
            "report": (report, 1, 2), "tasks": (tasks, 1, 1), "get": (get, 2, 2), "submit": (submit, 1, 2),
            "attempts": (lambda: show("/api/v1/me/attempts"), 0, 0)}
    if not a or a[0] not in cmds or not cmds[a[0]][1] <= len(a) - 1 <= cmds[a[0]][2]:
        print(__doc__)
        sys.exit(1)
    cmds[a[0]][0](*a[1:])


if __name__ == "__main__":
    main(sys.argv[1:])
