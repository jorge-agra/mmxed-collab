#!/usr/bin/env python3
"""Tests of the tools on a small database. Run: python3 tests/test_tools.py"""
import contextlib, hashlib, http.server, io, json, os, shutil, subprocess, sys, tempfile, threading, time, unittest
import unittest.mock

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import collab, mm, mmdb, prover

BASE = r"""
$c ( ) -> |- wff class setvar = A. $.
$( $j syntax 'wff'; syntax 'class'; syntax 'setvar'; syntax '|-' as 'wff'; $)
$v ph ps ch x y A B $.
wph $f wff ph $.  wps $f wff ps $.  wch $f wff ch $.
vx $f setvar x $.  vy $f setvar y $.  cA $f class A $.  cB $f class B $.
wi $a wff ( ph -> ps ) $.
cv $a class x $.
wceq $a wff A = B $.
wal $a wff A. x ph $.
$( A comment with $p in it. $)
${ mp.1 $e |- ph $.  mp.2 $e |- ( ph -> ps ) $.  mp $a |- ps $. $}
eqid $a |- A = A $.
${ $d x A $.  $d y A $.
  longer $a |- (
     A. x x = A -> A = A ) $. $}
"""
MISSION = r"""$[ set.mm $]
${ t.1 $e |- ph $.  t.2 $e |- ( ph -> ch ) $.  t.3 $e |- ( ch -> ps ) $.
   tst $p |- ps $= ? $. $}
other $p |- A = A $= ? $.
done $p |- B = B $= ( eqid ) AB $.
partial $p |- B = B $= ( eqid ) A? $.
df-x $a |- A = B $.
"""


class Base(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.dir)
        for name in ("DOWNLOADS", "WORK", "CACHE", "SOLUTIONS"):
            old = getattr(mmdb, name)
            self.addCleanup(setattr, mmdb, name, old)
            setattr(mmdb, name, os.path.join(self.dir, name.lower()))
        os.makedirs(mmdb.DOWNLOADS)
        for name, text in (("set.mm", BASE), ("demo.mm", MISSION)):
            with open(os.path.join(mmdb.DOWNLOADS, name), "w") as f:
                f.write(text)
        os.makedirs(mmdb.work_dir("tst"))
        with open(os.path.join(mmdb.work_dir("tst"), "statement.json"), "w") as f:
            json.dump({"area": "demo"}, f)
        with contextlib.redirect_stderr(io.StringIO()):
            self.db = mmdb.load_area("demo")

    def out(self, f, *a):
        buf, code = io.StringIO(), 0
        with contextlib.redirect_stdout(buf):
            try:
                f(*a)
            except SystemExit as e:
                code = e.code
        return buf.getvalue(), code


class Tools(Base):
    steps = [{"label": "h1", "expr": "|- ph", "ref": "t.1", "hyps": []},
             {"label": "h2", "expr": "|- ( ph -> ch )", "ref": "t.2", "hyps": []},
             {"label": "h3", "expr": "|- ( ch -> ps )", "ref": "t.3", "hyps": []},
             {"label": "s1", "expr": "|- ch", "ref": "mp", "hyps": ["1", "2"]},
             {"label": "qed", "expr": "|- ps", "ref": "mp", "hyps": ["s1", "3"]}]

    def test_lookups(self):
        text = mm.frame_text(self.db, "longer")
        self.assertIn("|- ( A. x x = A -> A = A )", text)
        self.assertIn("$d A x", text)
        self.assertIn("for variables used only in the proof) A y", text)
        self.assertIn("longer", self.out(mm.search, ["( A. x x = A -> A = A )"])[0])
        for label, mark in (("tst", "[mission, open]"), ("partial", "[mission, open]"),
                            ("done", "[mission, proved]"), ("df-x", "[mission]")):
            self.assertIn(mark, self.out(mm.search, ["--labels", label])[0])
            self.assertIn(mark, mm.frame_text(self.db, label))
        self.assertNotIn("[mission", mm.frame_text(self.db, "longer"))
        self.assertTrue(mm.frame_text(self.db, "tst").startswith("  hyp 1  t.1 $e |- ph"))

    def test_show_proof(self):
        with contextlib.redirect_stderr(io.StringIO()) as err:
            text, code = self.out(mm.main, ["proof", "done"])
            self.assertEqual((code, "eqid" in text, "MM>" in text), (0, True, False), text)
            text, _ = self.out(mm.show_proof, "done", 5)
            self.assertIn("cut", text)
            with open(os.path.join(mmdb.CACHE, "proofs", "done.txt")) as f:
                self.assertIn("eqid", f.read())
            for label in ("tst", "partial", "eqid", "missing"):
                self.assertEqual(self.out(mm.main, ["proof", label]), ("", 1))
        self.assertIn("still open", err.getvalue())

    def test_export_and_check(self):
        proof = mmdb.compressed_proof(self.db, "tst", self.steps)
        path = os.path.join(self.dir, "p")
        with open(path, "w") as f:
            f.write(proof)
        text, code = self.out(mm.check, "tst", path)
        self.assertEqual((code, "== OK" in text), (0, True), text)
        with open(path, "w") as f:
            f.write("( mp ) AB")
        text, code = self.out(mm.check, "tst", path)
        self.assertEqual((code, "== NOT OK" in text), (1, True), text)

    def test_export_refuses_bad_steps(self):
        wrong = [dict(s) for s in self.steps]
        wrong[3]["expr"] = "|- ps"
        with self.assertRaises(ValueError):
            mmdb.compressed_proof(self.db, "tst", wrong)

    def test_open_proofs_are_not_complete(self):
        show = "MM-PA> show new_proof /compressed\nProof of x:\n---Clip out the proof below this line to\n   ( mp ) %s $.\n---"
        self.assertIsNone(mm.printed_proof(show % "AB?CD"))
        self.assertEqual(mm.printed_proof(show % "AB\n CD"), "( mp ) AB CD")

    def test_check_only_submission(self):
        os.makedirs(mmdb.SOLUTIONS)
        with open(os.path.join(mmdb.SOLUTIONS, "tst.proof"), "w") as f:
            f.write("( mp ) AB")
        with open(os.path.join(mmdb.work_dir("tst"), "statement.json"), "w") as f:
            json.dump({"area": "demo", "statementHash": "h"}, f)
        sent, index = [], {}

        def call(method, path, body=None, auth=False, refusals=False):
            if method == "GET":
                return index
            sent.append(body)
            return {"verdict": "accepted"}

        self.addCleanup(setattr, collab, "call", collab.call)
        collab.call = call
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.out(collab.main, ["submit", "--check-only", "tst"])[1], 1)
            self.assertEqual(self.out(collab.main, ["submit", "--chek-only", "tst"])[1], 1)
        self.assertEqual(sent, [])           # an old server, or a typo: nothing is sent
        index["submissions"] = {"checkOnly": True}
        text, code = self.out(collab.main, ["submit", "tst", "--check-only"])
        self.assertEqual((code, sent[-1]["checkOnly"]), (0, True))
        self.assertIn("still open", text)
        self.out(collab.main, ["submit", "tst"])
        self.assertNotIn("checkOnly", sent[-1])

    @unittest.skipUnless(mm.tool("rumm", required=False), "rumm is not installed")
    def test_long_requests_reach_rumm(self):
        # Rumm's grammar check refuses the `longer` statement, which this test does not need.
        with open(os.path.join(mmdb.DOWNLOADS, "set.mm"), "w") as f:
            f.write(BASE.split("${ $d x A")[0])
        steps = [dict(s) for s in self.steps[:3]]
        for n in range(1, 400):       # well over the size of a pipe buffer
            steps.append({"label": f"s{n}", "expr": "|- ch", "ref": "mp", "hyps": ["1", "2"]})
        steps.append({"label": "qed", "expr": "|- ps", "ref": None, "hyps": []})
        r = prover.rumm("demo", {"method": "apply", "goal": "qed", "tactic": "{ apply ~mp ? ! }",
                                 "state": {"theorem": "tst", "steps": steps, "dv": []}}, timeout=30)
        self.assertTrue(r["ok"], r["error"])

    def test_endless_output_is_stopped(self):
        text, problem = mm.run(["sh", "-c", "yes"], self.dir, 20, 10000)
        self.assertIn("endless", problem)

    def test_repeated_questions_are_shown_once(self):
        text = "start\n" + "Step 3:  which one?\n  A or B?\n" * 500 + "Step 3:  whi"
        self.assertEqual(mm.without_repeats(text),
                         "start\nStep 3:  which one?\n  A or B?\n... (repeated 500 times)")
        self.assertEqual(mm.without_repeats("a\nb\nc\nd\n"), "a\nb\nc\nd\n")

    @unittest.skipUnless(mm.tool("rumm", required=False), "rumm is not installed")
    def test_prover_from_start_to_proof(self):
        with open(os.path.join(mmdb.DOWNLOADS, "set.mm"), "w") as f:
            f.write(BASE.split("${ $d x A")[0])
        with contextlib.redirect_stderr(io.StringIO()):
            text, _ = self.out(prover.main, ["init", "tst"])
            self.assertIn("no $d for variables used only in the proof", text)
            text, code = self.out(prover.main, ["apply", "tst", "qed", "{ apply ~mp ? ! }", "--open"])
            self.assertEqual(code, 0, text)
            self.assertIn("|- ch", text)
            self.assertNotIn("h1:", text)
            self.assertIn("h1:", self.out(prover.main, ["show", "tst"])[0])
            self.out(prover.main, ["undo", "tst"])
            nested = "{ apply ~mp { apply ~mp ! ! with ~wph $ ph $ } ! with ~wph $ ch $ }"
            text, code = self.out(prover.main, ["apply", "tst", "qed", nested])
            self.assertIn("PROVED", text)
            text, code = self.out(prover.main, ["proof", "tst"])
        self.assertEqual((code, "== OK" in text), (0, True), text)

    def test_server_address(self):
        for given in ("http://localhost:8000", "http://localhost:8000/", "http://localhost:8000/api/v1",
                      "http://localhost:8000/api/v1/"):
            self.assertEqual(collab.base_address(given), "http://localhost:8000")

    def test_version_compares_with_the_remote(self):
        def git(where, *args):
            subprocess.run(["git", "-C", where, "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args],
                           check=True, capture_output=True)
        origin, clone = os.path.join(self.dir, "origin"), os.path.join(self.dir, "clone")
        os.makedirs(origin)
        git(origin, "init", "-q")
        git(origin, "commit", "-q", "--allow-empty", "-m", "one")
        git(self.dir, "clone", "-q", origin, clone)
        self.addCleanup(setattr, collab, "ROOT", collab.ROOT)
        collab.ROOT = clone
        self.assertEqual(self.out(collab.version)[1], 0)
        git(origin, "commit", "-q", "--allow-empty", "-m", "two")
        text, code = self.out(collab.version)
        self.assertEqual((code, "out of date by 1 commit:" in text), (1, True), text)


class Claims(Base):
    """The claim commands against a loopback server. `replies` maps "METHOD path" to (status, body)."""
    CLAIM = "/api/v1/missions/demo/statements/tst/claim"
    ATTEMPTS = "/api/v1/missions/demo/statements/tst/attempts"
    EXPIRES = 1797260400000

    def setUp(self):
        super().setUp()
        self.sent, self.replies = [], {"GET /api/v1": (200, {"claims": {"required": True, "ttlSeconds": 3600}})}
        test = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def reply(self):
                body = self.rfile.read(int(self.headers.get("Content-Length") or 0))
                test.sent.append((self.command, self.path, self.headers.get("Authorization"), body))
                status, out = test.replies.get(f"{self.command} {self.path}", (404, {"error": {"code": "no_route"}}))
                out = out if isinstance(out, bytes) else json.dumps(out).encode()
                self.send_response(status)
                self.send_header("Content-Length", str(len(out)))
                self.end_headers()
                self.wfile.write(out)

            do_GET = do_POST = do_DELETE = reply

            def log_message(self, *a):
                pass

        httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=httpd.serve_forever, kwargs={"poll_interval": 0.01}, daemon=True).start()
        self.addCleanup(httpd.server_close)
        self.addCleanup(httpd.shutdown)
        for name in ("TOKEN", "SERVER"):
            self.addCleanup(setattr, collab, name, getattr(collab, name))
            setattr(collab, name, os.path.join(self.dir, name.lower()))
        env = unittest.mock.patch.dict(os.environ, {"MMXED": f"http://127.0.0.1:{httpd.server_port}",
                                                    "no_proxy": "127.0.0.1"})
        env.start()
        self.addCleanup(env.stop)
        with open(collab.TOKEN, "w") as f:
            f.write("secret\n")
        self.when = time.strftime("%Y-%m-%d %H:%M", time.localtime(self.EXPIRES / 1000))

    def run_collab(self, *a):
        """Standard output, standard error, exit code."""
        with contextlib.redirect_stderr(io.StringIO()) as err:
            text, code = self.out(collab.main, list(a))
        return text, err.getvalue(), code

    def requests(self):
        return [f"{method} {path}" for method, path, _, _ in self.sent]

    def refusal(self, code):
        return 409, {"error": {"code": code, "message": f"the server's words on {code}"}}

    def test_claim(self):
        for refreshed in (False, True):
            self.sent.clear()
            self.replies["POST " + self.CLAIM] = (200, {"area": "demo", "label": "tst", "expires": self.EXPIRES,
                                                        "expiresIn": 3599, "refreshed": refreshed})
            text, _, code = self.run_collab("claim", "demo", "tst")
            self.assertEqual(code, 0)
            self.assertEqual(self.requests(), ["GET /api/v1", "POST " + self.CLAIM])
            self.assertEqual(self.sent[-1][2:], ("Bearer secret", b""))
            self.assertIn("demo tst", text)
            self.assertIn(self.when, text)
            self.assertIn("59 minutes", text)
            self.assertEqual("already held" in text, refreshed)

    def test_claim_commands_need_a_token_and_good_arguments(self):
        self.assertEqual(self.run_collab("claim", "demo", "a/b")[2], 1)
        os.remove(collab.TOKEN)
        for args in (("claim", "demo", "tst"), ("release", "demo", "tst"), ("claims",)):
            _, err, code = self.run_collab(*args)
            self.assertEqual(code, 1)
            self.assertIn("collab.py login", err)
        self.assertIn("not a Metamath label", self.run_collab("claim", "demo", "a/b")[1])
        self.assertEqual(self.sent, [])

    def test_claim_refusals(self):
        for name in ("claimed", "already_proved", "not_provable", "reserved"):
            self.replies["POST " + self.CLAIM] = self.refusal(name)
            self.assertEqual(self.run_collab("claim", "demo", "tst"), ("", f"error: the server's words on {name}\n", 1))

    def test_claim_error_without_a_message(self):
        self.replies["POST " + self.CLAIM] = (502, b"<html>bad gateway</html>")
        _, err, code = self.run_collab("claim", "demo", "tst")
        self.assertEqual((code, "HTTP 502 <html>" in err), (1, True), err)

    def test_release(self):
        texts = set()
        for released in (True, False):
            self.sent.clear()
            self.replies["DELETE " + self.CLAIM] = (200, {"area": "demo", "label": "tst", "released": released})
            text, _, code = self.run_collab("release", "demo", "tst")
            self.assertEqual(code, 0)
            self.assertEqual(self.requests(), ["GET /api/v1", "DELETE " + self.CLAIM])
            self.assertEqual(self.sent[-1][2], "Bearer secret")
            texts.add(text)
        self.assertEqual(len(texts), 2)

    def test_own_claims(self):
        mine = [{"area": "demo", "label": "tst", "expires": self.EXPIRES, "expiresIn": 125},
                {"area": "also", "label": "other", "expires": self.EXPIRES + 3600000, "expiresIn": 3600}]
        self.replies["GET /api/v1/me/claims"] = (200, {"claims": mine})
        text, _, code = self.run_collab("claims")
        first, second = text.splitlines()
        self.assertEqual((code, self.sent[-1][2]), (0, "Bearer secret"))
        for part in ("demo", "tst", self.when, "2 minutes"):
            self.assertIn(part, first)
        for part in ("also", "other", collab.local_time(self.EXPIRES + 3600000), "60 minutes"):
            self.assertIn(part, second)
        self.replies["GET /api/v1/me/claims"] = (200, {"claims": []})
        text, _, code = self.run_collab("claims")
        self.assertEqual((code, "no live claims" in text), (0, True), text)

    def test_older_server_without_claims(self):
        self.replies["GET /api/v1"] = (200, {"submissions": {"checkOnly": True}})
        for args in (("claim", "demo", "tst"), ("release", "demo", "tst"), ("claims",)):
            self.sent.clear()
            text, _, code = self.run_collab(*args)
            self.assertEqual((code, "does not use claims" in text), (0, True), text)
            self.assertEqual(self.requests(), ["GET /api/v1"])

    def test_tasks_show_claims(self):
        os.remove(collab.TOKEN)
        task = {"label": "tst", "steps_pred": 12, "title": "A title"}
        self.replies["GET /api/v1/missions/demo/tasks"] = (200, {"tasks": [
            task, {**task, "claim": None}, {**task, "claim": {"login": "ada", "expires": self.EXPIRES}}]})
        text, _, code = self.run_collab("tasks", "demo")
        today = "tst                     12  A title"
        self.assertEqual(code, 0)
        self.assertEqual(text.splitlines(), [today, today, f"{today}  [claimed by ada until {self.when}]"])

    TASKS = "/api/v1/missions/demo/tasks"
    TASK = {"label": "tst", "steps_pred": 12, "title": "A title", "claim": None}
    LINE = "tst                     12  A title"

    def test_tasks_mark_own_claims_and_count_others(self):
        own = {**self.TASK, "claim": {"login": "ada", "expires": self.EXPIRES}}
        for count, last in ((0, None), (1, "1 lemma is claimed by others"), (2, "2 lemmas are claimed by others")):
            self.sent.clear()
            self.replies["GET " + self.TASKS] = (200, {"tasks": [self.TASK, own], "claimedByOthers": count})
            text, err, code = self.run_collab("tasks", "demo")
            lines = text.splitlines()
            self.assertEqual((code, err, lines[:2]), (0, "", [self.LINE, f"{self.LINE}  [yours until {self.when}]"]))
            self.assertEqual(len(lines), 3 if last else 2)
            if last:
                self.assertTrue(lines[2].startswith(last), lines[2])
            self.assertEqual([(path, auth) for _, path, auth, _ in self.sent], [(self.TASKS, "Bearer secret")])

    def test_tasks_without_a_sign_in(self):
        os.remove(collab.TOKEN)
        self.replies["GET " + self.TASKS] = (200, {"tasks": [self.TASK], "claimedByOthers": 2})
        text, err, code = self.run_collab("tasks", "demo")
        self.assertEqual((code, err, text.splitlines()[0]), (0, "", self.LINE))
        self.assertIn("2 lemmas are claimed and", text)      # some may be the user's own
        self.assertEqual([auth for _, _, auth, _ in self.sent], [None])

    def test_tasks_when_none_are_open(self):
        for count, words in ((3, "3 lemmas are claimed by others and not listed, so none is open now"),
                             (0, "there are no open lemmas")):
            self.replies["GET " + self.TASKS] = (200, {"tasks": [], "claimedByOthers": count})
            text, _, code = self.run_collab("tasks", "demo")
            self.assertEqual((code, words in text), (0, True), text)

    def test_tasks_with_a_refused_token(self):
        anonymous = (200, {"tasks": [self.TASK], "claimedByOthers": 1})
        # The stand-in answers by path only, so switch to the public reply once the token was refused.
        real = collab.call

        def call(*a, **k):
            self.replies["GET " + self.TASKS] = (401, {"error": {"code": "expired_token"}}) if k.get("auth") else anonymous
            return real(*a, **k)

        with unittest.mock.patch.object(collab, "call", call):
            text, err, code = self.run_collab("tasks", "demo")
        self.assertEqual((code, text.splitlines()[0]), (0, self.LINE))
        self.assertIn("1 lemma is claimed and", text)
        self.assertIn("collab.py login", err)
        self.assertNotIn("secret", text + err)
        self.assertEqual([auth for _, _, auth, _ in self.sent], ["Bearer secret", None])

    def test_tasks_report_other_errors(self):
        body = {"error": {"code": "export_failed", "message": "no"}}
        self.replies["GET " + self.TASKS] = (502, body)
        self.assertEqual(self.run_collab("tasks", "demo"),
                         ("", f"error: GET {self.TASKS}: HTTP 502 {json.dumps(body)}\n", 1))

    def test_get_shows_the_claim(self):
        os.remove(collab.TOKEN)
        st = {"area": "demo", "statementHash": "h", "base": {"sha256": hashlib.sha256(BASE.encode()).hexdigest()},
              "statement": {"title": "A title", "status": "open", "steps_pred": 12, "deps": ["mp"]}}
        self.replies["GET /api/v1/missions/demo/files/collector"] = (200, MISSION.encode())
        head = "tst: A title  (predicted steps: 12, status: open)\n\nsuggested statements: mp\n"
        tail = "work folder: work/tst/\n"
        for extra, line in (({}, ""), ({"claim": None}, "claim: nobody has claimed this lemma\n"),
                            ({"claim": {"login": "ada", "expires": self.EXPIRES}},
                             f"claim: claimed by ada until {self.when}\n")):
            self.replies["GET /api/v1/missions/demo/statements/tst"] = (200, {**st, **extra})
            self.assertEqual(self.run_collab("get", "demo", "tst"), (head + line + tail, "", 0))
        self.assertEqual({(method, auth) for method, _, auth, _ in self.sent}, {("GET", None)})

    def setmm_download(self, mode="ok", base=None, local=None):
        """Two independent loopback sources; only the GitHub address is replaced."""
        self.github_sent = []
        self.download_base = {"sha256": hashlib.sha256(BASE.encode()).hexdigest(),
                              "commit": "844c01282c43f4ed03a8d302f19cd971a3a2be8c", "dirty": False}
        if base:
            self.download_base.update(base)
        self.replies["GET /api/v1/missions/demo/statements/tst"] = (200, {
            "area": "demo", "base": self.download_base,
            "statement": {"title": "A title", "status": "open"}})
        self.replies["GET /api/v1/missions/demo/files/set.mm"] = (200, BASE.encode())
        self.replies["GET /api/v1/missions/demo/files/collector"] = (200, MISSION.encode())
        self.setmm_path = os.path.join(mmdb.DOWNLOADS, "set.mm")
        if local is None:
            os.remove(self.setmm_path)
        else:
            with open(self.setmm_path, "wb") as f:
                f.write(local)
        test = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                test.github_sent.append((self.command, self.path, dict(self.headers)))
                if mode == "timeout":
                    time.sleep(0.15)
                    return
                self.send_response(302 if mode == "redirect" else 404 if mode == "404" else 200)
                if mode == "redirect":
                    self.send_header("Location", "/redirect-target")
                out = b"wrong hash" if mode == "mismatch" else BASE.encode()
                self.send_header("Content-Length", str(len(out) + (100 if mode == "broken" else 0)))
                self.end_headers()
                self.wfile.write(out)

            def log_message(self, *a):
                pass

        httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        address = f"http://127.0.0.1:{httpd.server_port}/{{commit}}/set.mm"
        if mode == "refused":
            httpd.server_close()
        else:
            threading.Thread(target=httpd.serve_forever, kwargs={"poll_interval": 0.01}, daemon=True).start()
            self.addCleanup(httpd.server_close)
            self.addCleanup(httpd.shutdown)
        patch = unittest.mock.patch.object(collab, "GITHUB_SETMM", address)
        patch.start()
        self.addCleanup(patch.stop)

    def assert_setmm_installed(self, github=True, server=False, attempted=None):
        text, err, code = self.run_collab("get", "demo", "tst")
        self.assertEqual((err, code), ("", 0))
        with open(self.setmm_path, "rb") as f:
            self.assertEqual(f.read(), BASE.encode())
        self.assertFalse(os.path.exists(self.setmm_path + ".part"))
        self.assertEqual(len(self.github_sent), int(github))
        self.assertEqual(self.requests().count("GET /api/v1/missions/demo/files/set.mm"), int(server))
        lines = [line for line in text.splitlines() if "downloading" in line]
        self.assertEqual(len(lines), int(github if attempted is None else attempted) + int(server))
        for line in lines:
            self.assertIn("downloading set.mm", line)
            self.assertTrue("GitHub" in line or "server" in line)
        if server:
            self.assertRegex(text, r"GitHub not used: .+; falling back to the server")
        return text

    def test_get_setmm_github_missing(self):
        self.setmm_download()
        text = self.assert_setmm_installed()
        self.assertNotIn("falling back", text)
        method, path, headers = self.github_sent[0]
        self.assertEqual((method, path), ("GET", f"/{self.download_base['commit']}/set.mm"))
        self.assertNotIn("authorization", {key.lower() for key in headers})
        for private in ("secret", "demo", "tst", collab.server()):
            self.assertNotIn(private, path + json.dumps(headers))

    def test_get_setmm_github_replaces_old_hash(self):
        self.setmm_download(local=b"old base")
        self.assert_setmm_installed()

    def test_get_setmm_github_refused(self):
        self.setmm_download("refused")
        self.assertIn("download failed", self.assert_setmm_installed(github=False, server=True, attempted=True))

    def test_get_setmm_github_timeout(self):
        self.setmm_download("timeout")
        with unittest.mock.patch.object(collab, "GITHUB_TIMEOUT", 0.03):
            self.assertIn("timed out", self.assert_setmm_installed(server=True))

    def test_get_setmm_github_404(self):
        self.setmm_download("404")
        self.assertIn("HTTP 404", self.assert_setmm_installed(server=True))

    def test_get_setmm_github_redirect(self):
        self.setmm_download("redirect")
        self.assertIn("HTTP 302", self.assert_setmm_installed(server=True))
        self.assertFalse(any(path == "/redirect-target" for _, path, _ in self.github_sent))

    def test_get_setmm_github_broken_body(self):
        self.setmm_download("broken")
        self.assertIn("download failed", self.assert_setmm_installed(server=True))

    def test_get_setmm_github_wrong_hash(self):
        self.setmm_download("mismatch")
        self.assertIn("another sha256", self.assert_setmm_installed(server=True))

    def test_get_setmm_dirty_base(self):
        self.setmm_download(base={"dirty": True})
        self.assert_setmm_installed(github=False, server=True)

    def test_get_setmm_missing_commit(self):
        self.setmm_download()
        del self.download_base["commit"]
        self.assert_setmm_installed(github=False, server=True)

    def test_get_setmm_null_commit(self):
        self.setmm_download(base={"commit": None})
        self.assert_setmm_installed(github=False, server=True)

    def test_get_setmm_invalid_commit(self):
        self.setmm_download()
        for commit in ("../../x", "A" * 40, "a" * 39, "a" * 41, "a" * 40 + "\n", 123):
            with self.subTest(commit=commit):
                self.download_base["commit"] = commit
                if os.path.exists(self.setmm_path):
                    os.remove(self.setmm_path)
                self.sent.clear()
                self.assert_setmm_installed(github=False, server=True)

    def test_get_setmm_missing_dirty_is_clean(self):
        self.setmm_download()
        del self.download_base["dirty"]
        self.assert_setmm_installed()

    def test_get_setmm_neither_hash_matches(self):
        self.setmm_download("mismatch", local=b"keep these bytes")
        self.replies["GET /api/v1/missions/demo/files/set.mm"] = (200, b"also wrong")
        _, err, code = self.run_collab("get", "demo", "tst")
        self.assertEqual(code, 1)
        self.assertIn("does not match the statement's base", err)
        with open(self.setmm_path, "rb") as f:
            self.assertEqual(f.read(), b"keep these bytes")
        self.assertFalse(os.path.exists(self.setmm_path + ".part"))

    def test_get_setmm_matching_local_needs_no_download(self):
        self.setmm_download(local=BASE.encode())
        self.assertNotIn("downloading", self.assert_setmm_installed(github=False))

    def test_get_setmm_default_address(self):
        self.assertEqual(collab.GITHUB_SETMM.format(commit="844c01282c43f4ed03a8d302f19cd971a3a2be8c"),
                         "https://raw.githubusercontent.com/metamath/set.mm/844c01282c43f4ed03a8d302f19cd971a3a2be8c/set.mm")
        self.assertEqual(collab.GITHUB_TIMEOUT, 30)

    def ready_to_submit(self):
        os.makedirs(mmdb.SOLUTIONS)
        path = os.path.join(mmdb.SOLUTIONS, "tst.proof")
        with open(path, "w") as f:
            f.write("( mp ) AB")
        with open(os.path.join(mmdb.work_dir("tst"), "statement.json"), "w") as f:
            json.dump({"area": "demo", "statementHash": "h"}, f)
        return path

    def test_submit_without_a_claim(self):
        path = self.ready_to_submit()
        for name, advice in (("not_claimed", "collab.py claim demo tst"), ("claimed", "do not submit")):
            self.sent.clear()
            self.replies["POST " + self.ATTEMPTS] = self.refusal(name)
            text, err, code = self.run_collab("submit", "tst")
            self.assertEqual(code, 1)
            self.assertIn(f"the server's words on {name}", err)
            self.assertIn(advice, err)
            self.assertNotIn("HTTP 409", text + err)
            self.assertEqual(self.requests(), ["POST " + self.ATTEMPTS])
            with open(path) as f:
                self.assertEqual(f.read(), "( mp ) AB")

    def test_submit_reports_other_errors_as_before(self):
        self.ready_to_submit()
        for status, name in ((401, "unauthorized"), (409, "something_else")):
            body = {"error": {"code": name, "message": "no"}}
            self.replies["POST " + self.ATTEMPTS] = (status, body)
            self.assertEqual(self.run_collab("submit", "tst"),
                             ("", f"error: POST {self.ATTEMPTS}: HTTP {status} {json.dumps(body)}\n", 1))

    def test_check_only_sends_no_claim_request(self):
        self.ready_to_submit()
        self.replies["GET /api/v1"][1]["submissions"] = {"checkOnly": True}
        self.replies["POST " + self.ATTEMPTS] = (200, {"verdict": "accepted"})
        self.assertEqual(self.run_collab("submit", "--check-only", "tst")[2], 0)
        self.assertEqual(self.requests(), ["GET /api/v1", "POST " + self.ATTEMPTS])

    def test_help_lists_the_claim_commands(self):
        text = self.run_collab()[0]
        for name in ("claim <area> <label>", "release <area> <label>", "claims "):
            self.assertIn("collab.py " + name, text)


if __name__ == "__main__":
    unittest.main()
