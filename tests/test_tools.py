#!/usr/bin/env python3
"""Tests of the tools on a small database. Run: python3 tests/test_tools.py"""
import contextlib, io, json, os, shutil, subprocess, sys, tempfile, unittest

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


class Tools(unittest.TestCase):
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

        def call(method, path, body=None, auth=False):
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


if __name__ == "__main__":
    unittest.main()
