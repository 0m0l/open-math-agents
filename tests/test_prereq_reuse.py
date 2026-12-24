#!/usr/bin/env python3
"""tools/prereq_store.py and tools/batch_check.sh reuse_check: compiled prerequisites are reused only when everything
they were compiled from is unchanged, and no verdict that reuse could have spoiled is ever given.

No Lean and no bubblewrap here: a stub bwrap compiles a module to "compiled <its source> with <its imports' files>".
Run: python3 -I tests/test_prereq_reuse.py"""
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "tools"))
import prereq_store  # noqa: E402

BWRAP = r'''#!/usr/bin/env python3
import json, os, pathlib, sys
args = sys.argv[1:]
at = {args[i + 2]: (args[i], args[i + 1]) for i, a in enumerate(args) if a in ("--bind", "--ro-bind")}
mode, module = args[-2:]
ctl = pathlib.Path(os.environ["STUB"])
with open(ctl / "calls", "a") as f:
    f.write(json.dumps([mode, module, at, args[:args.index("bash")], os.environ.get("CAPPED")]) + "\n")
if (ctl / "hangs").exists():
    import time; time.sleep(60)
name = module.replace(".", "/").replace("«", "").replace("»", "")
if (ctl / f"{mode}-fails").exists():
    sys.exit(1)
if mode == "replay":
    build = pathlib.Path(at[os.environ["OMA_FC"] + "/.lake/build"][1]) / "lib/lean"
    text = (build / (name + ".olean")).read_text()
    # what it was compiled with is there too
    sys.exit(0 if all((build / b).is_file() for b in json.loads(text.split(" with ")[1])) else 3)
sources = pathlib.Path(at["/work/sources"][1])
if name.startswith("FormalConjectures/"):  # it is in the read-only project already: nothing may be copied over it
    assert not (sources / "FormalConjectures").exists()
    sources = pathlib.Path(at[os.environ["OMA_FC"] + "/FormalConjectures"][1]).parent
source = (sources / (name + ".lean")).read_text()
build = pathlib.Path(at["/work/fc-template/.lake/build"][1]) / "lib/lean"
below = [str(p.relative_to(build)) for lib in ("OMAStatements", "OMAReductions") for p in sorted(build.glob(lib + "/*.olean"))]
out = pathlib.Path(at["/work/out"][1]) / "files/lib/lean" / name
out.parent.mkdir(parents=True)
for suffix in (".olean", ".ilean", ".trace"):
    pathlib.Path(str(out) + suffix).write_text(f"compiled {source} with {json.dumps(below)}")
if (ctl / "leaves-link").exists():
    os.unlink(str(out) + ".olean"); os.symlink("/etc/passwd", str(out) + ".olean")
if (ctl / "leaves-extra").exists():
    (out.parent / "Other.olean").write_text("not mine")
'''


class Base(unittest.TestCase):
    def setUp(self):
        self.t = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.t, ignore_errors=True)
        self.fc, self.store, self.stub = self.t / "fc", self.t / "store", self.t / "stub"
        self.main = self.t / "main"
        for d in (self.fc / ".lake/build/lib/lean", self.fc / ".lake/packages", self.fc / "FormalConjectures/Wikipedia",
                  self.stub, self.t / "bin", self.main / "tools", self.main / "statements", self.main / "reductions"):
            d.mkdir(parents=True)
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            (self.fc / name).write_text(name)
        (self.fc / ".lake/build/lib/lean/Base.olean").write_text("base")
        (self.fc / ".lake/build/lib/lean/Base.olean.hash").write_text("1")
        subprocess.run(["git", "init", "-q", self.fc], check=True)
        subprocess.run(["git", "-C", self.fc, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q",
                        "--allow-empty", "-m", "pin"], check=True)
        for name in ("prereq_store.py", "prereq_build.sh", "check.sh", "proof_checkout.py"):
            shutil.copy(REPO / "tools" / name, self.main / "tools")
        (self.t / "bin/bwrap").write_text(BWRAP)
        (self.t / "bin/bwrap").chmod(0o755)
        self.put("statements/p-one", "import Mathlib\ntheorem main : True := sorry")
        self.put("reductions/p-one.R1", "import OMAStatements.S_p_one\n-- first")
        self.put("reductions/p-one.R1.H1.R1", "import OMAReductions.R_p_one_R1\n-- second")
        self.env = {**os.environ, "PATH": f"{self.t}/bin:{os.environ['PATH']}", "OMA_FC": str(self.fc),
                    "ELAN_HOME": str(self.t / "elan"), "STUB": str(self.stub)}
        self.count = 0

    def put(self, path, text):
        (self.main / (path + ".lean")).write_text(text)

    def work(self, submission="proofs/p-one.R1.H1.R1.H2.lean", imports="OMAReductions.R_p_one_R1_H1_R1"):
        self.count += 1
        work = self.t / f"w{self.count}"
        shutil.copytree(self.main, work / "root")
        (work / "submission.lean").write_text("the submission")
        (work / "lint.json").write_text(json.dumps(dict(ok=True, file=submission, imports=imports)))
        return work

    def overlay(self, *args, seconds="60", prefix=(), **kw):
        work = self.work(*args, **kw)
        run = subprocess.run([sys.executable, "-I", work / "root/tools/prereq_store.py", "overlay", work, self.store,
                              "--seconds", seconds, *prefix], env=self.env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        result = json.loads(run.stdout)
        self.assertEqual(run.returncode == 0, (work / "reuse/build").is_dir(), run.stderr)
        self.assertEqual(run.returncode == 0, result["reused"] + result["built"] > 0)
        result["work"] = work
        return result

    def calls(self):
        path = self.stub / "calls"
        rows = [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []
        path.unlink(missing_ok=True)
        return rows

    def filled(self):
        self.overlay()
        result = self.overlay()
        self.assertEqual(result["built"], 3, result)
        self.calls()
        return result

    def got(self, result):
        return (result["reused"], result["built"])


class Store(Base):
    def test_stored_the_second_time_reused_the_third(self):
        self.assertEqual(self.got(self.overlay()), (0, 0))
        self.assertEqual(self.calls(), [])
        self.assertEqual(self.got(self.overlay()), (0, 3))
        self.assertEqual([c[:2] for c in self.calls()], [
            [m, n] for n in ("OMAStatements.S_p_one", "OMAReductions.R_p_one_R1", "OMAReductions.R_p_one_R1_H1_R1")
            for m in ("build", "replay")])
        third = self.overlay()
        self.assertEqual(self.got(third), (3, 0))
        self.assertEqual(self.calls(), [])
        lib = third["work"] / "reuse/build/lib/lean"
        self.assertEqual((lib / "Base.olean").read_text(), "base")
        self.assertIn("-- second", (lib / "OMAReductions/R_p_one_R1_H1_R1.olean").read_text())

    def test_with_the_list_of_files_to_come_only_what_enough_of_them_need_is_stored(self):
        chain = ["OMAStatements.S_p_one", "OMAReductions.R_p_one_R1", "OMAReductions.R_p_one_R1_H1_R1"]
        this = "proofs/p-one.R1.H1.R1.H2.lean"

        def stored(*others):
            shutil.rmtree(self.store, ignore_errors=True)
            (self.t / "ahead").write_text("\n".join([this, *others]) + "\n")
            self.overlay(prefix=("--ahead", self.t / "ahead"))
            return [c[1] for c in self.calls() if c[0] == "build"]
        self.assertEqual(stored(), [])
        self.assertEqual(stored("proofs/p-one.R1.H1.R1.H1.lean"), [])
        self.assertEqual(stored("proofs/p-one.R1.H1.R1.H1.lean", "reductions/p-one.R1.H1.R1.H3.R1.lean"), chain)
        self.assertEqual(stored("proofs/p-one.R1.H3.lean", "proofs/p-one.R1.H4.R2.H1.lean"), chain[:2])
        self.assertEqual(stored("proofs/p-one.lean", "proofs/p-one.R2.H1.lean"), chain[:1])
        # other problems, a longer name with the same start, and statements, which import nothing
        self.assertEqual(stored("proofs/p-one-b.R1.H1.R1.H1.lean", "proofs/p-one.R11.H1.lean", "statements/p-one.lean",
                                "proofs/p-two.R1.H1.lean", "nonsense", ""), [])
        self.assertEqual(stored("proofs/p-one.R11.H1.lean", "proofs/p-one.R12.H1.lean"), chain[:1])
        # without a list that can be read: the second time
        shutil.rmtree(self.store)
        missing = ("--ahead", self.t / "none")
        self.assertEqual(self.got(self.overlay(prefix=missing)), (0, 0))
        self.assertEqual(self.got(self.overlay(prefix=missing)), (0, 3))

    def test_what_is_stored_is_reused_by_the_last_file_too(self):
        self.filled()
        (self.t / "ahead").write_text("proofs/p-one.R1.H1.R1.H2.lean\n")
        self.assertEqual(self.got(self.overlay(prefix=("--ahead", self.t / "ahead"))), (3, 0))

    def test_a_shorter_chain_shares_the_stored_part(self):
        self.filled()
        self.assertEqual(self.got(self.overlay("proofs/p-one.R1.H2.lean", "OMAReductions.R_p_one_R1")), (2, 0))

    def test_a_change_in_a_source_changes_everything_above_it(self):
        self.filled()
        self.put("reductions/p-one.R1", "import OMAStatements.S_p_one\n-- changed")
        result = self.overlay()
        self.assertEqual(self.got(result), (1, 0))  # the statement only
        self.assertFalse((result["work"] / "reuse/build/lib/lean/OMAReductions").exists())
        result = self.overlay()
        self.assertEqual(self.got(result), (1, 2))
        self.assertIn("-- changed", (result["work"] / "reuse/build/lib/lean/OMAReductions/R_p_one_R1.olean").read_text())

    def test_a_change_in_the_environment_changes_every_key(self):
        self.filled()
        for path in (self.fc / "lean-toolchain", self.fc / "lakefile.toml", self.fc / "lake-manifest.json",
                     self.fc / ".lake/build/lib/lean/Base.olean.hash", self.main / "tools/check.sh",
                     self.main / "tools/prereq_build.sh"):
            before = path.read_bytes()
            path.write_bytes(before + b"\n# changed\n")
            self.assertEqual(self.got(self.overlay()), (0, 0), path)
            path.write_bytes(before)
        self.assertEqual(self.got(self.overlay()), (3, 0))
        subprocess.run(["git", "-C", self.fc, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q",
                        "--allow-empty", "-m", "another pin"], check=True)
        self.assertEqual(self.got(self.overlay()), (0, 0))

    def entry(self, module):
        for path in (self.store / "modules").iterdir():
            if json.loads((path / "manifest.json").read_text())["module"] == module:
                return path

    def test_a_damaged_entry_is_never_used(self):
        self.filled()
        module, name = "OMAReductions.R_p_one_R1", "files/lib/lean/OMAReductions/R_p_one_R1.olean"

        def rewrite(change):
            manifest = self.entry(module) / "manifest.json"
            data = json.loads(manifest.read_text())
            change(data)
            manifest.write_text(json.dumps(data))

        def as_link():
            path = self.entry(module) / name
            (self.t / "copy").write_bytes(path.read_bytes())
            path.unlink()
            path.symlink_to(self.t / "copy")
        for harm in (lambda: (self.entry(module) / name).write_text("forged"),
                     lambda: (self.entry(module) / name).unlink(), as_link,
                     lambda: rewrite(lambda d: d.update(key="0" * 64)),
                     lambda: rewrite(lambda d: d.update(files={})),
                     lambda: rewrite(lambda d: d["files"].update({"../../../escape": "0"})),
                     lambda: (self.entry(module) / "manifest.json").write_text("not json")):
            harm()
            result = self.overlay()
            self.assertEqual(self.got(result), (2, 1))  # compiled again, from main
            self.assertIn("-- first", (result["work"] / "reuse/build/lib/lean/OMAReductions/R_p_one_R1.olean").read_text())

    def test_an_entry_under_another_modules_key_is_refused(self):
        self.filled()
        one, two = self.entry("OMAReductions.R_p_one_R1"), self.entry("OMAStatements.S_p_one")
        shutil.rmtree(one)
        shutil.copytree(two, one)
        self.assertEqual(self.got(self.overlay()), (2, 1))

    def test_nothing_of_a_submission_reaches_the_build_and_the_store_is_never_writable(self):
        self.overlay()
        result = self.overlay()
        calls = self.calls()
        self.assertEqual(len(calls), 6)
        for mode, _, binds, flags, _ in calls:
            for flag in ("--unshare-all", "--clearenv", "--new-session", "--die-with-parent"):
                self.assertIn(flag, flags)
            writable = {inside for inside, (kind, _) in binds.items() if kind == "--bind"}
            self.assertEqual(writable, {str(self.fc), "/work/out"} if mode == "build" else set())
            for kind, host in binds.values():
                self.assertNotIn(host, (str(result["work"]), str(result["work"] / "root"), str(self.store)))
                self.assertFalse(host.startswith(str(self.store / "modules")))
                if host.startswith(str(result["work"])):
                    self.assertEqual((kind, host), ("--ro-bind", str(result["work"] / "root/tools")))
                if Path(host).name == "sources":
                    self.assertFalse(any("the submission" in p.read_text() for p in Path(host).rglob("*.lean")))

    def test_a_failed_build_or_replay_is_not_stored_nor_repeated(self):
        for mode in ("build", "replay"):
            with self.subTest(mode):
                shutil.rmtree(self.store, ignore_errors=True)
                (self.stub / f"{mode}-fails").touch()
                self.overlay()
                self.calls()
                self.assertEqual(self.got(self.overlay()), (0, 0))
                self.assertEqual(len(self.calls()), 1 if mode == "build" else 2)
                self.assertEqual(list((self.store / "modules").iterdir()), [])
                (self.stub / f"{mode}-fails").unlink()
                self.assertEqual(self.got(self.overlay()), (0, 0))
                self.assertEqual(self.calls(), [])

    def test_the_memory_cap_goes_before_every_sandbox(self):
        self.overlay()
        self.overlay(prefix=("--", "env", "CAPPED=1"))
        self.assertEqual([c[4] for c in self.calls()], ["1"] * 6)

    def test_a_module_too_slow_to_store_is_not_tried_by_every_check(self):
        self.overlay()
        (self.stub / "hangs").touch()
        self.assertEqual(self.got(self.overlay(seconds="12")), (0, 0))
        self.assertEqual(len(self.calls()), 1)
        self.assertEqual(self.got(self.overlay(seconds="12")), (0, 0))
        self.assertEqual(self.calls(), [])

    def test_no_time_to_fill_marks_nothing(self):
        self.overlay()
        self.assertEqual(self.got(self.overlay(seconds="0")), (0, 0))
        self.assertEqual(self.calls(), [])
        self.assertEqual(self.got(self.overlay()), (0, 3))

    def test_harvest_takes_the_modules_own_files(self):
        build, out = self.t / "build", self.t / "out"
        names = ["lib/lean/OMAReductions/R_x.olean", "lib/lean/OMAReductions/R_x.trace", "ir/OMAReductions/R_x.c"]
        for name in [*names, "lib/lean/OMAReductions/R_x_y.olean", "lib/lean/OMAReductions/R_x.other"]:
            (build / name).parent.mkdir(parents=True, exist_ok=True)
            (build / name).write_text(name)
        prereq_store.harvest("OMAReductions.R_x", build, out)
        self.assertEqual(sorted(str(p.relative_to(out / "files")) for p in out.rglob("*") if p.is_file()), sorted(names))

    def test_only_plain_files_of_the_module_itself_are_kept(self):
        (self.stub / "leaves-link").touch()
        self.overlay()
        self.assertEqual(self.got(self.overlay()), (0, 0))
        shutil.rmtree(self.store)
        (self.stub / "leaves-link").unlink()
        (self.stub / "leaves-extra").touch()
        self.overlay()
        result = self.overlay()
        self.assertEqual(self.got(result), (0, 3))
        self.assertEqual(list((result["work"] / "reuse").rglob("Other.olean")), [])

    def test_what_it_cannot_read_is_left_to_the_check(self):
        for text in ("import all\n", "import «a/b»\n", "/- open", "import OMAReductions.R_somewhere_else\n",
                     "import Unknown.Library\n", "prelude\nimport Init\n", "import OMAReductions.R_p_one_R1_H1_R1\n"):
            with self.subTest(text):
                self.put("reductions/p-one.R1", text)
                self.assertEqual((self.overlay()["reused"], self.overlay()["built"]), (0, 0))
        (self.main / "reductions/p-one.R1.lean").unlink()
        self.assertEqual(self.got(self.overlay()), (0, 0))
        self.assertEqual(self.calls(), [])

    def test_a_formal_conjectures_problem(self):
        (self.fc / "FormalConjectures/Wikipedia/12.lean").write_text("module\n\npublic import FormalConjecturesUtil\n")
        names = "proofs/A.b.lean", "FormalConjectures.Wikipedia.«12»"
        self.overlay(*names)
        self.assertEqual(self.got(self.overlay(*names)), (0, 1))
        self.assertEqual(self.got(self.overlay(*names)), (1, 0))
        # prebuilt with the project: nothing to do
        built = self.fc / ".lake/build/lib/lean/FormalConjectures/Wikipedia/12.olean"
        built.parent.mkdir(parents=True)
        built.write_text("prebuilt")
        self.assertEqual(self.overlay(*names)["modules"], 0)

    def test_a_formal_conjectures_problem_is_stored_the_second_time_whatever_the_list_says(self):
        (self.fc / "FormalConjectures/Wikipedia/12.lean").write_text("module\n\npublic import FormalConjecturesUtil\n")
        (self.t / "ahead").write_text("proofs/another.name.lean\n")
        problem, listed = ("proofs/A.b.lean", "FormalConjectures.Wikipedia.«12»"), dict(prefix=("--ahead", self.t / "ahead"))
        self.assertEqual([self.got(self.overlay(*problem, **listed)) for _ in range(3)], [(0, 0), (0, 1), (1, 0)])

    def test_two_lanes_compile_a_module_once(self):
        self.overlay()
        works = [self.work() for _ in range(4)]
        runs = [subprocess.Popen([sys.executable, "-I", w / "root/tools/prereq_store.py", "overlay", w, self.store],
                                 env=self.env, stdout=subprocess.PIPE) for w in works]
        results = [json.loads(r.communicate()[0]) for r in runs]
        self.assertEqual([r["reused"] + r["built"] for r in results], [3] * 4)
        self.assertEqual(sum(r["built"] for r in results), 3)

    def test_the_least_recently_used_modules_go_first(self):
        self.filled()
        store = prereq_store.Store(self.store, None, self.fc, [], 0)
        old = self.entry("OMAStatements.S_p_one")
        os.utime(old, (1, 1))
        size = sum(p.stat().st_size for p in (self.store / "modules").rglob("*") if p.is_file())
        limit, prereq_store.MAX_STORE = prereq_store.MAX_STORE, size - 1
        self.addCleanup(setattr, prereq_store, "MAX_STORE", limit)
        store.prune()
        self.assertFalse(old.exists())
        self.assertEqual(len(list((self.store / "modules").iterdir())), 2)

    def test_imports(self):
        for text, want in (("import Mathlib\nimport A.B\n", ["Mathlib", "A.B"]),
                           ("/- a /- b -/ import X -/\n-- import Y\nimport Z\ntheorem import W", ["Z"]),
                           ("module\npublic import A\nimport all B.«1 2»\nmeta import C", ["A", "B.«1 2»", "C"]),
                           ("import A import B", ["A", "B"]), ("theorem x : True := trivial\nimport A", []),
                           ("importA", [])):
            self.assertEqual(prereq_store.imports(text.encode()), want, text)


POLICY = r'''
set -uo pipefail
source <(sed '/^case "\$CMD" in/,$d' "$REPO/tools/batch_check.sh")
memory_cap() { CAP=(${CAPS:-}); }
remote_check() { return 1; }
python3() { echo "$*" > "$T/store-args"; [[ $* == *--seconds\ ${FILL:-200}* ]] || return 1; sleep "${SPENT:-0}"; echo '{"reused": 1}'; mkdir -p "$W/reuse/build"; return "${NOTHING:-0}"; }
# each check: <R with reuse, F in full><verdict given>; the script's line n is "verdict|reason|seconds"
lean_check() {
  local kind=F v r s; [[ -z ${REUSE_BUILD:-} ]] || kind=R
  if [[ $kind == R && ${FAIL_COMPARE:-} == 1 ]]; then
    echo '{"verdict":"accepted"}' > "$1/verdict.json"
    return 1
  fi
  IFS='|' read -r v r s <<< "${!kind}"
  SECONDS=$((SECONDS + s)); echo -n "$kind" >> "$T/ran"; echo "${LEAN_LIMIT:-3400}" >> "$T/limits"
  jq -nc --arg v "$v" --arg r "$r" '{verdict: $v, reason: $r}' > "$1/verdict.json"; echo "of $kind" > "$1/times"
}
W="$T/w"; mkdir -p "$W/root/tools"; touch "$W/root/tools/prereq_store.py"; echo x > "$W/submission.lean"
echo proofs/x.lean > "$W/file"; echo "{\"imports\": \"${IMPORTS:-OMAStatements.S_x}\"}" > "$W/lint.json"
if [[ ${EXHAUSTED:-} == 1 ]]; then REUSE_LIMIT=0; touch "$T/ran" "$T/limits"; fi
sandbox "$W" ${MODE:-}
[[ ${EXHAUSTED:-} != 1 ]] || touch "$W/times"
echo "$(cat "$T/ran") $(jq -r '.verdict + ":" + .reason' "$W/verdict.json") times $(cat "$W/times")"
'''


class Policy(unittest.TestCase):
    def setUp(self):
        self.t = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.t, ignore_errors=True)

    def check(self, reuse="accepted|ok|9", full="accepted|ok|9", audit="0", **env):
        for name in ("ran", "limits"):
            (self.t / name).unlink(missing_ok=True)
        out = subprocess.run(["bash", "-c", POLICY], env={
            **os.environ, "REPO": str(REPO), "T": str(self.t), "BC": str(self.t / "bc"), "WS": str(self.t),
            "OMA_FC": "/x", "OMA_PREREQ_REUSE": "1", "OMA_PREREQ_AUDIT": audit, "R": reuse, "F": full, **env},
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.assertEqual(out.stderr, "")
        self.limits = [int(n) for n in (self.t / "limits").read_text().split()]
        return out.stdout.strip()

    def stopped(self):
        return (self.t / "bc/prereqs/stop").exists()

    def test_off_unless_asked(self):
        self.assertEqual(self.check(OMA_PREREQ_REUSE="0"), "F accepted:ok times of F")
        self.assertEqual(self.check(OMA_PREREQ_REUSE=""), "F accepted:ok times of F")
        self.assertEqual(self.check(IMPORTS="Mathlib"), "F accepted:ok times of F")

    def test_accepted_with_reuse(self):
        self.assertEqual(self.check(), "R accepted:ok times of R")

    def test_nothing_to_reuse(self):
        self.assertEqual(self.check(NOTHING="1"), "F accepted:ok times of F")

    def test_a_rejection_is_always_checked_in_full(self):
        self.assertEqual(self.check("rejected|does not compile|9", "rejected|in full|9"),
                         "RF rejected:in full times of F")
        self.assertFalse(self.stopped())

    def test_a_wrong_rejection_is_undone_and_stops_reuse(self):
        self.assertEqual(self.check("rejected|does not compile|9"), "RF accepted:ok times of F")
        self.assertTrue(self.stopped())
        self.assertEqual(self.check("rejected|does not compile|9"), "F accepted:ok times of F")

    def test_a_limit_or_fault_with_reuse_is_no_disagreement(self):
        for first in ("fault|could not build|9", "rejected|timeout: over 30 minutes|9",
                      "rejected|does not compile (exit 137: killed)|9"):
            self.assertEqual(self.check(first), "RF accepted:ok times of F")
            self.assertFalse(self.stopped())

    def test_no_time_left_for_the_full_check(self):
        got = self.check("rejected|does not compile|2000")
        self.assertEqual(got, "R fault:checker produced no verdict (exit 75) times of R")
        self.assertEqual(self.check("rejected|does not compile|2000"), "F accepted:ok times of F")

    def test_a_late_time_limit_keeps_its_own_words(self):
        self.assertEqual(self.check("rejected|timeout: over 30 minutes|2000"),
                         "R rejected:timeout: over 30 minutes times of R")
        self.assertEqual(self.check(), "F accepted:ok times of F")

    def test_everything_for_one_file_fits_its_limit(self):
        def near(*want):
            self.assertEqual(len(self.limits), len(want))
            for got, limit in zip(self.limits, want):
                self.assertTrue(limit - 2 <= got <= limit, (self.limits, want))
        self.check(SPENT="4")
        near(3396)
        self.check(SPENT="4", NOTHING="1")
        near(3396)
        self.check("rejected|does not compile|300", SPENT="4")
        near(3396, 3096)
        shutil.rmtree(self.t / "bc")
        self.check("accepted|ok|300", "accepted|ok|400", audit="100", SPENT="4")
        near(3396, 2996)

    def test_exhausted_overlay_budget_never_starts_an_unbounded_check(self):
        self.assertEqual(self.check(EXHAUSTED="1"), "fault:checker produced no verdict (exit 75) times")
        self.assertEqual(self.limits, [])
        self.assertEqual(self.check(), "F accepted:ok times of F")

    def test_a_small_lane_compiles_nothing_for_the_store(self):
        self.assertEqual(self.check(MODE="require-cap", FILL="0", CAPS="x"), "R accepted:ok times of R")

    def test_the_list_of_files_to_come_reaches_the_store(self):
        self.check(OMA_PREREQ_AHEAD="/some/list")
        self.assertIn(" --ahead /some/list --", (self.t / "store-args").read_text())
        self.check()
        self.assertNotIn("--ahead", (self.t / "store-args").read_text())

    def test_an_odd_audit_share(self):
        for share in ("08", "x", ""):
            self.assertEqual(self.check(audit=share).split()[1], "accepted:ok")

    def test_an_audit_gives_the_full_verdict(self):
        self.assertEqual(self.check(audit="100"), "FR accepted:ok times of F")
        self.assertFalse(self.stopped())
        self.assertEqual(self.check(full="rejected|uses forbidden axioms: x|9", audit="100"),
                         "FR rejected:uses forbidden axioms: x times of F")
        self.assertTrue(self.stopped())

    def test_failed_comparison_cannot_replace_the_full_rejection(self):
        self.assertEqual(self.check(full="rejected|wrong|9", audit="100", FAIL_COMPARE="1"),
                         "F rejected:wrong times of F")
        self.assertIn("inconclusive", (self.t / "w/reuse.note").read_text())

    def test_an_audit_never_costs_the_verdict(self):
        self.assertEqual(self.check(full="accepted|ok|2000", audit="100"), "F accepted:ok times of F")
        note = self.t / "w/reuse.note"
        self.assertIn("skipped", note.read_text())
        for result in ("fault|out of memory|9", "rejected|timeout: over 30 minutes|9"):
            self.assertEqual(self.check(result, audit="100"), "FR accepted:ok times of F")
            self.assertIn("inconclusive", note.read_text())
        self.assertFalse(self.stopped())


SANDBOX = r'''
set -uo pipefail
source <(sed '/^case "\$CMD" in/,$d' "$REPO/tools/batch_check.sh")
W="$T/w"; mkdir -p "$W/root/tools" "$W/out" "$T/fc/.lake/packages" "$T/fc/src" "$BC"
cp "$REPO/tools/check.sh" "$W/root/tools/"; echo proofs/x.lean > "$W/file"; echo old > "$W/out/verdict.json"
REUSE_BUILD="$T/reuse" lean_check "$W"; cat "$W/verdict.json"
'''


class Harness(unittest.TestCase):
    def test_the_check_mounts_the_reused_files_read_only_and_starts_clean(self):
        with tempfile.TemporaryDirectory() as t:
            t = Path(t)
            (t / "bin").mkdir()
            (t / "bin/bwrap").write_text('#!/bin/bash\nprintf "%s\\n" "$@" > "$T/args"\n')
            (t / "bin/bwrap").chmod(0o755)
            out = subprocess.run(["bash", "-c", SANDBOX], stdout=subprocess.PIPE, text=True, env={
                **os.environ, "PATH": f"{t}/bin:{os.environ['PATH']}", "REPO": str(REPO), "T": str(t),
                "BC": str(t / "bc"), "WS": str(t), "OMA_FC": str(t / "fc"), "ELAN_HOME": "/elan"}).stdout
            args = (t / "args").read_text().split("\n")
            at = args.index("/work/fc-template/.lake/build")
            self.assertEqual(args[at - 2:at], ["--ro-bind", str(t / "reuse")])
            self.assertGreater(at, args.index("/work/fc-template"))
            self.assertIn("no verdict", out)  # not the last check's

    def test_the_lanes_share_one_store_and_show_what_was_reused(self):
        for name in (".github/workflows/batch-check.yml", ".github/workflows/batch-pr.yml"):
            text = (REPO / name).read_text()
            self.assertIn("OMA_PREREQ_REUSE: ${{ vars.OMA_PREREQ_REUSE || '0' }}", text)
            self.assertIn("OMA_PREREQ_AUDIT: ${{ vars.OMA_PREREQ_AUDIT || '5' }}", text)
            self.assertIn("OMA_PREREQ_STORE: /mnt/oma/prereqs", text)
        for name in ("batch_pr.sh", "site_batch.sh"):
            body = re.search(r"^log_times\(\) \{.*?^\}", (REPO / "tools" / name).read_text(), re.M | re.S)[0]
            with tempfile.TemporaryDirectory() as t:
                (Path(t) / "check.0.log").write_text("check times: wall=1\ncheck reuse: STOPPED for this job, checks disagree\n")
                out = subprocess.run(["bash", "-uc", f'log() {{ echo "$*"; }}; PATHS=(p.lean) SEQ=(7)\n{body}\nlog_times 0'],
                                     env={**os.environ, "BC": t, "OMA_PREREQ_REUSE": "1"}, stdout=subprocess.PIPE, text=True, check=True).stdout
            self.assertRegex(out, r"(?m)^p.lean.* reuse: STOPPED")
            self.assertRegex(out, r"(?m)^::warning title=prerequisite reuse stopped::p.lean: STOPPED")

    def test_the_lanes_list_the_files_still_to_be_checked(self):
        for name in ("batch_pr.sh", "site_batch.sh"):
            text = (REPO / "tools" / name).read_text()
            self.assertIn('OMA_PREREQ_AHEAD="$BC/ahead.$i"', text)
            body = re.search(r"^files_ahead\(\) \{.*?^\}", text, re.M | re.S)[0]
            script = f"""{body}
PATHS=(proofs/a statements/b reductions/c proofs/d proofs/e reductions/f); N=6
for i in 0 1 2 3 4 5; do KIND[$i]=${{PATHS[$i]%%/*}}; VERDICT[$i]=""; done; VERDICT[4]=rejected
for i in 1 2 5 0 3; do echo $(files_ahead $i); done"""
            out = subprocess.run(["bash", "-uc", script], stdout=subprocess.PIPE, text=True, check=True).stdout
            self.assertEqual(out.splitlines(), [
                "proofs/a statements/b reductions/c proofs/d reductions/f", "proofs/a reductions/c proofs/d reductions/f",
                "proofs/a proofs/d reductions/f", "proofs/a proofs/d", "proofs/d"])

    def test_a_lane_hands_its_list_to_a_check_that_may_reuse(self):
        for name in ("batch_pr.sh", "site_batch.sh"):
            text = (REPO / "tools" / name).read_text()
            bodies = "\n".join(re.search(rf"^{f}\(\) \{{.*?^\}}", text, re.M | re.S)[0]
                               for f in ("files_ahead", "check_one"))
            for reuse, alone, want in (("1", "", "1 proofs/a.lean proofs/b.lean"), ("0", "", "0 none"),
                                       ("1", "alone", "0 none")):
                with tempfile.TemporaryDirectory() as t:
                    (Path(t) / "check").write_text(
                        'echo "{\\"got\\": \\"$OMA_PREREQ_REUSE $(cat "$OMA_PREREQ_AHEAD" 2>/dev/null || echo none)\\"}" | tr "\\n" " "\n')
                    script = f"""{bodies}
with_files() {{ echo tree; }}; alone_mem() {{ :; }}; G=(echo); NOLOCAL=0; PR=1; WS=/; CHECK=$BC/check; N=3
PATHS=(proofs/a.lean proofs/b.lean proofs/c.lean); KIND=(proofs proofs proofs); VERDICT=("" "" accepted); SEQ=(1 2 3)
check_one 0 tip {alone}; cat "$BC/v.0.json" """
                    out = subprocess.run(["bash", "-uo", "pipefail", "-c", script], stdout=subprocess.PIPE, text=True,
                                         env={**os.environ, "BC": t, "OMA_PREREQ_REUSE": reuse}).stdout
                self.assertEqual(json.loads(out)["got"].split(), want.split(), (name, reuse, alone))

    def test_the_site_lane_leaves_out_files_that_wait(self):
        text = (REPO / "tools/site_batch.sh").read_text()
        body = re.search(r"^files_ahead\(\) \{.*?^\}", text, re.M | re.S)[0]
        out = subprocess.run(["bash", "-uc", f"""{body}
PATHS=(a b c); KIND=(proofs proofs proofs); VERDICT=("" "" ""); declare -A WAIT=([1]=1); N=3; files_ahead 0"""],
                             stdout=subprocess.PIPE, text=True, check=True).stdout
        self.assertEqual(out.split(), ["a", "c"])

    def test_the_build_uses_check_shs_own_library_settings(self):
        text = subprocess.run(["sed", "-n", r"/^configure_library() {$/,/^}$/p", REPO / "tools/check.sh"],
                              stdout=subprocess.PIPE, text=True, check=True).stdout
        self.assertIn("leanOptions = { autoImplicit = true", text)
        self.assertTrue(text.rstrip().endswith("}"))
        subprocess.run(["bash", "-nc", text], check=True)


if __name__ == "__main__":
    unittest.main()
