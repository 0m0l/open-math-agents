#!/usr/bin/env python3
"""Tests for tools/lint_corpus_regression.py. Run: python3 -I tests/test_lint_corpus_regression.py
Builds a fixture corpus (known-good legit files + known exploit shapes) in a temp repo layout."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def stage(name, dest):
    src = os.path.join(ROOT, "data", name)
    if os.path.isfile(src):
        shutil.copy(src, dest)
    else:  # sparse/blobless checkout
        r = subprocess.run(["git", "-C", ROOT, "show", f"HEAD:data/{name}"], capture_output=True, timeout=300)
        assert r.returncode == 0, r.stderr.decode()[:200]
        Path(dest, name).write_bytes(r.stdout)


tmp = tempfile.mkdtemp()
os.makedirs(os.path.join(tmp, "data"))
for name in ("catalog.json", "extra.json", "placeholders.json"):
    stage(name, os.path.join(tmp, "data"))
EXTRA = json.load(open(os.path.join(tmp, "data", "extra.json")))
U, U2 = EXTRA["problems"][0]["id"], EXTRA["problems"][1]["id"]
SAN = lambda s: "".join(c if c.isalnum() else "_" for c in s)
for d in ("proofs", "reductions", "statements", "tools"):
    os.makedirs(os.path.join(tmp, d))
shutil.copy(os.path.join(ROOT, "tools", "lint.py"), os.path.join(tmp, "tools"))
HARNESS = os.path.join(ROOT, "tools", "lint_corpus_regression.py")


def write(rel, text):
    Path(tmp, rel).write_text(text, encoding="utf-8")


# known-good legit: statement with a real target, value proof with explicit answer
write(f"statements/{U}.lean",
      f"import Mathlib\n\nnamespace OMA.S_{SAN(U)}\n\ntheorem main : ∀ n : ℕ, n = n + 0 := by\n  sorry\n\nend OMA.S_{SAN(U)}\n")
write("proofs/BusyBeaver.BB_6.lean",
      "import FormalConjectures.Wikipedia.BusyBeaver\n\ndef OMA.answer : ℕ := 7\n\n"
      "theorem OMA.solution : BusyBeaver.BB_6.answer = OMA.answer → type_of% @BusyBeaver.BB_6 :=\n  fun _ => by\n    exact?\n")

failures = 0


def run(name, expect_exit, *args):
    global failures
    report = os.path.join(tmp, "report.json")
    r = subprocess.run([sys.executable, "-I", HARNESS, "--root", tmp, "--json", report, *args],
                       capture_output=True, text=True, timeout=600)
    try:
        rep = json.load(open(report))
    except Exception:
        rep = {}
    good = r.returncode == expect_exit
    print(("PASS" if good else "FAIL"), name, "" if good else (r.stdout + r.stderr))
    failures += not good
    return rep, r


rep, _ = run("legit corpus: 0% flagged, exit 0", 0, "--sample", "0")
assert rep["checked"] == 2 and rep["flagged"] == 0 and rep["flag_rate"] == 0.0, rep
assert rep["by_kind"] == {"statements": 1, "proofs": 1}, rep

# exploit shapes main lint already catches: conclusion-True statement, sorry proof
write(f"statements/{U2}.lean",
      f"import Mathlib\n\nnamespace OMA.S_{SAN(U2)}\n\ntheorem main : ∀ n : ℕ, 1 ≤ n → True := by\n  sorry\n\nend OMA.S_{SAN(U2)}\n")
write("proofs/BusyBeaver.BB_5.lean",
      "import FormalConjectures.Wikipedia.BusyBeaver\n\ntheorem OMA.solution : type_of% @BusyBeaver.BB_5 := by\n  sorry\n")
rep, _ = run("exploits in corpus: above 0.1% threshold, exit 1", 1, "--sample", "0")
assert rep["checked"] == 4 and rep["flagged"] == 2 and rep["flag_rate"] == 0.5, rep
assert {e["file"] for e in rep["examples"]} == {f"statements/{U2}.lean", "proofs/BusyBeaver.BB_5.lean"}, rep

rep, _ = run("baseline = candidate: grandfathered errors are not new flags", 0,
             "--sample", "0", "--baseline-lint", os.path.join(tmp, "tools", "lint.py"))
assert rep["flagged"] == 0, rep

rep, _ = run("rule filter: only matching errors count", 1, "--sample", "0", "--rule", "concludes True")
assert rep["flagged"] == 1, rep

rep, _ = run("threshold above rate passes", 0, "--sample", "0", "--threshold", "0.6")
assert rep["pass"] is True, rep

rep1, _ = run("seeded sample is deterministic (1/2)", 1, "--sample", "2", "--seed", "42")
rep2, _ = run("seeded sample is deterministic (2/2)", 1, "--sample", "2", "--seed", "42")
assert rep1["sampled"] == rep2["sampled"] == 2 and rep1["examples"] == rep2["examples"], (rep1, rep2)

print(f"\n{failures} failures")
sys.exit(1 if failures else 0)
