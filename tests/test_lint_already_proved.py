#!/usr/bin/env python3
"""tools/lint.py, the already-proved rules (21 Dec 2026): with OMA_LINT_BASE naming the base commit, a NEW proof of a
twin whose twin is proved there, and a NEW reduction or step proof whose target (or an ancestor, or their twin) is
proved there, are refused; a file already on the base (re-check, shorter replacement), and every lint run that names
no base, are judged exactly as before. Run: python3 -I tests/test_lint_already_proved.py
Works in a temporary git repository with the repository's data and lint; nothing in the working tree is touched."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CAT = json.load(open(ROOT / "data" / "catalog.json", encoding="utf-8"))
PROBLEMS = {p["id"]: p for p in CAT["problems"]}
P = PROBLEMS["Erdos3.erdos_3.variants.gowers"]
SAN = lambda s: "".join(c if c.isalnum() else "_" for c in s)
RED = f"{P['id']}.R1"
RNS = f"OMA.R_{SAN(RED)}"
NESTED = f"{RED}.H1.R1"
NNS = f"OMA.R_{SAN(NESTED)}"
TW, TWIN_OF = "Green59.green_59", "erdos-334"          # a pair of data/twins.json; Green59.green_59 is in the catalogue
Q = PROBLEMS[TW]

GOOD_RED = (f"import {P['module']}\n\nnamespace {RNS}\n\ndef H1 : Prop := ∀ k : ℕ, 3 ≤ k → 0 < k\n\ndef H2 : Prop :=\n"
            f"  ∀ n : ℕ, n + 0 = n\n\ntheorem main : H1 → H2 → type_of% @{P['decl']} := by\n  intro h1 h2\n  exact?\n\nend {RNS}\n")
RED2 = GOOD_RED.replace(RNS, f"OMA.R_{SAN(P['id'] + '.R2')}")
NESTED_RED = (f"import OMAReductions.R_{SAN(RED)}\n\nnamespace {NNS}\n\ndef H1 : Prop := ∀ m : ℕ, 2 ≤ m → 1 < m\n\n"
              f"def H2 : Prop := ∀ m : ℕ, m * 1 = m\n\ntheorem main : H1 → H2 → {RNS}.H1 := by\n  intro a b k hk\n  trivial\n\nend {NNS}\n")
STEP = f"import OMAReductions.R_{SAN(RED)}\n\ntheorem OMA.solution : {RNS}.H2 := by\n  intro n\n  rfl\n"
NSTEP = f"import OMAReductions.R_{SAN(NESTED)}\n\ntheorem OMA.solution : {NNS}.H2 := by\n  intro m\n  simp\n"
PROOF = lambda p: f"import {p['module']}\n\ntheorem OMA.solution : type_of% @{p['decl']} := by\n  exact?\n"

tmp = Path(tempfile.mkdtemp())
for d in ("data", "tools", "proofs", "reductions", "statements"):
    (tmp / d).mkdir()
for f in ("catalog.json", "extra.json", "placeholders.json", "twins.json"):
    shutil.copy(ROOT / "data" / f, tmp / "data")
shutil.copy(ROOT / "tools" / "lint.py", tmp / "tools")
git = lambda *a: subprocess.run(["git", "-c", "user.email=t@t", "-c", "user.name=t", *a], cwd=tmp, check=True,
                                capture_output=True, text=True).stdout.strip()
git("init", "-q")


def commit(files):
    """A base commit holding exactly `files` (path -> text) under proofs/ and reductions/; returns its sha."""
    for d in ("proofs", "reductions"):
        for f in (tmp / d).glob("*"):
            f.unlink()
    for rel, text in files.items():
        (tmp / rel).write_text(text, encoding="utf-8")
    git("add", "-A")
    git("commit", "-q", "--allow-empty", "-m", "base")
    return git("rev-parse", "HEAD")


failures = 0


def lint(rel, text, base, expect_ok, must=None, name="", tree=None):
    """Lint `rel` (written into the tree) with OMA_LINT_BASE=base (None: unset). tree: extra files present in the
    working tree only (not on the base), as a checkout of the base plus the submission would have them."""
    global failures
    written = []
    for r, t in {**(tree or {}), rel: text}.items():
        p = tmp / r
        if not p.exists():
            written.append(p)
        p.write_text(t, encoding="utf-8")
    env = {k: v for k, v in os.environ.items() if k != "OMA_LINT_BASE"}
    if base is not None:
        env["OMA_LINT_BASE"] = base
    r = subprocess.run([sys.executable, "-I", "tools/lint.py", rel, "data/catalog.json"], cwd=tmp, env=env,
                       capture_output=True, text=True)
    git("checkout", "-q", "--", ".")      # what the base has, back as it was
    for p in written:
        if p.exists() and not git("ls-files", str(p.relative_to(tmp))):
            p.unlink()
    try:
        out = json.loads(r.stdout)
    except json.JSONDecodeError:
        out = {"ok": False, "errors": ["no JSON: " + r.stdout + r.stderr]}
    ok = out.get("ok") is True and r.returncode == 0
    good = ok == expect_ok and (must is None or any(must in e for e in out.get("errors", [])))
    print(("PASS" if good else "FAIL"), name, "" if good else out, *(out.get("errors", [])[:1] if good and not expect_ok else []))
    failures += not good
    return out


# ---- twins -------------------------------------------------------------------------------------------------------
twins = json.load(open(ROOT / "data" / "twins.json", encoding="utf-8"))["pairs"]
assert [TW, TWIN_OF] in [[b, a] for a, b in twins] or [TWIN_OF, TW] in twins
b0 = commit({})
lint(f"proofs/{TW}.lean", PROOF(Q), b0, True, name="twin: nothing proved on the base, accepted")
b1 = commit({f"proofs/{TWIN_OF}.lean": "-- the twin's proof\n"})
out = lint(f"proofs/{TW}.lean", PROOF(Q), b1, False, f"already proved: twin {TWIN_OF} of {TW}", "twin: proved on the base, refused")
assert out["errors"][0].startswith("already proved: "), out
lint(f"proofs/{TW}.lean", PROOF(Q), None, True, name="twin: no base named, judged as before")
b2 = commit({f"proofs/{TWIN_OF}.lean": "-- the twin's proof\n", f"proofs/{TW}.lean": PROOF(Q) + "-- longer\n"})
lint(f"proofs/{TW}.lean", PROOF(Q), b2, True, name="twin: shorter replacement of a proof already on the base, as before")
lint(f"proofs/{TW}.lean", PROOF(Q), "0" * 40, True, name="twin: unreadable base, rules skipped")
lint(f"proofs/{TW}.lean", PROOF(Q), "not-a-sha", True, name="twin: malformed base, rules skipped")

# ---- reductions ------------------------------------------------------------------------------------------------
b3 = commit({})
lint(f"reductions/{RED}.lean", GOOD_RED, b3, True, name="reduction: target not proved, accepted")
b4 = commit({f"proofs/{P['id']}.lean": PROOF(P)})
lint(f"reductions/{P['id']}.R2.lean", RED2, b4, False, f"proofs/{P['id']}.lean is on main", "reduction: target proved, refused")
lint(f"reductions/{P['id']}.R2.lean", RED2, None, True, name="reduction: target proved, no base named, as before")
lint(f"reductions/{P['id']}.R2.lean", RED2, b3, True, name="reduction: proof only in the tree (not on the base), accepted",
     tree={f"proofs/{P['id']}.lean": PROOF(P)})
b5 = commit({f"proofs/{P['id']}.lean": PROOF(P), f"reductions/{RED}.lean": GOOD_RED})
lint(f"reductions/{RED}.lean", GOOD_RED, b5, True, name="reduction: already on the base (re-check), as before")
lint(f"reductions/{NESTED}.lean", NESTED_RED, b5, False, f"proofs/{P['id']}.lean is on main", "nested reduction: root proved, refused")
b6 = commit({f"reductions/{RED}.lean": GOOD_RED, f"proofs/{RED}.H1.lean": "-- H1 proved\n"})
lint(f"reductions/{NESTED}.lean", NESTED_RED, b6, False, f"proofs/{RED}.H1.lean is on main", "nested reduction: its step target proved, refused")
b7 = commit({f"reductions/{RED}.lean": GOOD_RED, f"proofs/{RED}.H2.lean": STEP})
lint(f"reductions/{NESTED}.lean", NESTED_RED, b7, True, name="nested reduction: only a sibling step proved, accepted")

# ---- step proofs -----------------------------------------------------------------------------------------------
b8 = commit({f"reductions/{RED}.lean": GOOD_RED})
lint(f"proofs/{RED}.H2.lean", STEP, b8, True, name="step: target not proved, accepted")
b9 = commit({f"reductions/{RED}.lean": GOOD_RED, f"proofs/{P['id']}.lean": PROOF(P)})
lint(f"proofs/{RED}.H2.lean", STEP, b9, False, f"proofs/{P['id']}.lean is on main", "step: reduction's target proved, refused")
lint(f"proofs/{RED}.H2.lean", STEP, None, True, name="step: target proved, no base named, as before")
b10 = commit({f"reductions/{RED}.lean": GOOD_RED, f"proofs/{P['id']}.lean": PROOF(P), f"proofs/{RED}.H2.lean": STEP + "-- longer\n"})
lint(f"proofs/{RED}.H2.lean", STEP, b10, True, name="step: shorter replacement of a step already on the base, as before")
b11 = commit({f"reductions/{RED}.lean": GOOD_RED, f"reductions/{NESTED}.lean": NESTED_RED, f"proofs/{P['id']}.lean": PROOF(P)})
lint(f"proofs/{NESTED}.H2.lean", NSTEP, b11, False, f"proofs/{P['id']}.lean is on main", "nested step: root proved, refused")
b12 = commit({f"reductions/{RED}.lean": GOOD_RED, f"reductions/{NESTED}.lean": NESTED_RED, f"proofs/{RED}.H1.lean": "-- H1\n"})
lint(f"proofs/{NESTED}.H2.lean", NSTEP, b12, False, f"proofs/{RED}.H1.lean is on main", "nested step: ancestor step proved, refused")

# ---- a reduction of a twin whose twin is proved ----------------------------------------------------------------
QRED = f"{TW}.R1"
QNS = f"OMA.R_{SAN(QRED)}"
QR = (f"import {Q['module']}\n\nnamespace {QNS}\n\ndef H1 : Prop := ∀ k : ℕ, 3 ≤ k → 0 < k\n\ndef H2 : Prop :=\n"
      f"  ∀ n : ℕ, n + 0 = n\n\ntheorem main : H1 → H2 → type_of% @{Q['decl']} := by\n  intro h1 h2\n  exact?\n\nend {QNS}\n")
lint(f"reductions/{QRED}.lean", QR, b0, True, name="twin reduction: nothing proved, accepted")
lint(f"reductions/{QRED}.lean", QR, b1, False, f"proofs/{TWIN_OF}.lean is on main", "twin reduction: twin proved, refused")

# ---- the base listed by the caller (OMA_LINT_BASE_FILES: the batch check's sandbox, where git cannot run) -------------
def lint_listed(rel, text, listed, expect_ok, must=None, name=""):
    global failures
    (tmp / rel).write_text(text, encoding="utf-8")
    env = {k: v for k, v in os.environ.items() if k not in ("OMA_LINT_BASE", "OMA_LINT_BASE_FILES")}
    if listed is not None:
        env["OMA_LINT_BASE_FILES"] = str(listed)
    r = subprocess.run([sys.executable, "-I", "tools/lint.py", rel, "data/catalog.json"], cwd=tmp, env=env, capture_output=True, text=True)
    (tmp / rel).unlink()
    out = json.loads(r.stdout)
    good = (out.get("ok") is True) == expect_ok and (must is None or any(must in e for e in out.get("errors", [])))
    print(("PASS" if good else "FAIL"), name, "" if good else out)
    failures += not good


commit({})
bp = subprocess.run([sys.executable, "-I", "tools/lint.py", "--base-paths", f"proofs/{NESTED}.H2.lean"], cwd=tmp,
                    capture_output=True, text=True).stdout.split()
good = bp == [f"proofs/{NESTED}.H2.lean", f"proofs/{RED}.H1.lean", f"proofs/{P['id']}.lean"]
print("PASS" if good else "FAIL", "--base-paths: the file, then its target and ancestors", "" if good else bp)
failures += not good
bp = subprocess.run([sys.executable, "-I", "tools/lint.py", "--base-paths", f"proofs/{TW}.lean"], cwd=tmp, capture_output=True, text=True).stdout.split()
good = bp == [f"proofs/{TW}.lean", f"proofs/{TWIN_OF}.lean"]
print("PASS" if good else "FAIL", "--base-paths: a twin", "" if good else bp)
failures += not good
lst = Path(tempfile.mkdtemp()) / "lint-base"
lst.write_bytes(f"proofs/{TWIN_OF}.lean\0".encode())
lint_listed(f"proofs/{TW}.lean", PROOF(Q), lst, False, f"already proved: twin {TWIN_OF}", "listed base: twin proved, refused")
lst.write_bytes(f"proofs/{TWIN_OF}.lean\0proofs/{TW}.lean\0".encode())
lint_listed(f"proofs/{TW}.lean", PROOF(Q), lst, True, name="listed base: the file itself listed (replacement), as before")
lst.write_bytes(b"")
lint_listed(f"proofs/{TW}.lean", PROOF(Q), lst, True, name="listed base: nothing proved, accepted")
lint_listed(f"proofs/{TW}.lean", PROOF(Q), lst.parent / "missing", True, name="listed base: unreadable list, rules skipped")

# ---- tools/batch_check.sh stage_lint_base: what the batch check lists from the main it checks against --------------
fn = (ROOT / "tools" / "batch_check.sh").read_text(encoding="utf-8")
a, b = fn.index("stage_lint_base() {"), fn.index("lint_in_sandbox() {")
W = Path(tempfile.mkdtemp())
(W / "root").mkdir()
shutil.copytree(tmp / "tools", W / "root" / "tools")
shutil.copytree(tmp / "data", W / "root" / "data")
commit({f"proofs/{TWIN_OF}.lean": "-- the twin\n", f"reductions/{RED}.lean": GOOD_RED})
script = fn[a:b] + '\nstage_lint_base "$1" "$2"; lint_base_args "$1"; printf "%s\\n" "${LINT_BASE_ARGS[@]}"\n'
for rel, want, args in ((f"proofs/{TW}.lean", [f"proofs/{TWIN_OF}.lean"], True), (f"proofs/{RED}.H2.lean", [], True),
                        ("statements/x.lean", None, False)):
    r = subprocess.run(["bash", "-c", script, "stage", str(W), rel], env={**os.environ, "WS": str(tmp)}, capture_output=True, text=True)
    got = (W / "lint-base").read_bytes().decode().split("\0")[:-1] if (W / "lint-base").exists() else None
    good = r.returncode == 0 and got == want and (("OMA_LINT_BASE_FILES" in r.stdout) == args)
    print("PASS" if good else "FAIL", f"batch_check stage_lint_base {rel}", "" if good else (got, r.stdout, r.stderr))
    failures += not good
shutil.rmtree(W)

# ---- tools/writer_publish.py lint_env: the publisher's lint runs name the main they check against ----------------
probe = ("import importlib.util, json, sys\n"
         "spec = importlib.util.spec_from_file_location('wp', sys.argv[1]); wp = importlib.util.module_from_spec(spec)\n"
         "spec.loader.exec_module(wp)\n"
         "print(json.dumps([wp.lint_env(sys.argv[2], 'HEAD').get('OMA_LINT_BASE'), wp.lint_env(sys.argv[2], 'no-such-ref').get('OMA_LINT_BASE'),"
         " wp.lint_env(sys.argv[2], None).get('OMA_LINT_BASE')]))\n")
r = subprocess.run([sys.executable, "-I", "-c", probe, str(ROOT / "tools" / "writer_publish.py"), str(tmp)], capture_output=True, text=True)
try:
    got = json.loads(r.stdout.strip().splitlines()[-1])
except (ValueError, IndexError):
    got = r.stdout + r.stderr
good = got == [git("rev-parse", "HEAD"), None, None]
print("PASS" if good else "FAIL", "writer_publish lint_env: main's commit, or none", "" if good else got)
failures += not good

shutil.rmtree(tmp)
print(f"{failures} failure(s)")
sys.exit(1 if failures else 0)
