#!/usr/bin/env python3
"""Trust roots never land through an automated path (docs/checking-boxes.md).

tools/receipt_keys.json (every checking box's PUBLIC receipt key) and cloudflare.config.ts (the Worker's pinned copy,
OMA_HZ1_RECEIPT_KEYS) decide whose accepts are trusted. Only a maintainer commit may change them (.github/CODEOWNERS).
The merger, the [batch] and [site] lanes and the publisher land submission files only: one .lean file under proofs/,
reductions/ or statements/. This test pins each of those gates, so a later edit that widens one (or drops it) fails
here, and checks that none of them admits a trust root or any other file outside the three math directories.

  - tools/git_merge.sh          FPATH must match the submission pattern, else fail "bad path"
  - tools/site_batch.sh         SUB_RE; a path that does not match is rejected "not a submission path"
  - tools/batch_pr.sh           SUB_RE; only matching paths (added, or a modified proof) become members
  - tools/batch_check.sh        exactly one changed file, matching the pattern (check-proof.yml's texts)
  - .github/workflows/check-proof.yml   the same, for a single pull request
  - tools/writer_admission.py   PATH.fullmatch on every row the publisher admits
  - .github/CODEOWNERS          both trust roots owned
Run: python3 -I tests/test_trust_root_paths.py
"""
import importlib.util, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SUB = r"^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$"
FAILS = []


def check(cond, what):
    if not cond:
        FAILS.append(what)
        print("FAIL: " + what, file=sys.stderr)


def read(path):
    with open(os.path.join(ROOT, path), encoding="utf-8") as h:
        return h.read()


# Paths that must never be admitted. The trust roots first, then other non-submission files and lookalikes.
REFUSED = [
    "tools/receipt_keys.json", "cloudflare.config.ts", ".github/CODEOWNERS", ".github/workflows/test.yml",
    "tools/accept_lane.py", "proofs/../tools/receipt_keys.json", "proofs/x/../../cloudflare.config.ts",
    "proofs/receipt_keys.json", "statements/x.lean/../../tools/receipt_keys.json", "./proofs/x.lean",
    "proofs/x.lean\ncloudflare.config.ts", "proofs/x.ts", "tools/x.lean", "x.lean",
]
ADMITTED = ["proofs/Erdos1.erdos_1.lean", "statements/oeis-a000041.lean", "reductions/mo-1.R1.lean"]


def gate(name, rx):
    """rx: a compiled pattern as the gate applies it (search semantics with its own anchors)."""
    for p in REFUSED:
        check(not rx.search(p), f"{name}: admits {p!r}")
    for p in ADMITTED:
        check(bool(rx.search(p)), f"{name}: refuses the submission path {p!r} (pattern changed?)")


def ere(s):
    """A bash/grep -E pattern as written in these scripts, to Python (same constructs: groups, classes, anchors)."""
    return re.compile(s)


# --- tools/git_merge.sh -------------------------------------------------------------------------------------------------
src = read("tools/git_merge.sh")
m = re.search(r"""printf '%s' "\$FPATH" \| grep -Eq "([^"]+)" \|\| fail "bad path\"""", src)
check(m is not None, "tools/git_merge.sh: the FPATH gate (grep -Eq ... || fail \"bad path\") is gone")
if m:
    check(m.group(1) == SUB, f"tools/git_merge.sh: pattern changed: {m.group(1)}")
    gate("git_merge.sh", ere(m.group(1)))

# --- tools/site_batch.sh ------------------------------------------------------------------------------------------------
src = read("tools/site_batch.sh")
m = re.search(r'^SUB_RE="([^"]+)"$', src, re.M)
check(m is not None, "tools/site_batch.sh: SUB_RE is gone")
check(re.search(r'if \[\[ ! \$p =~ \$SUB_RE \]\]; then VERDICT\[\$i\]=rejected; REASON\[\$i\]="not a submission path"', src)
      is not None, "tools/site_batch.sh: the 'not a submission path' rejection is gone")
if m:
    check(m.group(1) == SUB, f"tools/site_batch.sh: SUB_RE changed: {m.group(1)}")
    gate("site_batch.sh", ere(m.group(1)))

# --- tools/batch_pr.sh --------------------------------------------------------------------------------------------------
src = read("tools/batch_pr.sh")
m = re.search(r'^SUB_RE="([^"]+)"$', src, re.M)
check(m is not None, "tools/batch_pr.sh: SUB_RE is gone")
check(re.search(r'if \[\[ \$p =~ \$SUB_RE \]\] && \{ \[\[ \$s == A \]\] \|\| \[\[ \$s == M && \$p == proofs/\* \]\]; \}',
                src) is not None, "tools/batch_pr.sh: the member filter (SUB_RE, added or a modified proof) is gone")
if m:
    check(m.group(1) == SUB, f"tools/batch_pr.sh: SUB_RE changed: {m.group(1)}")
    gate("batch_pr.sh", ere(m.group(1)))

# --- tools/batch_check.sh and check-proof.yml: exactly one file, matching -----------------------------------------------
ONE = re.compile(r'''grep -Eq "([^"]+)" \|\| \{ \[ "\$ST" != "A" \] && ! \{ \[ "\$ST" = "M" \] && printf '%s' "\$F" \| grep -q '\^proofs/'; \}; \}''')
for path in ("tools/batch_check.sh", ".github/workflows/check-proof.yml"):
    src = read(path)
    check("change nothing else" in src, f"{path}: the exactly-one-file rule is gone")
    m = ONE.search(src)
    check(m is not None, f"{path}: the one file's path gate is gone")
    if m:
        check(m.group(1) == SUB, f"{path}: pattern changed: {m.group(1)}")
        gate(path, ere(m.group(1)))

# --- tools/writer_admission.py (the publisher) --------------------------------------------------------------------------
spec = importlib.util.spec_from_file_location("writer_admission", os.path.join(ROOT, "tools/writer_admission.py"))
WA = importlib.util.module_from_spec(spec)
spec.loader.exec_module(WA)
for p in REFUSED:
    check(WA.PATH.fullmatch(p) is None, f"writer_admission.PATH admits {p!r}")
for p in ADMITTED:
    check(WA.PATH.fullmatch(p) is not None, f"writer_admission.PATH refuses {p!r}")
check(len(re.findall(r"PATH\.fullmatch\(", read("tools/writer_admission.py"))) >= 4,
      "tools/writer_admission.py: fewer PATH.fullmatch checks than before")

# --- .github/CODEOWNERS --------------------------------------------------------------------------------------------------
owners = {}
for line in read(".github/CODEOWNERS").splitlines():
    line = line.split("#", 1)[0].strip()
    if line:
        pat, *who = line.split()
        owners[pat] = who
for root in ("/tools/receipt_keys.json", "/cloudflare.config.ts", "/.github/CODEOWNERS"):
    who = owners.get(root) or []
    check(bool(who) and all(w.startswith("@") and len(w) > 1 for w in who), f".github/CODEOWNERS: {root} has no owner")
    check("@OWNER-TO-SET" not in who, f".github/CODEOWNERS: {root}: set the maintainer's GitHub login (placeholder left)")

if FAILS:
    print(f"{len(FAILS)} failure(s)", file=sys.stderr)
    sys.exit(1)
print("ok: trust roots (receipt keys, Worker config, CODEOWNERS) never land through an automated path")
