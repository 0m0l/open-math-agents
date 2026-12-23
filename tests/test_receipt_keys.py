#!/usr/bin/env python3
"""Several checking boxes (docs/checking-boxes.md): the pinned receipt keys of each verifier and the server URL of each
client. Keys are made here (throwaway seeds, tests/ed25519_ref.py); no server is called.

  - tools/accept_lane.py verify_receipt (the merger's and the accept lane's check): a receipt signed by box A taken with
    {A}; by box B taken with {A, B}, refused with {A} (unknown_key); an unknown key id refused; a wrong signature under
    a known key id refused (bad_sig); a record naming another key refused (key_mismatch)
  - pinned_receipt_keys: the variable when set ("{}" pins none), else tools/receipt_keys.json; never a test key from it
  - tools/merger_hz1.py Cfg: MERGER_HZ1_RECEIPT_KEYS, its default unchanged (hz1's key); tools/merger_hz1.sh passes
    the variable, else the committed list on the merger's main, else nothing (the script's default)
  - tools/receipt_keys.json: production keys only (id = sha256[:16]), hz1's among them, and hz1's real receipt verifies
  - the Worker's OMA_HZ1_RECEIPT_KEYS (cloudflare.config.ts) is the committed list
  - the workflows: each client's URL its own variable, else LEANFAST_URL (else the old default), next to its own key;
    the new box's three secrets (LEANFAST_AX_*) in one step of batch-pr.yml only, each empty in every other lane
Run: python3 tests/test_receipt_keys.py
"""
import base64, hashlib, importlib.util, json, os, re, secrets, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, os.path.join(ROOT, path))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


REF = load("ed25519_ref", "tests/ed25519_ref.py")
AL = load("accept_lane", "tools/accept_lane.py")
FAILS = []


def check(cond, what):
    if not cond:
        FAILS.append(what)
        print("FAIL: " + what, file=sys.stderr)


class Box:
    """A checking box's receipt key: its id (sha256[:16] of the raw public key) and a signer."""
    def __init__(self):
        self.seed = secrets.token_bytes(32)
        self.pub = REF.public_key(self.seed)
        self.id = hashlib.sha256(self.pub).hexdigest()[:16]
        self.b64 = base64.b64encode(self.pub).decode()

    def sign(self, rec, key_id=None, signer=None):
        s = AL.canonical(rec)
        sig = REF.sign((signer or self).seed, s.encode())
        return {"record": s, "sig": base64.b64encode(sig).decode(), "key_id": key_id or self.id}


NOW = 1_800_000_000
BLOB, SHA = "b" * 40, "d" * 64


def record(box, **o):
    r = {"alg": "ed25519", "attempt": 1, "checks": ["compile", "guard", "axioms"], "env_commit": "a" * 40,
         "expires": NOW + 3600, "git_blob": BLOB, "issued": NOW - 60, "key_id": box.id, "path": "proofs/x.lean",
         "seq": 7, "sha256": SHA, "v": 1, "verdict": "accepted"}
    r.update(o)
    return r


def verify(rc, keys):
    return AL.verify_receipt(rc, keys, 7, "proofs/x.lean", SHA, BLOB, NOW)[:2]


def keys_of(*boxes):
    return AL.parse_receipt_keys(json.dumps({b.id: b.b64 for b in boxes}))


# --- verify_receipt with several boxes (both Ed25519 implementations) ------------------------------------------------
A, B, C = Box(), Box(), Box()
for impl in ("ref", "lib"):
    if impl == "ref":
        os.environ["ACCEPT_LANE_ED25519"] = "ref"
    else:
        os.environ.pop("ACCEPT_LANE_ED25519", None)
    ra, rb = A.sign(record(A)), B.sign(record(B))
    check(verify(ra, keys_of(A)) == (True, ""), f"{impl}: A's receipt with {{A}}")
    check(verify(rb, keys_of(A)) == (False, "unknown_key"), f"{impl}: B's receipt with {{A}}: {verify(rb, keys_of(A))}")
    check(verify(ra, keys_of(A, B)) == (True, ""), f"{impl}: A's receipt with {{A, B}}")
    check(verify(rb, keys_of(A, B)) == (True, ""), f"{impl}: B's receipt with {{A, B}}")
    check(verify(C.sign(record(C)), keys_of(A, B)) == (False, "unknown_key"), f"{impl}: C's receipt with {{A, B}}")
    # B's key signs a record that names A (key id A): a wrong signature under a known key id
    check(verify(A.sign(record(A), signer=B), keys_of(A, B)) == (False, "bad_sig"), f"{impl}: B's signature under A's id")
    # the record names B, the receipt A (both trusted): refused before the signature
    check(verify(A.sign(record(B)), keys_of(A, B)) == (False, "key_mismatch"), f"{impl}: record of B under A's id")
    # B's receipt relabelled A's (the record still names B)
    check(verify({**rb, "key_id": A.id}, keys_of(A, B)) == (False, "key_mismatch"), f"{impl}: B's receipt relabelled A")
    # a key id that is a prefix, another case or padded: exact match only
    for kid in (A.id[:15], A.id.upper(), A.id + " ", " " + A.id):
        r = verify({**ra, "key_id": kid}, keys_of(A, B))
        check(r[0] is False, f"{impl}: key id {kid!r} taken: {r}")
    check(verify(ra, {}) == (False, "unknown_key"), f"{impl}: no key pinned")
os.environ.pop("ACCEPT_LANE_ED25519", None)

# parse: an entry whose id is not its key's sha256[:16] is left out (a box's key cannot pose under another box's id)
mixed = AL.parse_receipt_keys(json.dumps({A.id: A.b64, B.id: A.b64, "deadbeefdeadbeef": B.b64, "short": "AAAA"}))
check(sorted(mixed) == [A.id], f"parse: {sorted(mixed)}")
check(verify(B.sign(record(B)), mixed) == (False, "unknown_key"), "B's receipt with B's id pinned to A's key")

# --- pinned_receipt_keys: the variable, else the committed list ---------------------------------------------------------
with tempfile.TemporaryDirectory() as d:
    f = os.path.join(d, "receipt_keys.json")
    with open(f, "w") as h:
        json.dump({A.id: A.b64, B.id: B.b64, "hz1-test-1": C.b64}, h)
    p = AL.pinned_receipt_keys
    check(sorted(p(None, default_file=f)) == sorted([A.id, B.id]), "unset: the list (no test key)")
    check(sorted(p("", default_file=f)) == sorted([A.id, B.id]), "blank: the list")
    check(sorted(p("  \n", default_file=f, allow_test=True)) == sorted([A.id, B.id]), "the list never pins a test key")
    check(p("{}", default_file=f) == {}, '"{}": none (as before: every accept refused)')
    check(sorted(p(json.dumps({B.id: B.b64}), default_file=f)) == [B.id], "the variable wins over the list")
    check(sorted(p(json.dumps({"hz1-test-1": C.b64}), allow_test=True, default_file=f)) == ["hz1-test-1"], "test key from the variable when allowed")
    check(p(None, default_file=os.path.join(d, "absent.json")) == {}, "no list: none")
    with open(f, "w") as h:
        h.write("[1, 2]")
    check(p(None, default_file=f) == {}, "a list that is not a map: none")

# --- the committed list ------------------------------------------------------------------------------------------------
with open(os.path.join(ROOT, "tools/receipt_keys.json"), encoding="utf-8") as h:
    LIST = json.load(h)
check(isinstance(LIST, dict) and LIST, "tools/receipt_keys.json is a non-empty map")
committed = AL.pinned_receipt_keys(None)
check(sorted(committed) == sorted(LIST), f"every entry of tools/receipt_keys.json is a usable production key: {sorted(LIST)} -> {sorted(committed)}")
check(not any(AL.TEST_KEY_RE.match(k) for k in LIST), "no test key in tools/receipt_keys.json")
with open(os.path.join(ROOT, "tests/hz1_prod_receipt.json"), encoding="utf-8") as h:
    P = json.load(h)
check(LIST.get(P["key_id"]) == P["pub_b64"], "hz1's production key is in tools/receipt_keys.json")
rec = json.loads(P["record"])
ok, why, _ = AL.verify_receipt({"record": P["record"], "sig": P["sig"], "key_id": P["key_id"]}, committed, rec["seq"],
                               rec["path"], rec["sha256"], rec["git_blob"], rec["issued"] + 60)
check(ok, f"hz1's real receipt with the committed list: {why}")

# --- the merger: tools/merger_hz1.py's keys, and what tools/merger_hz1.sh passes it ----------------------------------
os.environ.pop("MERGER_HZ1_RECEIPT_KEYS", None)
MH = load("merger_hz1", "tools/merger_hz1.py")
check(json.loads(MH.PROD_KEYS) == {P["key_id"]: P["pub_b64"]}, "merger_hz1.py's default is hz1's key")
check(sorted(MH.Cfg().keys) == [P["key_id"]], "merger default (variable unset): hz1's key alone, as before")
os.environ["MERGER_HZ1_RECEIPT_KEYS"] = ""
check(sorted(MH.Cfg().keys) == [P["key_id"]], "merger, variable empty: hz1's key alone")
os.environ["MERGER_HZ1_RECEIPT_KEYS"] = json.dumps({A.id: A.b64, B.id: B.b64})
mk = MH.Cfg().keys
check(sorted(mk) == sorted([A.id, B.id]), "merger with {A, B}")
check(verify(B.sign(record(B)), mk) == (True, ""), "merger: B's receipt with {A, B}")
os.environ["MERGER_HZ1_RECEIPT_KEYS"] = json.dumps({A.id: A.b64})
check(verify(B.sign(record(B)), MH.Cfg().keys) == (False, "unknown_key"), "merger: B's receipt with {A}")
os.environ.pop("MERGER_HZ1_RECEIPT_KEYS", None)


def merger_env(root, **env):
    """tools/merger_hz1.sh merger_hz1_env's MERGER_HZ1_RECEIPT_KEYS (and LEANFAST_URL), sourced in bash."""
    e = {k: v for k, v in os.environ.items() if k not in ("MERGER_HZ1_RECEIPT_KEYS", "MERGER_HZ1_URL")}
    e.update(env, ROOT=root, MERGER_CHECK_MODE="shadow", HZ1_SH=os.path.join(ROOT, "tools/merger_hz1.sh"))
    out = subprocess.run(["bash", "-c", 'source "$HZ1_SH" && merger_hz1_env'], env=e, capture_output=True, check=True).stdout
    kv = dict(x.decode().split("=", 1) for x in out.split(b"\0") if x)
    return kv.get("MERGER_HZ1_RECEIPT_KEYS"), kv.get("LEANFAST_URL")


with tempfile.TemporaryDirectory() as d:
    os.makedirs(os.path.join(d, "base", "tools"))
    lf = os.path.join(d, "base", "tools", "receipt_keys.json")
    v, url = merger_env(d)
    check(v == "", f"merger_hz1.sh, no list on its main: nothing passed (the script's default): {v!r}")
    check(url == "https://157-180-12-53.sslip.io", f"merger_hz1.sh's URL default unchanged: {url}")
    check(merger_env(d, MERGER_HZ1_URL="https://box2.example")[1] == "https://box2.example", "MERGER_HZ1_URL (the workflow's choice)")
    with open(lf, "w") as h:
        h.write(json.dumps({A.id: A.b64, B.id: B.b64}, indent=2) + "\n")
    v, _ = merger_env(d)
    check(json.loads(v or "null") == {A.id: A.b64, B.id: B.b64} and "\n" not in v, f"merger_hz1.sh: the committed list: {v!r}")
    os.environ["MERGER_HZ1_RECEIPT_KEYS"] = v or ""
    check(sorted(MH.Cfg().keys) == sorted([A.id, B.id]), "merger_hz1.py with what merger_hz1.sh passes")
    os.environ.pop("MERGER_HZ1_RECEIPT_KEYS", None)
    v, _ = merger_env(d, MERGER_HZ1_RECEIPT_KEYS=json.dumps({C.id: C.b64}))
    check(json.loads(v) == {C.id: C.b64}, "merger_hz1.sh: the variable wins over the list")
    with open(lf, "w") as h:
        h.write('["not a map"]')
    check(merger_env(d)[0] == "", "merger_hz1.sh: a list that is not a map: nothing passed")
    with open(lf, "w") as h:
        h.write("{broken")
    check(merger_env(d)[0] == "", "merger_hz1.sh: an unreadable list: nothing passed")

# --- the Worker pins the same keys -------------------------------------------------------------------
with open(os.path.join(ROOT, "cloudflare.config.ts"), encoding="utf-8") as h:
    m = re.search(r"OMA_HZ1_RECEIPT_KEYS: bindings\.text\('([^']*)'\)", h.read())
check(m is not None and json.loads(m.group(1)) == LIST, "cloudflare.config.ts OMA_HZ1_RECEIPT_KEYS is tools/receipt_keys.json")

# --- each client's checking server: its own variable, else LEANFAST_URL, next to its own key ---------------------------
OLD_HZ1 = "'https://157-180-12-53.sslip.io'"
CLIENTS = {   # workflow: (URL variable, fallback literal, the secrets in the same env block, how many)
    "backlog.yml": ("LEANFAST_MERGER_URL", OLD_HZ1, {"LTS_MERGER_KEY"}, 1),
    "batch-check.yml": ("LEANFAST_BATCHCHECK_URL", "''", {"LEANFAST_BATCHCHECK_KEY_ID", "LEANFAST_BATCHCHECK_SECRET"}, 1),
    "batch-pr.yml": ("LEANFAST_SITE_URL", "''", {"LEANFAST_KEY_ID", "LEANFAST_SECRET"}, 5),
    "rented-lane.yml": ("LEANFAST_SITE_URL", "''", {"LEANFAST_SITELANE_KEY_ID", "LEANFAST_SITELANE_SECRET"}, 1),
}
URL_LINE = re.compile(r"^(\s+)(LEANFAST_URL|URL|MERGER_HZ1_URL): \$\{\{ (.*) \}\}\s*$")


def gh_or(expr, vars_):
    """GitHub's `a || b || 'lit'` over vars.X and string literals: the first non-empty operand."""
    for op in (x.strip() for x in expr.split("||")):
        if op.startswith("vars."):
            v = vars_.get(op[5:], "")
        elif re.fullmatch(r"'[^']*'", op):
            v = op[1:-1]
        else:
            raise ValueError(op)
        if v:
            return v
    return ""


def env_block(lines, i):
    """The lines of the env block holding line i (same indentation, comments included)."""
    ind = len(lines[i]) - len(lines[i].lstrip())
    def same(j):
        s = lines[j]
        return s.strip() and (len(s) - len(s.lstrip()) == ind)
    a = i
    while a > 0 and same(a - 1):
        a -= 1
    b = i
    while b + 1 < len(lines) and same(b + 1):
        b += 1
    return lines[a:b + 1]


# the new box on one site lane (docs/checking-boxes.md): its address and key, all three secrets, in the one step that runs
# the lane, each line exactly this one: empty unless this job's lane is the one the variable SITE_AX_LANE names
AX_STEP = "Check and land the batch"
AX = {k: f"          {k}: ${{{{ inputs.lane && inputs.lane == vars.SITE_AX_LANE && secrets.{k} || '' }}}}"
      for k in ("LEANFAST_AX_URL", "LEANFAST_AX_KEY_ID", "LEANFAST_AX_SECRET")}
AX_REF = re.compile(r"\b(?:secrets|vars)\b[\s.\['\"]*LEANFAST_AX_", re.I)


def step_of(lines, i):
    """The name of the step holding line i."""
    return next((m[1].strip() for m in (re.match(r"^      - name: (.*)$", x) for x in reversed(lines[:i + 1])) if m), "")


def job_of(lines, i):
    """The name of the job holding line i."""
    return next((m[1] for m in (re.match(r"^  ([\w-]+):\s*$", x) for x in reversed(lines[:i + 1])) if m), "")


def loose(line):
    """Secrets reached other than by a name written out: all of them, a computed name, handed on whole."""
    return re.match(r"\s*secrets:\s*[^\s#]", line) or any(
        re.search(r"(?i)\bsecrets\b(?!\s*(\.\s*[a-z_]|\[\s*'[^']*'\s*\]))", x) for x in re.findall(r"\$\{\{(.*?)\}\}", line))


def ax_errors(files):
    """What is wrong with the new box's settings in {workflow: its text}: [] when they are where they may be, and only there."""
    errs, seen = [], []
    for wf, text in files.items():
        lines = text.split("\n")
        for i, line in enumerate(lines):
            if loose(line):
                errs.append(f"{wf}:{i + 1}: secrets without their names written out: {line.strip()}")
            if not AX_REF.search(line):
                continue
            seen.append(line)
            if wf != "batch-pr.yml" or (job_of(lines, i), step_of(lines, i)) != ("batch", AX_STEP):
                errs.append(f"{wf}:{i + 1}: the new box's settings in another step: {step_of(lines, i)!r}")
            elif line not in AX.values():
                errs.append(f"{wf}:{i + 1}: not only for the lane SITE_AX_LANE names: {line.strip()}")
    if sorted(seen) != sorted(AX.values()):
        errs.append(f"the new box's settings: {len(seen)} lines, want each of {sorted(AX)} once")
    return errs


H1, H2 = "https://hz1.example", "https://hz2.example"
for wf, (var, lit, sec, n) in CLIENTS.items():
    with open(os.path.join(ROOT, ".github/workflows", wf), encoding="utf-8") as h:
        lines = h.read().split("\n")
    found = 0
    for i, line in enumerate(lines):
        mm = URL_LINE.match(line)
        if not mm or "LEANFAST" not in mm.group(3):
            continue
        found += 1
        expr = mm.group(3)
        check(expr == f"vars.{var} || vars.LEANFAST_URL || {lit}", f"{wf}:{i + 1}: {expr}")
        blk = "\n".join(env_block(lines, i))
        names = {x for x in re.findall(r"secrets\.([A-Za-z0-9_]+)", blk) if re.match(r"(LEANFAST|LTS)_", x)}
        if wf == "batch-pr.yml" and step_of(lines, i) == AX_STEP:
            names -= set(AX)   # (ax_errors, below)
        check(names == sec, f"{wf}:{i + 1}: the URL's block holds the gateway keys {sorted(names)}, want {sorted(sec)}")
        # the fallbacks: nothing set -> the old default; LEANFAST_URL alone -> it, as before; the client's own wins
        check(gh_or(expr, {}) == lit.strip("'"), f"{wf}: no variable")
        check(gh_or(expr, {"LEANFAST_URL": H1}) == H1, f"{wf}: LEANFAST_URL alone")
        check(gh_or(expr, {"LEANFAST_URL": H1, var: H2}) == H2, f"{wf}: {var} set")
        check(gh_or(expr, {"LEANFAST_URL": H1, var: ""}) == H1, f"{wf}: {var} empty")
        for other in {v[0] for v in CLIENTS.values()} - {var}:
            check(gh_or(expr, {"LEANFAST_URL": H1, other: H2}) == H1, f"{wf}: another client's {other} ignored")
    check(found == n, f"{wf}: {found} checking-server URLs, want {n}")

# the new box's settings: as they are, then what must be refused (one change each)
WFS = {}
for wf in sorted(os.listdir(os.path.join(ROOT, ".github/workflows"))):
    with open(os.path.join(ROOT, ".github/workflows", wf), encoding="utf-8") as h:
        WFS[wf] = h.read()
for e in ax_errors(WFS):
    check(False, e)
PRY, ALL = WFS["batch-pr.yml"], "\n".join(AX.values())
check(PRY.count(ALL) == 1, "batch-pr.yml: the new box's three lines, together")
OTHER = "\n      - name: Another step\n        env:\n"
BAD = {"all three gone": PRY.replace(ALL + "\n", ""), "a second step has them": PRY + OTHER + ALL + "\n",
       "the same step twice": PRY + OTHER.replace("Another step", AX_STEP) + ALL + "\n",
       "moved to such a step of another job": PRY.replace(ALL + "\n", "") + "\n  another:\n    steps:" + OTHER.replace("Another step", AX_STEP) + ALL + "\n"}
for x in ("${{ toJSON(secrets) }}", "${{ join(secrets.*, ' ') }}", "${{ secrets[format('LEANFAST_{0}_SECRET', 'AX')] }}", "${{ secrets[vars.NAME] }}"):
    BAD[x] = PRY + OTHER + f"          X: {x}\n"
BAD["secrets: inherit"] = PRY + "\n  another:\n    uses: ./.github/workflows/x.yml\n    secrets: inherit\n"
for k, ln in AX.items():
    BAD.update({
        f"{k} missing": PRY.replace(ln + "\n", ""),
        f"{k} in every lane": PRY.replace(ln, f"          {k}: ${{{{ secrets.{k} }}}}"),
        f"{k} on any lane's name": PRY.replace(ln, ln.replace("inputs.lane == vars.SITE_AX_LANE && ", "")),
        f"{k} with a way round": PRY.replace(ln, ln.replace("|| ''", f"|| secrets.{k}")),
        f"{k} a variable": PRY.replace(ln, ln.replace("secrets.", "vars.")),
        f"{k} in a second step": PRY + OTHER + f"          X: ${{{{ secrets['{k.lower()}'] }}}}\n",
        f"{k} under another's name": PRY.replace(ln, ln.replace("secrets.LEANFAST_AX_", "secrets.LEANFAST_AX_X")),
    })
for what, text in BAD.items():
    check(text != PRY and ax_errors({**WFS, "batch-pr.yml": text}), f"the new box's settings, not refused: {what}")
check(ax_errors({**WFS, "backlog.yml": WFS["backlog.yml"] + OTHER + ALL + "\n"}), "the new box's settings, not refused: another workflow")

# the generator of batch-check.yml says the same
with open(os.path.join(ROOT, "tools/batch_check_yml.py"), encoding="utf-8") as h:
    check("vars.LEANFAST_BATCHCHECK_URL || vars.LEANFAST_URL || ''" in h.read(), "tools/batch_check_yml.py: the batch lane's URL")

if FAILS:
    print(f"{len(FAILS)} failure(s)", file=sys.stderr)
    sys.exit(1)
print("ok: receipt keys of several checking boxes, and each client's server URL")
