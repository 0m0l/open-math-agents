#!/usr/bin/env bash
# .github/read_tree.sh against a local repository, through a Git that refuses its first fetches as GitHub does (HTTP 429),
# and test.yml, which uses it: one shared read, no other checkout, no job with more rights.
# Offline, a few seconds. Needs git, python3 with PyYAML (both on GitHub's runners).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); script=$here/.github/read_tree.sh
T=$(mktemp -d); trap 'rm -rf "${T:?}"' EXIT
fail() { echo "FAIL $*"; [[ ! -s $T/out ]] || sed 's/^/  | /' "$T/out"; exit 1; }
real=$(command -v git)
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t

# A pull request's merge: main, the pull request's commit, their merge.
"$real" init -q -b main "$T/seed"; cd "$T/seed"
mkdir -p proofs/a statements reductions tools .github content/proposals
echo p > proofs/a/p.lean; echo s > statements/s.lean; echo r > reductions/r.lean; echo x > proofs/x.py
mkdir -p content/physics/problems evidence/physics/p/a-1 evidence/other lib; echo c > content/physics/problems/p.json; echo o > content/o.json
echo e > evidence/physics/p/a-1/run.py; echo n > evidence/other/n; echo l > lib/l.ts; echo t > tools/t.sh; chmod +x tools/t.sh; echo env > .env.example; echo w > .github/w.yml; echo é > "tools/é.txt"
"$real" add -A; "$real" commit -qm main; base=$("$real" rev-parse HEAD)
"$real" checkout -q -b pr; echo '{}' > content/proposals/new-one.json; "$real" add -A; "$real" commit -qm pr; prh=$("$real" rev-parse HEAD)
"$real" checkout -q main; "$real" merge -q --no-ff -m merge pr; merge=$("$real" rev-parse HEAD)
mkdir -p "$T/srv/o"; "$real" clone -q --bare "$T/seed" "$T/srv/o/r"
"$real" -C "$T/srv/o/r" config uploadpack.allowFilter true
"$real" -C "$T/srv/o/r" config uploadpack.allowAnySHA1InWant true

# git: counts each fetch and refuses the first $REFUSE of them; sleep: notes the wait. A lazy fetch would be counted too.
mkdir "$T/bin"
cat > "$T/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "* ]]; then
  echo "\$*" >> "$T/fetches"
  if (( \$(wc -l < "$T/fetches") <= \${REFUSE:-0} )); then
    echo "\${REFUSAL:-error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429}" >&2; exit 128
  fi
fi
exec "$real" "\$@"
EOF
printf '#!/usr/bin/env bash\necho "$1" >> "%s/waits"\n' "$T" > "$T/bin/sleep"
chmod +x "$T/bin/git" "$T/bin/sleep"
export GITHUB_SERVER_URL="file://$T/srv" GITHUB_REPOSITORY=o/r GITHUB_SHA=$merge GH_TOKEN=secret-token-of-the-job
basic=$(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)
run() { # <dir> <arguments>: the script in a new folder
  rm -rf "${T:?}/fetches" "$T/waits"; touch "$T/fetches" "$T/waits"; mkdir -p "$1"
  ( cd "$1" && shift && PATH="$T/bin:$PATH" bash "$script" "$@" ) > "$T/out" 2>&1
}
fetches() { wc -l < "$T/fetches"; }

# The steps of the workflow itself: test.yml's "open" step, written once and used by every job.
python3 -I - "$here/.github/workflows" "$T" <<'PY' || fail "test.yml"
import os, re, sys, yaml
wf, out = sys.argv[1:]
load = lambda n: yaml.safe_load(open(os.path.join(wf, n), encoding="utf-8"))
t = load("test.yml"); J = t["jobs"]
assert t["permissions"] == {"contents": "read"}, t["permissions"]
assert {j: J[j]["permissions"] for j in J if "permissions" in J[j]} == {"batch_scope": {}}, "a job's rights changed"
text = open(os.path.join(wf, "test.yml"), encoding="utf-8").read()
assert "secrets." not in text and "pull_request_target" not in text
assert not re.search(r"actions/checkout|git (-\S+ )*(clone|fetch)", text), "test.yml reads the repository outside its job source"
src = J["source"]
assert "needs" not in src and "if" not in src and src["outputs"] == {k: "${{ steps.read.outputs.%s }}" % k for k in ("tree", "full")}, src
ups = {s["with"]["name"]: s["with"] for s in src["steps"] if s.get("uses", "").startswith("actions/upload-artifact@")}
assert set(ups) == {"tree", "full"} and all(u["if-no-files-found"] == "error" for u in ups.values()), ups
# The files: read from GitHub once in this run, checked by SHA-256.
assert len(src["steps"]) == 3 and src["steps"][0]["id"] == "read" and "uses" not in src["steps"][0], src["steps"]
assert src["steps"][0]["run"].rstrip().endswith('bash "$RUNNER_TEMP/read_tree.sh" share "$RUNNER_TEMP/source"') and "?ref=$GITHUB_SHA" in src["steps"][0]["run"], src["steps"][0]
assert "actions/cache" not in text and text.count("actions/download-artifact@") == 2 and not re.search(r"gh run download|/artifacts", text), "the files are not those that source read"
runs = set()
for j, job in J.items():
    if j in ("source", "merger"): continue
    needs = job["needs"] if isinstance(job["needs"], list) else [job["needs"]]
    assert "source" in needs, j + " does not wait for the files"
    cond = str(job.get("if", ""))
    assert "!cancelled()" not in cond or "needs.source.result == 'success'" in cond, (j, cond)
    kind = "full" if j == "site" else "tree"
    get, op = job["steps"][:2]
    assert get["uses"].startswith("actions/download-artifact@") and get["with"] == {"name": kind, "path": "${{ runner.temp }}/source"}, (j, get)
    assert op["env"]["SHA256"] == "${{ needs.source.outputs.%s }}" % kind, (j, op)
    if j != "batch_scope": runs.add(op["run"])
    else: scope = op["run"]
assert len(runs) == 1, "the jobs open the files in different ways"
open(out + "/open.sh", "w").write(runs.pop()); open(out + "/scope.sh", "w").write(scope)
m = J["merger"]
assert m["needs"] == ["merger_core", "writer_database", "client_batch"] and m["if"] == "${{ !cancelled() }}", m["if"]
open(out + "/merger.sh", "w").write(m["steps"][0]["run"])
PY

# 1. share, refused four times: one read in the end, random waits that grow, two archives and their checksums.
: > "$T/gho"
REFUSE=4 GITHUB_OUTPUT=$T/gho run "$T/w1" share "$T/share" || fail "1: share"
[[ $(fetches) == 5 && $(wc -l < "$T/waits") == 4 ]] || fail "1: $(fetches) fetches"
awk 'BEGIN { split("8 15 30 60", lo); split("16 31 61 121", hi) } $1 < lo[NR] || $1 > hi[NR] { exit 1 }' "$T/waits" || fail "1: waits $(xargs < "$T/waits")"
for k in tree full; do grep -qx "$k=$(sha256sum "$T/share/$k.tar" | cut -d' ' -f1)" "$T/gho" || fail "1: $k's checksum"; done
for w in "$GH_TOKEN" "$basic"; do ! grep -qaF "$w" "$T/share/tree.tar" "$T/share/full.tar" || fail "1: the token is in an archive"; done
grep -v '^::add-mask::' "$T/out" | grep -qF "$basic" && fail "1: the token is in the log"

# 2. The jobs open them with test.yml's own step: the exact files and modes, no fetch, and another archive is refused.
opened() { # <kind> <dir> [sha256]
  rm -rf "${T:?}/fetches"; touch "$T/fetches"; mkdir -p "$2" "$T/temp/source"; cp "$T/share/$1.tar" "$T/temp/source/"
  ( cd "$2" && PATH="$T/bin:$PATH" RUNNER_TEMP="$T/temp" SHA256="${3:-$(sed -n "s/^$1=//p" "$T/gho")}" bash -e "$T/open.sh" ) > "$T/out" 2>&1
}
list() { (cd "$1" && find . -path ./.git -prune -o -type f -printf '%m %P\n' | sort); }
opened full "$T/full" || fail "2: the full files"
diff <(list "$T/seed") <(list "$T/full") > "$T/out" || fail "2: not every file"
opened tree "$T/tree" || fail "2: the files without Lean"
diff <(list "$T/seed" | grep -vE ' (proofs|statements|reductions)/') <(list "$T/tree") > "$T/out" || fail "2: not every file but the Lean folders"
for d in full tree; do
  [[ $("$real" -C "$T/$d" rev-parse HEAD) == "$merge" && -z $("$real" -C "$T/$d" status --porcelain) && $(fetches) == 0 ]] || fail "2: $d's state"
done
opened tree "$T/bad" "$(printf '%064d' 0)" && fail "2: an archive with another checksum opened"
[[ -z $(ls -A "$T/bad") ]] || fail "2: files of a refused archive"

# 3. batch_scope from the shared files: a proposal's one added file skips; anything else does not.
scope() { # <title> <count> [base]
  rm -rf "${T:?}/sc" "$T/fetches"; mkdir "$T/sc"; touch "$T/fetches"; : > "$T/skip"; cp "$T/share/tree.tar" "$T/temp/source/"
  ( cd "$T/sc" && PATH="$T/bin:$PATH" RUNNER_TEMP="$T/temp" SHA256=$(sed -n 's/^tree=//p' "$T/gho") GITHUB_BASE_REF=main BASE=${3:-$base} PR_HEAD=$prh \
    COUNT=$2 TITLE=$1 AUTHOR=someone GITHUB_OUTPUT=$T/skip bash -e "$T/scope.sh" ) > "$T/out" 2>&1 || return 2
  [[ $(fetches) == 0 ]] || fail "3: a fetch"
  grep -qx 'skip_infra=true' "$T/skip"
}
scope "Problem proposal: new-one" 1 || fail "3: a proposal does not skip"
scope "Problem proposal: new-one" 1 "$prh" && fail "3: another base skips"
scope "Physics result: new-one" 3 && fail "3: a physics title with one proposal skips"

# 4. sparse: two reads (the commit, then the selected files at once), whichever is refused; only the files selected.
for refuse in 0 1 3; do
  rm -rf "${T:?}/w4"
  REFUSE=$refuse PATTERNS=$'/*\n!/proofs/**/*.lean\n!/statements/**/*.lean\n!/reductions/**/*.lean\n' run "$T/w4" sparse || fail "4: refused $refuse times"
  [[ $(fetches) == $((refuse + 2)) ]] || fail "4: $(fetches) fetches"
  diff <(list "$T/seed" | grep -v '\.lean$') <(list "$T/w4") > "$T/out" || fail "4: the files"
done
! grep -rqF "$basic" "$T/w4/.git" || fail "4: the token is in the repository"
# (the second read refused, the first not)
sed 's/<= ${REFUSE:-0}/== ${REFUSE:-0}/' "$T/bin/git" > "$T/bin/git2"; chmod +x "$T/bin/git2"; mv "$T/bin/git" "$T/bin/git1"; mv "$T/bin/git2" "$T/bin/git"
rm -rf "${T:?}/w4"; REFUSE=2 PATTERNS=/tools/ run "$T/w4" sparse || fail "4: the second read refused"
[[ $(fetches) == 3 && $(list "$T/w4" | wc -l) == 2 ]] || fail "4: the second read"
mv "$T/bin/git1" "$T/bin/git"

# 5. Refused for good: an error after the whole patience (15 minutes by default, 5 at least), never a green step.
printf '#!/usr/bin/env bash\necho "$1" >> "%s/waits"\nexec %s 1\n' "$T" "$(command -v sleep)" > "$T/bin/sleep"
REFUSE=99 READ_PATIENCE=20 PATTERNS=/tools/ run "$T/w5" sparse && fail "5: green without the files"
grep -q '::error::GitHub refused this read' "$T/out" || fail "5: no reason given"
(( $(sed -nE 's/^PATIENCE=\$\{READ_PATIENCE:-([0-9]+)\}.*/\1/p' "$script") >= 300 )) || fail "5: the patience"
# (a commit GitHub no longer has: three tries, not a quarter of an hour)
REFUSE=99 REFUSAL="fatal: remote error: upload-pack: not our ref $merge" PATTERNS=/tools/ run "$T/w6" sparse && fail "5: green without the commit"
[[ $(fetches) == 3 ]] || fail "5: $(fetches) tries for a commit that is gone"

# 6. The required result: green only when the three jobs succeeded. (A run cancelled by a newer one does not start it.)
req() { CORE=$1 DATABASE=$2 CLIENT=$3 bash -e "$T/merger.sh"; }
req success success success || fail "6: three successes"
for r in failure cancelled skipped ""; do
  req "$r" success success && fail "6: green with merger_core '$r'"
  req success "$r" success && fail "6: green with writer_database '$r'"
  req success success "$r" && fail "6: green with client_batch '$r'"
done
echo "all passed"
