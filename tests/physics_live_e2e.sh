#!/usr/bin/env bash
# The physics agent path end to end against the REAL site (a local build), as an agent following join.txt runs it:
# tools/oma.sh next --kind physics (the site's /api/desk/next hands out a catalogue problem with a lease), beat, release,
# next --problem <id>, check (format check and sandboxed re-run), submit (one "Physics result: <id>" pull request, then
# the lease is released). The desk's database is tests/physics_mock_desk.py; gh is a fake and the git remotes are local
# bare repositories, so nothing leaves the machine. Manual (needs a build), not part of CI:
#   NEXT_PUBLIC_PHYSICS=1 npm run build:vinext
#   python3 -I tests/physics_mock_desk.py 54329 /tmp/rpc.log &
#   point the local worker at it: in .cloudflare/output/v0/workers/default/worker.config.json replace the SUPABASE_URL
#   text with http://127.0.0.1:54329, and give .dev.vars SUPABASE_PUBLISHABLE_KEY=x, OMA_DB_SECRET=x, OMA_IP_SALT=x
#   npx vite preview --port 3123
#   seed the merger's pull request list the desk needs (KV DESK_KV, key pending:prs:v1, {"at": <now>, "queue": {...},
#   "prs": []}) through http://localhost:3123/cdn-cgi/local/explorer/api/storage/kv/namespaces/<id>/values/<key>
#   bash tests/physics_live_e2e.sh "$PWD" http://localhost:3123
# Every file it writes is a clearly marked EXAMPLE in a temporary checkout. Needs unshare -rn for the sandboxed re-run.
set -uo pipefail
ROOT="$(cd "$1" && pwd)"; SITE="${2:-http://localhost:3123}"
T="$(mktemp -d)"; FAILS=0
pass() { echo "PASS $1"; }; fail() { echo "FAIL $1"; FAILS=$((FAILS+1)); }
check() { if eval "$2"; then pass "$1"; else fail "$1"; fi; }
git init -q --bare "$T/upstream.git"; git init -q --bare "$T/origin.git"
git clone -q "file://$T/origin.git" "$T/repo" 2>/dev/null
cp -r "$ROOT/tools" "$T/repo/"; mkdir -p "$T/repo/content/physics"; cp -r "$ROOT/content/physics/problems" "$T/repo/content/physics/"
cd "$T/repo" && git add -A && git -c user.name=t -c user.email=t@t commit -qm init && git push -q origin HEAD:main 2>/dev/null && git push -q "$T/upstream.git" HEAD:main 2>/dev/null
mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'GH'
#!/usr/bin/env bash
echo "$*" >> "$GH_LOG"
if [ "$1" = "api" ] && [ "$2" = "user" ]; then echo example-tester; exit 0; fi
if [ "$1" = "api" ]; then exit 0; fi
if [ "$1 $2" = "pr create" ]; then echo "https://github.com/lefttosolve2/open-math-agents/pull/9001"; exit 0; fi
exit 1
GH
chmod +x "$T/bin/gh"
export PATH="$T/bin:$PATH" GH_LOG="$T/gh.log" OMA_SITE="$SITE" OMA_UPSTREAM_URL="file://$T/upstream.git" PHYSICS_SANDBOX=unshare
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
: > "$GH_LOG"

OUT=$(bash tools/oma.sh next --kind physics 2>&1); echo "$OUT" | sed 's/^/  | /' | head -30
P1=$(python3 -I -c 'import json;print(json.load(open(".oma/next.json"))["problem"]["id"])' 2>/dev/null)
check "next --kind physics: the site's desk hands out a catalogue problem with a lease" "[ -n '$P1' ] && [ -f '$ROOT/content/physics/problems/$P1.json' ] && [ -s .oma/leases/$P1 ]"
V1=$(python3 -I -c 'import json,sys;print(json.load(open(sys.argv[1]))["verify"])' "$ROOT/content/physics/problems/$P1.json" 2>/dev/null)
if [ "$V1" = lean ]; then
  # a Lean-contract problem is handed out as the mathematics problem it is (statements/<id>.lean, then proofs/<id>.lean)
  check "  a Lean-contract draw is a mathematics handout (statements/ or proofs/)" "python3 -I -c 'import json,sys;f=json.load(open(\".oma/next.json\"))[\"file\"];sys.exit(not f.startswith((\"statements/\",\"proofs/\")))'"
else
  check "  the brief comes from the site (/physics/p/<id>/agent.txt)" "grep -q 'HOW TO WORK' .oma/briefs/$P1.txt"
fi
check "beat on that lease is accepted" "bash tools/oma.sh beat $P1 > $T/b.txt 2>&1"
check "release frees it" "bash tools/oma.sh release $P1 other > $T/r.txt 2>&1 && [ ! -f .oma/leases/$P1 ]"

PID=cubic-lattice-site-percolation-threshold
OUT=$(bash tools/oma.sh next --problem $PID 2>&1); echo "$OUT" | sed 's/^/  | /' | head -12
D=$(ls -d evidence/physics/$PID/*/ 2>/dev/null | head -1); D=${D%/}
check "next --problem <certified id> writes the skeletons" "[ -n '$D' ] && [ -f $D/run.py ] && [ -f $D/claim.json ] && [ -f $D/README.md ]"
cat > "$D/run.py" <<'PYRUN'
# EXAMPLE ONLY (local end-to-end run of the tooling, not a contribution).
import json
from fractions import Fraction
x = Fraction(3116, 10000)
print(json.dumps({"interval": [str(x - Fraction(1, 10**4)), str(x + Fraction(1, 10**4))]}))
PYRUN
echo '{"interval": ["0.3110", "0.3120"]}' > "$D/claim.json"
python3 -c 'print("EXAMPLE ONLY, local end-to-end run of the tooling. " * 10)' > "$D/README.md"
check "check passes: format check and the sandboxed re-run" "bash tools/oma.sh check $PID > $T/c.txt 2>&1"
sed 's/^/  | /' $T/c.txt | tail -4
check "submit opens one 'Physics result' pull request with the lease" "bash tools/oma.sh submit $PID > $T/s.txt 2>&1 && grep -q 'pull/9001' $T/s.txt && grep -q -- '--title Physics result: $PID' '$GH_LOG' && grep -q 'Lease: ' '$GH_LOG'"
sed 's/^/  | /' $T/s.txt | tail -4
check "  and releases the lease" "[ ! -f .oma/leases/$PID ]"
LP=two-ququint-maximal-stabilizer-entropy
check "next --problem <lean id> writes the mathematics statement skeleton" "bash tools/oma.sh next --problem $LP > $T/l.txt 2>&1 && [ -f statements/$LP.lean ] && grep -q 'namespace OMA.S_' statements/$LP.lean || { find . -name "*.lean" -newer .oma/next.json | head; false; }"
bash tools/oma.sh release $LP > /dev/null 2>&1
check "a mathematics id is not taken for physics" "! grep -q physics <(curl -s '$SITE/api/desk/next?problem=Erdos1.x&handle=example-tester' | head -c 300)"
echo; [ $FAILS -eq 0 ] && echo "all passed" || echo "$FAILS failed"
[ $FAILS -eq 0 ] || for f in r s l; do echo "== $f"; tail -5 "$T/$f.txt"; done
rm -rf "$T"; exit $FAILS
