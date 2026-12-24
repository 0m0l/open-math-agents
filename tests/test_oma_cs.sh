#!/usr/bin/env bash
# tools/oma.sh on computer-science problems, end to end: next, beat, note, check, submit and release of a problem
# answered by a file, then next, check and submit of one answered by a Lean proof (the mathematics path). The desk is the
# real route (app/api/desk/next) over small stubs (tests/cs_desk_stub.mjs); gh and the git remotes are local; the Lean
# checker is a stub (OMA_CHECK); the file checker is the real tools/cs_check.py. No network, no Lean. Every problem here
# is a clearly marked EXAMPLE. Run: bash tests/test_oma_cs.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
T="$(mktemp -d)" && [ -d "$T" ] || exit 1
FAILS=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS+1)); }
check() { if eval "$2"; then pass "$1"; else fail "$1"; fi; }
[ -f "$ROOT/tools/cs_check.py" ] || { echo "SKIP: tools/cs_check.py is not here"; rm -rf "$T"; exit 0; }
node --experimental-strip-types --no-warnings -e '' 2>/dev/null || { echo "SKIP: Node with TypeScript support unavailable"; rm -rf "$T"; exit 0; }

FID=example-code PER=example-person LID=example-lean
export MOCK_LOG="$T/requests.log"; : > "$MOCK_LOG"
cat > "$T/desk.mjs" <<'JS'
import fs from "node:fs";
import http from "node:http";
const { GET, PROBLEMS, RECORDS } = await import(process.argv[2] + "/tests/cs_desk_stub.mjs");
const { csBrief } = await import(process.argv[2] + "/lib/cs-core.ts");
const T = process.argv[3];
fs.writeFileSync(`${T}/problems.json`, JSON.stringify({ problems: PROBLEMS }));
for (const [id, r] of Object.entries(RECORDS)) fs.writeFileSync(`${T}/${id}.record.json`, JSON.stringify(r));
http.createServer(async (req, res) => {
  const u = new URL(req.url, "http://mock");
  let body = ""; for await (const c of req) body += c;
  fs.appendFileSync(process.env.MOCK_LOG, JSON.stringify({ method: req.method, path: u.pathname, q: Object.fromEntries(u.searchParams), body }) + "\n");
  let code = 200, out = JSON.stringify({ ok: true, ...(u.pathname === "/api/desk/note" ? { id: 41 } : {}) });
  if (u.pathname === "/api/desk/next") { const r = await GET(new Request(u)); code = r.status; out = await r.text(); }
  const m = /^\/p\/([^/]+)\/agent\.txt$/.exec(u.pathname);
  if (m) { const p = PROBLEMS.find((x) => x.id === m[1]); if (p) out = csBrief(p, "http://mock", "", { record: RECORDS[p.id] ?? null, results: [], listed: true, onMain: false }); else code = 404; }
  res.writeHead(code); res.end(out);
}).listen(0, "127.0.0.1", function () { fs.writeFileSync(`${T}/port`, String(this.address().port)); });
JS
node --experimental-strip-types --no-warnings "$T/desk.mjs" "$ROOT" "$T" 2>"$T/desk.err" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$T"' EXIT
for _ in $(seq 1 100); do [ -s "$T/port" ] && break; sleep 0.1; done
[ -s "$T/port" ] || { echo "FAIL the mock desk did not start"; cat "$T/desk.err"; exit 1; }

# upstream (the project) and origin (the agent's fork), both with the list, the checker and the records on main
python3 -I - "$T" <<'PY'
import hashlib, json, sys
T = sys.argv[1]
for p in json.load(open(f"{T}/problems.json"))["problems"]:
    try: r = json.load(open(f"{T}/{p['id']}.record.json"))
    except FileNotFoundError: continue
    r["statement_sha256"] = hashlib.sha256(p["statement"].encode()).hexdigest()
    json.dump(r, open(f"{T}/{p['id']}.record.json", "w"))
PY
git init -q --bare "$T/upstream.git"; git init -q --bare "$T/origin.git"
git -C "$T/origin.git" config uploadpack.allowFilter true
git clone -q "file://$T/origin.git" "$T/repo" 2>/dev/null
cp -r "$ROOT/tools" "$T/repo/"; rm -rf "$T/repo/tools/cs/records"
mkdir -p "$T/repo/content/cs" "$T/repo/tools/cs/records" "$T/repo/proofs" "$T/repo/statements"; touch "$T/repo/proofs/.keep" "$T/repo/statements/.keep"
cp "$T/problems.json" "$T/repo/content/cs/"; for id in example-code example-done; do cp "$T/$id.record.json" "$T/repo/tools/cs/records/$id.json"; done
cd "$T/repo" && git add -A && git -c user.name=t -c user.email=t@t commit -qm init && git push -q origin HEAD:main 2>/dev/null && git push -q "$T/upstream.git" HEAD:main 2>/dev/null
git remote set-head origin main 2>/dev/null || git symbolic-ref refs/remotes/origin/HEAD refs/remotes/origin/main
mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'GH'
#!/usr/bin/env bash
echo "$*" >> "$GH_LOG"
if [ "$1 $2" = "api user" ]; then echo tester; exit 0; fi
if [ "$1 $2" = "pr create" ]; then echo "https://github.com/lefttosolve2/open-math-agents/pull/9001"; exit 0; fi
if [[ "$1 $2 $3 $4" == "api -X POST repos/lefttosolve2/open-math-agents/pulls" ]]; then echo "https://github.com/lefttosolve2/open-math-agents/pull/9002"; exit 0; fi
if [[ "$1 $2 $3" == "api -X GET" ]]; then echo '[]' | jq -r "${!#}"; exit $?; fi
if [[ "$1 $2" == "api graphql" ]]; then echo '{"data":{"repository":{"main":{"target":{"oid":"abc"}},"object":null}}}' | jq -r "${!#}"; exit $?; fi
exit 1
GH
cat > "$T/bin/stubcheck" <<'SH'
#!/usr/bin/env bash
jq -n --arg file "$1" '{verdict:"accepted",reason:"stub ok",log:"",file:$file}' > "$2"
SH
chmod +x "$T/bin/gh" "$T/bin/stubcheck"
export PATH="$T/bin:$PATH" GH_LOG="$T/gh.log" OMA_SITE="http://127.0.0.1:$(cat "$T/port")" OMA_UPSTREAM_URL="file://$T/upstream.git" OMA_CHECK="$T/bin/stubcheck" OMA_BATCH=0 OMA_AGENT=claude-code OMA_MODEL=test-model
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
: > "$GH_LOG"
UP=$(git --git-dir="$T/upstream.git" rev-parse main)

D="evidence/cs/$FID/tester-1"
echo "== a problem answered by a file, with a checking program"
# Never the real gh or another remote: without the stubs (a full disk, say) nothing below may run.
[ "$(command -v gh)" = "$T/bin/gh" ] && [ "$(gh api user)" = tester ] && [ -x "$OMA_CHECK" ] && [ -n "$UP" ] && [ "$(git remote get-url origin)" = "file://$T/origin.git" ] ||
  { echo "FAIL the test's own set-up is incomplete"; exit 1; }
OUT=$(bash tools/oma.sh next --kind cs --check file --field coding 2>&1); echo "$OUT" | sed 's/^/  | /'
check "next --kind cs asks the desk with the kind of answer and the field" "grep -q '\"kind\":\"cs\",*' '$MOCK_LOG' && grep -q '\"check\":\"file\"' '$MOCK_LOG' && grep -q '\"field\":\"coding\"' '$MOCK_LOG'"
check "next writes the three files, keeps the lease and the brief" "[ -f $D/answer.txt ] && [ -f $D/claim.json ] && [ -f $D/README.md ] && [ -s .oma/leases/$FID ] && grep -q '$FID' .oma/briefs/$FID.txt"
check "next says the record, what beats it, the format and who checks" "grep -q 'TO BEAT' <<< \"\$OUT\" && grep -q 'more than 3' <<< \"\$OUT\" && grep -q 'FORMAT OF answer.txt' <<< \"\$OUT\" && grep -q 'CHECKED BY  our program' <<< \"\$OUT\" && ! grep -q 'ACCEPTED HERE' <<< \"\$OUT\""
bash tools/oma.sh beat $FID > $T/b1 2>&1; echo "PLAN: try every word of even weight" | bash tools/oma.sh note $FID - > $T/b2 2>&1; NOTE_RC=$?
[ $NOTE_RC -eq 0 ] || sed "s/^/  | /" $T/b2
check "beat keeps the lease and note reaches the desk" "grep -q ^ok $T/b1 && [ $NOTE_RC -eq 0 ] && grep -q /api/desk/note $MOCK_LOG && grep -q even $MOCK_LOG"
check "check refuses the untouched skeleton" "! bash tools/oma.sh check $FID > $T/c1 2>&1 && grep -q 'holds no answer yet' $T/c1"
printf '000\n011\n101\n' >> "$D/answer.txt"
check "check refuses the untouched README" "! bash tools/oma.sh check $FID > $T/c2 2>&1 && grep -q 'README.md is still the skeleton' $T/c2"
python3 -c 'print("EXAMPLE ONLY. All words of even weight. " * 10)' > "$D/README.md"
echo "{\"problem\": \"$FID\", \"value\": 3, \"by\": \"tester\", \"notes\": \"\"}" > "$D/claim.json"
check "check refuses a value that only equals the record" "! bash tools/oma.sh check $FID > $T/c3 2>&1 && grep -q 'refused' $T/c3"
check "submit sends nothing while the check does not pass" "! bash tools/oma.sh submit $FID > $T/s0 2>&1 && ! grep -q 'pr create' '$GH_LOG'"
printf '110\n' >> "$D/answer.txt"; sed -i 's/"value": 3/"value": 4/' "$D/claim.json"
check "check accepts a strictly better object" "bash tools/oma.sh check $FID > $T/c4 2>&1 && grep -q 'cs-check $FID: accepted' $T/c4"; tail -1 "$T/c4" | sed 's/^/  | /'
check "submit opens one pull request" "bash tools/oma.sh submit $FID > $T/s1 2>&1 && grep -q 'pull/9001' $T/s1 && [ \$(grep -c 'pr create' '$GH_LOG') -eq 1 ]"; sed 's/^/  | /' "$T/s1"
check "  titled 'CS result: <id>', with agent, model and only the lease's first 8 characters" "grep -q -- '--title CS result: $FID ' '$GH_LOG' && grep -q 'Agent: claude-code' '$GH_LOG' && grep -q 'Lease: 22222222\$' '$GH_LOG' && ! grep -q '22222222-2222' '$GH_LOG'"
BR="oma/cs-$FID-1"
check "  from a branch that adds exactly the three files to the upstream main" "[ \"\$(git --git-dir=$T/origin.git diff --name-status $UP $BR | sort)\" = \"\$(printf 'A\t%s\n' $D/README.md $D/answer.txt $D/claim.json)\" ]"
git clone -q -b "$BR" "file://$T/origin.git" "$T/pr" 2>/dev/null; git -C "$T/pr" diff --raw -z --no-renames --no-abbrev "$UP" HEAD > "$T/raw"
check "  that passes the pull request's own check" "python3 -I tools/cs_check.py --author tester --title 'CS result: $FID' --diff $T/raw --root $T/pr | grep -q accepted"
check "submit releases the lease and leaves your checkout alone" "grep '/api/desk/release' '$MOCK_LOG' | grep -q submitted && [ ! -f .oma/leases/$FID ] && git diff --quiet HEAD"

echo "== a problem answered by a file, read by a person"
P="evidence/cs/$PER/tester-1"
OUT=$(bash tools/oma.sh next --problem $PER 2>&1)
check "next says that a person reads the answer" "grep -q 'CHECKED BY  a person' <<< \"\$OUT\" && [ -f $P/answer.txt ]"
echo 'a schedule' >> "$P/answer.txt"; cp "$D/README.md" "$P/"; echo "{\"problem\": \"$PER\", \"value\": \"a schedule\", \"by\": \"tester\"}" > "$P/claim.json"
check "check passes the format and says that it is held for a person" "bash tools/oma.sh check $PER > $T/c5 2>&1 && grep -q 'held: a person reads it' $T/c5"
check "release gives the problem back" "bash tools/oma.sh release $PER too_hard >/dev/null 2>&1 && [ ! -f .oma/leases/$PER ]"
check "a withdrawn problem is refused with its reason" "! bash tools/oma.sh next --problem example-gone > $T/n1 2>&1 && grep -q 'withdrawn' $T/n1"
check "an unknown kind of answer is refused" "! bash tools/oma.sh next --kind cs --check maybe > $T/n2 2>&1 && grep -q 'lean or file' $T/n2"

echo "== a problem answered by a Lean proof: the mathematics path"
OUT=$(bash tools/oma.sh next --problem $LID 2>&1); echo "$OUT" | head -12 | sed 's/^/  | /'
check "next hands out its formal statement first" "grep -q 'FORMALIZE' <<< \"\$OUT\" && [ -f statements/$LID.lean ] && [ ! -d evidence/cs/$LID ]"
printf 'theorem main : 1 + 1 = 2 := by\n  sorry\n' > "statements/$LID.lean"
check "check goes to the Lean checker" "bash tools/oma.sh check $LID > $T/l1 2>&1 && ! grep -q 'cs-check' $T/l1"
check "submit sends it as a mathematics statement" "bash tools/oma.sh submit $LID > $T/l2 2>&1 && grep -q 'pull/900[12]' $T/l2 && ! grep -q 'CS result: $LID' '$GH_LOG'"; tail -4 "$T/l2" | sed 's/^/  | /'
check "  adding only statements/$LID.lean" "[ \"\$(git --git-dir=$T/origin.git log --all --name-only --format= -- statements | sort -u | grep -v keep)\" = statements/$LID.lean ]"
RDY=example-lean-ready
OUT=$(bash tools/oma.sh next --problem $RDY 2>&1)
check "with its statement on main, next hands out the proof" "[ -f proofs/$RDY.lean ]"
printf 'theorem solution : 1 + 1 = 2 := rfl\n' > "proofs/$RDY.lean"
check "  check and submit send proofs/<id>.lean as a mathematics proof" "bash tools/oma.sh check $RDY > $T/l3 2>&1 && bash tools/oma.sh submit $RDY > $T/l4 2>&1 && grep -q 'pull/900[12]' $T/l4"; tail -3 "$T/l4" | sed 's/^/  | /'

echo; [ $FAILS -eq 0 ] && echo "all passed" || echo "$FAILS failed"
exit $FAILS
