#!/usr/bin/env bash
# PB4, the [site] lane through the publisher (.github/publisher-lanes "use <expiry>" on main): tools/site_batch.sh
# against a local origin, a stub checker, a mock site (tests/mock_site.py) and a stub of the decision store's CLI and the
# publisher (tests/publisher_stub.py). The claim's accepted files offered as ONE row (no push of its own, no push gap);
# the publisher's ONE aggregated single-parent [site] commit carrying several claims' receipts reported landed and
# credited; a row returned whole planned again; a row not decided in time keeps its place, and the outbox reports its
# landing at the next run; the same path filed earlier in another lane lands first (the order handed to the publisher);
# a multi-claim [site] commit recognised as an earlier landing (and not from a claim that never held the receipt); the
# control off: the lane pushes itself as before, the store never asked. Run: bash tests/test_publisher_lanes_site.sh
set -uo pipefail
# (each case changes the stubbed search: the list shared between jobs, tools/batch_lib.sh shared_open_batches, is
# tested in tests/test_open_share.sh)
export BATCH_LIST_SHARE=0
unset CHECK_MEM_ALONE CHECK_MEM
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
export BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0   # the open-batch listing's pauses (tools/batch_lib.sh list_open_batches)
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done

mkdir -p "$fx/bin"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then jq -r "\${!#}" "$fx/search.json"; exit \$?; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH"
# remote_shim <dir>: git and gh on PATH there, each call that reaches a remote logged to $RC_LOG ("git fetch", "gh api"...)
# (git's own lazy fetches in a blob-less clone do NOT go through PATH: git runs its fetch from its exec path; PARTIAL=1
# setups count them at origin, $UP_LOG), then the real one run
remote_shim() {
  local d=$1 real_git real_gh
  real_git=$(command -v git); real_gh=$(command -v gh)
  mkdir -p "$d"
  cat > "$d/git" <<EOF
#!/usr/bin/env bash
a=("\$@"); i=0; sub=""
while (( i < \${#a[@]} )); do case \${a[i]} in -C|-c|--git-dir|--work-tree|--namespace) i=\$((i + 2)) ;; -*) i=\$((i + 1)) ;; *) sub=\${a[i]}; break ;; esac; done
case \$sub in fetch|ls-remote|push|pull|clone|fetch-pack|send-pack|archive) [[ -z \${RC_LOG:-} ]] || echo "git \$sub" >> "\$RC_LOG" ;; esac
exec "$real_git" "\$@"
EOF
  printf '#!/usr/bin/env bash\n[[ -z ${RC_LOG:-} ]] || echo "gh $1" >> "$RC_LOG"\nexec "%s" "$@"\n' "$real_gh" > "$d/gh"
  chmod +x "$d/git" "$d/gh"
}
# journal_deny <dir>: git there failing every call that would read the publisher's journal (as GitHub not answering)
journal_deny() {
  mkdir -p "$1"
  printf '#!/bin/sh\ncase "$*" in *ls-remote*|*merger-writer-receipts*) exit 1;; esac\nexec "%s" "$@"\n' "$(command -v git)" > "$1/git"
  chmod +x "$1/git"
}
# stub checker (as tests/test_batch_pr.sh): rejected if main has the file, if it says sorry, or a proof without statement
cat > "$fx/check.sh" <<'EOF'
#!/usr/bin/env bash
echo 'check times: wall=0.50 cpu=0.40 maxrss_mb=12 lint=0.10 total=0.45' >&2
c=$4; f=$(git -C "$WS" diff --name-only "$c^" "$c")
if git -C "$WS" cat-file -e "HEAD:$f" 2>/dev/null; then echo '{"verdict":"rejected","reason":"already on main"}'; exit 0; fi
if git -C "$WS" show "$c:$f" | grep -q sorry; then echo '{"verdict":"rejected","reason":"uses sorry"}'; exit 0; fi
id=$(basename "$f" .lean); pre=""
case "$f" in proofs/*) pre=statements/$id.lean ;; esac
if [[ -n $pre ]] && ! git -C "$WS" cat-file -e "$c:$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
echo '{"verdict":"accepted","reason":""}'
EOF
chmod +x "$fx/check.sh"; export CHECK="$fx/check.sh"

# The blob-less partial clone of production: origin serving filters, and every upload-pack it runs logged ($UP_LOG)
partial_origin() { git --git-dir="$1" config uploadpack.allowFilter true; git --git-dir="$1" config uploadpack.allowAnySHA1InWant true; }
printf '#!/usr/bin/env bash\n[[ -z ${UP_LOG:-} ]] || echo upload-pack >> "$UP_LOG"\nexec git-upload-pack "$@"\n' > "$fx/upload-pack"; chmod +x "$fx/upload-pack"
# workflow_sparse: the sparse set batch-pr.yml's site jobs give their clone ("Main with history, for the landing")
workflow_sparse() {
  sed -nE 's/^ *git -C "\$RUNNER_TEMP\/split\/ws" sparse-checkout set (.*)$/\1/p' "$here/.github/workflows/batch-pr.yml" | tail -1
}
setup() {   # main: statements/old.lean and statements/s2.lean, long on main; the mock site emptied
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws" "$fx/bc"* "$MOCK_SITE"/* "$fx/groups"
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"
  echo "old" > "$fx/seed/statements/old.lean"; echo "s2" > "$fx/seed/statements/s2.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  # (PARTIAL=1: a real blob-less partial clone, as the site jobs' "Main with history" steps make it, sparse set and all
  # (origin serves filters: without uploadpack.allowFilter git ignores --filter and clones everything), and every
  # upload-pack origin runs for it, lazy fetches included, logged to $UP_LOG)
  [[ -z ${PARTIAL:-} ]] || partial_origin "$fx/origin.git"
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  if [[ -n ${PARTIAL:-} ]]; then
    git -C "$fx/ws" rev-list --objects --missing=print --all | grep -c '^?' > "$fx/missing-at-clone" || :
    # shellcheck disable=SC2046
    git -C "$fx/ws" sparse-checkout set $(workflow_sparse)
    git -C "$fx/ws" config remote.origin.uploadpack "$fx/upload-pack"
  fi
  git -C "$fx/ws" checkout -q main
  mkdir -p "$fx/repo/tools"; cp "$here/tools/site_batch.sh" "$here/tools/batch_lib.sh" "$here/tools/writer_admission.py" "$fx/repo/tools/"
  echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$fx/search.json"
  echo true > "$MOCK_SITE/live"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
}
ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.000Z; }
eh() { printf 'receipt %s %s %s %s' "$@" | sha256sum | cut -d' ' -f1; }   # <seq> <handle> <path> <content>: a receipt's entry hash
claim() {   # "<seq>[/<submission>] <path> <handle> <content>" lines on stdin -> claim.json (received an hour ago; each
  local seq p h c out="" b s sub lines=()   # receipt its own submission "s<seq>" unless one is named; its group: every
  mapfile -t lines   # receipt of that submission named in any claim since setup; $PAST: the claims that held each
                     # receipt before, as the site lists them)
  for l in "${lines[@]}"; do read -r seq _ <<< "$l"; sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; echo "$sub ${seq%%/*}" >> "$fx/groups"; done
  for l in "${lines[@]}"; do
    read -r seq p h c <<< "$l"
    sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; seq=${seq%%/*}
    b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg s "$s" --arg at "${AT:-$(ago 3600)}" \
      --arg sub "$sub" --argjson g "$(awk -v s="$sub" '$1 == s { print $2 }' "$fx/groups" | sort -nu | jq -sc '.')" --arg e "$(eh "$seq" "$h" "$p" "$c")" --arg past "${PAST:-}" \
      '{seq: $q, path: $p, gitBlob: $b, sha256: $s, content: $c, handle: $h, receivedAt: $at, submission: $sub, group: $g, agent: "test-agent", model: "test-model", entryHash: $e, claims: ($past | split(" ") | map(select(length > 0)))}')
    out+=$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
# (exit 6: no file of the claim reached a check, the loop claims again at once; a run as good as exit 0 here, kept in RC)
run() { RC=0; WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; return $(( RC == 6 ? 0 : RC )); }
bot() {   # git as the batch job's landing identity (author and committer)
  GIT_AUTHOR_NAME="github-actions[bot]" GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" \
  GIT_COMMITTER_NAME="github-actions[bot]" GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" git "$@"
}
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }
export PUB="$fx/pub" PUB_ORIGIN="$fx/origin.git" PUBLISHER_CLI="python3 -I $here/tests/publisher_stub.py" LANE_WAIT_SLICE=1
export SITE_OUTBOX="$fx/outbox.tsv"
export SITE_LANE_WAIT=${SITE_LANE_WAIT:-30}   # (a wait the stub never answers ends in 30 s, not 20 minutes)
lanes() {  # <mode line>: .github/publisher-lanes on origin's main (a commit of its own), and the stub's state emptied
  local d; d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/.github"
  printf '%s\n' "$1" > "$d/c/.github/publisher-lanes"; git -C "$d/c" add -A && git -C "$d/c" commit -qm lanes && git -C "$d/c" push -q origin main
  rm -rf "$d" "$PUB" "$SITE_OUTBOX" "$SITE_OUTBOX.lock"; mkdir -p "$PUB"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
}
ON="use 4102444800"
offers() { jq -c "$1" "$PUB/offers.log"; }
epoch() { date -u -d "$1" +%s; }
# (a push gap that would hold any push of the lane's own for 15 minutes: never waited for through the publisher)
export BATCH_PUSH_GAP=900 BATCH_PUSH_STAMP="$fx/stamp"

# L1. One claim, one row; the publisher lands it in ONE commit with another claim's receipts ("(claims c777 <claim>)").
setup; lanes "$ON"; date +%s > "$fx/stamp"
# (a proof admission rule file on main, tools/lint.py: the offer names its blob)
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/tools"; echo '# rules' > "$d/c/tools/lint.py"
git -C "$d/c" add -A && git -C "$d/c" commit -qm rules && git -C "$d/c" push -q origin main; rm -rf "$d"
main0=$(git --git-dir="$fx/origin.git" rev-parse main)
claim <<'EOT'
1 statements/n1.lean alice n1-statement
3 proofs/s2.lean bob proof-of-s2
4 proofs/orphan.lean carol orphan
EOT
echo "aggregate c777" > "$PUB/answers"
run || fail "L1: $(tail -5 "$fx/err")"
[[ $(wc -l < "$PUB/offers.log") == 1 ]] || fail "L1: one offer: $(cat "$PUB/offers.log")"
CL=$(offers '.key' | tr -d '"')
[[ $CL =~ ^c[0-9]+$ ]] || fail "L1: ref_key is the claim: $CL"
offers 'select(.lane == "site" and .parents == [] and (.head | test("^[0-9a-f]{40}$")) and .checked_base == "'"$main0"'"
  and ([.files[].path] | sort) == ["proofs/s2.lean", "statements/n1.lean"] and ([.receipts[].seq] | sort) == [1, 3]
  and (.files | all(.mode == "new" and .checker == "stock")) and (.receipts[] | select(.seq == 1) | .entry) == "'"$(eh 1 alice statements/n1.lean n1-statement)"'"
  and (.receipts | all(.claim == .claim)) and (.message | test("^\\[site\\] 2 files \\(claim c[0-9]+\\)")))' | grep -q . ||
  fail "L1: the request: $(cat "$PUB/offers.log")"
# (each file's checker, files[].checker: stock here, leanfast for a file the checking server's accept lands, as its
# "Land-audit:" line says; the publisher sends back a row with none, and holds any not stock under the land audit's stop)
# the proof admission rules the plan checked the files under (main's at the offer: tools/lint.py, tools/large_proofs.txt,
# "" when absent), so the publisher can send the row back when they change before it lands
rules=$(jq -nc --arg l "$(git --git-dir="$fx/origin.git" rev-parse -q --verify "$main0:tools/lint.py" || :)" \
  --arg p "$(git --git-dir="$fx/origin.git" rev-parse -q --verify "$main0:tools/large_proofs.txt" || :)" \
  '{"tools/lint.py": $l, "tools/large_proofs.txt": $p}')
[[ $(offers '.rules') == "$rules" && $(offers '.rules["tools/lint.py"]') =~ ^\"[0-9a-f]{40}\"$ ]] ||
  fail "L1: the rules: $(offers '.rules') (expected $rules)"
# filed at the earliest receipt's time (the claim's receivedAt, an hour ago)
at=$(offers '.at' | tr -d '"'); (( $(epoch "$at") >= $(date +%s) - 3700 && $(epoch "$at") <= $(date +%s) - 3500 )) || fail "L1: filing time $at"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(awk '{ print $3 }' "$PUB/published.log") == "$tip" ]] || fail "L1: main is not the publisher's commit"
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%P "$tip") == "$main0" ]] || fail "L1: not one single-parent commit on main"
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%s "$tip") == "[site] 2 files (claims c777 $CL)" ]] || fail "L1: subject $(git --git-dir="$fx/origin.git" log -1 --format=%s "$tip")"
[[ $(reported 1) == "landed $tip" && $(reported 3) == "landed $tip" && $(reported 4) == "rejected no statement" ]] || fail "L1: reports: $(cat "$MOCK_SITE/reports.log")"
jq -e "select(.receipt == 1 and .mergeSha == \"$tip\")" "$MOCK_SITE/verdicts.log" > /dev/null || fail "L1: credit on the publisher's commit: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
! grep -q 'push gap' "$fx/err" || fail "L1: a push gap waited for"
# (the lane reported and credited its files itself: the store's credit of exactly those files is settled, by the commit)
[[ $(sort "$PUB/settles.log" 2>/dev/null | tr '\n' ' ') == "site $tip proofs/s2.lean site $tip statements/n1.lean " ]] ||
  fail "L1: settle: $(cat "$PUB/settles.log" 2>/dev/null)"
[[ $(awk -F'\t' '$2 == "reported" { print $5 }' "$SITE_OUTBOX" | sort -n | tr '\n' ' ') == "1 3 " ]] || fail "L1: the outbox: $(cat "$SITE_OUTBOX")"
[[ $(awk -F'\t' '$2 == "settled" { print $5 }' "$SITE_OUTBOX" | sort -n | tr '\n' ' ') == "1 3 " ]] || fail "L1: the outbox (settled): $(cat "$SITE_OUTBOX")"
# the files staged for the publisher on a tag of their own (their bytes are only in this clone), deleted once decided
st=$(offers '.objects_ref' | tr -d '"')
[[ $st =~ ^refs/tags/oma-lane/site/$CL/[0-9a-f]{12}$ ]] || fail "L1: objects_ref $st"
[[ -z $(git --git-dir="$fx/origin.git" for-each-ref refs/tags/oma-lane/) ]] || fail "L1: the staging tag left: $(git --git-dir="$fx/origin.git" for-each-ref refs/tags/oma-lane/)"

# L1b. The staging push refused (GitHub refuses a token's push it may not make): the refusal is in the log, nothing is
# offered, the files keep their place.
setup; lanes "$ON"
echo "1 statements/n1.lean alice n1-statement" | claim
printf '#!/bin/sh\nwhile read -r o n r; do case $r in refs/tags/oma-lane/*) echo "refusing to allow a GitHub App to create or update workflow" >&2; exit 1;; esac; done\n' > "$fx/origin.git/hooks/pre-receive"
chmod +x "$fx/origin.git/hooks/pre-receive"
run || fail "L1b: $(tail -5 "$fx/err")"
grep -q 'the staging push was refused: .*refusing to allow a GitHub App' "$fx/err" || fail "L1b: the refusal not logged: $(grep -i stag "$fx/err")"
[[ ! -e $PUB/offers.log && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "L1b: offered or landed"
rm -f "$fx/origin.git/hooks/pre-receive"

# L1c. The publisher's commit holds another version of one file: only the file that landed is merged in the outbox (a
# replay reports exactly that one); the other is closed there and keeps its place.
# rcpt <seq> <path> <handle> <content>: the Receipt: line a landing of that receipt carries
rcpt() { printf 'Receipt: %s %s %s %s' "$1" "$2" "$3" "$(eh "$1" "$3" "$2" "$4")"; }
setup; lanes "$ON"
claim <<'EOT'
1 statements/n1.lean alice n1-statement
3 proofs/s2.lean bob proof-of-s2
EOT
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/proofs"
printf '%s' "someone else" > "$d/c/statements/n1.lean"; printf '%s' proof-of-s2 > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "[site] 2 files (claim c1)" -m "$(rcpt 1 statements/n1.lean alice n1-statement)
$(rcpt 3 proofs/s2.lean bob proof-of-s2)" && git -C "$d/c" push -q origin HEAD:refs/heads/elsewhere
other=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
git -C "$fx/ws" fetch -q origin refs/heads/elsewhere   # (the commit readable here; main itself unchanged for the checks)
echo "merged 1=$other 3=$other" > "$PUB/answers"
run || fail "L1c: $(tail -5 "$fx/err")"
grep -q "statements/n1.lean (receipt 1): the publisher's commit $other is not its landing" "$fx/err" || fail "L1c: not logged"
[[ $(awk -F'\t' '$2 == "merged" || $2 == "reported" { print $5 }' "$SITE_OUTBOX" | sort -u | tr '\n' ' ') == "3 " ]] || fail "L1c: the outbox: $(cat "$SITE_OUTBOX")"
[[ $(awk -F'\t' '$5 == 1 { s = $2 } END { print s }' "$SITE_OUTBOX") != merged ]] || fail "L1c: receipt 1 left merged: $(cat "$SITE_OUTBOX")"
[[ $(reported 1) != "landed $other" ]] || fail "L1c: receipt 1 reported landed"

# L1d. The publisher's commit (readable here) does not hold one of the row's files at all (the stored row it landed was
# an earlier offer without it, the offer answered conflict): that file is not taken as landed, reported or credited.
setup; lanes "$ON"
claim <<'EOT'
1 statements/n1.lean alice n1-statement
3 proofs/s2.lean bob proof-of-s2
EOT
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/proofs"; printf '%s' proof-of-s2 > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "[site] 1 files (claim c1)" -m "$(rcpt 3 proofs/s2.lean bob proof-of-s2)" && git -C "$d/c" push -q origin HEAD:refs/heads/elsewhere
other=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
git -C "$fx/ws" fetch -q origin refs/heads/elsewhere
echo conflict > "$PUB/offer_answer"; echo "merged 3=$other" > "$PUB/answers"
run || fail "L1d: $(tail -5 "$fx/err")"
grep -q "statements/n1.lean (receipt 1): returned by the publisher (not in the row the publisher decided)" "$fx/err" || fail "L1d: not logged: $(grep receipt "$fx/err" | tail -3)"
[[ $(reported 1) != "landed $other" && $(reported 3) == "landed $other" ]] || fail "L1d: reports: $(cat "$MOCK_SITE/reports.log")"
[[ $(cat "$PUB/settles.log" 2>/dev/null) == "site $other proofs/s2.lean" ]] || fail "L1d: settled: $(cat "$PUB/settles.log" 2>/dev/null)"

# L1f (round 11). The store keeps each receipt file as a row of its own, so a set's files may land in different turns:
# "merged 1=<c1> 3=<c2>" (round 12: each receipt's own commit). Each file is recorded landed in the commit that put it
# there (reported, credited and settled by that commit).
setup; lanes "$ON"
claim <<'EOT'
1 statements/n1.lean alice n1-statement
3 proofs/s2.lean bob proof-of-s2
EOT
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/proofs"
printf '%s' n1-statement > "$d/c/statements/n1.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "[site] 1 files (claim c1)" -m "$(rcpt 1 statements/n1.lean alice n1-statement)"; first=$(git -C "$d/c" rev-parse HEAD)
printf '%s' proof-of-s2 > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "[site] 1 files (claim c1)" -m "$(rcpt 3 proofs/s2.lean bob proof-of-s2)"; second=$(git -C "$d/c" rev-parse HEAD)
git -C "$d/c" push -q origin HEAD:refs/heads/elsewhere; rm -rf "$d"
git -C "$fx/ws" fetch -q origin refs/heads/elsewhere
echo "merged 1=$first 3=$second" > "$PUB/answers"
run || fail "L1f: $(tail -5 "$fx/err")"
[[ $(reported 1) == "landed $first" && $(reported 3) == "landed $second" ]] || fail "L1f: reports: $(cat "$MOCK_SITE/reports.log")"
[[ $(sort "$PUB/settles.log" 2>/dev/null | tr '\n' ' ') == "$(printf 'site %s statements/n1.lean\nsite %s proofs/s2.lean\n' "$first" "$second" | sort | tr '\n' ' ')" ]] ||
  fail "L1f: settled: $(cat "$PUB/settles.log" 2>/dev/null)"
[[ $(awk -F'\t' '$2 == "merged" { print $5, $8 }' "$SITE_OUTBOX" | sort | tr '\n' ' ') == "1 $first 3 $second " ]] || fail "L1f: the outbox: $(cat "$SITE_OUTBOX")"

# L1g (round 12, Codex P2). A claim {x, y}; an earlier pull request landed the very same y (identical bytes) after the
# claim's checks, so the publisher returned y (path-on-main) and landed x alone in C, whose tree holds that y all the
# same (from its parent). a19d591 answered "merged C" for the set and took y as landed (C holds its blob at its path):
# reported landed to the site and credited (first-solve theft). Now the answer is per receipt, and y is not landed.
# The same when the store's answer were to name C for y too: C has no Receipt: line for y and did not change it.
for answer in "merged 1=@ 2=returned:path-on-main" "merged 1=@ 2=@"; do
  setup; lanes "$ON"
  printf '%s\n' "1 statements/x1.lean alice x-statement" "2 statements/y1.lean alice y-statement" | claim
  d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"
  printf '%s' y-statement > "$d/c/statements/y1.lean"
  git -C "$d/c" add -A && git -C "$d/c" commit -qm "y (#7)"
  printf '%s' x-statement > "$d/c/statements/x1.lean"
  git -C "$d/c" add -A && bot -C "$d/c" commit -qm "[site] 1 files (claim c1)" -m "$(rcpt 1 statements/x1.lean alice x-statement)"
  c=$(git -C "$d/c" rev-parse HEAD); git -C "$d/c" push -q origin HEAD:refs/heads/elsewhere; rm -rf "$d"
  git -C "$fx/ws" fetch -q origin refs/heads/elsewhere
  answer=${answer//@/$c}
  echo "$answer" > "$PUB/answers"
  run || fail "L1g ($answer): $(tail -5 "$fx/err")"
  [[ $(reported 1) == "landed $c" && $(reported 2) != "landed $c" ]] || fail "L1g ($answer): reports: $(cat "$MOCK_SITE/reports.log")"
  ! jq -e 'select(.receipt == 2 and .mergeSha != null)' "$MOCK_SITE/verdicts.log" > /dev/null 2>&1 || fail "L1g ($answer): receipt 2 credited: $(cat "$MOCK_SITE/verdicts.log")"
  [[ $(cat "$PUB/settles.log" 2>/dev/null) == "site $c statements/x1.lean" ]] || fail "L1g ($answer): settled: $(cat "$PUB/settles.log" 2>/dev/null)"
  [[ $(awk -F'\t' '$2 == "merged" || $2 == "reported" || $2 == "settled" { print $5 }' "$SITE_OUTBOX" | sort -u | tr '\n' ' ') == "1 " ]] ||
    fail "L1g ($answer): the outbox: $(cat "$SITE_OUTBOX")"
done

# L1h (round 12, Neon P1 1). Bob's receipt 2 (claim c2) on P and Alice's receipt 1 on a land in ONE aggregated commit C1;
# Alice's receipt 3 is the same file P with the same bytes, and was returned; C1^ lacks P. a19d591 answered Alice's set
# "merged C1", her lane took receipt 3 as landed (C1 holds that blob at P), credited it to Alice, and settled and
# finalized BOB's store credit by (site, C1, P) before Bob's lane credited it. Now: per-receipt answer, and C1's
# Receipt: line for P is Bob's receipt 2, not Alice's 3 (even if the store named C1 for 3), so nothing of P is hers.
for answer in "merged 1=@ 3=returned:path-on-main" "merged 1=@ 3=@"; do
  setup; lanes "$ON"
  printf '%s\n' "1 statements/a1.lean alice a-statement" "3 statements/p1.lean alice p-statement" | claim
  d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"
  printf '%s' a-statement > "$d/c/statements/a1.lean"; printf '%s' p-statement > "$d/c/statements/p1.lean"
  git -C "$d/c" add -A && bot -C "$d/c" commit -qm "[site] 2 files (claims c2 c1)" -m "$(rcpt 2 statements/p1.lean bob p-statement)" \
    -m "$(rcpt 1 statements/a1.lean alice a-statement)"
  c=$(git -C "$d/c" rev-parse HEAD); git -C "$d/c" push -q origin HEAD:refs/heads/elsewhere; rm -rf "$d"
  git -C "$fx/ws" fetch -q origin refs/heads/elsewhere
  answer=${answer//@/$c}
  echo "$answer" > "$PUB/answers"
  run || fail "L1h ($answer): $(tail -5 "$fx/err")"
  [[ $(reported 1) == "landed $c" && $(reported 3) != "landed $c" ]] || fail "L1h ($answer): reports: $(cat "$MOCK_SITE/reports.log")"
  ! jq -e 'select(.receipt == 3 and .mergeSha != null)' "$MOCK_SITE/verdicts.log" > /dev/null 2>&1 || fail "L1h ($answer): receipt 3 credited: $(cat "$MOCK_SITE/verdicts.log")"
  ! grep -q "statements/p1.lean" "$PUB/settles.log" "$PUB/finals.log" 2>/dev/null ||
    fail "L1h ($answer): Bob's credit settled or finalized by Alice's lane: $(cat "$PUB/settles.log" "$PUB/finals.log" 2>/dev/null)"
  [[ $(cat "$PUB/settles.log" 2>/dev/null) == "site $c statements/a1.lean" ]] || fail "L1h ($answer): settled: $(cat "$PUB/settles.log" 2>/dev/null)"
done

# L1i (round 12, Neon P1 2). A one-commit answer whose commit did not bring the file: an earlier commit E did (the same
# bytes), and C, on E, lands only the other receipt, even with a Receipt: line naming both. a19d591 checked the parent
# only for answers of several commits. Now a receipt is landed only in a commit that changed its file.
setup; lanes "$ON"
claim <<'EOT'
1 statements/a1.lean alice a-statement
3 statements/p1.lean alice p-statement
EOT
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"
printf '%s' p-statement > "$d/c/statements/p1.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "p (#8)"
printf '%s' a-statement > "$d/c/statements/a1.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "[site] 2 files (claim c1)" -m "$(rcpt 1 statements/a1.lean alice a-statement)
$(rcpt 3 statements/p1.lean alice p-statement)"
c=$(git -C "$d/c" rev-parse HEAD); git -C "$d/c" push -q origin HEAD:refs/heads/elsewhere; rm -rf "$d"
git -C "$fx/ws" fetch -q origin refs/heads/elsewhere
echo "merged 1=$c 3=$c" > "$PUB/answers"
run || fail "L1i: $(tail -5 "$fx/err")"
[[ $(reported 1) == "landed $c" && $(reported 3) != "landed $c" ]] || fail "L1i: reports: $(cat "$MOCK_SITE/reports.log")"
grep -q "statements/p1.lean (receipt 3): the publisher's commit $c is not its landing" "$fx/err" || fail "L1i: not logged"
[[ $(cat "$PUB/settles.log" 2>/dev/null) == "site $c statements/a1.lean" ]] || fail "L1i: settled: $(cat "$PUB/settles.log" 2>/dev/null)"

# L1e. The store cannot be reached when the run settles its credited files: they stay "credited" in the outbox, and the
# next run's replay settles exactly those files (by the commit they landed in), then nothing more.
setup; lanes "$ON"
claim <<'EOT'
1 statements/n1.lean alice n1-statement
3 proofs/s2.lean bob proof-of-s2
EOT
echo publish > "$PUB/answers"; touch "$PUB/settle_fail"
run || fail "L1e: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ ! -s $PUB/settles.log ]] || fail "L1e: settled while the store failed: $(cat "$PUB/settles.log")"
[[ $(awk -F'\t' '$2 == "credited" { print $5 }' "$SITE_OUTBOX" | sort -n | tr '\n' ' ') == "1 3 " ]] || fail "L1e: the outbox: $(cat "$SITE_OUTBOX")"
rm -f "$PUB/settle_fail"; echo '[]' > "$MOCK_SITE/claim.json"
run || fail "L1e replay: $(tail -5 "$fx/err")"
[[ $(sort "$PUB/settles.log" 2>/dev/null | tr '\n' ' ') == "site $tip proofs/s2.lean site $tip statements/n1.lean " ]] || fail "L1e replay: settled: $(cat "$PUB/settles.log" 2>/dev/null)"
[[ ! -s $SITE_OUTBOX ]] || fail "L1e replay: the outbox still open: $(cat "$SITE_OUTBOX")"
: > "$PUB/settles.log"; run || fail "L1e replay 2"
[[ ! -s $PUB/settles.log ]] || fail "L1e: settled twice: $(cat "$PUB/settles.log")"

# L2. Returned whole (a member failed at the publisher), planned again and offered again: the same receipt set is the
# same key, so the second offer is the same row
setup; lanes "$ON"
claim <<'EOT'
1 statements/n1.lean alice n1-statement
3 proofs/s2.lean bob proof-of-s2
EOT
printf '%s\n' "returned inputs: a member failed" publish > "$PUB/answers"
run || fail "L2: $(tail -5 "$fx/err")"
[[ $(wc -l < "$PUB/offers.log") == 2 && $(offers '.head' | sort -u | wc -l) == 1 ]] || fail "L2: offered twice, the same key: $(cat "$PUB/offers.log")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(reported 1) == "landed $tip" && $(reported 3) == "landed $tip" ]] || fail "L2: reports: $(cat "$MOCK_SITE/reports.log")"
grep -q 'the publisher returned the row whole (inputs: a member failed)' "$fx/err" || fail "L2: not logged"

# L3. Not decided in time: the files keep their place (nothing landed, nothing pushed by the lane), the outbox holds the
# offer; the row lands later, and the next run here reports it from the outbox (once), then nothing more
setup; lanes "$ON"
echo "1 statements/n1.lean alice n1-statement" | claim
SITE_LANE_WAIT=2 run || fail "L3: $(tail -5 "$fx/err")"
CL=$(offers '.key' | tr -d '"')
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "L3: main moved"
[[ $(reported 1) == "defer not landed by the publisher in this run (offered, not decided within the wait (its row stays in the store)): tried again" ]] || fail "L3: $(reported 1)"
[[ $(awk -F'\t' '{ print $2, $3, $5 }' "$SITE_OUTBOX") == "offered $CL 1" ]] || fail "L3: the outbox: $(cat "$SITE_OUTBOX")"
[[ -n $(git --git-dir="$fx/origin.git" for-each-ref "refs/tags/oma-lane/site/$CL/") ]] || fail "L3: the staging tag of an undecided row is kept"
# (the staged commit holds the row's files only, with no parent: never main's tree, so never a .github/workflows change;
# each file carries its own receipt's filing time)
sref=$(git --git-dir="$fx/origin.git" for-each-ref --format='%(refname)' "refs/tags/oma-lane/site/$CL/")
[[ -z $(git --git-dir="$fx/origin.git" log -1 --format=%P "$sref") && $(git --git-dir="$fx/origin.git" ls-tree -r --name-only "$sref") == statements/n1.lean ]] ||
  fail "L3: the staging commit: $(git --git-dir="$fx/origin.git" ls-tree -r --name-only "$sref" | head -5)"
[[ $(offers '[.files[].filing_at] == [.at]') == true ]] || fail "L3: per-file filing times: $(cat "$PUB/offers.log")"
echo publish > "$PUB/answers"; : > "$MOCK_SITE/reports.log"
run || fail "L3 replay: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(jq -c 'select(.seq == 1) | [.claim, .outcome, .sha]' "$MOCK_SITE/reports.log") == "[\"$CL\",\"landed\",\"$tip\"]" ]] || fail "L3 replay: $(cat "$MOCK_SITE/reports.log")"
[[ ! -s $SITE_OUTBOX ]] || fail "L3 replay: the outbox not settled: $(cat "$SITE_OUTBOX")"
: > "$MOCK_SITE/reports.log"; run || fail "L3 replay 2"
[[ ! -s $MOCK_SITE/reports.log ]] || fail "L3: replayed twice: $(cat "$MOCK_SITE/reports.log")"

# L4. The same path across lanes: a [batch] row filed BEFORE the receipt lands first (the publisher's order by filing
# time), the site's row is returned whole and its file goes back to be checked again; filed AFTER it, the receipt lands
# and the batch row is the one returned.
for order in batch-first site-first; do
  setup; lanes "$ON"
  if [[ $order == batch-first ]]; then bat=$(date -u -d "@$(( $(date +%s) - 7200 ))" +%Y-%m-%dT%H:%M:%SZ); else bat=$(date -u -d "@$(( $(date +%s) - 60 ))" +%Y-%m-%dT%H:%M:%SZ); fi
  jq -n --arg at "$bat" '[{lane: "batch", key: "9", head: "x", at: $at, parents: [], files: [{path: "proofs/s2.lean", content: "batch-proof-of-s2"}], message: "[batch] 1 files from @zed (#9)\n\nproofs/s2.lean\n"}]' > "$PUB/others.json"
  echo "3 proofs/s2.lean bob proof-of-s2" | claim
  echo order > "$PUB/answers"
  run || fail "L4 $order: $(tail -5 "$fx/err")"
  sat=$(epoch "$(offers '.at' | tr -d '"')")   # (the receipt's filing time goes to the publisher, which orders by it)
  if [[ $order == batch-first ]]; then (( sat > $(epoch "$bat") )) || fail "L4 $order: filing times"; else (( sat < $(epoch "$bat") )) || fail "L4 $order: filing times"; fi
  tip=$(git --git-dir="$fx/origin.git" rev-parse main)
  if [[ $order == batch-first ]]; then
    [[ $(git --git-dir="$fx/origin.git" log -1 --format=%s "$tip") == "[batch] 1 files from @zed (#9)" ]] || fail "L4 $order: the batch did not land first"
    [[ $(reported 3) == "defer proofs/s2.lean changed on main while this file was checked: checked again" ]] || fail "L4 $order: $(reported 3)"
    [[ $(wc -l < "$PUB/offers.log") == 1 ]] || fail "L4 $order: offered again after the path landed: $(cat "$PUB/offers.log")"
  else
    [[ $(reported 3) == "landed $tip" && $(jq -r '.[0].done' "$PUB/others.json") == returned ]] || fail "L4 $order: $(reported 3) / $(cat "$PUB/others.json")"
  fi
done

# L5. A [site] commit from the publisher naming several claims is recognised as an earlier landing of a receipt any of
# those claims held (its report lost), and only then.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "r7" > "$d/c/statements/r7.lean"; printf '%s' "r8" > "$d/c/statements/r8.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "$(printf '[site] 2 files (claims c1 c2)\n\nReceipt: 7 statements/r7.lean alice\nReceipt: 8 statements/r8.lean bob')" && git -C "$d/c" push -q origin main
earlier=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
PAST="c2" claim <<'EOT'
7 statements/r7.lean alice r7
8 statements/r8.lean bob r8
EOT
run || fail "L5: $(tail -5 "$fx/err")"
[[ $(reported 7) == "landed $earlier" && $(reported 8) == "landed $earlier" ]] || fail "L5: $(reported 7) / $(reported 8)"
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "r7" > "$d/c/statements/r7.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claims c1 c2)\n\nReceipt: 7 statements/r7.lean alice')" && git -C "$d/c" push -q origin main; rm -rf "$d"
echo "7 statements/r7.lean alice r7" | PAST="c5 c6" claim
run || fail "L5 other claims: $(tail -5 "$fx/err")"
[[ $(reported 7) == "rejected already on main" ]] || fail "L5: a multi-claim landing from claims that never held the receipt was believed: $(reported 7)"

# L7. A landing that started while the lanes were off: its push is refused (GitHub failing) and the lanes go on
# meanwhile. The next try reads the switch again and offers the files to the publisher; the lane never pushes after the
# switch.
# (two files: a push refused with one file alone is kept for the next run, while a refused group splits and its halves
# are tried again in this run)
setup; lanes "off 4102444800"; rm -f "$fx/stamp"
printf '%s\n' "1 statements/n1.lean alice n1-statement" "3 proofs/s2.lean bob proof-of-s2" | claim
printf '%s\n' publish publish > "$PUB/answers"
touch "$fx/refuse-once"
# (the hook switches the lanes on itself, a push of its own from a clean environment, before it refuses: the switch is
# on main before the lane's next try, whatever the timing)
cat > "$fx/flip.sh" <<EOT
d=\$(mktemp -d); git clone -q "file://$fx/origin.git" "\$d/c"; printf '%s\\n' "$ON" > "\$d/c/.github/publisher-lanes"
git -C "\$d/c" -c user.name=t -c user.email=t@t commit -qam "lanes on" && git -C "\$d/c" push -q origin main; rm -rf "\$d"
EOT
printf '#!/bin/sh\nwhile read -r o n r; do\n  if [ "$r" = refs/heads/main ] && [ -e "%s/refuse-once" ]; then rm -f "%s/refuse-once"; env -i PATH="$PATH" HOME="$HOME" bash "%s/flip.sh" >&2; echo "simulated outage" >&2; exit 1; fi\ndone\n' "$fx" "$fx" "$fx" > "$fx/origin.git/hooks/pre-receive"
chmod +x "$fx/origin.git/hooks/pre-receive"
BATCH_PUSH_GAP=0 run || fail "L7: $(tail -5 "$fx/err")"
rm -f "$fx/origin.git/hooks/pre-receive"
[[ ! -e $fx/refuse-once ]] || fail "L7: no push was tried while the lanes were off: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
# (round 4: the refused group stays split through the publisher too, one offer a half, as its pushes would be)
[[ $(wc -l < "$PUB/offers.log" 2>/dev/null) == 2 && $(awk '{ print $3 }' "$PUB/published.log" 2>/dev/null | tail -1) == "$tip" ]] ||
  fail "L7: not offered to the publisher after the switch: $(grep -E 'publisher|push' "$fx/err" | tail -3)"
[[ $(reported 1) == landed* && $(reported 3) == landed* ]] ||
  fail "L7: $(reported 1) / $(reported 3)"
[[ $(git --git-dir="$fx/origin.git" log --format=%s "$main0..$tip" | grep -c '^\[site\]') == 2 ]] || fail "L7: not the publisher's two commits"

# L8 (round 3). Returned for ONE file ("returned <reason> <path>"): that file keeps its place, the rest is offered again
# at once without it, and lands (7107831 offered the same row again until its tries ran out: one file starved the rest).
setup; lanes "$ON"
claim <<'EOT'
1 statements/n1.lean alice n1-statement
3 proofs/s2.lean bob proof-of-s2
EOT
printf '%s\n' "returned not-shorter proofs/s2.lean" publish > "$PUB/answers"
run || fail "L8: $(tail -5 "$fx/err")"
[[ $(offers '[.files[].path] | sort | join(" ")' | tr -d '"' | tr '\n' '|') == "proofs/s2.lean statements/n1.lean|statements/n1.lean|" ]] ||
  fail "L8: the second offer: $(offers '[.files[].path]')"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(reported 1) == "landed $tip" && $(reported 3) == "defer returned by the publisher (not-shorter): tried again" ]] || fail "L8: $(reported 1) / $(reported 3)"
# (checked_base: the main the files were checked on, the claim's START, not the main of the second plan)
[[ $(offers '.checked_base' | sort -u | tr -d '"') == "$main0" ]] || fail "L8: checked_base: $(offers '.checked_base')"

# L9 (round 3). The lanes' switch goes off between two offers (the publisher returned the first): nothing more is
# offered, and the landing pushes itself on the new main, as with the switch off.
setup; lanes "$ON"
echo "1 statements/n1.lean alice n1-statement" | claim
echo "switchoff returned publisher-off" > "$PUB/answers"
BATCH_PUSH_GAP=0 SITE_LANE_WAIT=4 run || fail "L9: $(tail -5 "$fx/err")"
[[ $(wc -l < "$PUB/offers.log") == 1 ]] || fail "L9: offered again after the switch went off"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%s "$tip") =~ ^\[site\]\ 1\ files\ \(claim\ c[0-9]+\)$ && $(reported 1) == "landed $tip" ]] ||
  fail "L9: not pushed by the lane itself: $(reported 1) $(tail -3 "$fx/err")"
grep -q "the lanes' switch went off: this landing pushes itself" "$fx/err" || fail "L9: not logged"

# L10 (round 3). The site does not acknowledge one landing in the report (ok: false): that receipt is not marked
# reported in the outbox (7107831 marked every one), so the next run's replay reports it again.
setup; lanes "$ON"
claim <<'EOT'
1 statements/n1.lean alice n1-statement
3 proofs/s2.lean bob proof-of-s2
EOT
echo publish > "$PUB/answers"; echo 3 > "$MOCK_SITE/notrecorded"
run || fail "L10: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(awk -F'\t' '$5 == 3 { s = $2 } END { print s }' "$SITE_OUTBOX") == merged ]] || fail "L10: receipt 3 not left merged: $(cat "$SITE_OUTBOX")"
[[ -z $(reported 3) ]] || fail "L10: receipt 3 recorded: $(reported 3)"
echo '[]' > "$MOCK_SITE/claim.json"; run || fail "L10 replay: $(tail -5 "$fx/err")"
[[ $(reported 3) == "landed $tip" ]] || fail "L10: not reported again by the replay: $(reported 3)"

# L11 (round 3). The credit sweep: the store first, the site's credit state after. The store's settle fails: the
# files are recorded owed at the site, not credited (7107831 recorded them credited and stranded the store's credit).
# And with the switch never on (and the store's secret set), the store is never asked.
setup; lanes "$ON"
echo "1 statements/n1.lean alice n1-statement" | claim
echo publish > "$PUB/answers"; run || fail "L11 setup: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
jq -n --arg c "$tip" '[{seq: 1, path: "statements/n1.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"
: > "$MOCK_SITE/credits.log"; : > "$PUB/settles.log"; touch "$PUB/settle_fail"
run --sweep || fail "L11 sweep: $(tail -5 "$fx/err")"
rm -f "$PUB/settle_fail"
[[ $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == owed ]] || fail "L11: recorded $(cat "$MOCK_SITE/credits.log") with the store's settle failed"
: > "$MOCK_SITE/credits.log"; run --sweep || fail "L11 sweep 2: $(tail -5 "$fx/err")"
[[ $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok && $(cat "$PUB/settles.log") == "site $tip statements/n1.lean" ]] ||
  fail "L11: the next sweep: $(cat "$MOCK_SITE/credits.log") / $(cat "$PUB/settles.log")"
setup; lanes "off 4102444800"
echo "1 statements/n1.lean alice n1-statement" | claim
BATCH_PUSH_GAP=0 run || fail "L11 off: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
jq -n --arg c "$tip" '[{seq: 1, path: "statements/n1.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"
real_python=$(command -v python3); mkdir -p "$fx/shim"; rm -f "$fx/store-calls"
printf '#!/bin/sh\ncase "$*" in *writer_admission.py*) echo "$*" >> "%s/store-calls";; esac\nexec "%s" "$@"\n' "$fx" "$real_python" > "$fx/shim/python3"; chmod +x "$fx/shim/python3"
PATH="$fx/shim:$PATH" PUBLISHER_CLI="" OMA_WRITER_PG_URL="${OMA_TEST_028_URL:-}" run --sweep || fail "L11 off sweep: $(tail -5 "$fx/err")"
# (round 7: the landing carries no publisher's line, so the store is never asked, with a 028-only store's secret or with
# none (a9a927c read the catalog once per sweep with the secret set))
[[ ! -e $fx/store-calls ]] || fail "L11: the store was asked about a lane's own landing: $(cat "$fx/store-calls" 2>/dev/null)"
[[ ! -e $PUB/settles.log ]] || fail "L11: settled with the switch never on"
[[ $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] || fail "L11 off: $(cat "$MOCK_SITE/credits.log")"

# L21 (round 8). The D1 side of a lane credit is recorded in the store (finalize-items), only once the site took the
# receipts' credit states: the 035 rollback requires every lane credit settled AND final (ce646f5 settled the store and
# then wrote the site's credit state; a rollback after a lost credit write left the receipt owed at the site, and every
# later sweep postponed it for good: a 028 store names no landing). The run: settled, credited, final. A credit write the
# site loses: settled, not final; the sweep credits it, settles again (a no-op) and records it final. A finalize the
# store does not take: logged, the credit stays ok at the site (the rollback stays refused for it).
setup; lanes "$ON"
echo "1 statements/n1.lean alice n1-statement" | claim
echo publish > "$PUB/answers"; : > "$PUB/finals.log"
run || fail "L21: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(cat "$PUB/settles.log") == "site $tip statements/n1.lean" && $(cat "$PUB/finals.log") == "site $tip statements/n1.lean" &&
   $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] ||
  fail "L21 run: settles $(cat "$PUB/settles.log") / finals $(cat "$PUB/finals.log") / $(cat "$MOCK_SITE/credits.log")"
setup; lanes "$ON"
echo "1 statements/n1.lean alice n1-statement" | claim
echo publish > "$PUB/answers"; : > "$PUB/finals.log"; echo 3 > "$MOCK_SITE/credit503"   # (queue_api tries 3 times)
run || fail "L21 lost: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(cat "$PUB/settles.log") == "site $tip statements/n1.lean" && ! -s $PUB/finals.log && ! -s $MOCK_SITE/credits.log ]] ||
  fail "L21 lost credit: finalized without the site's credit state: $(cat "$PUB/finals.log") / $(cat "$MOCK_SITE/credits.log" 2>/dev/null)"
jq -n --arg c "$tip" '[{seq: 1, path: "statements/n1.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"
run --sweep || fail "L21 sweep: $(tail -5 "$fx/err")"
[[ $(cat "$PUB/finals.log") == "site $tip statements/n1.lean" && $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] ||
  fail "L21 sweep: $(cat "$PUB/finals.log") / $(cat "$MOCK_SITE/credits.log")"
: > "$PUB/finals.log"; : > "$MOCK_SITE/credits.log"; echo 3 > "$MOCK_SITE/credit503"
! run --sweep 2> /dev/null || fail "L21: a sweep whose credit write is lost went on"
[[ ! -s $PUB/finals.log ]] || fail "L21: the sweep finalized a credit the site lost: $(cat "$PUB/finals.log")"
touch "$PUB/finalize_fail"
run --sweep || fail "L21 sweep (finalize fails): $(tail -5 "$fx/err")"
rm -f "$PUB/finalize_fail"
grep -q "could not record 1 credits final at the site" "$fx/err" || fail "L21: a finalize not taken not said: $(tail -3 "$fx/err")"
[[ $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] || fail "L21: $(cat "$MOCK_SITE/credits.log")"

# L12 (round 4; round 6; round 7). The publisher lands the row after the lanes' switch went off (a row still queued: the
# landing's own tree says off) and the run's settle fails (recorded owed): a row stranded with its store credit open.
# The credit sweep settles it all the same: the landing carries the publisher's "Published-by" line and the decision
# store names it the publisher's (its own record, no journal). 7695359 decided by the journal ref. A line-carrying
# landing the store does not name is credited, never settled.
for store in yes no; do
  setup; lanes "$ON"; touch "$PUB/no_journal"; [[ $store == no ]] && touch "$PUB/not_in_store"
  echo "1 statements/n1.lean alice n1-statement" | claim
  echo "switchoff publish" > "$PUB/answers"; touch "$PUB/settle_fail"
  run || fail "L12 $store: $(tail -5 "$fx/err")"
  rm -f "$PUB/settle_fail"
  tip=$(git --git-dir="$fx/origin.git" rev-parse main)
  [[ $(tail -1 "$PUB/published.log" | awk '{ print $1, $3 }') == "site $tip" && $(reported 1) == "landed $tip" ]] ||
    fail "L12 $store: not landed by the publisher: $(reported 1) $(tail -3 "$fx/err")"
  [[ $(git --git-dir="$fx/origin.git" show "$tip:.github/publisher-lanes") == "off 4102444800" ]] || fail "L12 $store: the switch is on in the landing's tree"
  jq -n --arg c "$tip" '[{seq: 1, path: "statements/n1.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"
  : > "$MOCK_SITE/credits.log"; : > "$PUB/settles.log"; rm -f "$SITE_OUTBOX" "$SITE_OUTBOX.lock"
  run --sweep || fail "L12 $store sweep: $(tail -5 "$fx/err")"
  if [[ $store == yes ]]; then
    [[ $(cat "$PUB/settles.log") == "site $tip statements/n1.lean" && $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] ||
      fail "L12: the sweep did not settle the publisher's landing: $(cat "$PUB/settles.log") / $(cat "$MOCK_SITE/credits.log")"
  else
    [[ ! -s $PUB/settles.log && $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] ||
      fail "L12: a landing the store does not name: $(cat "$PUB/settles.log") / $(cat "$MOCK_SITE/credits.log")"
  fi
done

# L13 (round 4). The store answers merged in a commit this lane cannot fetch: nothing is recorded landed or reported
# (9702379's fetch || true recorded every file landed), the row stays offered in the outbox, the files keep their
# place. Once that commit is on main, the outbox's replay checks each receipt in it and reports it.
setup; lanes "$ON"
echo "1 statements/n1.lean alice n1-statement" | claim
ghost=$(printf 'f%.0s' {1..40})
echo "merged 1=$ghost" > "$PUB/answers"
run || fail "L13: $(tail -5 "$fx/err")"
[[ $(reported 1) == defer* ]] || fail "L13: reported $(reported 1) on a commit never read"
grep -q "which cannot be read here" "$fx/err" || fail "L13: not logged: $(tail -5 "$fx/err")"
[[ $(awk -F'\t' '$5 == 1 { s = $2 } END { print s }' "$SITE_OUTBOX") == offered ]] || fail "L13: the outbox: $(cat "$SITE_OUTBOX")"
key=$(awk -F'\t' '$5 == 1 { k = $4 } END { print k }' "$SITE_OUTBOX"); cl=$(awk -F'\t' '$5 == 1 { c = $3 } END { print c }' "$SITE_OUTBOX")
# (the publisher's commit, now really on main: the stub lands the stored row)
echo publish > "$PUB/answers"
real=$(cd "$fx" && WS="$fx/ws" python3 -I "$here/tests/publisher_stub.py" wait site "$cl" "$key" 1)
echo "$real" > "$PUB/answers"
echo '[]' > "$MOCK_SITE/claim.json"; run || fail "L13 replay: $(tail -5 "$fx/err")"
[[ $(reported 1) == "landed ${real#merged 1=}" ]] || fail "L13: not reported by the replay once readable: $(reported 1) ($real)"

# L14 (round 4). Isolation: a file refused before (the site counts its refusals) goes to the publisher alone, after
# the others, as it would be pushed alone (9702379 cleared the queue's head, ONLY=(), and offered it with the rest).
setup; lanes "$ON"
claim <<'EOT'
1 statements/n1.lean alice n1-statement
3 proofs/s2.lean bob proof-of-s2
EOT
jq -c 'map(if .seq == 3 then . + {refused: 1} else . end)' "$MOCK_SITE/claim.json" > "$MOCK_SITE/claim.json.n" && mv "$MOCK_SITE/claim.json.n" "$MOCK_SITE/claim.json"
printf '%s\n' publish publish > "$PUB/answers"
run || fail "L14: $(tail -5 "$fx/err")"
[[ $(offers '[.files[].path] | join(" ")' | tr -d '"' | tr '\n' '|') == "statements/n1.lean|proofs/s2.lean|" ]] ||
  fail "L14: offers $(offers '[.files[].path]' | tr '\n' ' ')"
[[ $(reported 1) == landed* && $(reported 3) == landed* ]] || fail "L14: $(reported 1) / $(reported 3)"

# L15 (round 4). A staging push refused for one file (a rule declines it, naming it): that file keeps its place and the
# rest is still handed to the publisher and lands (9702379 stopped the whole handoff).
setup; lanes "$ON"
claim <<'EOT'
1 statements/n1.lean alice n1-statement
3 proofs/s2.lean bob proof-of-s2
EOT
cat > "$fx/origin.git/hooks/pre-receive" <<'EOT'
#!/bin/sh
while read -r o n r; do
  case $r in refs/tags/oma-lane/*)
    if git ls-tree -r --name-only "$n" | grep -qx proofs/s2.lean; then echo "remote: error: GH013: Repository rule violations: proofs/s2.lean declined" >&2; exit 1; fi ;;
  esac
done
EOT
chmod +x "$fx/origin.git/hooks/pre-receive"
printf '%s\n' publish publish > "$PUB/answers"
run || fail "L15: $(tail -5 "$fx/err")"
rm -f "$fx/origin.git/hooks/pre-receive"
[[ $(offers '[.files[].path] | join(" ")' | tr -d '"' | tr '\n' '|') == "statements/n1.lean|" ]] || fail "L15: offers $(offers '[.files[].path]' 2>/dev/null | tr '\n' ' ')"
[[ $(reported 1) == landed* ]] || fail "L15: the other file not landed: $(reported 1) $(tail -3 "$fx/err")"
[[ $(reported 3) != landed* ]] || fail "L15: the declined file landed"

# L6. The control off (and expired): the lane pushes itself as before; the store is never asked.
for mode in "off 4102444800" "use 1000"; do
  setup; lanes "$mode"
  echo "1 statements/n1.lean alice n1-statement" | claim
  BATCH_PUSH_GAP=0 run || fail "L6 $mode: $(tail -5 "$fx/err")"
  tip=$(git --git-dir="$fx/origin.git" rev-parse main)
  [[ ! -e $PUB/offers.log && ! -e $PUB/waits.log && ! -e $PUB/settles.log && ! -e $SITE_OUTBOX ]] || fail "L6 $mode: the store was asked"
  [[ $(git --git-dir="$fx/origin.git" log -1 --format=%s "$tip") =~ ^\[site\]\ 1\ files\ \(claim\ c[0-9]+\)$ && $(reported 1) == "landed $tip" ]] || fail "L6 $mode: $(reported 1)"
done

# L16 (round 5; round 6). A landing of the publisher's taken from main's history ("landed earlier": the run that offered
# it lost its report, or its claim lapsed) by a run that offers nothing itself (the switch now off): its store credit is
# settled once credited (de36253 settled only when this run used the lanes, LANES_USED, so it stayed open for good).
# Whose landing it is: the decision store's record (no journal here). A landing the store does not name is credited and
# never settled; with the store not readable it is owed.
for store in yes no down; do
  setup; lanes "$ON"; touch "$PUB/no_journal"; [[ $store == no ]] && touch "$PUB/not_in_store"
  echo "1 statements/n1.lean alice n1-statement" | claim
  echo publish > "$PUB/answers"; echo 1 > "$MOCK_SITE/notrecorded"
  run || fail "L16 $store: $(tail -5 "$fx/err")"
  tip=$(git --git-dir="$fx/origin.git" rev-parse main); CL=$(offers '.key' | tr -d '"')
  [[ $(tail -1 "$PUB/published.log" | awk '{ print $1, $3 }') == "site $tip" ]] || fail "L16 $store: not landed by the publisher"
  rm -f "$MOCK_SITE/notrecorded" "$SITE_OUTBOX" "$SITE_OUTBOX.lock"
  mv "$PUB/published.log" "$fx/published.keep"; lanes "off 4102444800"; mv "$fx/published.keep" "$PUB/published.log"   # (the store's record kept)
  touch "$PUB/no_journal"; [[ $store == no ]] && touch "$PUB/not_in_store"; [[ $store == down ]] && touch "$PUB/store_down"
  echo "1 statements/n1.lean alice n1-statement" | PAST="$CL" claim
  : > "$MOCK_SITE/credits.log"; : > "$MOCK_SITE/verdicts.log"
  run || fail "L16 $store run: $(tail -5 "$fx/err")"
  [[ $store == down ]] || jq -e "select(.receipt == 1 and .mergeSha == \"$tip\")" "$MOCK_SITE/verdicts.log" > /dev/null || fail "L16 $store: not credited on the landing: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
  case $store in
    yes) [[ $(cat "$PUB/settles.log" 2>/dev/null) == "site $tip statements/n1.lean" && $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] ||
           fail "L16: the publisher's landing taken from history not settled: $(cat "$PUB/settles.log" 2>/dev/null) / $(cat "$MOCK_SITE/credits.log")" ;;
    no) [[ ! -s $PUB/settles.log && $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] ||
          fail "L16: a landing the store does not name: $(cat "$PUB/settles.log" 2>/dev/null) / $(cat "$MOCK_SITE/credits.log")" ;;
    down) [[ ! -s $PUB/settles.log && $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == owed ]] ||
          fail "L16: the store not readable: $(cat "$PUB/settles.log" 2>/dev/null) / $(cat "$MOCK_SITE/credits.log")" ;;
  esac
done

# L17 (round 5; round 8: in a real partial clone, every fetch from origin counted). Both switches off
# (.github/publisher-lanes present and "off") and no publisher history: the run (its own landing and credit) and the
# credit sweep make exactly the remote calls main's tools make: git (fetch, ls-remote, push...) and gh counted by a PATH
# shim, and every upload-pack origin runs for the clone, its lazy fetches included, which the shim never sees (round 8:
# before, origin did not serve filters and the test clone was never partial; the switch's own read is counted in
# tests/test_publisher_lanes.sh); a lane's own landing is credited ok whatever GitHub answers for the journal (de36253 ran
# ls-remote for the journal in every sweep, and recorded the credit owed when it failed).
main_ref=""
for r in ${OMA_MAIN_TOOLS_REF:-main origin/main}; do git -C "$here" rev-parse -q --verify "$r^{commit}" > /dev/null && { main_ref=$r; break; }; done
if [[ -z $main_ref ]]; then
  echo "L17: skipped (no main to compare with: set OMA_MAIN_TOOLS_REF)" >&2
else
  PARTIAL=1 setup; lanes "off 4102444800"
  [[ $(cat "$fx/missing-at-clone") -gt 0 ]] || fail "L17: the clone is not a partial clone (every object fetched)"
  # (the job's clone is of main as it is now, the switch in it: fetched and checked out as the job's step does)
  git -C "$fx/ws" fetch -q origin && git -C "$fx/ws" checkout -q -B main origin/main
  mkdir -p "$fx/main/tools"
  for f in site_batch.sh batch_lib.sh; do git -C "$here" show "$main_ref:tools/$f" > "$fx/main/tools/$f"; done
  echo "1 statements/n1.lean alice n1-statement" | claim
  rm -rf "$fx/snap"; mkdir -p "$fx/snap"; cp -a "$fx/origin.git" "$fx/ws" "$MOCK_SITE" "$fx/snap/"
  remote_shim "$fx/rc"
  for v in repo main; do
    rm -rf "$fx/origin.git" "$fx/ws" "$fx/bc"* "$MOCK_SITE"; cp -a "$fx/snap/origin.git" "$fx/snap/ws" "$fx/"; cp -a "$fx/snap/site" "$MOCK_SITE"
    export RC_LOG="$fx/calls.$v" UP_LOG="$fx/up.$v"; : > "$RC_LOG"; : > "$UP_LOG"
    RC=0; PATH="$fx/rc:$PATH" PUBLISHER_CLI="" OMA_WRITER_PG_URL="${OMA_TEST_028_URL:-}" BATCH_PUSH_GAP=0 \
      WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/$v/tools/site_batch.sh" > "$fx/out" 2> "$fx/err.$v" || RC=$?
    (( RC == 0 || RC == 6 )) || fail "L17 $v run: $(tail -5 "$fx/err.$v")"
    tip=$(git --git-dir="$fx/origin.git" rev-parse main)
    [[ $(reported 1) == "landed $tip" ]] || fail "L17 $v: not landed by the lane: $(reported 1) $(tail -3 "$fx/err.$v")"
    jq -n --arg c "$tip" '[{seq: 1, path: "statements/n1.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"; : > "$MOCK_SITE/credits.log"
    PATH="$fx/rc:$PATH" PUBLISHER_CLI="" OMA_WRITER_PG_URL="${OMA_TEST_028_URL:-}" \
      WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/$v/tools/site_batch.sh" --sweep > "$fx/out" 2> "$fx/err.$v.sweep" || fail "L17 $v sweep: $(tail -5 "$fx/err.$v.sweep")"
    [[ $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] || fail "L17 $v: the sweep's credit: $(cat "$MOCK_SITE/credits.log")"
    unset RC_LOG UP_LOG
  done
  grep -q . "$fx/calls.main" || fail "L17: no remote call counted for main's tools (the shim)"
  grep -q . "$fx/up.main" || fail "L17: no upload-pack counted for main's tools"
  [[ $(sort "$fx/calls.repo" | uniq -c) == "$(sort "$fx/calls.main" | uniq -c)" ]] ||
    fail "L17: remote calls with both switches off differ from main's: $(sort "$fx/calls.repo" | uniq -c | tr '\n' ' ')vs main $(sort "$fx/calls.main" | uniq -c | tr '\n' ' ')"
  [[ $(grep -c . "$fx/up.repo") == "$(grep -c . "$fx/up.main")" ]] ||
    fail "L17: upload-packs (fetches from origin, lazy ones included) with both switches off: $(grep -c . "$fx/up.repo") vs main's $(grep -c . "$fx/up.main")"
fi

# L18 (round 6). Confirm lost after the push: the publisher's commit is on main and its confirm() did not run (the store's
# attempt still staged: publisher-landings says staged, settle-items answers none). The run's settle answers none: the
# credit is recorded owed, not ok (7695359 took "none" as settled: the site said credited, and the credit confirm()
# creates later was never settled). The sweep, once the recovery confirmed it, settles it and records it ok.
setup; lanes "$ON"; touch "$PUB/no_journal"
echo "1 statements/n1.lean alice n1-statement" | claim
real_cli=$PUBLISHER_CLI
cat > "$fx/lost-confirm.sh" <<EOT
#!/usr/bin/env bash
out=\$($real_cli "\$@"); rc=\$?
if [[ \$1 == wait && \$out == "merged "* ]]; then for t in \${out#merged }; do echo "\${t#*=}"; done | sort -u >> "$PUB/unconfirmed"; fi
printf '%s\n' "\$out"; exit \$rc
EOT
chmod +x "$fx/lost-confirm.sh"
echo publish > "$PUB/answers"; : > "$PUB/unconfirmed"
PUBLISHER_CLI="bash $fx/lost-confirm.sh" run || fail "L18: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(reported 1) == "landed $tip" && $(cat "$PUB/unconfirmed") == "$tip" ]] || fail "L18: setup: $(reported 1)"
[[ ! -s $PUB/settles.log && $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == owed ]] ||
  fail "L18: settle none taken as settled: $(cat "$PUB/settles.log" 2>/dev/null) / $(cat "$MOCK_SITE/credits.log")"
[[ $(awk -F'\t' '$5 == 1 { st = $2 } END { print st }' "$SITE_OUTBOX") != settled ]] || fail "L18: the outbox says settled: $(cat "$SITE_OUTBOX")"
jq -n --arg c "$tip" '[{seq: 1, path: "statements/n1.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"
: > "$MOCK_SITE/credits.log"; rm -f "$SITE_OUTBOX" "$SITE_OUTBOX.lock"
run --sweep || fail "L18 sweep: $(tail -5 "$fx/err")"
[[ ! -s $PUB/settles.log && $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == owed ]] ||
  fail "L18: the sweep before the confirm: $(cat "$PUB/settles.log" 2>/dev/null) / $(cat "$MOCK_SITE/credits.log")"
: > "$PUB/unconfirmed"; : > "$MOCK_SITE/credits.log"   # (the recovery confirmed it)
run --sweep || fail "L18 sweep 2: $(tail -5 "$fx/err")"
[[ $(cat "$PUB/settles.log") == "site $tip statements/n1.lean" && $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] ||
  fail "L18: not settled once confirmed: $(cat "$PUB/settles.log") / $(cat "$MOCK_SITE/credits.log")"

# L19 (round 6). A cold credit sweep over many landings of the publisher's (15 owed receipts, each landed in a [site]
# commit of its own carrying the "Published-by" line, no journal): ONE question to the store for all of them, ONE
# settle call, every one settled and credited ok, and no remote call but the ones the sweep makes for main itself
# (7695359 fetched the journal again for every older landing).
setup; lanes "off 4102444800"; touch "$PUB/no_journal"
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/statements"; : > "$PUB/answered.log"; owed='[]'
for n in $(seq 1 15); do
  echo "cold $n" > "$d/c/statements/cold$n.lean"; git -C "$d/c" add -A
  bot -C "$d/c" commit -qm "[site] 1 files (claim c$n)"$'\n\n'"Receipt: $n statements/cold$n.lean alice"$'\n'"Published-by: oma-sole-publisher"
  c=$(git -C "$d/c" rev-parse HEAD); echo "$c" >> "$PUB/answered.log"
  owed=$(jq -c --argjson n "$n" --arg c "$c" '. + [{seq: $n, path: "statements/cold\($n).lean", landedSha: $c}]' <<< "$owed")
done
git -C "$d/c" push -q origin main; rm -rf "$d"
printf '%s\n' "$owed" > "$MOCK_SITE/owed.json"; : > "$MOCK_SITE/credits.log"; : > "$PUB/settles.log"; rm -f "$PUB/landings.log"
remote_shim "$fx/rc"; export RC_LOG="$fx/calls.cold"; : > "$RC_LOG"
PATH="$fx/rc:$PATH" run --sweep || fail "L19 sweep: $(tail -5 "$fx/err")"
unset RC_LOG
[[ $(grep -c . "$PUB/landings.log" 2>/dev/null) == 1 && $(wc -w < "$PUB/landings.log") == 15 ]] || fail "L19: not one question for the 15 landings: $(cat "$PUB/landings.log" 2>/dev/null)"
[[ $(grep -c . "$PUB/settles.log") == 15 && $(jq -r '.credit' "$MOCK_SITE/credits.log" | sort | uniq -c | tr -s ' ') == " 15 ok" ]] ||
  fail "L19: $(grep -c . "$PUB/settles.log") settled, credits $(jq -r '.credit' "$MOCK_SITE/credits.log" | sort | uniq -c | tr '\n' ' ')"
! grep -qE 'git (ls-remote|fetch-pack|clone|push)' "$fx/calls.cold" && (( $(grep -c 'git fetch' "$fx/calls.cold") <= 1 )) ||
  fail "L19: remote calls: $(sort "$fx/calls.cold" | uniq -c | tr '\n' ' ')"

# L20 (round 7). Whose landing is decided locally first, from the landing commit itself.
# (a) A lane's own landing (no "Published-by" line; the switch off) with the secret set and the store DOWN: the run and
# the credit sweep ask the store nothing and credit it ok, as main does (a9a927c asked the store about every landing
# whenever the secret was set: a store outage, a bad CA or a missing grant left every credit owed with both switches off).
setup; lanes "off 4102444800"
echo "1 statements/n1.lean alice n1-statement" | claim
touch "$PUB/store_down"; rm -f "$PUB/store-calls.log"
BATCH_PUSH_GAP=0 run || fail "L20a: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
! git --git-dir="$fx/origin.git" log -1 --format=%B "$tip" | grep -q '^Published-by:' || fail "L20a: a lane's own landing carries the line"
[[ $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] || fail "L20a: the run's credit: $(cat "$MOCK_SITE/credits.log")"
jq -n --arg c "$tip" '[{seq: 1, path: "statements/n1.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"; : > "$MOCK_SITE/credits.log"
run --sweep || fail "L20a sweep: $(tail -5 "$fx/err")"
[[ $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] || fail "L20a: the sweep's credit with the store down: $(cat "$MOCK_SITE/credits.log")"
[[ ! -e $PUB/store-calls.log ]] || fail "L20a: the store asked about a lane's own landing: $(cat "$PUB/store-calls.log")"
rm -f "$PUB/store_down"
# (b) A landing of the publisher's (it carries the line) taken from main's history by a run with NO store URL (the
# site_claim job of a9a927c, which credits a claim whose receipts all landed earlier), or whose store does not name
# itself 035 rev >= 7 ("store unknown"): its owner is unknown, so its credit is owed, never ok, and nothing is settled;
# the credit sweep, with the store answering, settles it and credits it ok. a9a927c took no URL (and a 028 store) as
# "a lane's own": credited ok, the store's credit never settled, the 035 rollback blocked.
for v in nosecret unknown; do
  setup; lanes "$ON"; touch "$PUB/no_journal"
  echo "1 statements/n1.lean alice n1-statement" | claim
  echo publish > "$PUB/answers"; echo 1 > "$MOCK_SITE/notrecorded"
  run || fail "L20 $v: $(tail -5 "$fx/err")"
  tip=$(git --git-dir="$fx/origin.git" rev-parse main); CL=$(offers '.key' | tr -d '"')
  git --git-dir="$fx/origin.git" log -1 --format=%B "$tip" | grep -qx 'Published-by: oma-sole-publisher' || fail "L20 $v: the landing does not carry the line"
  rm -f "$MOCK_SITE/notrecorded" "$SITE_OUTBOX" "$SITE_OUTBOX.lock"
  mv "$PUB/published.log" "$fx/published.keep"; lanes "off 4102444800"; mv "$fx/published.keep" "$PUB/published.log"   # (the store's record kept)
  touch "$PUB/no_journal"
  echo "1 statements/n1.lean alice n1-statement" | PAST="$CL" claim
  : > "$MOCK_SITE/credits.log"; : > "$PUB/settles.log"; rm -f "$PUB/store-calls.log"
  if [[ $v == nosecret ]]; then PUBLISHER_CLI="" OMA_WRITER_PG_URL="" run || fail "L20 $v run: $(tail -5 "$fx/err")"
  else touch "$PUB/store_unknown"; run || fail "L20 $v run: $(tail -5 "$fx/err")"; fi
  [[ ! -s $PUB/settles.log && $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == owed ]] ||
    fail "L20 $v: the publisher's landing with its owner unknown: $(cat "$PUB/settles.log") / $(cat "$MOCK_SITE/credits.log")"
  if [[ $v == nosecret ]]; then [[ ! -e $PUB/store-calls.log ]] || fail "L20 nosecret: the store asked: $(cat "$PUB/store-calls.log")"; fi
  rm -f "$PUB/store_unknown"
  jq -n --arg c "$tip" '[{seq: 1, path: "statements/n1.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"; : > "$MOCK_SITE/credits.log"
  run --sweep || fail "L20 $v sweep: $(tail -5 "$fx/err")"
  [[ $(cat "$PUB/settles.log") == "site $tip statements/n1.lean" && $(jq -r 'select(.seq == 1) | .credit' "$MOCK_SITE/credits.log" | tail -1) == ok ]] ||
    fail "L20 $v: the sweep did not settle it: $(cat "$PUB/settles.log") / $(cat "$MOCK_SITE/credits.log")"
done

# L23 (before switch-on, review of ef24b96). A [site] replacement that drops a "-- Credit:" or "-- Source:" line of main's
# file: the checking server (and its script) does not apply that rule (upstream 355c8ad; the stock check does), so it
# came accepted to plan(), was offered, came back "headers-removed" from the publisher, kept its place and was offered
# again every 15 minutes for ever. plan() now applies tools/prooflen.py --check-headers against main's file before the
# offer: rejected once, with the stock check's words, never offered; a replacement that keeps the lines is offered. (Both
# shorter than main's proof by the shortest-proof rule: one that is not is rejected before any check, "already proved")
setup; lanes "$ON"
cp "$here/tools/prooflen.py" "$fx/repo/tools/"
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/proofs"
printf -- '-- Credit: alice\n-- Source: https://example.org/s2\ntheorem s2 : True := by\n  trivial\n' > "$d/c/proofs/s2.lean"
printf -- '-- Credit: carol\ntheorem old : True := by\n  trivial\n' > "$d/c/proofs/old.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm proofs && git -C "$d/c" push -q origin main; rm -rf "$d"
git -C "$fx/ws" fetch -q origin && git -C "$fx/ws" checkout -q -B main origin/main
main0=$(git --git-dir="$fx/origin.git" rev-parse main)
# (as the checking server: every file accepted, the header rule not applied)
printf '#!/usr/bin/env bash\necho '"'"'{"verdict":"accepted","reason":""}'"'"'\n' > "$fx/check_all.sh"; chmod +x "$fx/check_all.sh"
claim <<'EOT'
1 statements/n1.lean alice n1-statement
3 proofs/s2.lean bob t
5 proofs/old.lean dave -- Credit: carol
EOT
# (the stub publisher lands what it is offered: it does not apply the header rule either)
echo publish > "$PUB/answers"
CHECK="$fx/check_all.sh" run || fail "L23: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
H23="replacement proof for proofs/s2.lean must preserve existing -- Credit: and -- Source: header lines"
[[ $(wc -l < "$PUB/offers.log") == 1 && -z $(offers 'select([.files[].path] | index("proofs/s2.lean"))') ]] || fail "L23: offered: $(offers '[.files[].path]' | tr '\n' ' ')"
[[ $(reported 3) == "rejected $H23" ]] || fail "L23: proofs/s2.lean: $(reported 3)"
[[ $(reported 1) == "landed $tip" && $(reported 5) == "landed $tip" ]] || fail "L23: the others: $(reported 1) / $(reported 5)"
[[ $(offers 'select(.files[] | select(.path == "proofs/old.lean" and .mode == "replace"))' | wc -l) == 1 ]] ||
  fail "L23: the replacement that keeps main's lines: $(offers '.files')"
[[ $(git --git-dir="$fx/origin.git" show "$tip:proofs/s2.lean" | head -1) == "-- Credit: alice" ]] || fail "L23: main's proofs/s2.lean changed"
rm -f "$fx/repo/tools/prooflen.py"

# L22 (before switch-on, review of e41c1b5). The publisher returns every [site] row its land audit stop holds in ONE
# call, "land-audit-stop" with no path (it returned "land-audit-stop <path>" one row at a time: up to 1,500 store calls
# under the main lock at its final check). The lane sends each such file (a checking server's accept, ENVC) to the
# stock check as plan() does under the stop: needs_hosted on a runner with no Lean (its needsLocal mark, which a plain
# "returned by the publisher" deferral dropped, so the stock check waited), else checked here first. Whether the answer
# names the receipt in a set that landed in part, the whole row, or one file (the old form); a stock file is not.
eval "$(sed -n '/^keep_place() {/,/^}/p; /^needs_hosted() {/,/^}/p; /^lane_audit_back() {/,/^}/p; /^lane_site_returned() {/,/^}/p; /^lane_site_merged() {/,/^}/p; /^headers_reason() {/p' "$here/tools/site_batch.sh")"
declare -F lane_audit_back lane_site_returned lane_site_merged > /dev/null || fail "L22: the lane's functions not found"
log() { :; }; lane_outbox() { :; }; LAND_STOP_FILE=.github/land-audit-stop; nolocal_retry=900
HOSTED="needs hosted runner: land audit stop (.github/land-audit-stop): the checking server's accept needs the stock check"
HERE="land audit stop (.github/land-audit-stop): the checking server's accept is checked with the stock check first: tried again"
l22() {   # <NOLOCAL> <ENVC of file 0> <how>: two files, 0 proofs/a.lean (the server's accept when ENVC is set), 1 stock
  NOLOCAL=$1; PATHS=(proofs/a.lean statements/b.lean); SEQ=(5 6); ENVC=("$2" ""); VERDICT=(accepted accepted)
  REASON=("" ""); RETRY=(0 0); NEEDLOC=(); L22RC=0
  case $3 in
    set) lane_site_merged "5=returned:land-audit-stop 6=returned:prerequisite-dropped" "$(printf 'k%.0s' {1..40})" 0 1 || L22RC=$? ;;
    whole) lane_site_returned "returned land-audit-stop" 0 1 || L22RC=$? ;;
    one) lane_site_returned "returned land-audit-stop proofs/a.lean" 0 1 || L22RC=$? ;;
  esac
}
for how in set whole one; do
  l22 1 "$(printf 'e%.0s' {1..40})" "$how"
  [[ $L22RC == 0 && ${REASON[0]} == "$HOSTED" && ${NEEDLOC[0]:-} == 1 && ${VERDICT[0]} == defer && -z ${NEEDLOC[1]:-} ]] ||
    fail "L22 $how, no Lean: rc $L22RC, ${REASON[0]} / needsLocal ${NEEDLOC[0]:-none}"
  l22 0 "$(printf 'e%.0s' {1..40})" "$how"
  [[ $L22RC == 0 && ${REASON[0]} == "$HERE" && -z ${NEEDLOC[0]:-} ]] || fail "L22 $how, Lean here: rc $L22RC, ${REASON[0]}"
  l22 1 "" "$how"   # (a stock file: no stock check owed, so no needsLocal)
  [[ -z ${NEEDLOC[0]:-} && ${REASON[0]} != "$HOSTED" ]] || fail "L22 $how, a stock file: ${REASON[0]} / needsLocal ${NEEDLOC[0]:-none}"
done
l22 1 "$(printf 'e%.0s' {1..40})" set
[[ ${REASON[1]} == "returned by the publisher (prerequisite-dropped): tried again" ]] || fail "L22 set: the other file: ${REASON[1]}"
l22 1 "$(printf 'e%.0s' {1..40})" whole
[[ ${VERDICT[1]} == accepted ]] || fail "L22 whole: the stock file not offered again: ${VERDICT[1]} ${REASON[1]}"
l22 1 "" whole
[[ $L22RC == 1 ]] || fail "L22 whole, no server's accept in the row: rc $L22RC (want 1: planned again as before)"

# L23b. The publisher's "headers-removed" (whether the answer names the receipt in a set that landed in part, or the
# one file of a row returned whole) is that rejection too: the file rejected with the stock check's words, never kept
# for another offer; the row's other files as before.
declare -F headers_reason > /dev/null || fail "L23b: headers_reason not found"
for how in set one; do
  l22 0 "" none
  case $how in
    set) lane_site_merged "5=returned:headers-removed 6=returned:prerequisite-dropped" "$(printf 'k%.0s' {1..40})" 0 1 || L22RC=$? ;;
    one) lane_site_returned "returned headers-removed proofs/a.lean" 0 1 || L22RC=$? ;;
  esac
  [[ $L22RC == 0 && ${VERDICT[0]} == rejected && ${REASON[0]} == "replacement proof for proofs/a.lean must preserve existing -- Credit: and -- Source: header lines" ]] ||
    fail "L23b $how: rc $L22RC, ${VERDICT[0]} ${REASON[0]}"
done
[[ ${VERDICT[1]} == accepted ]] || fail "L23b one: the other file not offered again: ${VERDICT[1]} ${REASON[1]}"

if (( FAILS )); then echo "$FAILS failure(s)" >&2; exit 1; fi
echo "test_publisher_lanes_site: ok"
