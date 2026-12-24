#!/usr/bin/env bash
# The site gate (.github/workflows/site-gate.yml, called by batch-pr.yml's job gate for the input lane=gate): N persistent
# site check workers, each tools/site_lane.sh with SITE_LANE_GATE=1 running tools/site_batch.sh claim after claim with
# the stock check, landing only through the publisher.
#   G1-G2: tools/site_batch.sh under SITE_PUBLISHER_ONLY=1 (every gate claim) never pushes to main itself: with
#          .github/publisher-lanes off, expired or absent its accepted files keep their place and main is unchanged;
#          without it (a site lane, a shard) the lane pushes as before.
#   G3-G7: tools/site_lane.sh SITE_LANE_GATE=1 (a stub claim): .github/site-gate and .github/publisher-lanes read from
#          main fetched before every claim; the gate off (absent, off, expired) stops the worker ("off"); the
#          publisher's switch off: no claim, the worker idles then stops ("publisher"); both on: claims back to back,
#          each with SITE_PUBLISHER_ONLY=1, their deadline the worker's end; the gate turned off on main between two
#          claims stops the worker before the next.
#   G10-G14 (review round 2): the publisher's switch off or its admission closed frees the runner (no idling); empty
#          claims back off (3 in a row, exponential, jittered); the open batches' map handed from claim to claim for a
#          bounded window; the decision waited for every 10-15 s on a connection of its own (tools/writer_admission.py);
#          the "switch went off" log under SITE_PUBLISHER_ONLY says nothing is pushed.
#   G12, G15 (review round 3): no open-batch map handed from claim to claim (a claim killed mid-build, a head pushed again
#          since: every claim builds its own, reading only new heads); a receipt another worker offered and the
#          publisher has not decided is neither checked nor offered again (the decision store, by receipt, not claim).
#   G16 (review rounds 4, 5): that lookup fails closed under SITE_PUBLISHER_ONLY=1 (before the checks and before the offer,
#          the receipt keeps its place, "offer lookup failed"), also on an answer with any line not a receipt number;
#          without it no lookup is made.
#   G8-G9: the workflows: batch-pr.yml's gate job (only for lane=gate; the batch job and the split's claim never for it;
#          the loop's shard 0 starts it while SITE_GATE_WORKERS > 0), site-gate.yml's plan (its switches, run with stubs)
#          and its workers (GitHub-hosted, stock Lean: no checking server, no OMA_NO_LOCAL_CHECKS or SITE_NO_LOCAL_LEAN,
#          one file a sandbox at CHECK_MEM 6G, setup once, claims until the job's end).
# Run: bash tests/test_site_gate.sh
set -uo pipefail
export BATCH_LIST_SHARE=0
unset CHECK_MEM_ALONE CHECK_MEM SITE_PUBLISHER_ONLY SITE_LANE_GATE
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
export BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done

mkdir -p "$fx/bin"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then jq -r "\${!#}" "$fx/search.json"; exit \$?; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH"
# the stub checker (as tests/test_publisher_lanes_site.sh): accepted unless main has the file or a proof lacks its statement
cat > "$fx/check.sh" <<'EOF'
#!/usr/bin/env bash
echo 'check times: wall=0.50 cpu=0.40 maxrss_mb=12 lint=0.10 total=0.45' >&2
echo "$3" >> "${CHECK_LOG:-/dev/null}"
c=$4; f=$(git -C "$WS" diff --name-only "$c^" "$c")
if git -C "$WS" cat-file -e "HEAD:$f" 2>/dev/null; then echo '{"verdict":"rejected","reason":"already on main"}'; exit 0; fi
id=$(basename "$f" .lean); pre=""
case "$f" in proofs/*) pre=statements/$id.lean ;; esac
if [[ -n $pre ]] && ! git -C "$WS" cat-file -e "$c:$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
echo '{"verdict":"accepted","reason":""}'
EOF
chmod +x "$fx/check.sh"; export CHECK="$fx/check.sh" CHECK_LOG="$fx/checks"
setup() {   # origin's main: statements/old.lean; a blob-less clone of it ($fx/ws); the mock site emptied
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws" "$fx/bc"* "$MOCK_SITE"/* "$fx/repo"
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/statements" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"; echo "old" > "$fx/seed/statements/old.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  git --git-dir="$fx/origin.git" config uploadpack.allowFilter true; git --git-dir="$fx/origin.git" config uploadpack.allowAnySHA1InWant true
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null; git -C "$fx/ws" checkout -q main
  mkdir -p "$fx/repo/tools" "$fx/repo/.github"
  cp "$here/tools/site_batch.sh" "$here/tools/batch_lib.sh" "$here/tools/site_lane.sh" "$here/tools/writer_admission.py" "$fx/repo/tools/"
  echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$fx/search.json"
  echo true > "$MOCK_SITE/live"
}
switch() {   # <file under .github> <line | none>: the switch on origin's main, a commit of its own
  local d; d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/.github"
  if [[ $2 == none ]]; then git -C "$d/c" rm -q -f --ignore-unmatch ".github/$1"; else printf '%s\n' "$2" > "$d/c/.github/$1"; git -C "$d/c" add -A; fi
  git -C "$d/c" commit -qm "$1" --allow-empty && git -C "$d/c" push -q origin main; rm -rf "$d"
}
ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.000Z; }
eh() { printf 'receipt %s %s %s %s' "$@" | sha256sum | cut -d' ' -f1; }
claim() {   # "<seq> <path> <handle> <content>" lines on stdin -> claim.json (each receipt its own submission)
  local seq p h c out="" b s
  while read -r seq p h c; do
    b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg s "$s" --arg at "$(ago 3600)" --arg e "$(eh "$seq" "$h" "$p" "$c")" \
      '{seq: $q, path: $p, gitBlob: $b, sha256: $s, content: $c, handle: $h, receivedAt: $at, submission: ("s" + ($q | tostring)), group: [$q], agent: "a", model: "m", entryHash: $e, claims: []}')$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
run() { RC=0; WS="$fx/ws" BC="$fx/bc" LANES=2 BATCH_PUSH_GAP=0 bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; return $(( RC == 6 ? 0 : RC )); }
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }
export PUB="$fx/pub" PUB_ORIGIN="$fx/origin.git" PUBLISHER_CLI="python3 -I $here/tests/publisher_stub.py" LANE_WAIT_SLICE=1 SITE_OUTBOX="$fx/outbox.tsv" SITE_LANE_WAIT=30

# G1. SITE_PUBLISHER_ONLY=1 (a gate worker's claim) with the publisher's switch off, expired or absent: the accepted file
# is not pushed (main unchanged, no push at all), it keeps its place, and the store is never asked.
for mode in "off 4102444800" "use 1000" none; do
  setup; switch publisher-lanes "$mode"; rm -rf "$PUB"; mkdir -p "$PUB"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
  echo "1 statements/n1.lean alice n1-statement" | claim
  SITE_PUBLISHER_ONLY=1 run || fail "G1 $mode: $(tail -5 "$fx/err")"
  [[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "G1 $mode: main moved: $(git --git-dir="$fx/origin.git" log -1 --format=%s main)"
  [[ $(reported 1) == "defer not landed by the publisher in this run (SITE_PUBLISHER_ONLY=1 (the site gate) and .github/publisher-lanes on main is not use: nothing is pushed to main): tried again" ]] ||
    fail "G1 $mode: the file's report: $(reported 1)"
  [[ ! -e $PUB/offers.log ]] || fail "G1 $mode: the store was asked"
done
# G2. The same without SITE_PUBLISHER_ONLY (a site lane, a shard): the lane pushes itself, as before.
setup; switch publisher-lanes "off 4102444800"; rm -rf "$PUB"; mkdir -p "$PUB"
echo "1 statements/n1.lean alice n1-statement" | claim
run || fail "G2: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%s "$tip") =~ ^\[site\]\ 1\ files && $(reported 1) == "landed $tip" ]] || fail "G2: $(reported 1)"

# G3-G7: the worker's loop, tools/site_lane.sh SITE_LANE_GATE=1, with a stub claim that records what it was given
cat > "$fx/stub.sh" <<EOF
#!/usr/bin/env bash
n=\$(( \$(cat "$fx/calls" 2>/dev/null || echo 0) + 1 )); echo "\$n" > "$fx/calls"
printf '%s %s\n' "\${SITE_PUBLISHER_ONLY:-none}" "\${SITE_DEADLINE:-none}" >> "$fx/given"
printf '%s|%s|%s|%s|%s|%s|%s\n' "\$(date +%s)" "\${BATCH_OPEN_PATHS:-}" "\${BATCH_OPEN_PATHS_AT:-}" "\${SITE_MAP_REUSE_SECONDS:-}" "\${SITE_LANE_WAIT:-}" "\${OMA_WAIT_POLL_SECONDS:-}" "\${OMA_WAIT_ONE_SHOT:-}" >> "$fx/given-env"
[[ ! -e $fx/off-after ]] || { d=\$(mktemp -d); git clone -q "file://$fx/origin.git" "\$d/c"; git -C "\$d/c" rm -q .github/site-gate; git -C "\$d/c" commit -qm off; git -C "\$d/c" push -q origin main; rm -rf "\$d" "$fx/off-after"; }
# (G12: the map a claim builds, from the list it was handed. "whole": a whole one; "killed": the empty files
# build_open_paths creates before it lists the heads, then killed (exit 137); "real": the claim's own choice, as
# tools/site_batch.sh makes it (reuse_open_paths, else build_open_paths on PR #7), then #7's head pushed again with a
# new file between this claim and the next)
if [[ -e $fx/map-mode ]]; then
  mkdir -p "\$BC"; cp -f "\${SITE_OPEN_QUEUE:-/dev/null}" "\$BC/open-queue"
  case \$(cat "$fx/map-mode") in
    whole) printf 'statements/a.lean\t7\tbob\t2026-11-01T00:00:00Z\n' > "\$BC/open-paths"; : > "\$BC/open-paths.missing"; : > "\$BC/open-paths.nohead" ;;
    killed) : > "\$BC/open-paths"; : > "\$BC/open-paths.missing"; : > "\$BC/open-paths.nohead"; exit 137 ;;
    real)
      source "$fx/repo/tools/batch_lib.sh"; log() { echo "\$(date -u +%H:%M:%S) \$*" >&2; }; OPEN_FROM_LOOP=1
      eval "\$(sed -n '/^reuse_open_paths() {/,/^}/p' "$fx/site_batch.real")"
      reuse_open_paths || build_open_paths "$fx/q7" "\$BC/open-paths" || exit 4
      awk -F'\t' '\$2 == 7 { print \$1 }' "\$BC/open-paths" | sort | paste -sd' ' >> "$fx/maps"
      d=\$(mktemp -d); git clone -q "file://$fx/origin.git" "\$d/c"; git -C "\$d/c" fetch -q origin "refs/pull/7/head"; git -C "\$d/c" checkout -q FETCH_HEAD
      echo "x\$n" > "\$d/c/statements/x\$n.lean"; git -C "\$d/c" add -A; git -C "\$d/c" commit -qm "x\$n"; git -C "\$d/c" push -q origin HEAD:refs/pull/7/head; rm -rf "\$d" ;;
  esac
fi
# (G11: scripted outcomes, one line a claim: 6 nothing reached a check; empty the queue empty; else checked)
o=\$(sed -n "\${n}p" "$fx/script" 2>/dev/null)
case \$o in
  6) echo "00:00:00 claim c1\$n: 0 files, 0 landed" >&2; exit 6 ;;
  empty) echo "00:00:00 the site's queue is empty" >&2; exit 0 ;;
esac
echo "00:00:00 claim c1\$n: 4 files, 2 landed" >&2
exit 0
EOF
wsetup() { setup; cp "$fx/stub.sh" "$fx/repo/tools/site_batch.sh"; echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"
  rm -rf "$fx/script" "$fx/map-mode" "$PUB"; mkdir -p "$PUB"; }
worker() { rm -f "$fx/calls" "$fx/given" "$fx/given-env" "$fx/why"; RC=0
  WS="$fx/ws" BC="$fx/bc" SITE_LANE_GATE=1 SITE_LANE_IDLE_SECONDS=1 SITE_LANE_ERROR_SECONDS=0 SITE_LANE_END_FILE="$fx/why" "$@" \
    bash "$fx/repo/tools/site_lane.sh" > "$fx/out" 2> "$fx/err" || RC=$?; }
calls() { cat "$fx/calls" 2>/dev/null || echo 0; }
why() { cat "$fx/why" 2>/dev/null || echo none; }
ON="use 4102444800"
# G3. The gate's switch absent, off or expired: no claim, the worker stops ("off")
for mode in none "off 4102444800" "use 1000" "use soon"; do
  wsetup; switch publisher-lanes "$ON"; switch site-gate "$mode"
  worker env SITE_LANE_SECONDS=20
  (( RC == 0 && $(calls) == 0 )) && [[ $(why) == off ]] || fail "G3 $mode: rc $RC, $(calls) claims, why $(why): $(tail -2 "$fx/err")"
  grep -q 'gate: .github/site-gate on main (.*) is not "use <expiry>": the worker stops' "$fx/err" || fail "G3 $mode: no log line: $(tail -2 "$fx/err")"
done
# G4 (G10). The publisher's switch off (absent, off, expired): no claim, and the worker stops AT ONCE ("publisher"): it
# never holds its hosted runner waiting for a publisher that cannot land (review round 2: runner starvation), even with
# SITE_LANE_IDLE_EXIT_MINUTES 30
for mode in none "off 4102444800" "use 1000"; do
  wsetup; switch site-gate "$ON"; switch publisher-lanes "$mode"
  t0=$(date +%s); worker env SITE_LANE_SECONDS=20 SITE_LANE_IDLE_EXIT_MINUTES=30
  (( RC == 0 && $(calls) == 0 && $(date +%s) - t0 < 10 )) && [[ $(why) == publisher ]] || fail "G4 $mode: rc $RC, $(calls) claims, why $(why), $(( $(date +%s) - t0 ))s: $(tail -2 "$fx/err")"
  grep -q 'is not "use <expiry>": the worker stops (it lands only through the publisher, never pushing to main itself, and frees its runner)' "$fx/err" || fail "G4 $mode: no log line: $(tail -2 "$fx/err")"
done
# G10. The publisher's admission (its heartbeat, 035 admit_until): closed, unreadable (the store down) or no decision
# store at all: no claim, and the worker stops after SITE_GATE_PUBLISHER_GRACE_SECONDS; open again within it: claims
for mode in closed down nostore; do
  wsetup; switch site-gate "$ON"; switch publisher-lanes "$ON"
  case $mode in closed) echo closed > "$PUB/admission" ;; down) : > "$PUB/store_down" ;; esac
  t0=$(date +%s)
  if [[ $mode == nostore ]]; then worker env -u PUBLISHER_CLI -u OMA_WRITER_PG_URL SITE_LANE_SECONDS=30 SITE_LANE_ERROR_SECONDS=1 SITE_GATE_PUBLISHER_GRACE_SECONDS=2
  else worker env SITE_LANE_SECONDS=30 SITE_LANE_ERROR_SECONDS=1 SITE_GATE_PUBLISHER_GRACE_SECONDS=2; fi
  el=$(( $(date +%s) - t0 ))
  (( RC == 0 && $(calls) == 0 && el >= 2 && el < 15 )) && [[ $(why) == publisher ]] || fail "G10 $mode: rc $RC, $(calls) claims, why $(why), ${el}s: $(tail -2 "$fx/err")"
  grep -q "gate: the publisher's admission is .*: the worker stops (it lands only through the publisher, and frees its runner)" "$fx/err" || fail "G10 $mode: no log line: $(tail -2 "$fx/err")"
done
wsetup; switch site-gate "$ON"; switch publisher-lanes "$ON"; echo open > "$PUB/admission"
worker env SITE_LANE_SECONDS=3
(( $(calls) >= 1 )) && [[ -s $PUB/admission.log ]] || fail "G10 open: $(calls) claims, admission asked $(wc -l < "$PUB/admission.log" 2>/dev/null) times"
# G5. Both on: claims back to back, each with SITE_PUBLISHER_ONLY=1 and the worker's end plus SITE_DEADLINE_AFTER_LOOP
wsetup; switch site-gate "$ON"; switch publisher-lanes "$ON"
t0=$(date +%s)
worker env SITE_LANE_SECONDS=3 SITE_DEADLINE_AFTER_LOOP=3700
(( RC == 0 && $(calls) >= 2 )) && [[ $(why) == time ]] || fail "G5: rc $RC, $(calls) claims, why $(why): $(tail -3 "$fx/err")"
read -r po d < "$fx/given"
[[ $po == 1 ]] || fail "G5: SITE_PUBLISHER_ONLY given to the claim: $po"
[[ $d =~ ^[0-9]+$ ]] && (( d - t0 >= 3703 && d - t0 <= 3710 )) || fail "G5: the claim's deadline $d (started $t0)"
[[ $(git -C "$fx/ws" rev-parse refs/batch/main) == "$(git --git-dir="$fx/origin.git" rev-parse main)" ]] || fail "G5: main not fetched"
# G6. The gate switched off on main during a claim: the worker stops before the next
wsetup; switch site-gate "$ON"; switch publisher-lanes "$ON"; : > "$fx/off-after"
worker env SITE_LANE_SECONDS=20
(( RC == 0 && $(calls) == 1 )) && [[ $(why) == off ]] || fail "G6: rc $RC, $(calls) claims, why $(why): $(tail -3 "$fx/err")"
# G7. Both switches renewed on main since the job started (their blobs neither in the blob-less clone nor in the job's
# checkout): the gate's read with one fetch of its blob; the publisher's too, the job having started under use (its
# checkout's copy, tools/batch_lib.sh publisher_lanes_on): on, claims
wsetup; echo "$ON" > "$fx/repo/.github/publisher-lanes"; switch publisher-lanes "use 4102444802"; switch site-gate "use 4102444801"
worker env SITE_LANE_SECONDS=2
(( $(calls) >= 1 )) && [[ $(why) == time ]] || fail "G7: $(calls) claims, why $(why): $(tail -3 "$fx/err")"
# G7b. A job that did not start under the publisher's use (site-gate.yml's plan starts no worker then) reads a switch
# turned on since as off, as every lane does (no fetch while off): no claim
wsetup; switch publisher-lanes "use 4102444802"; switch site-gate "use 4102444801"
worker env SITE_LANE_SECONDS=2
(( $(calls) == 0 )) || fail "G7b: $(calls) claims: $(tail -3 "$fx/err")"

# G11. Empty claims back off: 3 claims in a row with nothing to check (exit 6), then a jittered backoff (not 20 claims
# back to back); a claim that found the queue empty backs off too, the backoff doubling (jittered: half to whole) up to
# its cap, and reset by a claim that checked something
wsetup; switch site-gate "$ON"; switch publisher-lanes "$ON"; printf '6\n6\n6\n6\n6\n6\n6\n6\n' > "$fx/script"
worker env SITE_LANE_SECONDS=4 SITE_GATE_BACKOFF_SECONDS=30
(( $(calls) == 3 )) && grep -q 'gate: 3 claims in a row with nothing to check: backing off [0-9]*s (backoff 1 in a row)' "$fx/err" ||
  fail "G11 empty: $(calls) claims: $(grep -m2 'nothing to check' "$fx/err")"
wsetup; switch site-gate "$ON"; switch publisher-lanes "$ON"; printf 'empty\nempty\nempty\nempty\nok\nempty\n' > "$fx/script"
worker env SITE_LANE_SECONDS=22 SITE_GATE_BACKOFF_SECONDS=2 SITE_GATE_BACKOFF_MAX_SECONDS=4
mapfile -t bo < <(grep -o 'nothing to claim now: backing off [0-9]*s (backoff [0-9]* in a row)' "$fx/err" | awk '{ sub(/s$/, "", $7); print $7, $9 }')
want=("1 1" "2 2" "4 3" "4 4" "2 1")   # (the cap of each backoff: 2, 4, 4 (the cap), 4; then reset by the claim that checked)
(( ${#bo[@]} >= 5 )) || fail "G11 backoff: ${#bo[@]} backoffs: ${bo[*]}"
for k in 0 1 2 3 4; do
  read -r s c <<< "${bo[$k]:-0 0}"; read -r _ wc <<< "${want[$k]}"
  case $k in 0) lo=1 hi=2 ;; 1) lo=2 hi=4 ;; 2|3) lo=2 hi=4 ;; 4) lo=1 hi=2 ;; esac
  (( s >= lo && s <= hi && c == wc )) || fail "G11 backoff $k: ${s}s (backoff $c), want $lo-${hi}s (backoff $wc): ${bo[*]}"
done
# G12 (review round 3). No open-batch map is handed from one claim to the next: a map kept for minutes missed a file an
# earlier open batch added since (a later receipt for that path then went first), and a claim killed mid-build left
# the empty files build_open_paths starts with, which the next claims trusted. Every claim builds its own (reading
# only the heads it has not read: tools/batch_lib.sh BATCH_MAP_KEEP), whatever SITE_GATE_MAP_REUSE_SECONDS or
# SITE_MAP_REUSE_SECONDS say; a BATCH_OPEN_PATHS from the environment is dropped too.
for mode in whole killed; do
  wsetup; switch site-gate "$ON"; switch publisher-lanes "$ON"; echo "$mode" > "$fx/map-mode"
  worker env SITE_LANE_SECONDS=3 SITE_GATE_MAP_REUSE_SECONDS=600 SITE_MAP_REUSE_SECONDS=600 BATCH_OPEN_PATHS="$fx/stale" BATCH_OPEN_PATHS_AT="$(date +%s)"
  (( $(calls) >= 2 )) && ! cut -d'|' -f2,3,4 "$fx/given-env" | grep -q '[^|]' || fail "G12 $mode: a map or its reuse handed on: $(head -3 "$fx/given-env")"
done
# a competing head: PR #7 (open, filed before every receipt) adds statements/x1.lean after the first claim read it;
# the next claim's map has it (the real choice of tools/site_batch.sh: reuse_open_paths, else build_open_paths)
wsetup; switch site-gate "$ON"; switch publisher-lanes "$ON"; echo real > "$fx/map-mode"
cp "$here/tools/site_batch.sh" "$fx/site_batch.real"; printf '7 bob 2026-11-01T00:00:00Z\n' > "$fx/q7"; rm -f "$fx/maps"
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; echo a > "$d/c/statements/a.lean"; git -C "$d/c" add -A; git -C "$d/c" commit -qm a
git -C "$d/c" push -q origin HEAD:refs/pull/7/head; rm -rf "$d"
worker env SITE_LANE_SECONDS=10 BATCH_MAP_RETRY_SLEEP=0   # (two claims at least: each builds its map, 2 to 3 s on a busy machine)
[[ $(sed -n 1p "$fx/maps" 2>/dev/null) == "statements/a.lean" && $(sed -n 2p "$fx/maps" 2>/dev/null) == "statements/a.lean statements/x1.lean" ]] ||
  fail "G12 a head pushed again between claims: the maps $(tr '\n' '|' < "$fx/maps" 2>/dev/null): $(grep -m3 'open batch' "$fx/err")"
# G13. The decision waited for (tools/writer_admission.py wait): the gate's workers (OMA_WAIT_POLL_SECONDS,
# OMA_WAIT_ONE_SHOT=1, SITE_LANE_WAIT at most 600) ask every 10-15 s, each on a connection of its own; default: every 2 s
# on one connection, as before. admission: open / closed from the store.
wsetup; switch site-gate "$ON"; switch publisher-lanes "$ON"
worker env SITE_LANE_SECONDS=2 SITE_LANE_WAIT=1200
IFS='|' read -r _ _ _ _ lw pl os < <(sed -n 1p "$fx/given-env")
[[ $lw == 600 && $pl == 10 && $os == 1 ]] || fail "G13 the claim's wait: SITE_LANE_WAIT $lw, poll $pl, one shot $os"
mkdir -p "$fx/pg"
cat > "$fx/pg/psql" <<'EOF'
#!/usr/bin/env bash
d=$(dirname "$0"); echo start >> "$d/log"
while IFS= read -r l; do
  case $l in
    '\echo '*) printf '%s\n' "${l#'\echo '}" ;;
    *outcome*) echo "ask $(date +%s.%N)" >> "$d/log"; echo pending ;;
    *admit_until*) cat "$d/adm" ;;
  esac
done
EOF
chmod +x "$fx/pg/psql"
wa() { rm -f "$fx/pg/log"; ( cd "$fx" && env -u OMA_WRITER_PG_URL PATH="$fx/pg:$PATH" "$@" python3 -I "$here/tools/writer_admission.py" wait site c1 "$(printf '%040d' 0)" 7 ); }
out=$(wa OMA_WAIT_POLL_SECONDS=3 OMA_WAIT_ONE_SHOT=1)
starts=$(grep -c start "$fx/pg/log"); asks=$(grep -c ask "$fx/pg/log")
# (the smallest gap between asks, but the last: a last ask at the wait's end comes whatever the poll, as before)
gaps=$(awk '/^ask/ { t[++n] = $2 } END { for (i = 2; i < n; i++) { g = t[i] - t[i - 1]; if (m == "" || g < m) m = g }; print m + 0 }' "$fx/pg/log")
[[ $out == timeout ]] && (( asks >= 3 && asks <= 4 && starts == asks )) && awk -v g="$gaps" 'BEGIN { exit !(g >= 2.9) }' ||
  fail "G13 gate wait: $out, $asks asks, $starts connections, smallest gap $gaps: $(tr '\n' ' ' < "$fx/pg/log")"
out=$(wa)
starts=$(grep -c start "$fx/pg/log"); asks=$(grep -c ask "$fx/pg/log")
[[ $out == timeout ]] && (( starts == 1 && asks >= 3 )) || fail "G13 default wait: $out, $asks asks, $starts connections"
echo t > "$fx/pg/adm"; out=$(cd "$fx" && env -u OMA_WRITER_PG_URL PATH="$fx/pg:$PATH" python3 -I "$here/tools/writer_admission.py" admission)
echo f > "$fx/pg/adm"; out2=$(cd "$fx" && env -u OMA_WRITER_PG_URL PATH="$fx/pg:$PATH" python3 -I "$here/tools/writer_admission.py" admission)
[[ $out == open && $out2 == closed ]] || fail "G13 admission: $out / $out2"
# G14. The lanes' switch turned off while a gate claim's offer waits (SITE_PUBLISHER_ONLY=1): the log says nothing is
# pushed (not "this landing pushes itself"), and nothing is
setup; switch publisher-lanes "$ON"; echo "$ON" > "$fx/repo/.github/publisher-lanes"; rm -rf "$PUB"; mkdir -p "$PUB"
echo "switchoff returned path-on-main" > "$PUB/answers"
echo "1 statements/n1.lean alice n1-statement" | claim
SITE_PUBLISHER_ONLY=1 run || fail "G14: $(tail -5 "$fx/err")"
grep -q "the lanes' switch went off: SITE_PUBLISHER_ONLY=1 (the site gate): this landing does not push to main, the files keep their place" "$fx/err" &&
  ! grep -q 'this landing pushes itself' "$fx/err" || fail "G14: the log: $(grep -m3 "switch went off\|pushes itself\|offer" "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%B main | head -1) == "lanes off (#98)" ]] && ! git --git-dir="$fx/origin.git" cat-file -e main:statements/n1.lean 2>/dev/null ||
  fail "G14: main: $(git --git-dir="$fx/origin.git" log -1 --format=%s main)"

# G15 (review round 3). A receipt another worker offered to the publisher, not decided yet (that worker's wait ran out
# and the site gave the receipt to another claim): the next worker, on another runner (an outbox of its own), neither
# checks it again nor offers it again; it keeps its place. The decision store answers, by receipt (number, path and
# blob), not by claim. Once the first row is decided (returned), the receipt is checked and offered again as before.
g15() {   # <outbox>: a gate claim of receipt 1 (statements/n1.lean), its wait 2 s
  echo "1 statements/n1.lean alice n1-statement" | claim
  SITE_PUBLISHER_ONLY=1 SITE_OUTBOX="$fx/$1" SITE_LANE_WAIT=2 run || fail "G15 $1: $(tail -5 "$fx/err")"
}
offers() { wc -l < "$PUB/offers.log" 2>/dev/null || echo 0; }
setup; switch publisher-lanes "$ON"; echo "$ON" > "$fx/repo/.github/publisher-lanes"; rm -rf "$PUB" "$fx/checks"; mkdir -p "$PUB"
g15 outbox-a.tsv
(( $(offers) == 1 )) && [[ $(reported 1) == defer* ]] || fail "G15 first worker: $(offers) offers, report $(reported 1)"
rm -f "$fx/checks"; g15 outbox-b.tsv
(( $(offers) == 1 )) && [[ ! -s $fx/checks && $(reported 1) == "defer offered to the publisher under another claim, not decided yet: tried again" ]] ||
  fail "G15 second worker: $(offers) offers, $(wc -l < "$fx/checks" 2>/dev/null) checks, report $(reported 1)"
grep -q ' 1$' "$PUB/site-offered.log" 2>/dev/null || fail "G15: the store not asked: $(cat "$PUB/site-offered.log" 2>/dev/null)"
# (the same just before the offer: the store's first answer missed it, e.g. the other worker offered meanwhile)
echo 1 > "$PUB/site_offered_blind"; rm -f "$fx/checks"; g15 outbox-c.tsv
(( $(offers) == 1 )) && [[ -s $fx/checks && $(reported 1) == "defer offered to the publisher under another claim, not decided yet: tried again" ]] ||
  fail "G15 at the offer: $(offers) offers, $(wc -l < "$fx/checks" 2>/dev/null) checks, report $(reported 1)"
# (decided: returned. The receipt is checked and offered again)
jq -c 'map_values(.returned = true)' "$PUB/rows.json" > "$PUB/rows.t" && mv "$PUB/rows.t" "$PUB/rows.json"
rm -f "$fx/checks"; g15 outbox-d.tsv
(( $(offers) == 2 )) && [[ -s $fx/checks ]] || fail "G15 after the return: $(offers) offers, report $(reported 1)"
# (without SITE_PUBLISHER_ONLY, a site lane or a shard: the store is not asked, as before)
rm -f "$PUB/site-offered.log"; echo "2 statements/n2.lean alice n2-statement" | claim
SITE_OUTBOX="$fx/outbox-e.tsv" SITE_LANE_WAIT=2 run || fail "G15 lane: $(tail -5 "$fx/err")"
[[ ! -e $PUB/site-offered.log ]] || fail "G15 lane: the store asked: $(cat "$PUB/site-offered.log")"

# G16 (review round 4). The decision store's lookup fails closed under SITE_PUBLISHER_ONLY=1: a lookup that fails (the
# store did not answer) is not "nothing pending". Before the checks: nothing checked, nothing offered, the receipt keeps
# its place ("offer lookup failed"). Just before the offer (the first lookup answered): checked, not offered, kept the
# same way. Without SITE_PUBLISHER_ONLY (a site lane, a shard): no lookup at all, the file lands as before.
# (a PUBLISHER_CLI of its own: site-offered fails from ask number $fx/so_fail on (so_asks: one line per ask), or answers
# with $fx/so_reply and exit 0 when that file exists, even empty (round 6: a zero-byte answer); the rest is the stub's)
cat > "$fx/so-cli" <<EOF
#!/usr/bin/env bash
if [[ \${1:-} == site-offered ]]; then
  echo ask >> "$fx/so_asks"
  if [[ -s $fx/so_fail ]] && (( \$(wc -l < "$fx/so_asks") >= \$(cat "$fx/so_fail") )); then
    cat > /dev/null; if [[ -e $fx/so_reply ]]; then cat "$fx/so_reply"; exit 0; fi; exit 1
  fi
fi
exec python3 -I "$here/tests/publisher_stub.py" "\$@"
EOF
chmod +x "$fx/so-cli"
g16() {   # <the failing ask, or empty> <SITE_PUBLISHER_ONLY> [<its answer, exit 0, maybe empty>]: receipt 1
          # (statements/n1.lean) claimed and run (G16_TWO=1: receipt 2, statements/n2.lean, with it), a fresh store.
          # Without an answer, the failing ask exits 1
  rm -rf "$PUB" "$fx/checks" "$fx/so_asks" "$fx/so_reply" "$fx/outbox-g16.tsv"; mkdir -p "$PUB"; printf '%s' "$1" > "$fx/so_fail"
  (( $# < 3 )) || printf '%b' "$3" > "$fx/so_reply"
  { echo "1 statements/n1.lean alice n1-statement"
    [[ ${G16_TWO:-} != 1 ]] || echo "2 statements/n2.lean alice n2-statement"; } | claim
  PUBLISHER_CLI="$fx/so-cli" SITE_PUBLISHER_ONLY=$2 SITE_OUTBOX="$fx/outbox-g16.tsv" SITE_LANE_WAIT=2 run ||
    fail "G16 $1 $2: $(tail -5 "$fx/err")"
}
asks() { if [[ -e $fx/so_asks ]]; then wc -l < "$fx/so_asks"; else echo 0; fi; }
setup; switch publisher-lanes "$ON"; echo "$ON" > "$fx/repo/.github/publisher-lanes"
g16 1 1
(( $(offers) == 0 && $(asks) == 1 )) && [[ ! -s $fx/checks && $(reported 1) == "defer offer lookup failed: tried again" ]] ||
  fail "G16 before the checks: $(asks) asks, $(offers) offers, $(wc -l < "$fx/checks" 2>/dev/null) checks, report $(reported 1)"
g16 2 1
(( $(offers) == 0 && $(asks) == 2 )) && [[ -s $fx/checks && $(reported 1) == "defer offer lookup failed: tried again" ]] ||
  fail "G16 before the offer: $(asks) asks, $(offers) offers, $(wc -l < "$fx/checks" 2>/dev/null) checks, report $(reported 1)"
# (review round 5: an answer with exit 0 but any line not a receipt number is a failed lookup too, the whole answer
# unused: malformed only ("garbage": not "nothing pending") and mixed ("1\ngarbage": not "1 pending"), both guards)
# (round 6: the answer ends with the line done; without it, an answer with exit 0 that is empty (zero bytes) or cut
# short ("1\n") failed too, never "nothing pending" or "1 pending", as does a blank line or a line after done)
for r in 'garbage' '1\ngarbage' '' '1\n' '1' 'done\n1\n' '1\n\ndone\n' '\ndone\n'; do
  g16 1 1 "$r"
  (( $(offers) == 0 && $(asks) == 1 )) && [[ ! -s $fx/checks && $(reported 1) == "defer offer lookup failed: tried again" ]] ||
    fail "G16 before the checks, answer '$r': $(asks) asks, $(offers) offers, $(wc -l < "$fx/checks" 2>/dev/null) checks, report $(reported 1)"
  g16 2 1 "$r"
  (( $(offers) == 0 && $(asks) == 2 )) && [[ -s $fx/checks && $(reported 1) == "defer offer lookup failed: tried again" ]] ||
    fail "G16 before the offer, answer '$r': $(asks) asks, $(offers) offers, $(wc -l < "$fx/checks" 2>/dev/null) checks, report $(reported 1)"
done
# (the control: both lookups answer, the receipt is checked and offered)
g16 "" 1
(( $(offers) == 1 && $(asks) == 2 )) && [[ -s $fx/checks ]] ||
  fail "G16 the store answering: $(asks) asks, $(offers) offers, report $(reported 1)"
# (round 6: an answer of done only, exit 0, is "nothing pending": at either ask, checked and offered)
for a in 1 2; do
  g16 $a 1 'done\n'
  (( $(offers) == 1 && $(asks) == 2 )) && [[ -s $fx/checks && $(reported 1) != "defer offer lookup failed"* ]] ||
    fail "G16 done only at ask $a: $(asks) asks, $(offers) offers, report $(reported 1)"
done
# (round 6, several receipts: an answer cut short ("1\n", exit 0) or empty keeps every receipt asked about in its
# place, at either ask; "1\ndone" keeps receipt 1 only, as offered elsewhere, and receipt 2 is checked and offered)
for r in '1\n' ''; do
  G16_TWO=1 g16 1 1 "$r"
  (( $(offers) == 0 && $(asks) == 1 )) && [[ ! -s $fx/checks && $(reported 1) == "defer offer lookup failed: tried again" &&
    $(reported 2) == "defer offer lookup failed: tried again" ]] ||
    fail "G16 two receipts before the checks, answer '$r': $(asks) asks, $(offers) offers, report $(reported 1) / $(reported 2)"
  G16_TWO=1 g16 2 1 "$r"
  (( $(offers) == 0 && $(asks) == 2 )) && [[ -s $fx/checks && $(reported 1) == "defer offer lookup failed: tried again" &&
    $(reported 2) == "defer offer lookup failed: tried again" ]] ||
    fail "G16 two receipts before the offer, answer '$r': $(asks) asks, $(offers) offers, report $(reported 1) / $(reported 2)"
done
G16_TWO=1 g16 1 1 '1\ndone\n'
(( $(offers) == 1 && $(asks) == 2 )) && [[ -s $fx/checks &&
  $(reported 1) == "defer offered to the publisher under another claim, not decided yet: tried again" &&
  $(reported 2) != "defer offer lookup failed"* && $(reported 2) != *"under another claim"* ]] ||
  fail "G16 two receipts, answer '1\\ndone': $(asks) asks, $(offers) offers, report $(reported 1) / $(reported 2)"
# (no SITE_PUBLISHER_ONLY, a store that would fail every ask: never asked, the lane checks and lands as before)
g16 1 ""
(( $(asks) == 0 )) && [[ -s $fx/checks && $(reported 1) != "defer offer lookup failed"* ]] ||
  fail "G16 lane: $(asks) asks, $(wc -l < "$fx/checks" 2>/dev/null) checks, report $(reported 1)"

# G8. The workflows, as parsed: batch-pr.yml's gate job, the batch job and the split's claim not for lane=gate, the
# loop's shard 0 starting it; site-gate.yml's jobs and its workers' environment.
mkdir -p "$fx/wf"
python3 -I - "$here/.github/workflows/batch-pr.yml" "$here/.github/workflows/site-gate.yml" "$fx/wf" <<'PY' || fail "G8: the workflows"
import json, re, sys, yaml
w = yaml.safe_load(open(sys.argv[1])); J = w["jobs"]
def ev(expr, lane, var, repo="lefttosolve2/open-math-agents"):
    e = expr.strip(); assert e.startswith("${{") and e.endswith("}}"), e
    py = re.sub(r"!(?!=)", " not ", e[3:-2].strip().replace("&&", " and ").replace("||", " or "))
    py = py.replace("github.repository", "G").replace("inputs.lane", "I").replace("vars.RENTED_RUNNER_LABEL", "V").replace("vars.SITE_LANE_SPLIT", "S")
    for k, v in (("inputs.pr", "P"), ("inputs.dry_run", "D"), ("inputs.credit_only", "C"), ("inputs.site_release", "R")):
        py = py.replace(k, v)
    o = var.get("other", "")
    return eval(py, {"G": repo, "I": lane, "V": var.get("V", ""), "S": var.get("S", ""), "P": o == "pr" and "12", "D": o == "dry_run",
                     "C": o == "credit_only", "R": o == "site_release" and "5"})
on = {"S": "1", "V": "lts-rented"}
for lane in ("", "site-0", "gate"):
    for split in ({}, on):
        for other in ("", "pr", "dry_run", "credit_only", "site_release"):
            var = dict(split, other=other)
            b, c, g = bool(ev(J["batch"]["if"], lane, var)), bool(ev(J["site_claim"]["if"], lane, var)), bool(ev(J["gate"]["if"], lane, var))
            # (review round 2: the gate's workers never for a run with pr, dry_run, credit_only or site_release: the
            # batch job runs then, and its input check refuses the run before anything is claimed)
            assert g is (lane == "gate" and not other), (lane, var, g)
            assert not any(ev(J[j]["if"], lane, var, "someone/open-math-agents") for j in ("batch", "site_claim", "gate")), ("a fork", lane, var)
            assert not (lane == "gate" and c), ("lane=gate never runs the split's claim", var)
            if lane == "gate":
                # (review round 3: the site lane split on too: refused by the input check, never skipped silently)
                assert b is bool(other), (lane, var, b)
            elif not other:
                assert b is (not (lane and split)), (lane, var, b)
ask = [x for x in J["batch"]["steps"] if x.get("name") == "The site lane asked for"][0]
assert ask["if"] == "${{ inputs.lane }}", ask
open(f"{sys.argv[3]}/ask.sh", "w").write(ask["run"])
names_b = [x.get("name") for x in J["batch"]["steps"]]
# (nothing before the input check claims, offers or checks out: only the runner guards)
assert names_b.index("The site lane asked for") <= 3 and all("uses" not in x for x in J["batch"]["steps"][:names_b.index("The site lane asked for")]), names_b[:5]
g = J["gate"]
assert g["uses"] == "./.github/workflows/site-gate.yml" and g["secrets"] == {"OMA_WRITER_PG_URL": "${{ secrets.OMA_WRITER_PG_URL }}"}, g
assert g["permissions"] == {"contents": "write", "pull-requests": "read", "id-token": "write", "actions": "write"}, g["permissions"]
start = [s for s in J["batch"]["steps"] if s.get("name") == "Start the site lanes"][0]
assert start["env"]["GATE_WORKERS"] == "${{ vars.SITE_GATE_WORKERS || '0' }}" and "for lane in $lanes $gate $mirror; do" in start["run"] and "for l in $SITE_LANES; do" in start["run"], start
s = yaml.safe_load(open(sys.argv[2]))
assert list(s[True]) == ["workflow_call"], s[True]   # (called only: the site takes batch-pr.yml's OIDC token alone)
S = s["jobs"]; assert set(S) == {"plan", "worker", "next"}, set(S)
for j in S.values():
    assert j["runs-on"] == "ubuntu-latest", j
wk = S["worker"]
assert wk["if"] == "${{ needs.plan.outputs.on == '1' }}" and wk["strategy"]["matrix"]["worker"] == "${{ fromJSON(needs.plan.outputs.workers) }}", wk
# (review round 2: the runner cap, as the matrix's max-parallel too)
assert wk["strategy"]["max-parallel"] == "${{ fromJSON(needs.plan.outputs.max) }}" and S["plan"]["outputs"]["max"] == "${{ steps.plan.outputs.max }}", wk["strategy"]
plan = [x for x in S["plan"]["steps"] if x.get("id") == "plan"][0]; pe = plan["env"]
# (review round 3: the plan reads the publisher's admission before it starts any worker)
assert pe["OMA_WRITER_PG_URL"] == "${{ secrets.OMA_WRITER_PG_URL }}" and "tools" in S["plan"]["steps"][0]["with"]["sparse-checkout"].split(), S["plan"]["steps"][0]
assert pe["MAX"] == "${{ vars.SITE_GATE_MAX || '20' }}" and pe["RUNNERS"] == "${{ vars.SITE_GATE_RUNNER_LIMIT || '' }}" and pe["RESERVE"] == "${{ vars.SITE_GATE_RESERVE || '21' }}", pe
assert wk["strategy"]["fail-fast"] is False and wk["timeout-minutes"] <= 360, wk
env = wk["env"]; assert env["CHECK_MEM"] == "6G" and env["LANES"] == "${{ vars.SITE_GATE_LANES || '2' }}", env
steps = {x.get("name") or x.get("uses"): x for x in wk["steps"]}
claims = steps["Claims"]; ce = claims["env"]
txt = json.dumps(wk)
# stock Lean, no checking server, no hard switch set anywhere in the worker
assert ce["SITE_REMOTE_WAVES"] == "0" and ce["SITE_REMOTE_ACCEPT"] == "check", ce
assert "LEANFAST" not in txt and not re.search(r'"(OMA_NO_LOCAL_CHECKS|SITE_NO_LOCAL_LEAN)"\s*:', txt), "the worker sets a no-Lean switch or the checking server"
# (the decision store reachable, as every landing step of batch-pr.yml: tests/test_publisher_lanes.sh)
assert "OMA_WRITER_PG_URL" in ce and "OMA_WRITER_PG_CA_PEM" in ce and "OMA_WRITER_PG_CA_FILE" in claims["run"], ce
assert "SITE_LANE_GATE=1" in claims["run"] and "bash tools/site_lane.sh" in claims["run"] and "SITE_DEADLINE_AFTER_LOOP=$after" in claims["run"], claims["run"]
# (the queue's floor from its variable, never a constant in the run)
assert ce["SITE_LANE_MIN_QUEUED"] == "${{ vars.SITE_GATE_MIN_QUEUED || '1' }}" and "SITE_LANE_MIN_QUEUED=" not in claims["run"], claims["run"]
assert claims["timeout-minutes"] == 335 and ce["GATE_MINUTES"] == "${{ vars.SITE_GATE_MINUTES || '320' }}", claims
clamp = [l for l in claims["run"].splitlines() if "GATE_MINUTES =~" in l]
assert len(clamp) == 1, clamp
open(f"{sys.argv[3]}/clamp.sh", "w").write(clamp[0] + '\necho "$GATE_MINUTES"\n')
open(f"{sys.argv[3]}/stagger.sh", "w").write(steps["Stagger"]["run"])
assert steps["Stagger"]["env"]["N"] == "${{ strategy.job-total }}", steps["Stagger"]
# setup once: the Lean tree from main's cache (fail on a miss), the clone of main, the open-batch map restored (never saved)
# a refused checkout of main is done again, twice, each time only after the one before failed; the third failure fails the job
for j in ("plan", "worker"):
    co = [x for x in S[j]["steps"] if x.get("uses", "").startswith("actions/checkout@")]
    assert len(co) == 3 and all(x["with"] == co[0]["with"] and x["env"]["GIT_HTTP_MAX_RETRIES"] == "3" and x["env"]["GIT_HTTP_RETRY_AFTER"] == "60" for x in co), (j, co)
    assert [x.get("continue-on-error") for x in co] == [True, True, None], (j, co)
    assert [x.get("if") for x in co] == [None, "${{ steps.co1.outcome == 'failure' }}", "${{ steps.co2.outcome == 'failure' }}"], (j, co)
uses = [x.get("uses", "") for x in wk["steps"]]
assert not any("cache/save" in u for u in uses), uses
assert any("lean-mnt-v1-" in str(x.get("with", {}).get("key", "")) and x["with"].get("fail-on-cache-miss") is True for x in wk["steps"])
assert all(re.search(r"@[0-9a-f]{40}$", u) for u in uses if u), uses
names = [x.get("name") or x.get("uses") for x in wk["steps"]]
assert names.index("Stock Lean on this runner") < names.index("Main with history, for the checks and the landing") < names.index("Claims"), names
open(f"{sys.argv[3]}/plan.sh", "w").write(plan["run"])
open(f"{sys.argv[3]}/guard.sh", "w").write(steps["Stock Lean on this runner"]["run"])
nx = S["next"]
assert nx["if"] == "${{ !cancelled() && needs.plan.outputs.on == '1' }}" and nx["permissions"] == {"actions": "write"}, nx
assert "-f lane=gate" in nx["steps"][0]["run"]
PY
# G9. site-gate.yml's plan, run: workers only with SITE_GATE_WORKERS over 0, the gate's and the publisher's switches on,
# SITE_NO_LOCAL_LEAN off, and the queue not short; its matrix [0..N-1], at most 256. The worker's guard: hosted only.
plan() {   # <gate line|none> <lanes line|none> then NAME=value...: the plan's outputs in $fx/po
  local g=$1 l=$2; shift 2; rm -rf "$fx/pw"; mkdir -p "$fx/pw/.github"; : > "$fx/po"
  [[ $g == none ]] || echo "$g" > "$fx/pw/.github/site-gate"; [[ $l == none ]] || echo "$l" > "$fx/pw/.github/publisher-lanes"
  mkdir -p "$fx/pw/tools"; printf 'print(open("%s/adm").read().strip())\n' "$fx" > "$fx/pw/tools/writer_admission.py"
  [[ -f $fx/adm ]] || echo open > "$fx/adm"
  RC=0; ( cd "$fx/pw" && env -u OMA_NO_LOCAL_CHECKS GITHUB_OUTPUT="$fx/po" SITE="$OMA_SITE" WORKERS=3 NOLOCAL_VAR= MIN_QUEUED=1 MAX=20 RUNNERS=60 RESERVE=21 OMA_WRITER_PG_URL=postgres://stub "$@" bash -e "$fx/wf/plan.sh" ) > "$fx/out" 2>&1 || RC=$?
}
po() { sed -n "s/^$1=//p" "$fx/po"; }
echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"
plan "$ON" "$ON"; [[ $RC == 0 && $(po on) == 1 && $(po workers) == "[0,1,2]" && $(po t0) =~ ^[0-9]+$ ]] || fail "G9 on: rc $RC $(cat "$fx/po") $(cat "$fx/out")"
# (review round 2: the runner cap: min(SITE_GATE_WORKERS, SITE_GATE_MAX 20, SITE_GATE_RUNNER_LIMIT - SITE_GATE_RESERVE (21
# at least)), 256 at most, the matrix's max-parallel too; no runner limit set, or no room left: no worker)
for c in "900 20 60 21 20" "900 100 60 21 39" "900 100 60 5 39" "900 100 60 30 30" "7 100 60 21 7" "900 300 1000 21 256" "900 x 1000 21 20"; do
  read -r wn mx rn rs want <<< "$c"
  plan "$ON" "$ON" WORKERS="$wn" MAX="$mx" RUNNERS="$rn" RESERVE="$rs"
  [[ $(po on) == 1 && $(po workers) == "$(jq -nc --argjson n "$want" '[range($n)]')" && $(po max | tail -1) == "$want" ]] || fail "G9 cap ($c): on $(po on), max $(po max | tail -1), $(po workers | cut -c1-40)"
done
# (throughput step 2) the reserve's floor grows by one for each site lane past two (SITE_LANE_COUNT, 1..7)
for c in "6 21 35" "7 21 34" "6 30 30" "4 21 37" "junk 21 39" "9 21 35" "1 21 39"; do
  read -r ln rs want <<< "$c"
  plan "$ON" "$ON" WORKERS=900 MAX=100 RUNNERS=60 RESERVE="$rs" LANE_COUNT="$ln"
  [[ $(po on) == 1 && $(po max | tail -1) == "$want" ]] || fail "G9 lanes ($c): on $(po on), max $(po max | tail -1)"
done
# (review round 3) under the site lane split a lane past two holds two hosted runners: two each
for c in "6 21 31" "3 21 37" "2 21 39" "6 40 20" "junk 21 39"; do
  read -r ln rs want <<< "$c"
  plan "$ON" "$ON" WORKERS=900 MAX=100 RUNNERS=60 RESERVE="$rs" LANE_COUNT="$ln" SPLIT=1
  [[ $(po on) == 1 && $(po max | tail -1) == "$want" ]] || fail "G9 split lanes ($c): on $(po on), max $(po max | tail -1)"
done
plan "$ON" "$ON" WORKERS=900 RUNNERS=; [[ $(po on) == 0 && $(po max | tail -1) == 1 ]] && grep -q 'SITE_GATE_RUNNER_LIMIT .* is not set' "$fx/out" || fail "G9 no runner limit: $(cat "$fx/po") $(cat "$fx/out")"
plan "$ON" "$ON" WORKERS=900 RUNNERS=20; [[ $(po on) == 0 ]] && grep -q 'no runner to spare' "$fx/out" || fail "G9 no room: $(cat "$fx/out")"
plan "$ON" "$ON" WORKERS=900 RUNNERS=abc; [[ $(po on) == 0 ]] || fail "G9 RUNNERS=abc"
# (review round 3: SITE_GATE_MAX 0 says so; the publisher's admission not open, or no decision store: no worker)
plan "$ON" "$ON" WORKERS=900 MAX=0; [[ $(po on) == 0 ]] && grep -q 'SITE_GATE_MAX is 0' "$fx/out" || fail "G9 MAX=0: $(cat "$fx/out")"
for a in closed ""; do
  echo "$a" > "$fx/adm"; plan "$ON" "$ON"
  [[ $(po on) == 0 && $(po workers) == "[]" ]] && grep -q "the publisher's admission is not open" "$fx/out" || fail "G9 admission '$a': $(cat "$fx/po") $(cat "$fx/out")"
done
echo open > "$fx/adm"
plan "$ON" "$ON" OMA_WRITER_PG_URL=; [[ $(po on) == 0 ]] && grep -q 'no decision store' "$fx/out" || fail "G9 no store: $(cat "$fx/out")"
plan "$ON" "$ON"; [[ $(po on) == 1 ]] || fail "G9 admission open: $(cat "$fx/out")"
# (the claims' end: at most 325 minutes, 10 under the Claims step's 335-minute timeout)
for gm in 340 330 326 325 300 abc; do
  got=$(GATE_MINUTES=$gm bash "$fx/wf/clamp.sh")
  case $gm in 325|300) want=$gm ;; *) want=320 ;; esac
  [[ $got == "$want" ]] || fail "G9 GATE_MINUTES=$gm: $got (want $want)"
done
# (the stagger spread over N: S x i while that spans 600 s at most, else i x 600 / N: never many workers at the cap)
mkdir -p "$fx/sl"; printf '#!/usr/bin/env bash\necho "$1" >> "%s/sl/d"\n' "$fx" > "$fx/sl/sleep"; chmod +x "$fx/sl/sleep"
st() { rm -f "$fx/sl/d"; PATH="$fx/sl:$PATH" W=$1 N=$2 S=$3 bash -e "$fx/wf/stagger.sh" > /dev/null 2>&1; cat "$fx/sl/d" 2>/dev/null; }
for c in "3 4 15 45" "0 100 15 0" "40 100 15 240" "60 100 15 360" "99 100 15 594" "39 40 15 585" "255 256 15 597"; do
  read -r w n sv want <<< "$c"; got=$(st "$w" "$n" "$sv")
  [[ $got == "$want" ]] || fail "G9 stagger worker $w of $n (S $sv): ${got:-none}s, want ${want}s"
done
# (batch-pr.yml's input check: a lane with pr, dry_run, credit_only or site_release is refused, the gate's too)
for c in "gate 1" "site-0 1" "gate -" "site-0 -"; do
  read -r ln ot <<< "$c"; [[ $ot == - ]] && ot=""
  RC=0; LANE=$ln OTHER=$ot SITE_LANES="site-0 site-1" bash -e "$fx/wf/ask.sh" > "$fx/out" 2>&1 || RC=$?
  case "$ln $ot" in
    "site-0 ") (( RC == 0 )) || fail "G9 input check $c: $RC" ;;
    *" 1") (( RC == 1 )) && grep -q 'a lane runs alone' "$fx/out" || fail "G9 input check $c: rc $RC $(cat "$fx/out")" ;;
    *) (( RC == 1 )) || fail "G9 input check $c: rc $RC" ;;
  esac
done
for c in "none|$ON" "$ON|none" "off 4102444800|$ON" "use 1000|$ON" "$ON|use 1000" "$ON|off 4102444800"; do
  plan "${c%%|*}" "${c#*|}"; [[ $RC == 0 && $(po on) == 0 && $(po workers) == "[]" ]] || fail "G9 off ($c): $(cat "$fx/po")"
done
plan "$ON" "$ON" WORKERS=0; [[ $(po on) == 0 ]] || fail "G9 WORKERS=0"
plan "$ON" "$ON" WORKERS=abc; [[ $(po on) == 0 ]] || fail "G9 WORKERS=abc"
plan "$ON" "$ON" NOLOCAL_VAR=1; [[ $(po on) == 0 ]] && grep -q 'SITE_NO_LOCAL_LEAN is on' "$fx/out" || fail "G9 SITE_NO_LOCAL_LEAN: $(cat "$fx/out")"
plan "$ON" "$ON" OMA_NO_LOCAL_CHECKS=1; [[ $(po on) == 0 ]] || fail "G9 OMA_NO_LOCAL_CHECKS"
echo '{"queued": 0}' > "$MOCK_SITE/counts.json"
plan "$ON" "$ON"; [[ $(po on) == 0 ]] && grep -q '0 receipts queued' "$fx/out" || fail "G9 an empty queue: $(cat "$fx/out")"
for k in "KIND=github-hosted" "KIND=self-hosted" "KIND=github-hosted OMA_NO_LOCAL_CHECKS=1"; do
  # shellcheck disable=SC2086
  RC=0; env -u OMA_NO_LOCAL_CHECKS $k bash -e "$fx/wf/guard.sh" > "$fx/out" 2>&1 || RC=$?
  if [[ $k == "KIND=github-hosted" ]]; then (( RC == 0 )) || fail "G9 guard $k: $RC"; else (( RC == 1 )) && grep -q '^::error title=site-gate::' "$fx/out" || fail "G9 guard $k: rc $RC"; fi
done

if (( FAILS )); then echo "$FAILS failure(s)" >&2; exit 1; fi
echo "test_site_gate: ok"
