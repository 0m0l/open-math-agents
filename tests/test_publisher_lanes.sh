#!/usr/bin/env bash
# PB4 (.github/publisher-lanes): the lanes' shared pieces in tools/batch_lib.sh, against a stubbed decision-store CLI
# (tools/writer_admission.py offer-lane / wait): the control file's reading, an offer and its wait (merged, returned,
# timeout, a refused offer, conflict and a store that fails for a moment), the [site] subject of the publisher's
# aggregated commit, and the site handoff's outbox (written before the offer, replayed idempotently by claim and entry
# hash, a lost reply from the site sent again, compaction). Run: bash tests/test_publisher_lanes.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
WS="$fx/ws"; BC="$fx/bc"; ROOT=$here; mkdir -p "$BC"
git init -q -b main "$WS"; echo x > "$WS/x"; git -C "$WS" add -A; git -C "$WS" commit -qm base
source "$here/tools/batch_lib.sh"

# --- the control file -------------------------------------------------------------------------------------------------
ctl() { mkdir -p "$WS/.github"; if [[ $1 == none ]]; then git -C "$WS" rm -q -f --ignore-unmatch .github/publisher-lanes; else printf '%s\n' "$1" > "$WS/.github/publisher-lanes"; git -C "$WS" add -A; fi; git -C "$WS" commit -qm ctl --allow-empty; }
ctl none;                                    ! publisher_lanes_on HEAD || fail "no control file: on"
ctl "use $(( $(date +%s) + 3600 ))";         publisher_lanes_on HEAD || fail "use <future>: off"
ctl "use $(( $(date +%s) - 1 ))";            ! publisher_lanes_on HEAD || fail "use <past>: on"
ctl "off $(( $(date +%s) + 3600 ))";         ! publisher_lanes_on HEAD || fail "off: on"
ctl "shadow $(( $(date +%s) + 3600 ))";      ! publisher_lanes_on HEAD || fail "shadow: on"
ctl "use soon";                              ! publisher_lanes_on HEAD || fail "use <garbage>: on"
! publisher_lanes_on "" || fail "no commit: on"

# --- offer and wait, with a scripted CLI --------------------------------------------------------------------------------
# $fx/offer: offer-lane's answer; $fx/waits: one answer per wait (none left: timeout); every call logged
cat > "$fx/cli.sh" <<EOF
#!/usr/bin/env bash
echo "\$*" >> "$fx/calls"
case \$1 in
  offer-lane) [[ -f \$6 ]] || { echo "no request" >&2; exit 2; }; cat "$fx/offer" ;;
  wait) a=\$(head -1 "$fx/waits" 2>/dev/null); sed -i 1d "$fx/waits" 2>/dev/null; [[ \$a == FAIL ]] && exit 1; echo "\${a:-timeout}" ;;
esac
EOF
chmod +x "$fx/cli.sh"; export PUBLISHER_CLI="bash $fx/cli.sh" LANE_WAIT_SLICE=1
echo '{"files": []}' > "$fx/req.json"
ow() { : > "$fx/calls"; printf '%s\n' "$1" > "$fx/offer"; printf '%s' "$2" > "$fx/waits"; lane_offer_wait batch 7 "$(printf 'a%.0s' {1..40})" 2026-12-01T00:00:00Z "$fx/req.json" "${3:-30}"; }
M=$(printf 'b%.0s' {1..40}); M=${M//b/0}; M=1${M:1}
[[ $(ow acknowledged "merged $M"$'\n') == "merged $M" ]] || fail "merged: $(ow acknowledged "merged $M"$'\n')"
grep -q "^offer-lane batch 7 a\{40\} 2026-12-01T00:00:00Z $fx/req.json$" "$fx/calls" || fail "offer-lane arguments: $(cat "$fx/calls")"
grep -q "^wait batch 7 a\{40\} 1$" "$fx/calls" || fail "wait arguments (slice): $(cat "$fx/calls")"
[[ $(ow acknowledged $'returned inputs: proofs/x.lean on main\n') == "returned inputs: proofs/x.lean on main" ]] || fail "returned"
# A one-second replay can start just before a clock tick. It still gets one decision read.
: > "$fx/calls"; replay_key=$(printf 'a%.0s' {1..40})
[[ $(lane_wait site c1 "$replay_key" 0) == timeout && ! -s $fx/calls ]] || fail "zero wait budget"
[[ $(
  date() { if [[ -e $fx/tick ]]; then echo 101; else touch "$fx/tick"; echo 100; fi; }
  printf 'merged 11=%s\n' "$M" > "$fx/waits"
  lane_wait site c1 "$replay_key" 1
) == "merged 11=$M" && $(cat "$fx/calls") == "wait site c1 $replay_key 1" ]] || fail "one-second replay missed its first read"
# Only the retry sleeps advance this clock. A third wait would return instead of timing out.
[[ $(
  now=0
  date() { echo "$now"; }
  sleep() { now=$((now + $1)); }
  ow acknowledged $'timeout\ntimeout\nreturned over-budget\n' 2
) == timeout ]] || fail "timeout"
[[ $(awk '$1 == "wait" {print $NF}' "$fx/calls") == $'1\n1' ]] || fail "timeout: expected two one-second waits: $(cat "$fx/calls")"
[[ $(ow acknowledged "timeout"$'\n'"merged $M"$'\n') == "merged $M" ]] || fail "merged after a slice timed out"
[[ $(ow acknowledged $'FAIL\ngarbage\n'"merged $M"$'\n' 30) == "merged $M" ]] || fail "a failing store is asked again within the budget"
for d in full closed retry; do [[ $(ow "$d" "") == "refused $d" ]] || fail "offer $d"; ! grep -q '^wait' "$fx/calls" || fail "offer $d: waited"; done
[[ $(ow "" "") == "refused error" ]] || fail "offer printing nothing"
[[ $(ow conflict "merged $M"$'\n') == "merged $M" ]] || fail "conflict: the stored row is waited for"
[[ $(ow merged "merged $M"$'\n') == "merged $M" ]] || fail "decided already: its commit read by wait"
[[ $(ow acknowledged $'merged nonsense\n'"merged $M"$'\n') == "merged $M" ]] || fail "a merged line without a commit id is not believed"
# Round 12: a [site] set's answer is per receipt ("<seq>=<commit>" or "<seq>=returned:<reason>"), one landed at least;
# a19d591's "merged <c1> [<c2> ...]" (no receipt named) is not believed for [site] any more
osw() { : > "$fx/calls"; printf '%s\n' acknowledged > "$fx/offer"; printf '%s' "$1" > "$fx/waits"; lane_offer_wait site c1 "$(printf 'a%.0s' {1..40})" 2026-12-01T00:00:00Z "$fx/req.json" "${2:-30}"; }
[[ $(osw "merged 11=$M 12=returned:path-on-main"$'\n') == "merged 11=$M 12=returned:path-on-main" ]] || fail "site: per receipt"
[[ $(osw "merged $M"$'\n'"merged 11=$M"$'\n') == "merged 11=$M" ]] || fail "site: a bare commit list believed"
[[ $(osw "merged 11=returned:lint"$'\n' 2) == timeout ]] || fail "site: merged with nothing landed believed"

# --- the publisher's aggregated [site] subject ---------------------------------------------------------------------------
[[ $(site_subject_claims '[site] 3 files (claim c12)') == c12 ]] || fail "one claim"
[[ $(site_subject_claims '[site] 9 files (claims c12 c13 c140)') == c12,c13,c140 ]] || fail "several claims"
[[ -z $(site_subject_claims '[site] 9 files (claims c12 x13)') && -z $(site_subject_claims 'fix (#12)') && -z $(site_subject_claims '[site] 2 files (claim c1) extra') ]] ||
  fail "not a landing subject"

# --- the outbox -------------------------------------------------------------------------------------------------------------
export SITE_OUTBOX="$fx/outbox.tsv"
E1=$(printf 'e1' | sha256sum | cut -d' ' -f1); E2=$(printf 'e2' | sha256sum | cut -d' ' -f1); E3=$(printf 'e3' | sha256sum | cut -d' ' -f1)
K1=$(printf '%040d' 1); K2=$(printf '%040d' 2)
# (the publisher's commit the store names: in this clone, with each receipt's Receipt: line and file, as the replay
# checks them there before it believes a landing (round 4))
mkdir -p "$WS/statements" "$WS/proofs"; echo a > "$WS/statements/a.lean"; echo pa > "$WS/proofs/a.lean"
git -C "$WS" add statements/a.lean proofs/a.lean
git -C "$WS" commit -qm "[site] 2 files (claims c1 c3)"$'\n\n'"Receipt: 11 statements/a.lean h $E1"$'\n'"Receipt: 12 proofs/a.lean h $E2"$'\n'"Receipt: 21 statements/a.lean h $E1"$'\n'"Receipt: 22 proofs/a.lean h $E2"
M=$(git -C "$WS" rev-parse HEAD)
printf '%s\n' "11 $E1 statements/a.lean" "12 $E2 proofs/a.lean" | outbox_put offered c1 "$K1" - || fail "outbox_put"
printf '%s\n' "13 $E3 proofs/b.lean" | outbox_put offered c2 "$K2" - || fail "outbox_put c2"
[[ $(outbox_offered_elsewhere c9 "$E1") == "c1 $K1" ]] || fail "offered elsewhere: $(outbox_offered_elsewhere c9 "$E1")"
[[ -z $(outbox_offered_elsewhere c1 "$E1") ]] || fail "offered by the same claim is not elsewhere"
[[ -z $(outbox_offered_elsewhere c9 -) ]] || fail "no entry hash: nothing matched"
# the site (queue_api, the caller's): $fx/site: "lost" (the reply lost: no answer, the report applied), else answers
# ok true for every seq, except the seqs in $fx/gone (no longer held by that claim: ok false). Applied reports in sitelog.
queue_api() {
  local m; m=$(head -1 "$fx/site" 2>/dev/null); sed -i 1d "$fx/site" 2>/dev/null
  jq -c '.' <<< "$1" >> "$fx/sitelog"
  [[ $m == lost ]] && return 1
  jq -c --slurpfile g <(cat "$fx/gone" 2>/dev/null) '{results: [.results[] | {seq, ok: (.seq as $s | $g | any(. == $s) | not)}]}' <<< "$1"
}
: > "$fx/gone"; : > "$fx/sitelog"
# c1's row merged in the store, c2's not decided yet; the first report's reply is lost
printf '%s\n' "merged 11=$M 12=$M" timeout > "$fx/waits"; echo lost > "$fx/site"
outbox_replay 1
[[ $(outbox_latest | awk -F'\t' '$3 == "c1" { print $2 }' | sort -u) == merged ]] || fail "replay 1: c1 merged, not yet acknowledged: $(outbox_latest)"
[[ $(outbox_latest | awk -F'\t' '$3 == "c2" { print $2 }') == offered ]] || fail "replay 1: c2 still offered"
[[ $(jq -c 'select(.claim == "c1") | .results' "$fx/sitelog") == "[{\"seq\":11,\"outcome\":\"landed\",\"sha\":\"$M\"},{\"seq\":12,\"outcome\":\"landed\",\"sha\":\"$M\"}]" ]] ||
  fail "the landing reported under its claim: $(cat "$fx/sitelog")"
# replay 2: the same report again (the site answers ok to the same landing), c2 returned by the store
printf '%s\n' "returned filed later" > "$fx/waits"; : > "$fx/site"; : > "$fx/sitelog"
outbox_replay 1
grep -q "	reported	c1	" "$SITE_OUTBOX" 2>/dev/null && fail "replay 2: compaction left a reported row"
[[ -z $(outbox_latest | awk -F'\t' '$3 == "c1"') ]] || fail "replay 2: c1 still open: $(outbox_latest)"
[[ $(wc -l < "$fx/sitelog") == 1 ]] || fail "replay 2: one report"
# compacted: nothing open is left, and a third replay asks nothing of anyone
[[ ! -s $SITE_OUTBOX ]] || fail "compaction: $(cat "$SITE_OUTBOX")"
: > "$fx/calls"; : > "$fx/sitelog"; outbox_replay 1
[[ ! -s $fx/calls && ! -s $fx/sitelog ]] || fail "replay 3 did something: $(cat "$fx/calls" "$fx/sitelog")"
# the same (claim, entry) offered twice (an offer repeated after a lost answer) is one row; merged under one claim, a seq
# the site no longer holds there is handed to the claim that holds it now (ok false), never reported twice
printf '%s\n' "21 $E1 statements/a.lean" | outbox_put offered c3 "$K1" -
printf '%s\n' "21 $E1 statements/a.lean" | outbox_put offered c3 "$K1" -
printf '%s\n' "22 $E2 proofs/a.lean" | outbox_put merged c3 "$K1" "$M"
[[ $(outbox_latest | wc -l) == 2 ]] || fail "one row per (claim, seq, entry): $(outbox_latest)"
echo 22 > "$fx/gone"; printf '%s\n' "merged 21=$M 22=$M" > "$fx/waits"; : > "$fx/site"; : > "$fx/sitelog"; : > "$fx/calls"
outbox_replay 1
[[ $(grep -c '^wait site c3 ' "$fx/calls") == 1 ]] || fail "one wait per (claim, key): $(cat "$fx/calls")"
[[ $(outbox_latest | wc -l) == 0 && $(grep -c . "$fx/sitelog") == 1 ]] || fail "handed / reported: $(outbox_latest) / $(cat "$fx/sitelog")"
[[ $(tail -2 "$SITE_OUTBOX" 2>/dev/null | wc -l) == 0 ]] || fail "compaction after handing"
# an offered row the store cannot answer for is kept, then expires after SITE_OUTBOX_HOURS
printf '%s\n' "31 $E3 proofs/c.lean" | outbox_put offered c4 "$K2" -
: > "$fx/waits"; outbox_replay 1
[[ $(outbox_latest | awk -F'\t' '{ print $2 }') == offered ]] || fail "undecided: kept"
sed -i "s/^[0-9]*\t/1\t/" "$SITE_OUTBOX"; outbox_replay 1
[[ ! -s $SITE_OUTBOX ]] || fail "expired: $(cat "$SITE_OUTBOX")"
# The lane's overlap (tools/site_lane.sh SITE_LANE_OVERLAP=1): a claim still running in the other slot is named in
# SITE_OUTBOX_LIVE; the replay leaves its rows alone (it reports, credits and settles them itself: a replay racing it
# would send its report twice, or answer its settle, and its credit would be recorded owed), and takes them once that
# claim's run is over. Other claims' rows are replayed as always.
rm -f "$SITE_OUTBOX"; mkdir -p "$fx/live"; echo c8 > "$fx/live/2"
printf '%s\n' "81 $E1 statements/a.lean" | outbox_put merged c8 "$K1" "$M"
printf '%s\n' "91 $E2 proofs/a.lean" | outbox_put merged c9 "$K2" "$M"
: > "$fx/site"; : > "$fx/sitelog"; : > "$fx/gone"
SITE_OUTBOX_LIVE="$fx/live" outbox_replay 1
[[ $(jq -r '.claim' "$fx/sitelog" | tr '\n' ' ') == "c9 " ]] || fail "live claim: replayed: $(cat "$fx/sitelog")"
[[ $(outbox_latest | awk -F'\t' '{ print $3, $2 }' | tr '\n' ' ') == "c8 merged " ]] || fail "live claim: its row: $(outbox_latest)"
rm -f "$fx/live/2"; : > "$fx/sitelog"
SITE_OUTBOX_LIVE="$fx/live" outbox_replay 1
[[ $(jq -r '.claim' "$fx/sitelog" | tr '\n' ' ') == "c8 " && -z $(outbox_latest) ]] || fail "live claim over: not replayed: $(cat "$fx/sitelog") / $(outbox_latest)"
# Round 12: the replay believes each receipt's own decision, and only in a commit that is its landing (its Receipt: line,
# the file there, changed against the first parent). a19d591 took every offered receipt of the set as landed in any
# commit of the answer whose message named it and whose tree held the path: a receipt returned while a sibling landed,
# or one whose bytes an earlier commit brought, was reported landed.
git -C "$WS" commit -q --allow-empty -m "[site] 1 files (claim c7)"$'\n\n'"Receipt: 72 proofs/a.lean h $E2"$'\n'"Receipt: 71 statements/a.lean h $E1"
M2=$(git -C "$WS" rev-parse HEAD)   # (names 71 and 72, changes neither file: both came with $M)
rm -f "$SITE_OUTBOX"; : > "$fx/site"; : > "$fx/sitelog"; : > "$fx/gone"
printf '%s\n' "11 $E1 statements/a.lean" "12 $E2 proofs/a.lean" "13 $E3 proofs/b.lean" | outbox_put offered c1 "$K1" -
printf '%s\n' "71 $E1 statements/a.lean" "72 $E2 proofs/a.lean" | outbox_put offered c7 "$K2" -
printf '%s\n' "merged 11=$M 12=returned:path-on-main 13=$M" "merged 71=$M2 72=$M2" > "$fx/waits"
outbox_replay 1
[[ $(jq -c '[.claim, .results]' "$fx/sitelog") == "[\"c1\",[{\"seq\":11,\"outcome\":\"landed\",\"sha\":\"$M\"}]]" ]] ||
  fail "replay per receipt: only 11 reported landed: $(cat "$fx/sitelog")"
[[ ! -s $SITE_OUTBOX ]] || fail "replay per receipt: $(cat "$SITE_OUTBOX")"

# tools/site_split.sh's release reads the claims a landing names on main: the publisher's aggregated
# "[site] N files (claims c1 c2 ...)" names each of its claims, as "(claim c...)" names its one.
rel=$(
  BOT_NAME='github-actions[bot]' BOT_EMAIL='41898282+github-actions[bot]@users.noreply.github.com'
  BC="$fx/rel"; mkdir -p "$BC"; git init -q --bare -b main "$BC/rel.git"
  log() { :; }; die() { exit 9; }
  # shellcheck source=/dev/null
  source "$here/tools/site_split.sh"
  t=$(git -C "$BC/rel.git" mktree < /dev/null)
  bot() { GIT_AUTHOR_NAME=$BOT_NAME GIT_AUTHOR_EMAIL=$BOT_EMAIL GIT_COMMITTER_NAME=$BOT_NAME GIT_COMMITTER_EMAIL=$BOT_EMAIL \
            git -C "$BC/rel.git" commit-tree "$t" "$@"; }
  a=$(bot -m base); b=$(bot -p "$a" -m '[site] 2 files (claim c20261213100000001)')
  c=$(bot -p "$b" -m '[site] 3 files (claims c20261213100000002 c20261213100000003)')
  d=$(bot -p "$c" -m '[site] 1 files (claim c20261213100000004 c20261213100000005)')   # (not a landing subject)
  git -C "$BC/rel.git" update-ref refs/heads/main "$d"
  split_site_commits | while read -r h cl; do
    printf '%s %s\n' "$([[ $h == "$b" ]] && echo b || { [[ $h == "$c" ]] && echo c || echo other; })" "$cl"; done
)
[[ $rel == $'c c20261213100000002\nc c20261213100000003\nb c20261213100000001' ]] || fail "split_site_commits: $rel"

# Every step of batch-pr.yml that lands or credits a [batch] or [site] row can reach the decision store: the owner secret
# OMA_WRITER_PG_URL and the CA variable in its env, the CA written to a file of its own (the site_land job included).
python3 -I - "$here/.github/workflows/batch-pr.yml" <<'PY' || fail "batch-pr.yml: a landing step without the store's URL or CA"
import sys, yaml
jobs = yaml.safe_load(open(sys.argv[1]))['jobs']
bad = []
for name, job in jobs.items():
    for step in job.get('steps', []):
        run, env = step.get('run', ''), step.get('env', {}) or {}
        # (round 7: and every step that credits: the claim job credits a claim with no work, or one whose receipts all
        # landed earlier, so a publisher landing's credit there needs the store too)
        lands = 'tools/batch_pr.sh' in run or ('tools/site_batch.sh' in run and ('SITE_SPLIT=land' in run or 'SITE_SPLIT=claim' in run))
        if lands and not ('OMA_WRITER_PG_URL' in env and 'OMA_WRITER_PG_CA_PEM' in env and 'OMA_WRITER_PG_CA_FILE' in run):
            bad.append(f"{name}: {step.get('name')}")
print('\n'.join(bad), file=sys.stderr)
sys.exit(1 if bad else 0)
PY

# Round 3: one wait call is never longer than the CLI takes (3600 s, tools/writer_admission.py wait): a slice of 99999
# and a budget of 5000 s asked for 5000 s, which the real CLI refuses, so the lane asked again every 5 s for the budget.
: > "$fx/calls"; echo acknowledged > "$fx/offer"; printf 'merged %s\n' "$M" > "$fx/waits"
r=$(LANE_WAIT_SLICE=99999 lane_offer_wait batch 7 "$(printf 'a%.0s' {1..40})" 2026-12-01T00:00:00Z "$fx/req.json" 5000)
w=$(awk '$1 == "wait" { print $5 }' "$fx/calls" | head -1)
[[ $r == "merged $M" && $w =~ ^[0-9]+$ ]] && (( w <= 3600 )) || fail "wait slice: one wait of ${w}s ($r)"

# Round 4: every wait of a lane goes through lane_wait (sliced, believed only with a commit id): the pending row's
# recovery in tools/site_batch.sh asked `wait` for its whole budget at once (SITE_LANE_WAIT may exceed the CLI's 3600 s,
# which the CLI refuses, so the row was read as undecided) and took any "merged ..." line.
: > "$fx/calls"; printf 'merged nonsense\nmerged 11=%s\n' "$M" > "$fx/waits"
r=$(LANE_WAIT_SLICE=99999 lane_wait site c1 "$(printf 'a%.0s' {1..40})" 5000)
w=$(awk '$1 == "wait" { print $5 }' "$fx/calls" | head -1)
[[ $r == "merged 11=$M" && $w =~ ^[0-9]+$ ]] && (( w <= 3600 )) || fail "lane_wait: one wait of ${w}s ($r)"
for f in site_batch.sh batch_pr.sh batch_lib.sh; do
  n=$(grep -c 'lane_cli wait' "$here/tools/$f")
  [[ $f == batch_lib.sh && $n == 1 || $f != batch_lib.sh && $n == 0 ]] || fail "$f: a wait outside lane_wait ($n)"
done
# (the row this run offered and that was not decided is waited for before the switch is read: with the switch off the
# publisher may still land it, so its files are never pushed meanwhile)
awk '/^land_accepted\(\) \{/ { on = 1 } on && /lane_pending_site \|\| lpr/ { p = NR } on && /plo=0; publisher_lanes_on "\$LIVE" \|\| plo=\$\?/ { s = NR; exit } END { exit !(p && s && p < s) }' "$here/tools/site_batch.sh" ||
  fail "site_batch.sh: the pending row is not resolved before the switch is read"

# Round 5: an offer whose answer is lost ("refused error": the CLI failed, the row may be stored) is this run's pending
# row (LANE_PEND_KEY), as a timeout is: the next wave waits for its decision before it reads the switch (above), so a
# switch-off in between never has these files pushed while the publisher may still land them (de36253 kept nothing).
awk '/^lane_land_site\(\) \{/ { on = 1 } on && /^      "refused error"\)/ { e = 1 } e && /LANE_PEND_KEY=\$key; LANE_PEND_IDX="\$\{LANDED\[\*\]\}"/ { k = 1 }
     e && /lane_stopped/ { s = 1; exit } END { exit !(e && k && s) }' "$here/tools/site_batch.sh" ||
  fail "site_batch.sh: an offer whose answer was lost is not kept as the pending row"
# (and the pending row's recovery takes a row the store never had, "returned missing", as returned: planned again)
grep -q "'returned missing'" "$here/supabase/pending-review/035_publisher.sql" || fail "035 outcome: an unknown row is not 'returned missing'"
# the publisher's own line, the same in the lanes and the publisher (round 7: the lanes decide by it whether to ask the store)
[[ $(sed -nE "s/^PUBLISHED_BY = '(.*)'\$/\1/p" "$here/tools/writer_publish.py") == "$PUBLISHED_BY" ]] || fail "PUBLISHED_BY differs between batch_lib.sh and writer_publish.py"

# Round 7: publisher_landing / publisher_landings_load: whose landing a commit is. Decided locally first, from the
# commit itself: without the publisher's "Published-by" line it is a lane's own (main's behaviour: NO store call,
# whatever the secret or the store's health); with it, only the decision store's own record says (writer_admission.py
# publisher-landings, 035 publisher_landings: confirmed, or staged and not confirmed yet), asked ONCE for every
# line-carrying commit of a sweep. 0 the publisher's, 1 not, 2 unknown: a line-carrying commit with no secret, a store
# not readable, a 028-only store or one that does not name itself 035 rev >= 7 ("store unknown"). a9a927c asked the store
# about every commit whenever the secret was set (a DB outage stopped all crediting with the switch off) and took no
# secret or a 028 store as "a lane's own" (a recovered publisher landing credited without its settle).
{
  echo '#!/usr/bin/env bash'
  echo "echo \"\$*\" >> '$fx/store-calls'"
  echo "cat > '$fx/store-asked'"
  echo '[[ $1 == publisher-landings ]] || exit 3'
  echo "[[ -e '$fx/store-down' ]] && exit 1"
  echo "if [[ -e '$fx/store-028' ]]; then echo 'store 028'; exit 0; fi"
  echo "if [[ -e '$fx/store-unknown' ]]; then echo 'store unknown'; exit 0; fi"
  echo 'echo "store 035"'
  echo "while read -r c; do grep -m1 \"^\$c \" '$fx/store-landings' || :; done < '$fx/store-asked'"
} > "$fx/store.sh"
chmod +x "$fx/store.sh"
mkdir -p "$fx/gitlog"; real_git=$(command -v git)
printf '#!/bin/sh\necho "$*" >> "%s/gitlog/calls"\nexec "%s" "$@"\n' "$fx" "$real_git" > "$fx/gitlog/git"; chmod +x "$fx/gitlog/git"
lc() { git -C "$WS" commit -q --allow-empty -m "$1" ${2:+-m "$2"} && git -C "$WS" rev-parse HEAD; }
C1=$(lc "[site] 1 files (claim c1)" "$PUBLISHED_BY")    # the publisher's: confirmed
C2=$(lc "[batch] 2 files from @a (#5)" "$PUBLISHED_BY")  # the publisher's: staged
C3=$(lc "[site] 1 files (claim c3)" "$PUBLISHED_BY")    # carries the line, the store does not name it
C4=$(lc "[site] 1 files (claim c4)")                    # a lane's own push
C5=$(lc "[batch] 1 files from @b (#6)")                  # a lane's own push
C6=$(printf '6%.0s' {1..40})                            # not in this clone
printf '%s confirmed\n%s staged\n%s confirmed\n' "$C1" "$C2" "$C4" > "$fx/store-landings"
pl_reset() { PUB_LANDING=(); unset PUB_LANDING_FILE_READ PUBLISHER_STORE PUBLISHER_LANDINGS_FILE; rm -f "$fx/store-calls" "$fx/store-asked" "$fx/store-028" "$fx/store-unknown" "$fx/store-down" "$fx/landings-file"; : > "$fx/gitlog/calls"; }
pl() { publisher_landing "$1"; echo $?; }
remote_git() { grep -E '^(-C [^ ]+ )?(fetch|ls-remote|push|pull|clone|remote|fetch-pack)( |$)' "$fx/gitlog/calls" || :; }
# (one call for every line-carrying commit of the sweep, the lane's own never asked about, then answered from the run's
# copy: confirmed and staged are the publisher's, a line-carrying commit the store does not name is not; a commit
# without the line is a lane's own even if the store named it)
pl_reset
(
  export PUBLISHER_CLI="bash $fx/store.sh"; export PATH="$fx/gitlog:$PATH"
  publisher_landings_load "$C1" "$C2" "$C3" "$C4" "$C5" || echo "load failed"
  echo "$(pl "$C1") $(pl "$C2") $(pl "$C3") $(pl "$C4") $(pl "$C5") $(pl "$C1")"
) > "$fx/pl.out"
[[ $(cat "$fx/pl.out") == "0 0 1 1 1 0" ]] || fail "publisher_landing: $(cat "$fx/pl.out")"
[[ $(grep -c . "$fx/store-calls") == 1 ]] || fail "publisher_landings_load: not one call for the sweep: $(cat "$fx/store-calls")"
[[ $(sort "$fx/store-asked" | tr '\n' ' ') == "$(printf '%s\n' "$C1" "$C2" "$C3" | sort | tr '\n' ' ')" ]] || fail "the store asked about a lane's own commit: $(cat "$fx/store-asked")"
[[ -z $(remote_git) ]] || fail "publisher_landing: a remote git call: $(remote_git)"
# (no line-carrying commit: NO store call at all, whatever the secret or the store's health: switch-off independence)
for st in ok down 028 unknown; do
  pl_reset; [[ $st == ok ]] || touch "$fx/store-$st"
  ( export PUBLISHER_CLI="bash $fx/store.sh"; publisher_landings_load "$C4" "$C5"; echo "$? $(pl "$C4") $(pl "$C5")" ) > "$fx/pl.out"
  [[ $(cat "$fx/pl.out") == "0 1 1" && ! -e $fx/store-calls ]] || fail "lane's own landings, store $st: $(cat "$fx/pl.out") / $(cat "$fx/store-calls" 2>/dev/null)"
done
# (the store's answers kept in PUBLISHER_LANDINGS_FILE: a child of the sweep (a new process) asks nothing again)
pl_reset
(
  export PUBLISHER_CLI="bash $fx/store.sh" PUBLISHER_LANDINGS_FILE="$fx/landings-file"
  publisher_landings_load "$C1" "$C3"
  bash -c "source '$here/tools/batch_lib.sh'; WS='$WS'; publisher_landing $C1; a=\$?; publisher_landing $C3; echo \$a \$? \$PUBLISHER_STORE"
) > "$fx/pl.out"
[[ $(cat "$fx/pl.out") == "0 1 035" && $(grep -c . "$fx/store-calls") == 1 ]] || fail "a child of the sweep: $(cat "$fx/pl.out") / $(cat "$fx/store-calls")"
# (no secret: a line-carrying commit is unknown (2, owed), never a lane's own; nothing asked)
pl_reset
( unset PUBLISHER_CLI OMA_WRITER_PG_URL; publisher_landings_load "$C1" "$C4"; echo "$? $(pl "$C1") $(pl "$C2") $(pl "$C4")" ) > "$fx/pl.out"
[[ $(cat "$fx/pl.out") == "2 2 2 1" && ! -e $fx/store-calls ]] || fail "no secret: $(cat "$fx/pl.out") / $(cat "$fx/store-calls" 2>/dev/null)"
# (a 028-only store, or one not naming itself 035 rev >= 7: unknown, one call for the run, its children included)
for st in 028 unknown; do
  pl_reset; touch "$fx/store-$st"
  ( export PUBLISHER_CLI="bash $fx/store.sh"; publisher_landing "$C1"; a=$?; publisher_landing "$C2"; echo "$a $? $PUBLISHER_STORE"; bash -c "source '$here/tools/batch_lib.sh'; WS='$WS'; publisher_landing $C3; echo \$?; publisher_landing $C5; echo \$?" ) > "$fx/pl.out"
  [[ $(tr '\n' ' ' < "$fx/pl.out") == "2 2 $st 2 1 " && $(grep -c . "$fx/store-calls") == 1 ]] || fail "store $st: $(cat "$fx/pl.out") / $(cat "$fx/store-calls")"
done
# (the store down: 2, and asked again next time; the lane's own commit still 1; a commit not in this clone: unknown)
pl_reset; touch "$fx/store-down"
( export PUBLISHER_CLI="bash $fx/store.sh"; publisher_landings_load "$C1" "$C3" "$C5"; a=$?; b=$(pl "$C1"); rm -f "$fx/store-down"; echo "$a $b $(pl "$C5") $(pl "$C1") $(pl "$C3") $(pl "$C6")" ) > "$fx/pl.out"
[[ $(cat "$fx/pl.out") == "2 2 1 0 1 2" ]] || fail "the store down: $(cat "$fx/pl.out")"
pl_reset
# settle_answers_ok: settled and partial settle the named files of that row (round 12: "<commit> <key> <answer>", per
# row); none (the landing not confirmed yet, or a file not that row's) does not
[[ $(printf '%s 1 settled\n%s 2 none\n%s 3 partial\n%s 4 settled\n' "$C1" "$C2" "$C3" "$C1" | settle_answers_ok | tr '\n' ' ') == "$C1 1 $C3 3 $C1 4 " ]] || fail "settle_answers_ok"
[[ $(printf '%s 1 final\n%s 2 none\n' "$C1" "$C1" | final_answers_ok | tr '\n' ' ') == "$C1 1 " ]] || fail "final_answers_ok"
# (no sweep reads GitHub for it any more, nor decides by the switch)
! grep -q 'merger-writer-receipts\|publisher_journal\|PUBLISHER_JOURNAL' "$here/tools/batch_lib.sh" "$here/tools/batch_pr.sh" "$here/tools/site_batch.sh" ||
  fail "a sweep still reads the publisher's journal"
! grep -q 'publisher_lanes_at' "$here/tools/batch_pr.sh" "$here/tools/site_batch.sh" || fail "a sweep still decides by the switch"

# Round 6: the outbox's replay settles a credited row only when the store answers settled (or partial): "none" (the
# landing staged, its confirm() not run yet: no credit to settle yet) keeps it credited, so the next replay settles it.
{
  echo '#!/usr/bin/env bash'
  echo '[[ $1 == settle-items ]] || exit 3'
  echo "while read -r c k p; do echo \"\$c \$k \$(cat '$fx/settle-answer')\"; done | sort -u"
} > "$fx/settle.sh"
chmod +x "$fx/settle.sh"
rm -f "$SITE_OUTBOX"; : > "$fx/site"
printf '%s\n' "41 $E1 statements/a.lean" | outbox_put credited c41 "$K1" "$M"
echo none > "$fx/settle-answer"
PUBLISHER_CLI="bash $fx/settle.sh" outbox_replay 1
[[ $(outbox_latest | awk -F'\t' '$3 == "c41" { print $2 }') == credited ]] || fail "outbox replay: settle none taken as settled: $(outbox_latest)"
echo settled > "$fx/settle-answer"
PUBLISHER_CLI="bash $fx/settle.sh" outbox_replay 1
[[ -z $(outbox_latest | awk -F'\t' '$3 == "c41"') ]] || fail "outbox replay: settled not recorded: $(outbox_latest)"

# Round 6: the push path's guard is any undecided offer of the receipt, this claim's too (an earlier run of the same
# claim: a SITE_SPLIT=land rerun); and a rerun of a claim takes its earlier run's undecided row as its pending row,
# waited for before the switch is read (7695359: neither, so the rerun pushed files the publisher could still land).
rm -f "$SITE_OUTBOX"
printf '%s\n' "51 $E1 statements/a.lean" "52 $E2 proofs/a.lean" | outbox_put offered c50 "$K1" -
[[ $(declare -F outbox_offered_any > /dev/null && outbox_offered_any "$E1") == "c50 $K1" && -z $(outbox_offered_elsewhere c50 "$E1") ]] ||
  fail "outbox_offered_any: not this claim's own offer"
[[ -z $(declare -F outbox_offered_any > /dev/null && outbox_offered_any "$E3") ]] || fail "outbox_offered_any: a receipt never offered"
grep -qF 'o=$(outbox_offered_any "${ENTRY[$i]:-}")' "$here/tools/site_batch.sh" || fail "site_batch.sh: the push path does not guard this claim's own offers"
eval "$(awk '/^lane_restore_pending\(\) \{/ { on = 1 } on { print } on && /^}/ { exit }' "$here/tools/site_batch.sh")"
if declare -F lane_restore_pending > /dev/null; then
  r=$(
    log() { :; }; CLAIM=c50; N=3; SEQ=(51 52 53); ENTRY=("$E1" "$E2" "$E3"); LANDED_AT=(); LANE_PEND_KEY=""; LANE_PEND_IDX=""; LANES_USED=0
    lane_restore_pending; echo "$LANE_PEND_KEY|$LANE_PEND_IDX|$LANES_USED"
    CLAIM=c51; LANE_PEND_KEY=""; LANE_PEND_IDX=""; lane_restore_pending; echo "$LANE_PEND_KEY|$LANE_PEND_IDX"
  )
  [[ $r == "$K1|0 1|1"$'\n'"|" ]] || fail "lane_restore_pending: $r"
else
  fail "site_batch.sh: no lane_restore_pending"
fi
awk '/^land_accepted\(\) \{/ { on = 1 } on && /^  lane_restore_pending$/ { r = NR } on && /lane_pending_site \|\| lpr/ { p = NR; exit } END { exit !(r && p && r < p) }' "$here/tools/site_batch.sh" ||
  fail "site_batch.sh: land_accepted does not restore the claim's pending row before its landing"
rm -f "$SITE_OUTBOX"

# Round 3: the site claim size is decided at every claim (tools/batch_pr.sh site_pass), not latched when the workflow
# starts: batch-pr.yml no longer reads .github/publisher-lanes itself, and hands both sizes to the loop.
y="$here/.github/workflows/batch-pr.yml"
! grep -q '< .github/publisher-lanes' "$y" || fail "batch-pr.yml reads the lanes' switch once at its start"
grep -q 'export SITE_BATCH_MAX_LANES=200 SITE_BATCH_MAX_OFF=10' "$y" || fail "batch-pr.yml: no per-claim sizes"
grep -q 'publisher_lanes_on "$(git -C "$WS" rev-parse -q --verify refs/batch/main 2>/dev/null)"; (( $? == 1 )) || smax=$SITE_BATCH_MAX_LANES' "$here/tools/batch_pr.sh" ||
  fail "batch_pr.sh site_pass: the claim size not decided per claim"

# Round 8: the switch read with no remote call in production's blob-less partial clone. A job's clone of main
# (batch-pr.yml "Main with history": --filter=blob:none, sparse tools data reductions statements) held no blob of
# .github; ce646f5 read .github/publisher-lanes there with a lazy fetch from origin whenever the file was present (off,
# shadow, expired), at the loop's every claim size decision and the lanes' landings: a fetch main's tools never make.
# Now: from the clone when the blob is there, else from the job's own checkout of main ($ROOT, which checks out .github)
# when its blob id is main's, else (the switch edited since the job started) off, never fetched (round 9: 155b1e0
# fetched it once). Counted at origin: every upload-pack it runs, lazy fetches included (they never go through PATH).
# (Since upstream's land audit (e5c1103) the clone's sparse set also names .github (the audit's switch and stop, read by
# tools/site_batch.sh): the switch's blob at the job's start is then in the clone, read with no fetch (checked first,
# below). The cases after it model a switch blob the clone does not hold, the clone without .github, as before: what
# every job meets once the switch changed on main since its checkout.)
pc="$fx/pc"; mkdir -p "$pc"
git init -q --bare -b main "$pc/origin.git"
git --git-dir="$pc/origin.git" config uploadpack.allowFilter true; git --git-dir="$pc/origin.git" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$pc/seed"; mkdir -p "$pc/seed/.github" "$pc/seed/tools" "$pc/seed/statements"
echo t > "$pc/seed/tools/t.sh"; echo s > "$pc/seed/statements/s.lean"
printf 'off %s\n' "$(( $(date +%s) + 86400 ))" > "$pc/seed/.github/publisher-lanes"
git -C "$pc/seed" add -A; git -C "$pc/seed" commit -qm main; git -C "$pc/seed" push -q "file://$pc/origin.git" main 2> /dev/null
printf '#!/usr/bin/env bash\necho upload-pack >> "%s"\nexec git-upload-pack "$@"\n' "$pc/up.log" > "$pc/upload-pack"; chmod +x "$pc/upload-pack"
# (the clone and its sparse set as the batch job's step makes them: read from the workflow)
sparse=$(sed -nE 's/^ *git -C "\$WS" sparse-checkout set (.*)$/\1/p' "$y" | head -1)
[[ " $sparse " == *" tools "* ]] || fail "batch-pr.yml: the job's clone of main and its sparse set not found ($sparse)"
# (the workflow's own sparse set, .github in it: the switch read from the clone at the job's start, no fetch)
git clone -q --filter=blob:none --no-checkout "file://$pc/origin.git" "$pc/wsg" 2> /dev/null
git -C "$pc/wsg" config remote.origin.uploadpack "$pc/upload-pack"
# shellcheck disable=SC2086
git -C "$pc/wsg" sparse-checkout set $sparse; git -C "$pc/wsg" checkout -q main 2> /dev/null; : > "$pc/up.log"
if [[ " $sparse " == *" .github "* ]]; then
  r=$(WS="$pc/wsg" ROOT=""; publisher_lanes_on "$(git -C "$WS" rev-parse main)"; echo $?)
  [[ $r == 1 && ! -s $pc/up.log ]] || fail "the switch in the job's clone (.github checked out): $r, $(grep -c . "$pc/up.log") fetches (want off, none)"
fi
sparse=" $sparse "; sparse=${sparse// .github / }
git clone -q --filter=blob:none --no-checkout "file://$pc/origin.git" "$pc/ws" 2> /dev/null
git -C "$pc/ws" config remote.origin.uploadpack "$pc/upload-pack"
# shellcheck disable=SC2086
git -C "$pc/ws" sparse-checkout set $sparse; git -C "$pc/ws" checkout -q main 2> /dev/null
! GIT_NO_LAZY_FETCH=1 git -C "$pc/ws" cat-file -e "main:.github/publisher-lanes" 2> /dev/null || fail "partial clone: the switch's blob is in the clone"
# (the job's own checkout of main: .github checked out, as batch-pr.yml's actions/checkout steps of the landing jobs do)
# (four such steps: the loop's batch job, the accept mirror, and the lane split's claim and land jobs)
mkdir -p "$pc/root/.github"; cp "$pc/seed/.github/publisher-lanes" "$pc/root/.github/"
awk '/uses: actions\/checkout/ { c = 1; g = 0; next } c && /sparse-checkout: \|/ { s = 1; next } s && /^ *\.github *$/ { g = 1 }
     s && /^ *- / { s = 0 } /name: Main (with history|tip only)/ { n++; if (c && g) ok++; c = 0; s = 0 } END { exit !(n == 4 && ok == 4) }' "$y" ||
  fail "batch-pr.yml: a job that clones main for its landings does not check .github out"
# main moves (a lane's landing, no change to .github): the loop fetches it and decides at every claim
echo s2 > "$pc/seed/statements/s2.lean"; git -C "$pc/seed" add -A; git -C "$pc/seed" commit -qm land; git -C "$pc/seed" push -q "file://$pc/origin.git" main 2> /dev/null
git -C "$pc/ws" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main"
: > "$pc/up.log"
r=$(WS="$pc/ws" ROOT="$pc/root"; for i in 1 2 3; do publisher_lanes_on "$(git -C "$WS" rev-parse refs/batch/main)" && echo on || echo off; done | sort -u)
[[ $r == off && ! -s $pc/up.log ]] || fail "switch present and off, partial clone: $r, $(grep -c . "$pc/up.log") fetches from origin (main's tools: none)"
# (a copy in the job's checkout that is not main's blob is not believed. Round 10: that job started under use, so it
# reads main's switch with its one lazy fetch: off, as main says; with "off" in its checkout it fetches nothing: off)
printf 'use %s\n' "$(( $(date +%s) + 86400 ))" > "$pc/root/.github/publisher-lanes"; : > "$pc/up.log"
r=$(WS="$pc/ws" ROOT="$pc/root"; publisher_lanes_on "$(git -C "$WS" rev-parse refs/batch/main)"; echo $?)
[[ $r == 1 && $(grep -c . "$pc/up.log") == 1 ]] || fail "a stale use copy in the job's checkout: $r, $(grep -c . "$pc/up.log") fetches (want off, one)"
printf 'off 1\n' > "$pc/root/.github/publisher-lanes"; : > "$pc/up.log"
git clone -q --filter=blob:none --no-checkout "file://$pc/origin.git" "$pc/ws0" 2> /dev/null
git -C "$pc/ws0" config remote.origin.uploadpack "$pc/upload-pack"; git -C "$pc/ws0" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main"; : > "$pc/up.log"
r=$(WS="$pc/ws0" ROOT="$pc/root"; publisher_lanes_on "$(git -C "$WS" rev-parse refs/batch/main)"; echo $?)
[[ $r == 1 && ! -s $pc/up.log ]] || fail "a stale off copy in the job's checkout: $r, $(grep -c . "$pc/up.log") fetches (want off, none)"
# (the switch turned on since the job started: its blob is in neither place, so it reads as off for this job, with no
# fetch (round 9: 155b1e0 fetched it once); a new job, whose checkout has it, reads it on, with no fetch either)
printf 'use %s\n' "$(( $(date +%s) + 86400 ))" > "$pc/seed/.github/publisher-lanes"; git -C "$pc/seed" commit -qam on; git -C "$pc/seed" push -q "file://$pc/origin.git" main 2> /dev/null
git -C "$pc/ws" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main"
printf 'off 1\n' > "$pc/root/.github/publisher-lanes"; : > "$pc/up.log"
r=$(WS="$pc/ws" ROOT="$pc/root"; for i in 1 2; do publisher_lanes_on "$(git -C "$WS" rev-parse refs/batch/main)" && echo on || echo off; done | sort -u)
[[ $r == off && ! -s $pc/up.log ]] || fail "the switch turned on since the job started: $r, $(grep -c . "$pc/up.log") fetches (want off, none)"
cp "$pc/seed/.github/publisher-lanes" "$pc/root/.github/publisher-lanes"
r=$(WS="$pc/ws" ROOT="$pc/root"; publisher_lanes_on "$(git -C "$WS" rev-parse refs/batch/main)" && echo on || echo off)
[[ $r == on && ! -s $pc/up.log ]] || fail "the switch on in a new job's checkout: $r, $(grep -c . "$pc/up.log") fetches (want on, none)"

# Round 10 (Neon P2): the switch renewed on main ("use T1" -> "use T2", routine while the publisher runs). 1100477 read
# the new blob as off for the rest of every running job (no lazy fetch): every landing pushed itself under the active
# publisher. A job that started under use reads it with one lazy fetch (on, and the next reads fetch nothing), and
# when that fetch fails it answers 2 (land nothing now), never 1 (push itself).
printf 'use %s\n' "$(( $(date +%s) + 90000 ))" > "$pc/seed/.github/publisher-lanes"; git -C "$pc/seed" commit -qam renew; git -C "$pc/seed" push -q "file://$pc/origin.git" main 2> /dev/null
for ws in ws1 ws2; do
  git clone -q --filter=blob:none --no-checkout "file://$pc/origin.git" "$pc/$ws" 2> /dev/null
  git -C "$pc/$ws" config remote.origin.uploadpack "$pc/upload-pack"
done
printf 'use %s\n' "$(( $(date +%s) + 3600 ))" > "$pc/root/.github/publisher-lanes"   # (the job's T1, still active)
: > "$pc/up.log"
r=$(WS="$pc/ws1" ROOT="$pc/root"; for i in 1 2 3; do publisher_lanes_on "$(git -C "$WS" rev-parse origin/main)"; echo $?; done | sort -u | tr '\n' ' ')
[[ $r == "0 " && $(grep -c . "$pc/up.log") == 1 ]] || fail "the switch renewed under a job started under use: $r, $(grep -c . "$pc/up.log") fetches (want on, one)"
printf '#!/usr/bin/env bash\nexit 1\n' > "$pc/down"; chmod +x "$pc/down"; git -C "$pc/ws2" config remote.origin.uploadpack "$pc/down"
r=$(WS="$pc/ws2" ROOT="$pc/root"; publisher_lanes_on "$(git -C "$WS" rev-parse origin/main)"; echo $?)
[[ $r == 2 ]] || fail "the renewed switch unreadable in a job started under use: $r (want 2: land nothing, never push)"
# (T1 already expired when the job's checkout was written: not started under use; the same unreadable switch is off)
printf 'use %s\n' "$(( $(date +%s) - 10 ))" > "$pc/root/.github/publisher-lanes"
r=$(WS="$pc/ws2" ROOT="$pc/root"; publisher_lanes_on "$(git -C "$WS" rev-parse origin/main)"; echo $?)
[[ $r == 1 ]] || fail "unreadable, the job not started under use: $r (want 1)"
# The callers: 2 never falls through to a push of the lane's own.
for f in batch_pr.sh site_batch.sh; do
  ! grep -nE '(if|!) +publisher_lanes_on|publisher_lanes_on [^;|]*&&' "$here/tools/$f" | grep -v '^ *#' | grep -q . ||
    fail "$f: a caller reads publisher_lanes_on as on/off only: $(grep -nE '(if|!) +publisher_lanes_on|publisher_lanes_on [^;|]*&&' "$here/tools/$f")"
  [[ $(grep -c 'plo == 2' "$here/tools/$f") -ge 2 ]] || fail "$f: an unreadable switch is not a stop"
done

if (( FAILS )); then echo "$FAILS failure(s)" >&2; exit 1; fi
echo "test_publisher_lanes: ok"
