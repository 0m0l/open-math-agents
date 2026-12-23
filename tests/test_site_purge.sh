#!/usr/bin/env bash
# The queue's purge, the batch job's side (tools/site_batch.sh --main-sync, purge_run; lib/mainpurge.ts), against a
# local origin, a blob-less clone and a mock site (tests/mock_purge_site.py): the site only OFFERS candidates from its
# copy of main; the job confirms each on main as it fetches it itself, after the offer, and sends back only those:
# a statement or reduction on main (any bytes), a file with the same blob (already_on_main); a proof on main that the
# candidate is not shorter than, main's length measured here with tools/prooflen.py (not_shorter, both lengths sent).
# Never confirmed: a path main no longer has (removed upstream after the site's copy was synced), a proof main
# lengthened since (the candidate now shorter), a symlink, a candidate without its length, a malformed one; nothing at
# all when main cannot be fetched or its tree read, when the candidates cannot be read, when the site offers nothing
# (closed), or when main's proof cannot be measured (prooflen.py failing). The paths main added since this checkout's
# last purge are named in the first call (capped at 500, never emptied by a pipe closed early); each round's purge_confirm
# carries the offer's cursors (cursor, tail) once every candidate was judged, even with no confirmation, and nothing
# moves them otherwise (the site stores them with the confirmations: a lost round is offered again); oma-purge-last
# moves only once the first round was confirmed whole; rounds go on while the cursor has not come back to 0, each only
# with 20 s left (a candidate judged only with 15 s left), and also while the tail is not drained (tailDone false); main's
# blobs a round must measure are fetched in one request, their lengths kept by blob from pass to pass; a
# slow site is stopped at SITE_PURGE_SECONDS; a stalled fetch whose helper ignores TERM leaves nothing running and the
# --main-sync lock free, at its own time and at the purge's deadline; SITE_PURGE=0 runs none; a claim run never runs it.
# Run: bash tests/test_site_purge.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_purge_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
ok() { echo "PASS: $*"; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
export SITE_PURGE_PAUSES=off SITE_MAIN_RETRY_SECONDS=0   # (no second try of a refused fetch, but in the cases of 4b; no pause)
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done

git init -q --bare -b main "$fx/origin.git"
git -C "$fx/origin.git" config uploadpack.allowFilter true
git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$fx/seed"; mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/reductions"
push() { git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "$1" && git -C "$fx/seed" push -q "file://$fx/origin.git" main; }
blob() { printf '%s' "$1" | git hash-object --stdin; }
plen() { printf '%s' "$1" > "$fx/len.lean"; python3 -I "$here/tools/prooflen.py" "$fx/len.lean"; }
long="theorem p : True := by
  $(printf 'simp only [and_self, and_true, true_and]; %.0s' $(seq 1 12))
  trivial
"
short="theorem p : True := by trivial
"
printf '%s' "theirs" > "$fx/seed/statements/st.lean"
printf '%s' "red" > "$fx/seed/reductions/rd.R1.lean"
printf '%s' "$long" > "$fx/seed/proofs/ns.lean"          # a long proof: a candidate of the same length is not shorter
printf '%s' "$long" > "$fx/seed/proofs/sh.lean"          # a candidate much shorter: shorter, never confirmed
printf '%s' "same" > "$fx/seed/proofs/same.lean"
printf '%s' "$short" > "$fx/seed/proofs/len.lean"        # lengthened upstream below
printf '%s' "gone" > "$fx/seed/statements/gone.lean"     # removed upstream below
printf '%s' "$long" > "$fx/seed/proofs/nolen.lean"
ln -s st.lean "$fx/seed/statements/link.lean"
push one
# upstream main moves after the site's copy was synced (the site still lists both as on main): one statement removed,
# one proof lengthened
git -C "$fx/seed" rm -q statements/gone.lean
printf '%s' "$long" > "$fx/seed/proofs/len.lean"
push two
git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
mkdir -p "$fx/repo/tools"; cp "$here/tools/site_batch.sh" "$here/tools/batch_lib.sh" "$here/tools/main_sync.py" "$here/tools/prooflen.py" "$fx/repo/tools/"
MSG="$fx/ws/.git/oma-main-sync"   # (--main-sync's own git dir: the purge fetches and reads there, never in the checkout's)
LD="$MSG/oma-purge-len.$(sha256sum "$here/tools/prooflen.py" | cut -c1-12)"   # (main's lengths kept, for this prooflen.py)
run() { RC=0; rm -f "$MOCK_SITE"/candidates.log "$MOCK_SITE"/confirm.log; WS="$fx/ws" BC="$fx/bc" bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; }
cand() { jq -nc --argjson s "$1" --arg p "$2" --arg b "$3" --argjson n "${4:-null}" --arg r "${5:-already_on_main}" '{seq: $s, path: $p, gitBlob: $b, normLen: $n, reason: $r}'; }
offer() {  # <n> <cursor> <candidate lines...>: the answer to the n-th purge_candidates call
  local n=$1 c=$2; shift 2
  printf '%s\n' "$@" | grep . | jq -sc --argjson c "$c" '{ok: true, candidates: ., commit: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", scanned: 9, cursor: $c, tail: (100 + $c), bytes: 0}' > "$MOCK_SITE/cands.$n.json"
}
confirmed() { jq -c '.confirmed[]' "$MOCK_SITE/confirm.log" 2>/dev/null | jq -sc 'map({seq, reason, len, mainLen}) | sort_by(.seq)'; }

# 1. one round: each candidate judged on main as fetched now
L=$(plen "$long")
offer 1 0 \
  "$(cand 1 statements/st.lean "$(blob mine)")" \
  "$(cand 2 reductions/rd.R1.lean "$(blob other)")" \
  "$(cand 3 proofs/same.lean "$(blob same)")" \
  "$(cand 4 proofs/ns.lean "$(blob "$long -- mine")" "$L" not_shorter)" \
  "$(cand 5 proofs/sh.lean "$(blob "$short")" "$(plen "$short")" not_shorter)" \
  "$(cand 6 statements/gone.lean "$(blob mine)")" \
  "$(cand 7 proofs/len.lean "$(blob "$short -- x")" "$(plen "$short")" not_shorter)" \
  "$(cand 8 statements/link.lean "$(blob x)")" \
  "$(cand 9 proofs/nolen.lean "$(blob y)" null not_shorter)" \
  "$(cand 10 'proofs/../x.lean' "$(blob y)")" \
  "$(cand 11 statements/absent.lean nothex)"
run --main-sync
want='[{"seq":1,"reason":"already_on_main","len":null,"mainLen":null},{"seq":2,"reason":"already_on_main","len":null,"mainLen":null},{"seq":3,"reason":"already_on_main","len":null,"mainLen":null},{"seq":4,"reason":"not_shorter","len":'"$L"',"mainLen":'"$L"'}]'
[[ $(confirmed) == "$want" ]] && ok "only what main as fetched confirms (removed upstream, lengthened upstream, shorter, symlink, no length, malformed: not)" ||
  fail "confirmed: $(confirmed) / want $want; $(grep purge "$fx/err")"
C=$(git -C "$fx/origin.git" rev-parse main)
[[ $(jq -r .commit "$MOCK_SITE/confirm.log") == "$C" ]] && ok "the commit sent is main as fetched after the offer" || fail "commit: $(jq -r .commit "$MOCK_SITE/confirm.log")"
o=$(jq -r .observedAt "$MOCK_SITE/confirm.log"); [[ $o =~ ^20[0-9-]+T[0-9:]+Z$ ]] && (( $(date -u -d "$o" +%s) <= $(date +%s) )) && ok "observedAt: when main was fetched" || fail "observedAt $o"
[[ $(git -C "$MSG" rev-parse refs/batch/main-purge) == "$C" ]] && ok "fetched into refs/batch/main-purge of --main-sync's own git dir" || fail "no purge ref"
! git -C "$fx/ws" rev-parse -q --verify refs/batch/main-purge > /dev/null && [[ ! -e $fx/ws/.git/oma-purge-last && $(cat "$MSG/oma-purge-last") =~ ^[0-9a-f]{40}$ ]] &&
  ! ls "$fx/ws/.git" | grep -q '\.lock$' && ok "nothing of the purge's in the checkout's git dir (no ref, no state, no lock)" || fail "the purge wrote in the checkout's git dir"
[[ $(jq -c .paths "$MOCK_SITE/candidates.log") == "[]" ]] && ok "first purge: no paths (no earlier purge in this checkout)" || fail "paths: $(cat "$MOCK_SITE/candidates.log")"
grep -q "purge: 4 queued receipt(s) rejected" "$fx/err" && ok "logged" || fail "log: $(grep purge "$fx/err")"
# main's blobs to measure fetched in one request before the round is judged; their lengths kept, by blob (in a folder
# named by prooflen.py's hash), in --main-sync's own git dir for the next passes (proofs/ns, sh and len share one blob on main: one id asked for)
grep -q "purge: 1 of main's blobs fetched at once" "$fx/err" && [[ $(cat "$LD/$(blob "$long")" 2> /dev/null) == "$L" ]] &&
  ok "main's blobs fetched at once; their lengths kept by blob" || fail "prefetch or length cache: $(grep purge "$fx/err"); $(ls "$MSG" 2>&1)"

# 2. the next purge names the paths main added or changed since this checkout's last one
rm -f "$MOCK_SITE"/cands.*.json
printf '%s' "new" > "$fx/seed/statements/new.lean"; printf '%s' "$long " > "$fx/seed/proofs/same.lean"; printf '%s' x > "$fx/seed/README"; push three
run --main-sync
[[ $(jq -c .paths "$MOCK_SITE/candidates.log") == '["proofs/same.lean","statements/new.lean"]' ]] && ok "paths since the last purge" || fail "paths: $(cat "$MOCK_SITE/candidates.log")"
[[ $(jq -c . "$MOCK_SITE/confirm.log") == '{"action":"purge_confirm","confirmed":[],"cursor":0}' ]] && ok "no candidates: the offer's cursor sent alone (no confirmation, no commit)" || fail "confirm with no candidates: $(cat "$MOCK_SITE/confirm.log")"

# 3. rounds while the cursor has not come back to 0, at most SITE_PURGE_ROUNDS
offer 1 5 "$(cand 21 statements/st.lean "$(blob a)")"; offer 2 9 "$(cand 22 statements/st.lean "$(blob b)")"; offer 3 0 "$(cand 23 statements/st.lean "$(blob c)")"
run --main-sync
[[ $(wc -l < "$MOCK_SITE/candidates.log") == 3 && $(confirmed | jq -c 'map(.seq)') == "[21,22,23]" ]] && ok "three rounds, up to the cursor back at 0" || fail "rounds: $(wc -l < "$MOCK_SITE/candidates.log") $(confirmed)"
[[ $(sed -n 2p "$MOCK_SITE/candidates.log" | jq -c .paths) == null ]] && ok "paths only in the first round" || fail "paths in round 2"
[[ $(jq -c '[.cursor, .tail]' "$MOCK_SITE/confirm.log" | tr -d '\n') == "[5,105][9,109][0,100]" ]] && ok "each confirm carries its offer's cursors" || fail "cursors: $(jq -c '[.cursor, .tail]' "$MOCK_SITE/confirm.log")"
rm -f "$MOCK_SITE"/cands.*.json; offer 1 5 "$(cand 21 statements/st.lean "$(blob a)")"; offer 2 9; offer 3 0
SITE_PURGE_ROUNDS=2 run --main-sync
[[ $(wc -l < "$MOCK_SITE/candidates.log") == 2 ]] && ok "SITE_PURGE_ROUNDS" || fail "rounds: $(wc -l < "$MOCK_SITE/candidates.log")"

# 4. main cannot be fetched: nothing confirmed, nothing sent
rm -f "$MOCK_SITE"/cands.*.json; offer 1 0 "$(cand 31 statements/st.lean "$(blob a)")"
git -C "$fx/ws" remote set-url origin "file://$fx/nowhere.git"
run --main-sync
[[ ! -s $MOCK_SITE/confirm.log ]] && ok "main not fetched: nothing confirmed" || fail "confirmed without a fetch: $(cat "$MOCK_SITE/confirm.log")"
git -C "$fx/ws" remote set-url origin "file://$fx/origin.git"

# 4b. a refused fetch is tried again: the purge's of main (twice refused, then read), main's blobs (once refused), never
# without end, not at all with "off"; and the sync's own before them. A git first on PATH refuses the first $REFUSE
# fetches of the kind in $KIND, and counts them all
mkdir -p "$fx/gshim"; realgit=$(command -v git)
cat > "$fx/gshim/git" <<SH
#!/usr/bin/env bash
k=""; f=""
for a in "\$@"; do case \$a in +refs/heads/main:refs/batch/main-purge) k=main ;; +refs/heads/main:refs/batch/main-full) k=sync ;; --stdin) k=blobs ;; fetch) f=1 ;; esac; done
if [[ -n \$f && -n \$k && \$k == "\$KIND" ]]; then
  echo x >> "$fx/tries"; (( \$(wc -l < "$fx/tries") > REFUSE )) || { echo "error: 429" >&2; exit 128; }
fi
exec $realgit "\$@"
SH
chmod +x "$fx/gshim/git"
again() {  # <kind> <refused> <pauses>: a purge of a statement on main and of a proof not shorter than main's
  rm -f "$MOCK_SITE"/cands.*.json "$fx/tries"; rm -rf "$MSG"/oma-purge-len*
  offer 1 0 "$(cand 35 statements/st.lean "$(blob a)")" "$(cand 36 proofs/ns.lean "$(blob "$long -- w")" "$L" not_shorter)"
  # (main's proof moved to other bytes, so its blob is not in the clone and must be fetched)
  printf '%s' "$long-- $RANDOM$RANDOM" > "$fx/seed/proofs/ns.lean"; push "again $RANDOM"
  KIND=$1 REFUSE=$2 SITE_PURGE_PAUSES=$3 PATH="$fx/gshim:$PATH" run --main-sync; tries=$(cat "$fx/tries" 2> /dev/null | wc -l)
}
export KIND="" REFUSE=0
again main 2 "0 1 0"
[[ $tries == 3 && $(confirmed | jq -c 'map(.seq)') == "[35,36]" ]] && grep -q "purge: main could not be fetched: tried again in 1 s" "$fx/err" && ok "main refused twice, then read" || fail "main again: $tries tries, $(confirmed), $(grep purge "$fx/err")"
again main 9 "0 0"
[[ $tries == 3 && ! -s $MOCK_SITE/confirm.log ]] && grep -q "main could not be fetched: nothing purged" "$fx/err" && ok "main always refused: three tries, nothing confirmed" || fail "main never: $tries tries, $(grep purge "$fx/err")"
again main 1 off
[[ $tries == 1 && ! -s $MOCK_SITE/confirm.log ]] && ok "off: one try" || fail "off: $tries tries, $(grep purge "$fx/err")"
again main 1 900
[[ $tries == 1 && ! -s $MOCK_SITE/confirm.log ]] && ok "a pause past the purge's time: not taken" || fail "long pause: $tries tries, $(grep purge "$fx/err")"
again blobs 1 0
[[ $tries == 2 && $(confirmed | jq -c 'map(.seq)') == "[35,36]" ]] && ok "main's blobs refused once, then read" || fail "blobs again: $tries tries, $(confirmed), $(grep purge "$fx/err")"
again blobs 9 "0 0"
[[ $tries == 3 && $(confirmed | jq -c 'map(.seq)') == "[35]" && $(jq -c .cursor "$MOCK_SITE/confirm.log") == null ]] && ok "main's blobs always refused: the statement alone, the cursors left" || fail "blobs never: $tries tries, $(cat "$MOCK_SITE/confirm.log")"
again sync 2 off
[[ $RC == 0 && $tries == 3 && $(confirmed | jq -c 'map(.seq)') == "[35,36]" ]] && ok "the sync's fetch refused twice, then read: the purge runs" || fail "sync again: exit $RC, $tries tries, $(tail -3 "$fx/err")"
SITE_MAIN_SYNC_MODE=delta again "" 0 off   # (as a site lane runs it, tools/site_lane.sh maybe_purge)
[[ $RC == 0 && $(confirmed | jq -c 'map(.seq)') == "[35,36]" ]] && ok "the sync in delta mode: the purge runs after it" || fail "delta: exit $RC, $(confirmed), $(tail -3 "$fx/err")"
again sync 9 off
[[ $RC != 0 && $tries == 3 && ! -s $MOCK_SITE/confirm.log ]] && ok "the sync's fetch always refused: three tries, no purge" || fail "sync never: exit $RC, $tries tries"

printf '%s' "$long" > "$fx/seed/proofs/ns.lean"; push "again: as it was"
rm -f "$MOCK_SITE"/cands.*.json; rm -rf "$MSG"/oma-purge-len*; run --main-sync   # (its paths named here, not in the next case)

# 4c. SITE_PURGE_SKIPS: a round whose blobs cannot be fetched passes over its proofs to measure (never confirmed), sends
# the rest with its cursors, and the sweep goes on; past that many rounds, as without it. An index the site finds too old
# after the first round is asked for again; without SITE_PURGE_SKIPS, or in the first round, the pass ends there
sed -i 's/^PG_STALE_WAIT=30$/PG_STALE_WAIT=0/' "$fx/repo/tools/site_batch.sh"; grep -q '^PG_STALE_WAIT=0$' "$fx/repo/tools/site_batch.sh" || fail "PG_STALE_WAIT not found"
# (PG_COOL: the time after a refusal in which GitHub is not asked; 0 in the cases that count its answers)
cool() { sed -i "s/^PG_COOL=[0-9]*\$/PG_COOL=$1/" "$fx/repo/tools/site_batch.sh"; grep -q "^PG_COOL=$1\$" "$fx/repo/tools/site_batch.sh" || fail "PG_COOL not found"; }
cool 0
skips() {  # <SITE_PURGE_SKIPS> <refused fetches of blobs> <pauses>: rounds of a statement and a proof to measure each
  rm -f "$MOCK_SITE"/cands.*.json "$fx/tries"; rm -rf "$MSG"/oma-purge-len*
  printf '%s' "$long-- $RANDOM$RANDOM" > "$fx/seed/proofs/ns.lean"; push "skips $RANDOM"
  offer 1 5 "$(cand 61 statements/st.lean "$(blob a)")" "$(cand 62 proofs/ns.lean "$(blob "$long -- w")" "$L" not_shorter)"
  offer 2 7 "$(cand 63 statements/st.lean "$(blob b)")" "$(cand 64 proofs/ns.lean "$(blob "$long -- x")" "$L" not_shorter)"
  offer 3 0 "$(cand 65 reductions/rd.R1.lean "$(blob c)")"
  KIND=blobs REFUSE=$2 SITE_PURGE_PAUSES=$3 SITE_PURGE_SKIPS=$1 PATH="$fx/gshim:$PATH" run --main-sync; tries=$(cat "$fx/tries" 2> /dev/null | wc -l)
}
sent() { jq -sc 'map([(.confirmed | map(.seq)), .cursor])' "$MOCK_SITE/confirm.log" 2> /dev/null; }
skips 5 99 "0 0"
[[ $(sent) == "[[[61],5],[[63],7],[[65],0]]" && $tries == 4 ]] && ok "blobs always refused, 5 rounds may: every round's rest, no proof, one try after the first round" || fail "skips 5: $(sent), $tries tries, $(grep purge "$fx/err")"
skips 1 99 off
[[ $(sent) == "[[[61],5],[[63],null]]" ]] && ok "one round may: the second ends the pass, its cursors left" || fail "skips 1: $(sent), $(grep purge "$fx/err")"
for v in 0 "" x 100; do
  skips "$v" 99 off
  [[ $(sent) == "[[[61],null]]" ]] && ok "SITE_PURGE_SKIPS=[$v]: the first round ends the pass" || fail "skips [$v]: $(sent)"
done
skips 5 1 off
[[ $(sent) == "[[[61],5],[[63,64],7],[[65],0]]" ]] && ok "refused once: the next round measures again" || fail "skips, once: $(sent), $(grep purge "$fx/err")"
skips 5 0 off
[[ $(sent) == "[[[61,62],5],[[63,64],7],[[65],0]]" ]] && ok "nothing refused: as without it" || fail "skips, none: $(sent)"
cool 60; skips 5 99 off
[[ $(sent) == "[[[61],5],[[63],7],[[65],0]]" && $tries == 1 ]] && ok "refused: not asked again by the rounds of the next minute, every round's rest sent" || fail "skips, a minute: $(sent), $tries tries, $(grep purge "$fx/err")"
skips 5 0 off
[[ $(sent) == "[[[61,62],5],[[63,64],7],[[65],0]]" ]] && ok "nothing refused: every round measures" || fail "skips, a minute, none: $(sent)"
cp "$MOCK_SITE/cands.2.json" "$MOCK_SITE/cands.4.json"; mv "$MOCK_SITE/cands.3.json" "$MOCK_SITE/cands.5.json"
echo '{"ok": true, "candidates": [], "skipped": "no_index"}' | tee "$MOCK_SITE/cands.2.json" > "$MOCK_SITE/cands.3.json"
SITE_PURGE_SKIPS=5 run --main-sync
[[ $(sent) == "[[[61,62],5],[[63,64],7],[[65],0]]" ]] && ok "an old index twice after round 1: asked again" || fail "no_index: $(sent), $(grep purge "$fx/err")"
SITE_PURGE_SKIPS=0 run --main-sync
[[ $(sent) == "[[[61,62],5]]" ]] && ok "an old index, no skips: the pass ends" || fail "no_index, 0: $(sent)"
cp "$MOCK_SITE/cands.2.json" "$MOCK_SITE/cands.1.json"; SITE_PURGE_SKIPS=5 run --main-sync
[[ -z $(sent | grep -v '^\[\]$') && $(wc -l < "$MOCK_SITE/candidates.log") == 1 ]] && ok "an old index in round 1: nothing" || fail "no_index, round 1: $(sent)"
printf '%s' "$long" > "$fx/seed/proofs/ns.lean"; push "skips: as it was"
rm -f "$MOCK_SITE"/cands.*.json; rm -rf "$MSG"/oma-purge-len*; run --main-sync

# 5. the candidates unreadable, or nothing offered (the gate closed): no fetch, nothing sent
echo 503 > "$MOCK_SITE/cands_status"; git -C "$MSG" update-ref -d refs/batch/main-purge
run --main-sync
[[ ! -s $MOCK_SITE/confirm.log ]] && ! git -C "$MSG" rev-parse -q --verify refs/batch/main-purge > /dev/null && grep -q "candidates could not be read" "$fx/err" &&
  ok "candidates unreadable: nothing" || fail "candidates unreadable: $(grep purge "$fx/err")"
rm -f "$MOCK_SITE/cands_status"
echo '{"ok": true, "candidates": [], "skipped": "closed"}' > "$MOCK_SITE/cands.1.json"
run --main-sync
[[ ! -s $MOCK_SITE/confirm.log ]] && grep -q "nothing offered (closed)" "$fx/err" && ok "closed: nothing" || fail "closed: $(grep purge "$fx/err")"

# 6. main's proof cannot be measured (prooflen.py fails): the proof not confirmed, the statement still is
rm -f "$MOCK_SITE"/cands.*.json
offer 1 0 "$(cand 41 statements/st.lean "$(blob a)")" "$(cand 42 proofs/ns.lean "$(blob "$long -- v")" "$L" not_shorter)"
mkdir -p "$fx/shim"; real=$(command -v python3)
printf '#!/bin/sh\nfor a in "$@"; do case "$a" in *prooflen.py) [ "$1" = -I ] && [ "$2" = "$a" ] && exit 1;; esac; done\nexec %s "$@"\n' "$real" > "$fx/shim/python3"; chmod +x "$fx/shim/python3"
rm -rf "$fx/bc" "$MSG"/oma-purge-len*; PATH="$fx/shim:$PATH" run --main-sync
[[ $(confirmed | jq -c 'map(.seq)') == "[41]" ]] && ok "a proof that cannot be measured: not confirmed" || fail "prooflen failing: $(confirmed)"

# 7. the confirmations not answered: logged, nothing more
rm -f "$MOCK_SITE"/cands.*.json; offer 1 5 "$(cand 51 statements/st.lean "$(blob a)")"; offer 2 0 "$(cand 52 statements/st.lean "$(blob b)")"
echo 500 > "$MOCK_SITE/confirm_status"
run --main-sync
[[ $(wc -l < "$MOCK_SITE/candidates.log") == 1 ]] && grep -q "confirmations were not answered" "$fx/err" && ok "confirm failing: stops" || fail "confirm failing: $(grep purge "$fx/err")"
rm -f "$MOCK_SITE/confirm_status"
# a lost first round leaves oma-purge-last where it was: the paths since the last purge are named again
printf '%s' "newer" > "$fx/seed/statements/newer.lean"; push four
rm -f "$MOCK_SITE"/cands.*.json; echo 500 > "$MOCK_SITE/confirm_status"
run --main-sync
rm -f "$MOCK_SITE/confirm_status"
run --main-sync
[[ $(jq -c .paths "$MOCK_SITE/candidates.log") == '["statements/newer.lean"]' ]] && ok "a lost round: the same paths named again" || fail "paths after a lost round: $(cat "$MOCK_SITE/candidates.log")"
run --main-sync
[[ $(jq -c .paths "$MOCK_SITE/candidates.log") == '[]' ]] && ok "a confirmed round: oma-purge-last moved" || fail "paths after a confirmed round: $(cat "$MOCK_SITE/candidates.log")"

# 7b. more than 500 paths since the last purge: the first 500, never none (pipefail and a closed pipe)
for i in $(seq 1 600); do printf '%s' "s$i" > "$fx/seed/statements/many$i.lean"; done; push many
run --main-sync
[[ $(jq -c '.paths | length' "$MOCK_SITE/candidates.log") == 500 ]] && ok "600 paths changed: 500 named" || fail "many paths: $(jq -c '.paths | length' "$MOCK_SITE/candidates.log")"

# 7c. time floors: a budget too short for a round (ms_end 4 s before the budget's end): no call at all; candidates
# answered late, with less than 15 s left: the statement confirmed, the proof not judged, and no cursors sent
SITE_PURGE_SECONDS=22 run --main-sync
[[ ! -e $MOCK_SITE/candidates.log ]] && grep -q "no time for round 1" "$fx/err" && ok "less than 20 s: no round" || fail "time floor: $(grep purge "$fx/err")"
rm -f "$MOCK_SITE"/cands.*.json
offer 1 5 "$(cand 61 statements/st.lean "$(blob a)")" "$(cand 62 proofs/ns.lean "$(blob "$long -- w")" "$L" not_shorter)"
echo 13 > "$MOCK_SITE/cands_delay"
SITE_PURGE_SECONDS=31 run --main-sync
rm -f "$MOCK_SITE/cands_delay"
[[ $(confirmed | jq -c 'map(.seq)') == "[61]" && $(jq -c 'has("cursor") or has("tail")' "$MOCK_SITE/confirm.log") == false && $(wc -l < "$MOCK_SITE/candidates.log") == 1 ]] &&
  ok "out of time while judging: what was confirmed is sent, the cursors are not" || fail "partial: $(cat "$MOCK_SITE/confirm.log"; grep purge "$fx/err")"

# 8. a slow site: stopped at SITE_PURGE_SECONDS; SITE_PURGE=0: none
rm -f "$MOCK_SITE"/cands.*.json; echo 60 > "$MOCK_SITE/cands_delay"
t=$(date +%s); SITE_PURGE_SECONDS=27 run --main-sync; t=$(( $(date +%s) - t ))
(( t < 40 )) && grep -Eq "purge: ran out of its 27 s|candidates could not be read" "$fx/err" && [[ ! -s $MOCK_SITE/confirm.log ]] && ok "stopped at its budget ($t s)" || fail "budget: $t s $(grep purge "$fx/err")"
rm -f "$MOCK_SITE/cands_delay"
SITE_PURGE=0 run --main-sync
[[ ! -e $MOCK_SITE/candidates.log ]] && ok "SITE_PURGE=0: none" || fail "SITE_PURGE=0 still asked"
SITE_DEADLINE=$(( $(date +%s) + 15 )) run --main-sync
[[ ! -e $MOCK_SITE/candidates.log ]] && ok "no time before the deadline: none" || fail "purged past the deadline"

# 8b. rounds go on while the tail is not drained, even with the sweep's cursor back at 0 (tailDone false)
rm -f "$MOCK_SITE"/cands.*.json
offer 1 0 "$(cand 71 statements/st.lean "$(blob a)")"; jq -c '.tailDone = false' "$MOCK_SITE/cands.1.json" > "$MOCK_SITE/c.tmp" && mv "$MOCK_SITE/c.tmp" "$MOCK_SITE/cands.1.json"
offer 2 0 "$(cand 72 statements/st.lean "$(blob b)")"
offer 3 0 "$(cand 73 statements/st.lean "$(blob c)")"
run --main-sync
[[ $(wc -l < "$MOCK_SITE/candidates.log") == 2 && $(confirmed | jq -c 'map(.seq)') == "[71,72]" ]] && ok "a tail not drained: asked again; drained and the cursor at 0: done" ||
  fail "tail: $(wc -l < "$MOCK_SITE/candidates.log") rounds, $(confirmed)"

# 8c. a purge fetch whose leader ends on TERM while its helper ignores TERM (git gone, its git-remote-https living on):
# at its own time (a real --main-sync, holding its lock), and at purge_bounded's deadline (the call's own time made
# longer than the budget): nothing of it survives, none was given the lock's fd 9, and the next --main-sync takes the lock
realgit=$(command -v git); mkdir -p "$fx/stallbin"
cat > "$fx/stallbin/git" <<EOF2
#!/bin/bash
if [[ " \$* " == *" fetch "* && "\$*" == *refs/batch/main-purge* ]]; then
  ( trap '' TERM; exec -a oma-purge-helper-$PORT sleep 300 ) &
  exec -a oma-purge-stall-$PORT sleep 300
fi
exec "$realgit" "\$@"
EOF2
chmod +x "$fx/stallbin/git"
stalled() { pgrep -f "oma-purge-(helper|stall)-$PORT" > /dev/null; }
lockf="$fx/ws/.git/oma-main-sync.flock"
rm -f "$MOCK_SITE"/cands.*.json; offer 1 0 "$(cand 81 statements/st.lean "$(blob a)")"
t=$(date +%s); PATH="$fx/stallbin:$PATH" SITE_PURGE_SECONDS=30 run --main-sync; t=$(( $(date +%s) - t )); sleep 0.3
! stalled && flock -n "$lockf" true && grep -q "purge: main could not be fetched" "$fx/err" && [[ ! -s $MOCK_SITE/confirm.log ]] &&
  ok "a stalled purge fetch, its helper ignoring TERM: stopped at its time ($t s), nothing left, the lock free" ||
  { fail "stalled purge fetch ($t s): $(pgrep -af "oma-purge-.*-$PORT") lock $(flock -n "$lockf" true && echo free || echo held): $(tail -5 "$fx/err")"; pkill -KILL -f "oma-purge-.*-$PORT"; }
SITE_PURGE=0 run --main-sync
! grep -q "another --main-sync runs" "$fx/err" && ok "the next --main-sync takes the lock" || fail "the lock still held: $(cat "$fx/err")"
rm -f "$MOCK_SITE"/cands.*.json "$MOCK_SITE"/candidates.log; offer 1 0 "$(cand 82 statements/st.lean "$(blob a)")"
PATH="$fx/stallbin:$PATH" WS="$fx/ws" BC="$fx/bc9" ROOT="$fx/repo" bash -c '
  source /dev/stdin <<< "$(sed -n "/^log() /p; /^SUB_RE=/p; /^grp_stop() {/,/^}/p; /^run_grp() {/,/^}/p; /^kill_bounded() {/,/^}/p; /^token() {/,/^}/p; /^SYNC_FETCH=/p; /^MS_DIR=/,/^main_sync_run()/p; /^PG_DIR=/,/^if \[\[ \${1:-} == --main-sync \]\]; then\$/p" "$0" | sed "\$d")"
  exec 9> "$1"; flock -n 9 || { echo "no lock" >&2; exit 3; }
  GD="$WS/.git/oma-main-sync"; G=(git -C "$GD"); SITE=$OMA_SITE; mkdir -p "$BC"; MAIN_REF=refs/batch/main-full
  ms_secs() { echo 300; }   # (a call whose own time is past the budget: only purge_bounded stops it)
  t0=$(date +%s); purge_bounded 30; echo "took $(( $(date +%s) - t0 ))" >&2' "$fx/repo/tools/site_batch.sh" "$lockf" 2> "$fx/err"
dt=$(sed -n 's/^took //p' "$fx/err"); sleep 0.3
[[ $dt =~ ^[0-9]+$ ]] && (( dt <= 31 )) && ! stalled && flock -n "$lockf" true && grep -q "purge: ran out of its 30 s: stopped" "$fx/err" &&
  ok "the same at purge_bounded's deadline ($dt s): nothing left, the lock free" ||
  { fail "purge deadline: $dt s, $(pgrep -af "oma-purge-.*-$PORT") lock $(flock -n "$lockf" true && echo free || echo held): $(cat "$fx/err")"; pkill -KILL -f "oma-purge-.*-$PORT"; }

# 8d. the LAST candidate a proof whose main blob cannot be read in its time (the read stopped at pg_secs): that proof
# not judged, so the offer is not whole: what was confirmed before it is sent, the cursors are not (never moved past it)
mkdir -p "$fx/slowbin"
cat > "$fx/slowbin/git" <<EOF2
#!/bin/bash
[[ " \$* " == *" cat-file blob $(blob "$long") "* ]] && exec -a oma-purge-slowblob-$PORT sleep 300
exec "$realgit" "\$@"
EOF2
chmod +x "$fx/slowbin/git"
rm -f "$MOCK_SITE"/cands.*.json
offer 1 5 "$(cand 91 statements/st.lean "$(blob a)")" "$(cand 92 proofs/ns.lean "$(blob "$long -- z")" "$L" not_shorter)"
rm -rf "$MSG"/oma-purge-len*   # (no length kept: the blob must be read)
t=$(date +%s); PATH="$fx/slowbin:$PATH" SITE_PURGE_SECONDS=31 run --main-sync; t=$(( $(date +%s) - t )); sleep 0.3
[[ $(confirmed | jq -c 'map(.seq)') == "[91]" && $(jq -c 'has("cursor") or has("tail")' "$MOCK_SITE/confirm.log") == false ]] && ! pgrep -f "oma-purge-slowblob-$PORT" > /dev/null &&
  ok "the last proof's blob read out of time ($t s): not judged, the cursors not sent" ||
  { fail "last proof out of time ($t s): $(cat "$MOCK_SITE/confirm.log"; grep purge "$fx/err")"; pkill -KILL -f "oma-purge-slowblob-$PORT"; }

# 8e. a length kept from an earlier pass: the proof judged without reading its blob (the same blob read would stall);
# lengths kept for ANOTHER prooflen.py are never read, and deleted
rm -f "$MOCK_SITE"/cands.*.json
offer 1 5 "$(cand 95 proofs/ns.lean "$(blob "$long -- k")" "$L" not_shorter)"
mkdir -p "$LD" "$MSG/oma-purge-len.0123456789ab"; echo "$L" > "$LD/$(blob "$long")"; echo 1 > "$MSG/oma-purge-len.0123456789ab/$(blob "$long")"
PATH="$fx/slowbin:$PATH" SITE_PURGE_SECONDS=31 run --main-sync; sleep 0.3
[[ $(confirmed | jq -c 'map(.seq)') == "[95]" ]] && ! grep -q "fetched at once" "$fx/err" && ! pgrep -f "oma-purge-slowblob-$PORT" > /dev/null &&
  [[ ! -e $MSG/oma-purge-len.0123456789ab ]] &&
  ok "a kept length: judged with no blob read or fetch; another rule's lengths deleted" ||
  { fail "kept length: $(confirmed); $(grep purge "$fx/err"); $(ls "$MSG")"; pkill -KILL -f "oma-purge-slowblob-$PORT"; }
# another rule (prooflen.py changed): the length kept under the old hash is not used: measured again (the new rule
# says 999999, so a candidate of length L is now shorter: not confirmed)
rm -f "$MOCK_SITE"/cands.*.json
offer 1 5 "$(cand 96 proofs/ns.lean "$(blob "$long -- j")" "$L" not_shorter)"
mkdir -p "$fx/rule/tools"; cp "$fx/repo/tools/"* "$fx/rule/tools/"
printf 'def shorter(o, n):\n    return n < o\nif __name__ == "__main__":\n    print(999999)\n' > "$fx/repo/tools/prooflen.py"   # (another rule)
mkdir -p "$LD"; echo "$L" > "$LD/$(blob "$long")"
run --main-sync
cp "$fx/rule/tools/prooflen.py" "$fx/repo/tools/prooflen.py"
[[ $(confirmed | jq -c 'map(.seq)') == "[]" && ! -e $LD ]] && ok "prooflen.py changed: old lengths not used, deleted" ||
  fail "rule change: $(confirmed); $(grep purge "$fx/err"); $(ls "$MSG")"

# 8f. main's blobs cannot be fetched at once: their proofs not judged (no blob read one by one, no cursors sent: the
# pass ends), a statement in the same round still confirmed
rm -f "$MOCK_SITE"/cands.*.json; rm -rf "$MSG"/oma-purge-len*
offer 1 5 "$(cand 97 statements/st.lean "$(blob a)")" "$(cand 98 proofs/ns.lean "$(blob "$long -- i")" "$L" not_shorter)"
mkdir -p "$fx/nofetch"
cat > "$fx/nofetch/git" <<EOF2
#!/bin/bash
[[ " \$* " == *" --stdin origin "* ]] && exit 128
[[ " \$* " == *" cat-file blob "* ]] && { echo read >> "$fx/nofetch/reads"; }
exec "$realgit" "\$@"
EOF2
chmod +x "$fx/nofetch/git"; rm -f "$fx/nofetch/reads"
PATH="$fx/nofetch:$PATH" run --main-sync
[[ $(confirmed | jq -c 'map(.seq)') == "[97]" && $(jq -c 'has("cursor") or has("tail")' "$MOCK_SITE/confirm.log") == false && ! -e $fx/nofetch/reads ]] &&
  grep -q "could not be fetched: their proofs not judged" "$fx/err" && ok "blobs not fetched: proofs not judged, no reads one by one, no cursors" ||
  fail "prefetch failing: $(cat "$MOCK_SITE/confirm.log"); $(grep purge "$fx/err"); reads $(cat "$fx/nofetch/reads" 2>/dev/null)"

# 9. a claim run never purges
run
[[ ! -e $MOCK_SITE/candidates.log ]] && ok "a claim run: no purge" || fail "a claim run asked for candidates"

(( FAILS == 0 )) && echo "test_site_purge: all passed" || { echo "test_site_purge: $FAILS failed"; exit 1; }
