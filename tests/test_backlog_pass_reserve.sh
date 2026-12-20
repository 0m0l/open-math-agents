#!/usr/bin/env bash
# tools/backlog_pass.sh takes the final reservation of a path (tools/path_reserve.sh; Julian's P1, 19 Dec 13:36Z, the
# cross-lane race) right before each merge through the merge API, as tools/verdict_one.sh does. With the REAL
# backlog_pass.sh and path_reserve.sh (GitHub and the site stubbed; the site's answer in the test file form,
# OMA_PATH_RESERVE_ANSWER):
#   1. the switch .github/path-reserve absent, or "on <a time past>": no reservation asked, merged as before;
#   2. on, reserved: one request (holder backlog:<pr>, the path), then merged;
#   3. on, held by a site receipt credited at acceptance: not merged, its label kept, said why; the next one goes on;
#   4. on, no usable answer: not merged (fail closed), said so;
#   5. on, tools/path_reserve.sh missing from the checkout: not merged (fail closed).
# The reserve-writers review (984e3a7, P1-1/P1-2): the switch is read from MAIN through the API at each merge attempt,
# never the pass's checkout (the merger's copy at the pass's start):
#   6. the reviewers' repro: main's switch on, the stale checkout's off, the path held: not merged, not credited (before:
#      merged and credited with 0 reservation calls);
#   7. main's switch unreadable (HTTP 502, or a directory): held, never off;
#   8. a merge attempt that fails ("base branch was modified"): the reservation is taken again before the next attempt.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
fail() { echo "FAIL: $*" >&2; [[ -f $RUN/pass.log ]] && sed 's/^/  pass: /' "$RUN/pass.log" >&2; exit 1; }
export REPO=test/backlog GH_TOKEN=offline OMA_SITE=http://site.invalid FIX="$scratch/state"
unset GITHUB_WORKSPACE OMA_WRITER_SPACING ACTIONS_ID_TOKEN_REQUEST_URL LEDGER_FILE OMA_CREDIT_BATCH MERGER_V2 MERGER_V3 SITE_OIDC || :
export OMA_PATH_RESERVE_RETRY_SLEEP=0
mkdir -p "$scratch/bin" "$FIX"
export PATH="$scratch/bin:$PATH"

# GitHub: every pull request <n> adds proofs/p<n>.lean, checked and accepted; $FIX/<n>.merged once merged
cat > "$scratch/bin/gh" <<'SH'
#!/usr/bin/env bash
set -eu
H=$(printf 'a%.0s' {1..40})
pr_json() {
  local n=$1 state=open
  [[ -e $FIX/$n.merged ]] && state=closed
  printf '{"number":%s,"state":"%s","title":"proof","draft":false,"base":{"ref":"main"},"head":{"sha":"%s"},"user":{"login":"author"},"labels":[{"name":"needs-human-review"}]}\n' "$n" "$state" "$H"
}
echo "$*" >> "$FIX/gh.log"
case "$*" in
  'api --paginate repos/test/backlog/issues?'*) cat "$FIX/list" ;;
  'api repos/test/backlog/pulls/'*'/files') echo "[{\"status\":\"added\",\"filename\":\"proofs/p$(cut -d/ -f5 <<< "$2").lean\"}]" ;;
  'api repos/test/backlog/pulls/'*) pr_json "${2##*/}" ;;
  'api repos/test/backlog/actions/runs?head_sha='*) echo 123 ;;
  'run download 123 --repo test/backlog -n verdict -D art') mkdir -p art; echo '{"verdict":"accepted"}' > art/verdict.json ;;
  'api -H Accept: application/vnd.github.raw+json repos/test/backlog/contents/.github/path-reserve?ref=main')
    if [[ -e $FIX/main-switch-error ]]; then echo 'gh: Bad Gateway (HTTP 502)' >&2; exit 1; fi
    [[ -e $FIX/main-switch ]] || { echo 'gh: Not Found (HTTP 404)' >&2; exit 1; }
    cat "$FIX/main-switch" ;;
  'api -H Accept: application/vnd.github.raw+json repos/test/backlog/contents/'*'?ref=main') echo 'gh: Not Found (HTTP 404)' >&2; exit 1 ;;
  'api repos/test/backlog/contents/'*) echo 5389ecd09caee5c664540519f308971acf38f614; echo base64
    printf 'theorem t : True := trivial\n' | base64 ;;
  'pr merge '*) if [[ -e $FIX/merge-fail-once ]]; then rm -f "$FIX/merge-fail-once"; echo 'base branch was modified' >&2; exit 1; fi
    touch "$FIX/$3.merged" ;;
  'pr comment '*|'pr edit '*|'pr ready '*) : ;;
  *) echo "unexpected GitHub call: $*" >&2; exit 1 ;;
esac
SH
# The site (credit.sh only: the reservation's answer is the file OMA_PATH_RESERVE_ANSWER)
cat > "$scratch/bin/curl" <<'SH'
#!/usr/bin/env bash
echo '{"ok":true}'
SH
chmod +x "$scratch/bin/gh" "$scratch/bin/curl"

RUN="$scratch/run"
mkdir -p "$RUN/base/tools" "$RUN/base/data" "$RUN/base/.github"
cp "$repo"/tools/{backlog_pass.sh,flagged_hold.sh,merger_spacing.sh,credit.sh,gh_get.sh,path_reserve.sh} "$RUN/base/tools/"
echo '{}' > "$RUN/base/data/catalog.json"
printf 'print(%s)\n' "'{\"type\":\"proof\",\"kind\":\"open\"}'" > "$RUN/base/tools/lint.py"
export CREDIT_RETRY_FILE="$RUN/credit_retry.txt"; : > "$CREDIT_RETRY_FILE"
export OMA_PATH_RESERVE_ANSWER="$FIX/answer" OMA_PATH_RESERVE_LOG="$FIX/reserve.log"
pass() {  # pass <switch line or "-" for none> <pull requests...>: one backlog pass as the merger starts it
  # (main's switch: MAINSW when set ("-": none), else the same as the checkout's)
  local sw=$1 msw=${MAINSW-$1}; shift
  if [[ $sw == - ]]; then rm -f "$RUN/base/.github/path-reserve"; else printf '%s\n' "$sw" > "$RUN/base/.github/path-reserve"; fi
  if [[ $msw == - ]]; then rm -f "$FIX/main-switch"; else printf '%s\n' "$msw" > "$FIX/main-switch"; fi
  printf '%s\n' "$@" > "$FIX/list"; : > "$FIX/reserve.log"; rm -f "$FIX"/*.merged
  rm -rf "$RUN/backlog"; mkdir -p "$RUN/backlog"; cp -a "$RUN/base" "$RUN/backlog/base"
  ( cd "$RUN/backlog" && env LANES=1 BACKLOG_REUSE_BASE=1 bash base/tools/backlog_pass.sh > "$RUN/pass.log" 2>&1 ) || fail "the pass failed"
}
ans() { printf '%s\n' "$1" > "$FIX/answer"; }
ok='{"ok": true, "required": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {"proofs/p501.lean": {"ok": true}, "proofs/p502.lean": {"ok": true}}}'

# 1. the switch off (no file; on until a time past): nothing asked, merged
for sw in - "on 1000000000" off; do
  ans 'not json'
  pass "$sw" 501
  [[ -e $FIX/501.merged ]] || fail "switch '$sw': not merged"
  [[ ! -s $FIX/reserve.log ]] || fail "switch '$sw': a reservation was asked: $(cat "$FIX/reserve.log")"
done
# 2. on, reserved: one request, then merged
ans "$ok"; pass on 501
[[ -e $FIX/501.merged ]] || fail "reserved: not merged"
jq -se 'length == 1 and .[0].holder == "backlog:501" and .[0].items == [{"path": "proofs/p501.lean"}]' "$FIX/reserve.log" > /dev/null ||
  fail "reserved: the request $(cat "$FIX/reserve.log")"
# 3. on, the path held by a receipt credited at acceptance: not merged, label kept, said why; #502 still merged
ans '{"ok": true, "required": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {"proofs/p501.lean": {"ok": false, "by": "receipt 60"}}}'
: > "$FIX/gh.log"; pass on 501
[[ ! -e $FIX/501.merged ]] || fail "held: merged"
grep -q '#501: held: site receipt 60 was credited at acceptance for proofs/p501.lean' "$RUN/pass.log" || fail "held: not said"
! grep -qE '^pr (merge|close|ready) 501|^pr edit 501|^pr comment 501' "$FIX/gh.log" || fail "held: touched: $(grep '^pr ' "$FIX/gh.log")"
ans "$ok"; pass on 501 502
[[ -e $FIX/501.merged && -e $FIX/502.merged ]] || fail "two reserved: not both merged"
# 4. on, no usable answer (none, an error, a lease ending too soon): not merged
for a in MISSING '{"error": "unauthorized"}' \
         '{"ok": true, "reserved": true, "until": "2000-01-01T00:00:00.000Z", "results": {"proofs/p501.lean": {"ok": true}}}'; do
  if [[ $a == MISSING ]]; then rm -f "$FIX/answer"; else ans "$a"; fi
  pass on 501
  [[ ! -e $FIX/501.merged ]] || fail "no answer ($a): merged"
  grep -q '#501: held: the final reservation of proofs/p501.lean got no answer' "$RUN/pass.log" || fail "no answer ($a): not said"
done
# 5. on, the helper missing from the checkout: not merged
ans "$ok"; rm -f "$RUN/base/tools/path_reserve.sh"
pass on 501
[[ ! -e $FIX/501.merged ]] || fail "helper missing: merged"
grep -q '#501: held: tools/path_reserve.sh is missing' "$RUN/pass.log" || fail "helper missing: not said"
# 6. the reviewers' repro: main on, the pass's checkout off; held by a receipt: not merged, not credited
cp "$repo/tools/path_reserve.sh" "$RUN/base/tools/"
ans '{"ok": true, "required": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {"proofs/p501.lean": {"ok": false, "by": "receipt 61"}}}'
: > "$FIX/gh.log"; MAINSW=on pass - 501
[[ ! -e $FIX/501.merged ]] || fail "stale checkout: merged"
[[ $(jq -s length "$FIX/reserve.log") == 1 ]] || fail "stale checkout: reservations $(cat "$FIX/reserve.log")"
grep -q '#501: held: site receipt 61 was credited at acceptance' "$RUN/pass.log" || fail "stale checkout: not said"
! grep -qE '^pr (merge|comment) 501' "$FIX/gh.log" || fail "stale checkout: merged or credited: $(grep '^pr ' "$FIX/gh.log")"
# (and the other way round: main off, the checkout's copy on: no reservation, merged)
ans 'not json'; MAINSW=- pass on 501
[[ -e $FIX/501.merged && ! -s $FIX/reserve.log ]] || fail "main off: not merged, or asked"
# 7. main's switch unreadable: held
ans "$ok"; touch "$FIX/main-switch-error"; pass on 501; rm -f "$FIX/main-switch-error"
[[ ! -e $FIX/501.merged ]] || fail "unreadable main switch: merged"
grep -q '#501: held: .github/path-reserve on main could not be read' "$RUN/pass.log" || fail "unreadable main switch: not said"
# 8. a failed merge attempt: reserved again before the next
ans "$ok"; touch "$FIX/merge-fail-once"; pass on 501
[[ -e $FIX/501.merged ]] || fail "retry: not merged"
[[ $(jq -s 'map(.holder)' -c "$FIX/reserve.log") == '["backlog:501","backlog:501"]' ]] || fail "retry: reservations $(cat "$FIX/reserve.log")"
echo "backlog pass path reservation: switch off as before, reserved then merged, held and no answer left open, helper missing held: passed."
