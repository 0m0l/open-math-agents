#!/usr/bin/env bash
# tools/land_audit_stop.sh <stop-pending.json> <work>: the land audit's stop for a pending MISMATCH (tools/land_audit.py
# stop: one commit on main adding .github/land-audit-stop; already there, or written before and removed since by an
# operator: nothing written), pushed from the checkout in GITHUB_WORKSPACE with the job's token (persisted by checkout);
# refused for good (exit 3): again with the App's installation token (OMA_APP_ID, OMA_APP_KEY: from the environment
# only, never on a command line: GIT_CONFIG_* clears the checkout's header and sets the App's). Run twice by
# .github/workflows/land-audit.yml's record job: first, before anything else, for the stop pending in the state; then
# for a MISMATCH found this run. Exit: tools/land_audit.py stop's (0: on main, or written before; 4: the pending record
# is damaged, nothing written; 5: the switch on main is not on, nothing written). work/stop-commit:
# the stop's commit; work/stop-earlier: written before and removed since. The pending record gets the commit about to
# be pushed (stop_commit) before the push.
set -uo pipefail
P=$1 W=$2
here=$(cd "$(dirname "$0")" && pwd)
repo=${GITHUB_WORKSPACE:-.}
mkdir -p "$W"
# (a damaged pending record: stop-text refuses it (exit 4): no stop is ever written from it)
python3 -I "$here/land_audit.py" stop-text --mismatch "$P" --run-url "${RUN_URL:-}" > "$W/stop.txt" || exit
rc=0; python3 -I "$here/land_audit.py" stop --repo "$repo" --text "$W/stop.txt" --work "$W" --pending "$P" || rc=$?
if [ "$rc" = 3 ] && [ -n "${OMA_APP_ID:-}" ] && [ -n "${OMA_APP_KEY:-}" ] && [ -n "${REPO:-}" ]; then
  # (the job's token refused for a reason other than a race: the App's installation token)
  K=$(umask 077; mktemp); printf '%s\n' "$OMA_APP_KEY" > "$K"; NOW=$(date -u +%s)
  b64u() { openssl base64 -A | tr '+/' '-_' | tr -d '='; }
  H=$(printf '{"alg":"RS256","typ":"JWT"}' | b64u)
  PL=$(printf '{"iat":%d,"exp":%d,"iss":"%s"}' $((NOW - 60)) $((NOW + 540)) "$OMA_APP_ID" | b64u)
  S=$(printf '%s.%s' "$H" "$PL" | openssl dgst -sha256 -sign "$K" 2>/dev/null | b64u); rm -f "$K"
  J="$H.$PL.$S"; CFG=$(umask 077; mktemp); printf 'header = "Authorization: Bearer %s"\n' "$J" > "$CFG"
  INST=$(curl -sS -m 30 --retry 3 -K "$CFG" -H "Accept: application/vnd.github+json" "https://api.github.com/repos/$REPO/installation" | jq -r '.id // empty')
  TOK=""; [ -n "$INST" ] && TOK=$(curl -sS -m 30 --retry 3 -X POST -K "$CFG" -H "Accept: application/vnd.github+json" "https://api.github.com/app/installations/$INST/access_tokens" | jq -r '.token // empty')
  rm -f "$CFG"
  if [ -n "$TOK" ]; then
    echo "::add-mask::$TOK"
    B=$(printf 'x-access-token:%s' "$TOK" | base64 -w0); echo "::add-mask::$B"
    rc=0
    GIT_CONFIG_COUNT=2 GIT_CONFIG_KEY_0="http.https://github.com/.extraheader" GIT_CONFIG_VALUE_0="" \
      GIT_CONFIG_KEY_1="http.https://github.com/.extraheader" GIT_CONFIG_VALUE_1="AUTHORIZATION: basic $B" \
      python3 -I "$here/land_audit.py" stop --repo "$repo" --text "$W/stop.txt" --work "$W" --pending "$P" || rc=$?
  fi
fi
exit "$rc"
