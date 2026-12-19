#!/usr/bin/env bash
# Runs tools/shadow_scorecard.sql (READ ONLY: SELECTs) against D1 oma-submissions, one statement at a time, so that a
# statement whose table does not exist yet (sub_accept before the first shadow call, sub_path_reserve before 0014) is
# reported as skipped instead of failing the rest. docs/accept-live-runbook.md, "Shadow scorecard".
#
#   bash tools/shadow_scorecard.sh [--after <ISO>] <window start, ISO, e.g. 2026-12-19T14:43:00.000Z> [statement name ...]
#
# --after: the receipt statements' start (__AFTER__; default the window start): the deploy of the receipt seq fix and
# receipt_reused (@receipt_binding, @signatures_after, @receipt_mismatch_rows, @receipt_reused_rows).
#
# Needs npx wrangler with CLOUDFLARE_API_TOKEN (D1 read) and CLOUDFLARE_ACCOUNT_ID, as for any `wrangler d1 execute`.
# OMA_SCORECARD_DB overrides the database name (default oma-submissions; never oma-catalog or lts-bio-desk).
set -uo pipefail
iso='^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}(:[0-9]{2}(\.[0-9]{1,3})?)?Z$'
after=""; if [[ ${1:-} == --after ]]; then after=${2:-}; shift 2 || shift $#; [[ $after =~ $iso ]] || { echo "--after: not an ISO UTC time: $after" >&2; exit 2; }; fi
since=${1:?usage: shadow_scorecard.sh [--after <ISO>] <window start ISO> [name ...]}; shift
[[ $since =~ $iso ]] || { echo "not an ISO UTC time: $since" >&2; exit 2; }
after=${after:-$since}
db=${OMA_SCORECARD_DB:-oma-submissions}
sql=$(dirname "$0")/shadow_scorecard.sql
want=" $* "
# (statements: "-- @name ..." header, then the SELECT up to the next header; comment lines dropped)
awk -v s="$since" -v a="$after" '
  /^-- @/ { if (name != "") print name "\t" body; name = substr($2, 2); body = ""; next }
  /^--/ || name == "" { next }
  { gsub(/__SINCE__/, s); gsub(/__AFTER__/, a); body = body " " $0 }
  END { if (name != "") print name "\t" body }' "$sql" |
while IFS=$'\t' read -r name body; do
  [[ $want == "  " || $want == *" $name "* ]] || continue
  [[ $body =~ ^[[:space:]]*SELECT ]] || { echo "== @$name: not a SELECT, refused" >&2; continue; }
  echo "== @$name"
  if ! out=$(npx --no-install wrangler d1 execute "$db" --remote --json --command "$body" 2>&1); then
    if grep -q 'no such table' <<< "$out"; then echo "   skipped: $(grep -o 'no such table: [a-z_0-9]*' <<< "$out" | head -1) (not created yet)"
    elif grep -q 'no such column' <<< "$out"; then echo "   skipped: $(grep -o 'no such column: [a-z_0-9.]*' <<< "$out" | head -1) (migration 0015 / the new accept code not run yet)"
    else echo "   failed: $(tail -c 400 <<< "$out")"; fi
    continue
  fi
  jq -r '.[0].results // [] | if length == 0 then "   (no rows)" else (.[0] | keys_unsorted | join("\t")), (.[] | [.[] | tostring] | join("\t")) end' <<< "$out" 2>/dev/null ||
    echo "$out"
done
