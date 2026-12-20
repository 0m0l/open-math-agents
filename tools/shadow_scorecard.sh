#!/usr/bin/env bash
# Runs tools/shadow_scorecard.sql (READ ONLY: SELECTs) against D1 oma-submissions, one statement at a time. It reads
# sqlite_master once first and skips, without running it, every statement whose "[needs: ...]" table does not exist yet
# (sub_accept before the first shadow call, sub_path_reserve before 0014 or the Worker's first use), and says so; a
# statement that still fails on a missing table or column is reported skipped. docs/accept-live-runbook.md, "Shadow
# scorecard".
#
#   bash tools/shadow_scorecard.sh [--after <ISO>] <window start, ISO, e.g. 2026-12-19T14:43:00.000Z> [statement name ...]
#
# --after: the receipt statements' start (__AFTER__; default the window start): the deploy of the receipt seq fix and
# receipt_reused (@receipt_binding, @signatures_after, @receipt_mismatch_rows, @receipt_reused_rows).
#
# Exit: 0 every selected statement ran; 1 one failed (or none was selected); 3 none failed but one was skipped (a missing
# table or column: its criterion is not measured, so the scorecard is not a pass); 2 bad arguments (a statement name
# that is not in the scorecard among them, even next to known ones: the live-reserve review P2, it exited 0).
#
# The scorecard does NOT measure "credited exactly once" (agree is per row): run tools/credit_check.py for that.
#
# Needs npx wrangler with CLOUDFLARE_API_TOKEN (D1 read) and CLOUDFLARE_ACCOUNT_ID, as for any `wrangler d1 execute`.
# OMA_SCORECARD_DB overrides the database name (default oma-submissions; never oma-catalog or lts-bio-desk).
# OMA_SCORECARD_SQLITE=<file>: run against a local SQLite copy instead (opened read only; tests/test_shadow_scorecard.sh).
set -uo pipefail
iso='^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}(:[0-9]{2}(\.[0-9]{1,3})?)?Z$'
after=""; if [[ ${1:-} == --after ]]; then after=${2:-}; shift 2 || shift $#; [[ $after =~ $iso ]] || { echo "--after: not an ISO UTC time: $after" >&2; exit 2; }; fi
since=${1:?usage: shadow_scorecard.sh [--after <ISO>] <window start ISO> [name ...]}; shift
[[ $since =~ $iso ]] || { echo "not an ISO UTC time: $since" >&2; exit 2; }
after=${after:-$since}
db=${OMA_SCORECARD_DB:-oma-submissions}
case $db in oma-catalog|lts-bio-desk|lts-proposals) echo "refused: $db is not the submissions database" >&2; exit 2;; esac
local_db=${OMA_SCORECARD_SQLITE:-}
sql=$(dirname "$0")/shadow_scorecard.sql
want=" $* "
stmts=$(mktemp); trap 'rm -f "$stmts"' EXIT

# query <sql>: prints wrangler's --json shape ([{"results": [...]}]); non-zero with the error text on failure
query() {
  if [[ -n $local_db ]]; then
    python3 -I -c '
import json, sqlite3, sys
con = sqlite3.connect("file:" + sys.argv[1] + "?mode=ro", uri=True); con.row_factory = sqlite3.Row
try: rows = [dict(r) for r in con.execute(sys.argv[2])]
except sqlite3.Error as e: print(e); sys.exit(1)
print(json.dumps([{"results": rows}]))' "$local_db" "$1" 2>&1
  else
    npx --no-install wrangler d1 execute "$db" --remote --json --command "$1" 2>&1
  fi
}

if ! have=$(query "SELECT name FROM sqlite_master WHERE type IN ('table', 'view')"); then
  echo "cannot read sqlite_master: $(tail -c 400 <<< "$have")" >&2; exit 1
fi
have=" $(jq -r '.[0].results[].name' <<< "$have" | tr '\n' ' ') "

# (statements: "-- @name [needs: t1, t2 with col] ..." header, then the SELECT up to the next header; comments dropped)
awk -v s="$since" -v a="$after" '
  /^-- @/ { if (name != "") print name "\037" needs "\037" body; name = substr($2, 2); body = ""; needs = ""
            if (match($0, /\[needs: [^]]*\]/)) { n = substr($0, RSTART + 8, RLENGTH - 9); k = split(n, parts, ",")
              for (i = 1; i <= k; i++) { sub(/^ +/, "", parts[i]); split(parts[i], w, " "); needs = needs " " w[1] } }
            next }
  /^--/ || name == "" { next }
  { gsub(/__SINCE__/, s); gsub(/__AFTER__/, a); body = body " " $0 }
  END { if (name != "") print name "\037" needs "\037" body }' "$sql" > "$stmts" || { echo "cannot read $sql" >&2; exit 1; }
# (a name asked for that is no statement: bad arguments, nothing run)
unknown=""; for n in $want; do cut -d $'\037' -f1 "$stmts" | grep -Fxq -- "$n" || unknown="$unknown @$n"; done
[[ -z $unknown ]] || { echo "no such statement:$unknown" >&2; exit 2; }
# (\037 between the fields: a tab is IFS whitespace, and an empty needs would vanish. Read from a file, not a pipe: the
# counters below must survive the loop)
ran=0; failed=0; skipped=0
while IFS=$'\037' read -r -u 9 name needs body; do
  [[ $want == "  " || $want == *" $name "* ]] || continue
  [[ $body =~ ^[[:space:]]*SELECT ]] || { echo "== @$name: not a SELECT, refused" >&2; failed=$((failed + 1)); continue; }
  echo "== @$name"
  missing=""; for t in $needs; do [[ $have == *" $t "* ]] || missing="$missing $t"; done
  if [[ -n $missing ]]; then echo "   skipped: no table$missing (not created yet; not run)"; skipped=$((skipped + 1)); continue; fi
  if ! out=$(query "$body"); then
    if grep -q 'no such table' <<< "$out"; then echo "   skipped: $(grep -o 'no such table: [a-z_0-9]*' <<< "$out" | head -1) (not created yet)"
    elif grep -q 'no such column' <<< "$out"; then echo "   skipped: $(grep -o 'no such column: [a-z_0-9.]*' <<< "$out" | head -1) (its migration (0012, 0015, 0018) or the new accept code not run yet)"
    else echo "   failed: $(tail -c 400 <<< "$out")"; failed=$((failed + 1)); continue; fi
    skipped=$((skipped + 1)); continue
  fi
  ran=$((ran + 1))
  jq -r '.[0].results // [] | if length == 0 then "   (no rows)" else (.[0] | keys_unsorted | join("\t")), (.[] | [.[] | tostring] | join("\t")) end' <<< "$out" 2>/dev/null ||
    echo "$out"
done 9< "$stmts"
echo "== scorecard: $ran ran, $skipped skipped, $failed failed"
if (( failed > 0 || ran + skipped == 0 )); then exit 1; fi
if (( skipped > 0 )); then exit 3; fi
exit 0
