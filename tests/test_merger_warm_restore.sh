#!/usr/bin/env bash
# tools/merger_loop.sh start-up restore of the dedicated writer's reviews (tools/writer_admission.py restore), run as the
# loop runs it. 18 Dec, 15:07Z: restarted in place (MERGER_RESUME=1) after new tools on main, the new version found a
# review-rows/<run>.<attempt> file the dispatcher had rewritten with a later queue form of a review the store holds (same
# run, head and attempt; another url, updated time and mode field) and exited on "writer admission deferred
# (ValueError)": no merger for 80 minutes. A restart in place now restores that row from the store; a cold start keeps
# refusing any difference, and a warm one any file that is not the same review. The store is a stand-in psql that
# answers the restore's three reads (completed, replay, waiting) from fixed rows.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/bin" "$T/root/base"
ln -s "$repo/tools" "$T/root/base/tools"
HEAD_SHA=$(printf '%040d' 7)
STORED=$'b19-000000000000\t'"$HEAD_SHA"$'\t3\thttps://github.com/o/r/actions/runs/101#pr-19-000000000000\t2026-12-18T14:00:00Z\tsuccess\tbatch #19\tbatch'
LATER=$'b19-000000000000\t'"$HEAD_SHA"$'\t3\thttps://github.com/o/r/actions/runs/202#pr-19-000000000000\t2026-12-18T14:40:00Z\tsuccess\tbatch #19\tbatch'
OTHER_HEAD=$'b19-000000000000\t'"$(printf '%040d' 8)"$'\t3\turl\t2026-12-18T14:40:00Z\tsuccess\tbatch #19\tbatch'
KEY=b19-000000000000.3
# the stand-in store: one PR review of #19 returned to the ordinary journal (disposition retry), so in replay() only
python3 - "$T/bin/psql" "$STORED" "$HEAD_SHA" <<'PY'
import json, sys
path, queue_row, head = sys.argv[1:]
row = dict(id=1, lane='pr', pr=19, head=head, path='proofs/x.lean', disposition='retry', queue_row=queue_row)
with open(path, 'w') as out:
    out.write(f'#!{sys.executable}\nimport sys\nquery = sys.stdin.read()\n'
              f'if "replay()" in query:\n    print({json.dumps(json.dumps(row))})\n')
PY
chmod +x "$T/bin/psql"
export PATH="$T/bin:$PATH"
unset OMA_WRITER_PG_URL OMA_WRITER_PG_CA_FILE
# the restore as tools/merger_loop.sh runs it at start-up (the line itself, not a copy of its arguments)
line=$(grep -E '^  python3 -I "\$ROOT/base/tools/writer_admission\.py" restore ' "$repo/tools/merger_loop.sh")
[[ $(grep -cE '^  python3 -I "\$ROOT/base/tools/writer_admission\.py" restore ' "$repo/tools/merger_loop.sh") == 1 ]]
startup() { ( cd "$ROOT" && eval "${line/|| exit 1/}" ) 2> "$T/err"; }
fresh() {  # $1 the live review row's content (empty: no file)
  rm -rf "$T/root/review-rows" "$T/root/writer-turns" "$T/root/done"
  mkdir -p "$T/root/review-rows" "$T/root/done"
  [[ -z $1 ]] || printf '%s\n' "$1" > "$T/root/review-rows/$KEY"
}
ROOT="$T/root"

# cold start (a new job): no live file, the row comes from the store
fresh ""; ( unset MERGER_RESUME; startup )
[[ $(cat "$ROOT/review-rows/$KEY") == "$STORED" && $(cat "$ROOT/writer-turns/$KEY") == $'19\tproofs/x.lean' ]]

# the incident: restarted in place with the dispatcher's later form of the row. Before the fix this exited 1.
fresh "$LATER"; MERGER_RESUME=1 startup
[[ $(cat "$ROOT/review-rows/$KEY") == "$STORED" && $(cat "$ROOT/writer-turns/$KEY") == $'19\tproofs/x.lean' ]]
grep -qx "writer admission: review row $KEY restored from the store over a later queue form of it" "$T/err"
[[ -e "$ROOT/writer-pending.tsv" ]]

# the same live file on a cold start is still refused, and the message now names the refusal (fixed text only)
fresh "$LATER"; if ( unset MERGER_RESUME; startup ); then echo "a cold start accepted a differing row"; exit 1; fi
grep -qx 'writer admission deferred (ValueError): durable request and saved queue row disagree' "$T/err"
[[ $(cat "$ROOT/review-rows/$KEY") == "$LATER" ]]

# warm, but not the same review (another head under this run key, or not one queue row): refused, file kept
for bad in "$OTHER_HEAD" "$LATER"$'\n'"$LATER" "garbage"; do
  fresh "$bad"; if MERGER_RESUME=1 startup; then echo "a warm start accepted a different review"; exit 1; fi
  grep -qx 'writer admission deferred (ValueError): durable request and saved queue row disagree' "$T/err"
  [[ $(cat "$ROOT/review-rows/$KEY") == "$bad" && ! -e "$ROOT/writer-turns/$KEY" ]]
done

# the identical row, warm or cold: kept as it is
for resume in "" 1; do fresh "$STORED"; MERGER_RESUME=$resume startup; [[ $(cat "$ROOT/review-rows/$KEY") == "$STORED" ]]; done

# a store failure stays unnamed beyond its type (no psql output on the log)
printf '#!/bin/sh\necho "FATAL: password authentication failed for user secret" >&2\nexit 2\n' > "$T/bin/psql"
fresh ""; if MERGER_RESUME=1 startup; then echo "a failed store read passed"; exit 1; fi
[[ $(cat "$T/err") == 'writer admission deferred (RuntimeError)' ]]
# and an unknown flag is refused
if python3 -I "$repo/tools/writer_admission.py" restore "$ROOT" --warm 2> "$T/err"; then exit 1; fi
grep -qx 'writer admission deferred (ValueError): invalid admission command' "$T/err"
if python3 -I "$repo/tools/writer_admission.py" snapshot "$ROOT" --resume 2> "$T/err"; then exit 1; fi
echo "warm restore: a restart in place restores a later queue form of a stored review, cold and foreign rows refused: passed."
