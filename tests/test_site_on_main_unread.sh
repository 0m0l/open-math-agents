#!/usr/bin/env bash
# tools/site_batch.sh, a claimed file against the claim's main: on main (the same, another version), not on main, and
# main's tree unreadable (a tree-less clone whose origin does not answer): put off, never taken for a new file
set -uo pipefail
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
here=$(cd "$(dirname "$0")/.." && pwd); sb="$here/tools/site_batch.sh"
fx=$(mktemp -d); trap 'rm -rf -- "$fx"' EXIT
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$(( FAILS + 1 )); }
eval "$(sed -n '/^site_claim_probe() {/,/^}/p' "$here/tools/batch_lib.sh")"   # (when it is there)
eval "$(sed -n '/^on_tree() {/p; /^keep_place() {/,/^}/p' "$sb")"
# the check itself, from the claim's own loop
hunk=$(awk '/^  if on=\$\(.*rev-parse -q --verify "\$START:\$p"/ { p = 1 } /^  # Filed early/ { p = 0 } p' "$sb")
[[ $hunk == *'STATUS[$i]=M'* ]] || { echo "the check was not found in tools/site_batch.sh" >&2; exit 2; }
replace_len() { return 2; }; log() { :; }
git init -q -b main "$fx/s"; mkdir "$fx/s/proofs" "$fx/s/statements"; echo old > "$fx/s/proofs/a.lean"; echo s > "$fx/s/statements/a.lean"
git -C "$fx/s" add -A && git -C "$fx/s" commit -qm one && git -C "$fx/s" config uploadpack.allowFilter true || exit 2
START=$(git -C "$fx/s" rev-parse HEAD); same=$(git -C "$fx/s" rev-parse HEAD:proofs/a.lean); new=$(printf '%040d' 1)
is() {  # $1 what, $2 clone, $3 path, $4 its blob, $5 "<verdict> <status>" expected
  local i=0 p=$3 on ln ln_new ln_old; local -a SEQ=(7) BLOB=("$4") VERDICT=("") REASON=("") STATUS=(A) RETRY=()
  G=(git -C "$2"); for _ in 1; do eval "$hunk"; done
  [[ "${VERDICT[0]:-none} ${STATUS[0]}" == "$5" ]] || fail "$1: ${VERDICT[0]:-none} ${STATUS[0]} (want $5): ${REASON[0]}"
}
is "the same file" "$fx/s" proofs/a.lean "$same" "rejected A"
is "another version of a statement" "$fx/s" statements/a.lean "$new" "rejected A"
is "a replacing proof" "$fx/s" proofs/a.lean "$new" "none M"
is "a new proof" "$fx/s" proofs/b.lean "$new" "none A"
is "a new proof, no such folder" "$fx/s" reductions/b.lean "$new" "none A"
git clone -q --filter=tree:0 --no-checkout "file://$fx/s" "$fx/w" 2> /dev/null || exit 2
mv "$fx/s" "$fx/gone"
is "main's tree not readable, a file that is on main" "$fx/w" proofs/a.lean "$new" "defer A"
is "main's tree not readable, a file that is not" "$fx/w" proofs/b.lean "$new" "defer A"
mv "$fx/gone" "$fx/s"
is "readable again" "$fx/w" proofs/a.lean "$new" "none M"
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "on main, not on main, not read: all checks passed"
