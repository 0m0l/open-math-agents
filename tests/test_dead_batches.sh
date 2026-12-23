#!/usr/bin/env bash
# tools/batch_lib.sh dead_batches: the open batches the last map found cannot land (<kept>/.nohead, written by
# build_open_paths), as the JSON array a site claim sends (dead); [] when off, missing, damaged, stale, dated ahead or
# too long; and prune_open_map keeps that file; order_live / order_put_back set them aside from a pass's order and put
# them back. Run: bash tests/test_dead_batches.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
# shellcheck source=/dev/null
source "$here/tools/batch_lib.sh" || { echo "cannot load tools/batch_lib.sh" >&2; exit 1; }
export WS=$fx/ws; mkdir -p "$WS/.git/oma-open-map"
kn=$WS/.git/oma-open-map/.nohead
now=$(date +%s)
expect() {  # $1 case, $2 wanted
  local got; got=$(dead_batches)
  [[ $got == "$2" ]] || fail "$1: $got (wanted $2)"
}
expect "no list" '[]'
printf 'oma-nohead 1 %s\n68\n160638\n' "$now" > "$kn"; expect "fresh" '[68,160638]'
printf 'oma-nohead 1 %s\n' "$now" > "$kn"; expect "none" '[]'
SITE_DEAD_BATCHES=0 expect "off" '[]'
printf 'oma-nohead 1 %s\n68\n' "$(( now - 4000 ))" > "$kn"; expect "older than an hour" '[]'
printf 'oma-nohead 1 %s\n68\n' "$(( now - 4000 ))" > "$kn"; SITE_DEAD_MAX_AGE=5000 expect "SITE_DEAD_MAX_AGE" '[68]'
printf 'oma-nohead 1 %s\n68\n' "$(( now + 600 ))" > "$kn"; expect "dated ahead" '[]'
printf 'oma-nohead 2 %s\n68\n' "$now" > "$kn"; expect "another version" '[]'
printf 'oma-nohead 1 %s\n68\n0\n' "$now" > "$kn"; expect "a zero" '[]'
printf 'oma-nohead 1 %s\n68\n6 8\n' "$now" > "$kn"; expect "a bad line" '[]'
printf 'oma-nohead 1 %s\n68\n1234567890\n' "$now" > "$kn"; expect "over nine digits" '[]'
printf '68\n' > "$kn"; expect "no header" '[]'
{ printf 'oma-nohead 1 %s\n' "$now"; seq 1 5001; } > "$kn"; expect "over 5,000" '[]'
{ printf 'oma-nohead 1 %s\n' "$now"; seq 1 5000; } > "$kn"; [[ $(dead_batches | jq 'length') == 5000 ]] || fail "5,000: not all sent"
rm -f "$kn"; ln -s /etc/hostname "$kn"; expect "a link" '[]'; rm -f "$kn"
BATCH_MAP_KEEP=$fx/keep; mkdir -p "$BATCH_MAP_KEEP"; printf 'oma-nohead 1 %s\n7\n' "$now" > "$BATCH_MAP_KEEP/.nohead"
BATCH_MAP_KEEP=$fx/keep expect "BATCH_MAP_KEEP" '[7]'
# prune_open_map: the kept file lists' store keeps .live, the head entries listed in it, and .nohead; nothing else
h=$(printf '%040d' 1); printf '%s\n' "$h" > "$fx/keep/.live"; : > "$fx/keep/$h"; : > "$fx/keep/junk"; : > "$fx/keep/.nohead.tmp"
BATCH_MAP_KEEP=$fx/keep prune_open_map > /dev/null
[[ -f $fx/keep/.nohead && -f $fx/keep/.live && -f $fx/keep/$h && ! -e $fx/keep/junk && ! -e $fx/keep/.nohead.tmp ]] ||
  fail "prune_open_map: $(ls -A "$fx/keep" | tr '\n' ' ')"
rm -f "$fx/keep/.nohead"; ln -s /etc/hostname "$fx/keep/.nohead"; BATCH_MAP_KEEP=$fx/keep prune_open_map > /dev/null
[[ ! -e $fx/keep/.nohead && ! -L $fx/keep/.nohead ]] || fail "prune_open_map: a linked .nohead kept"
# order_live / order_put_back (tools/batch_pr.sh: the dead batches set aside from a pass's order, the others reordered,
# the dead ones put back in their places)
printf '9 a 1\n4 b 2\n7 c 3\n4 b 2\n12 d 4\n' > "$fx/order"; printf '7\n12\n' > "$fx/nohead"
[[ $(order_live "$fx/order" "$fx/nohead" | tr '\n' ' ') == "9 a 1 4 b 2 4 b 2 " ]] || fail "order_live: $(order_live "$fx/order" "$fx/nohead")"
printf '4 b 2\n9 a 1\n4 b 2\n' > "$fx/live"
got=$(order_put_back "$fx/order" "$fx/nohead" "$fx/live") || fail "order_put_back failed"
[[ $(tr '\n' ' ' <<< "$got") == "4 b 2 9 a 1 7 c 3 4 b 2 12 d 4 " ]] || fail "order_put_back: $got"
printf '4 b 2\n9 a 1\n' > "$fx/short"; order_put_back "$fx/order" "$fx/nohead" "$fx/short" > /dev/null && fail "order_put_back: a row short"
printf '4 b 2\n9 a 1\n4 b 2\n1 z 9\n' > "$fx/long"; order_put_back "$fx/order" "$fx/nohead" "$fx/long" > /dev/null && fail "order_put_back: a row more"
: > "$fx/none"; [[ $(order_live "$fx/order" "$fx/none") == "$(cat "$fx/order")" ]] || fail "order_live: no dead batch"
cp "$fx/order" "$fx/same"; got=$(order_put_back "$fx/order" "$fx/none" "$fx/same") && [[ $got == "$(cat "$fx/order")" ]] || fail "order_put_back: no dead batch"
if (( FAILS )); then echo "dead batches: $FAILS FAILED"; exit 1; fi
echo "dead batches: ok"
