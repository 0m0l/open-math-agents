#!/usr/bin/env bash
# 17 Dec 09:44Z: a 29-request group push hit its kill (124) after 98.6 s in push.negotiate and 21.3 s packing.
# Real repositories, file:// remotes, no network. main's proofs/ is one flat tree, as in production (72.5k entries);
# a git exec path whose upload-pack waits stands in for GitHub's upload-pack under load. Checks:
#  1. push.negotiate waits on upload-pack inside the push (before anything is sent); without it the push does not,
#     lands the same chain, and uploads about the same bytes (the thin pack deltas the heads' trees against main).
#  2. With several pack threads each thread's first proofs/ tree goes whole; one thread sends deltas only.
#  3. tools/git_merge.sh push_negotiate_set: auto skips negotiation only after a slow upload-pack; on / off.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
G=${G:-git}
NFILES=${NFILES:-20000} NMAIN=${NMAIN:-600} NHEADS=${NHEADS:-29} SLOW=${SLOW:-4}
work=$(mktemp -d); trap 'rm -rf -- "$work"' EXIT
cd "$work"
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_CONFIG_NOSYSTEM=1 HOME=$work

$G init -q --bare -b main origin.git
python3 - "$NFILES" "$NMAIN" "$NHEADS" <<'PY' | $G -C origin.git fast-import --quiet
import sys
nf, nm, nh = map(int, sys.argv[1:])
t0 = 1765000000; out = []; w = out.append; mark = 0
def blob(s):
    global mark; mark += 1; w(f"blob\nmark :{mark}\ndata {len(s) + 1}\n{s}\n"); return mark
files = [(f"proofs/Problem{i:06d}.R1.H{i % 7}.lean", blob(f"theorem t{i} : True := trivial")) for i in range(nf)]
mark += 1; c = mark
w(f"commit refs/heads/main\nmark :{c}\ncommitter t <t@t> {t0} +0000\ndata 4\ninit\n")
for p, m in files: w(f"M 100644 :{m} {p}\n")
w("\n"); mains = [c]
for k in range(1, nm + 1):
    b = blob(f"theorem m{k} : True := trivial"); mark += 1
    w(f"commit refs/heads/main\nmark :{mark}\ncommitter t <t@t> {t0 + 60 * k} +0000\ndata {len(str(k)) + 1}\nm{k}\nfrom :{mains[-1]}\nM 100644 :{b} proofs/Main{k:06d}.lean\n\n")
    mains.append(mark)
for j in range(nh):   # PR heads on a main that is days old
    b = blob(f"theorem pr{j} : True := trivial"); mark += 1
    w(f"commit refs/pull/{1000 + j}/head\nmark :{mark}\ncommitter t <t@t> {t0 + 60 * j + 30} +0000\ndata {len(str(j)) + 2}\npr{j}\nfrom :{mains[j]}\nM 100644 :{b} proofs/PR{j:04d}.lean\n\n")
sys.stdout.write("".join(out))
PY
$G -C origin.git config receive.hideRefs refs/pull   # as on GitHub: receive-pack does not advertise refs/pull/*
$G -C origin.git config uploadpack.allowAnySHA1InWant true
$G -C origin.git gc -q
mkdir slowexec; real=$($G --exec-path)
for f in "$real"/*; do ln -s "$f" slowexec/; done
rm slowexec/git-upload-pack
printf '#!/bin/sh\nsleep "${SLOW_UP:-0}"\nexec "%s/git-upload-pack" "$@"\n' "$real" > slowexec/git-upload-pack
chmod +x slowexec/git-upload-pack

# The leader as fetch_group leaves it (depth-1 main and heads), the chain as build_group makes it.
leader() {
  rm -rf remote.git leader; cp -a origin.git remote.git
  $G clone -q --depth 1 --no-checkout "file://$work/remote.git" leader
  mapfile -t HEADS < <($G -C remote.git for-each-ref --format='%(objectname)' 'refs/pull/*/head')
  local specs=() j P
  for j in "${!HEADS[@]}"; do specs+=("refs/pull/$((1000 + j))/head:refs/oma/h/$j"); done
  $G -C leader fetch -q --no-tags --depth 1 origin "${specs[@]}"
  MAIN=$($G -C leader rev-parse refs/remotes/origin/main); TIP=$MAIN
  GIT_INDEX_FILE=$work/idx $G -C leader read-tree "$TIP"
  for j in "${!HEADS[@]}"; do
    P=$(printf 'proofs/PR%04d.lean' "$j")
    GIT_INDEX_FILE=$work/idx $G -C leader update-index --add --cacheinfo "100644,$($G -C leader rev-parse "${HEADS[j]}:$P"),$P"
    TIP=$(echo "merge $j" | $G -C leader commit-tree "$(GIT_INDEX_FILE=$work/idx $G -C leader write-tree)" -p "$TIP" -p "${HEADS[j]}")
  done
}
# What send-pack would upload: pack-objects as it runs it, with the given commons.
upload() { { echo "$TIP"; for c in "$@"; do echo "^$c"; done; } |
  $G -C leader "${pack[@]}" pack-objects --revs --thin --stdout --delta-base-offset -q --shallow | wc -c; }
# push LABEL NEGOTIATE: wall seconds, the push_negotiate region (ms) and the result
push() {
  leader
  local t0=$SECONDS perf=$work/perf.$1 neg
  SLOW_UP=$SLOW GIT_EXEC_PATH=$work/slowexec GIT_TRACE2_PERF=$perf GIT_TRACE2_PERF_BRIEF=1 \
    timeout 120 $G -C leader -c "push.negotiate=$2" -c pack.threads=1 push -q origin "$TIP:refs/heads/main"
  neg=$(awk -F'|' '$3 ~ /region_leave/ && $8 ~ /push_negotiate/ {gsub(/ /, "", $6); print int($6 * 1000)}' "$perf" | head -1)
  [[ $($G -C remote.git rev-parse refs/heads/main) == "$TIP" ]]
  $G -C remote.git fsck --connectivity-only --no-progress >/dev/null
  echo "$1: wall=$((SECONDS - t0))s negotiate-ms=${neg:--}"
  eval "wall_$1=$((SECONDS - t0)) neg_$1=${neg:-0}"
}

# 1. negotiation waits on upload-pack; without it the push does not, and lands the same chain.
push negotiated true
push plain false
(( neg_negotiated >= SLOW * 1000 && wall_negotiated >= SLOW ))
(( neg_plain == 0 && wall_plain < SLOW ))
pack=(-c pack.threads=1)
with_heads=$(upload "$MAIN" "${HEADS[@]}"); main_only=$(upload "$MAIN")
echo "upload bytes: negotiated (main + ${#HEADS[@]} heads common)=$with_heads, main only=$main_only"
(( main_only <= 2 * with_heads + 65536 ))

# 2. pack threads split the proofs/ trees; one thread uploads deltas only.
pack=(-c pack.threads=4 -c pack.window=10); four=$(upload "$MAIN")
pack=(-c pack.threads=1 -c pack.window=2); one=$(upload "$MAIN")
echo "upload bytes: 4 threads=$four, 1 thread=$one"
(( one * 5 < four ))

# 3. The decision in tools/git_merge.sh.
eval "$(sed -n '/^push_negotiate_set() {/,/^}/p' "$root/tools/git_merge.sh")"
declare -F push_negotiate_set >/dev/null
gm_tick() { ticks+=" $1"; }
check() {  # MODE SLOW EXPECTED
  local transfer_note="" ticks=""; local -a negotiate_opts=()
  gm_upload_slow=$2 OMA_PUSH_NEGOTIATE=$1 push_negotiate_set
  [[ ${negotiate_opts[*]} == "-c push.negotiate=$3" ]] || { echo "mode=$1 slow=$2: ${negotiate_opts[*]}"; return 1; }
  if [[ $3 == false ]]; then [[ $transfer_note == " no-negotiate" && $ticks == " gmpushnoneg" ]]
  else [[ -z $transfer_note && -z $ticks ]]; fi
}
check auto 0 true; check auto 1 false; check "" 1 false; check "" 0 true
check on 1 true; check on 0 true; check off 0 false; check off 1 false
# fetch_group records a slow or failed GitHub group fetch for the push.
grep -q 'gm_tick gmghfail; gm_upload_slow=1' "$root/tools/git_merge.sh"
grep -q '(( SECONDS - gh_started < gh_slow )) || gm_upload_slow=1' "$root/tools/git_merge.sh"
echo "ok: push negotiation and pack threads"
