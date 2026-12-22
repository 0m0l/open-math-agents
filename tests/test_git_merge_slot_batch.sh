#!/usr/bin/env bash
# fetch_slot_batch (17 Dec): heads copied from the workers' slot repositories with a limit of OMA_SLOT_BATCH_TIMEOUT
# under the leader's lock (default 60 s, clamped 5-90; the off-lock prefetch keeps 15 s) and, with
# OMA_SLOT_BATCH_FASTPACK=1 (the default; 0 = old rule), a sender that packs without a delta search for every batch size.
set -euo pipefail
unset OMA_SLOT_BATCH_FASTPACK OMA_SLOT_BATCH_FASTPACK_MIN_MB
ROOT=$(cd "$(dirname "$0")/.." && pwd)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
eval "$(sed -n '/^slot_batch_limit() {/,/^}/p;/^fetch_slot_batch() (/,/^)/p' "$ROOT/tools/git_merge.sh")"
declare -F slot_batch_limit >/dev/null
declare -F fetch_slot_batch >/dev/null

# A standalone ! command can silently continue under set -e.
expect_no_pack() {
  local rc=0
  [[ -s stage-config ]] || { echo "$1: missing sender config" >&2; exit 1; }
  grep -i '^[[:space:]]*\[pack\]' stage-config >/dev/null || rc=$?
  [[ $rc == 1 ]] || { echo "$1: expected no [pack] section, grep returned $rc" >&2; exit 1; }
}

expect_batch_failure() {
  local reason=$1 rc=0
  shift
  rm -f gm-slot-batch.rc
  { fetch_slot_batch "$@" || rc=$?; } 2>"$W/fetch.err"
  if [[ $rc != 1 ]]; then
    cat "$W/fetch.err" >&2
    echo "$reason: fetch_slot_batch returned $rc, expected 1" >&2
    exit 1
  fi
}

# the limit
[[ $(unset OMA_SLOT_BATCH_TIMEOUT; slot_batch_limit) == 60 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=15 slot_batch_limit) == 15 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=2 slot_batch_limit) == 5 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=999 slot_batch_limit) == 90 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=1000 slot_batch_limit) == 90 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=075 slot_batch_limit) == 75 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=12345678901 slot_batch_limit) == 90 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=-3 slot_batch_limit) == 5 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=0075 slot_batch_limit) == 75 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=0005 slot_batch_limit) == 5 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=0000 slot_batch_limit) == 5 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=00091 slot_batch_limit) == 90 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=abc slot_batch_limit) == 60 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT='1;x' slot_batch_limit) == 60 ]]
# call sites: the leader uses slot_batch_limit, the off-lock prefetch 15 s
grep -q 'SLOT_BATCH_LIMIT=$(slot_batch_limit) fetch_slot_batch "${ready\[@\]}"' "$ROOT/tools/git_merge.sh"
grep -q 'SLOT_BATCH_LIMIT=15 fetch_slot_batch "${pins\[@\]}"' "$ROOT/tools/git_merge.sh"
grep -q 'timeout -k 5 "$limit" $G' "$ROOT/tools/git_merge.sh"
# the wait budgets count the copy
[[ $(grep -c '$(slot_batch_limit) + 5 + FETCH_TIMEOUT + PUSH_TIMEOUT' "$ROOT/tools/git_merge.sh") == 2 ]]
# real repositories: an upstream, a leader with main, three worker slots each holding one PR head
cd "$W"
git init -q -b main up && ( cd up && mkdir proofs && echo a > proofs/a.lean && git add -A && git commit -qm main )
git clone -q --bare up leader.git
for n in 1 2 3; do
  git clone -q up "slot$n"
  ( cd "slot$n" && echo "p$n" > "proofs/p$n.lean" && git add -A && git commit -qm "pr $n" )
done
MYREPO=$W/leader.git; G="git --git-dir=$MYREPO"
records=()
for n in 1 2 3; do records+=("$n"$'\t'"$(git -C "slot$n" rev-parse HEAD)"$'\t'"$W/slot$n/.git"); done
# the sender's config is inspected through a wrapper that records it
real_git=$(command -v git)
mkdir bin && cat > bin/git <<EOS
#!/usr/bin/env bash
for a in "\$@"; do
  if [[ \$a == file://* ]]; then cp "\${a#file://}/config" "$W/stage-config"; fi
done
exec "$real_git" "\$@"
EOS
chmod +x bin/git
# Hold free space at the default threshold. The low-disk case raises the minimum.
df() { printf 'heading\nvolume 8192 4096 4096 50%% /\n'; }
# FASTPACK=0 and 3 heads: the old sender (no pack section)
PATH="$W/bin:$PATH" OMA_SLOT_BATCH_FASTPACK=0 SLOT_BATCH_LIMIT=60 fetch_slot_batch "${records[@]}"
for r in "${records[@]}"; do IFS=$'\t' read -r _ h _ <<< "$r"; [[ $($G cat-file -t "$h") == commit ]]; done
expect_no_pack "fastpack disabled"
# FASTPACK unset (default on) on a fresh leader: window 0, compression 1, and the heads arrive
git clone -q --bare up leader2.git; MYREPO=$W/leader2.git; G="git --git-dir=$MYREPO"; rm -f stage-config
( unset OMA_SLOT_BATCH_FASTPACK; PATH="$W/bin:$PATH" SLOT_BATCH_LIMIT=60 fetch_slot_batch "${records[@]}" )
for r in "${records[@]}"; do IFS=$'\t' read -r _ h _ <<< "$r"; [[ $($G cat-file -t "$h") == commit ]]; done
grep -q 'window = 0' stage-config
grep -q 'compression = 1' stage-config
# 27 heads unset (default on): no 24-head cutoff; the leader keeps the pack (unpackLimit 1)
for n in $(seq 11 37); do
  git clone -q up "slot$n"
  ( cd "slot$n" && echo "p$n" > "proofs/p$n.lean" && git add -A && git commit -qm "pr $n" )
done
big=(); for n in $(seq 11 37); do big+=("$n"$'\t'"$(git -C "slot$n" rev-parse HEAD)"$'\t'"$W/slot$n/.git"); done
git clone -q --bare up leaderF6.git; MYREPO=$W/leaderF6.git; G="git --git-dir=$MYREPO"; rm -f stage-config
packs0=$(find "$MYREPO/objects/pack" -name "*.pack" | wc -l)
( unset OMA_SLOT_BATCH_FASTPACK; PATH="$W/bin:$PATH" SLOT_BATCH_LIMIT=60 fetch_slot_batch "${big[@]}" )
for r in "${big[@]}"; do IFS=$'\t' read -r _ h _ <<< "$r"; [[ $($G cat-file -t "$h") == commit ]]; done
grep -q 'window = 0' stage-config
grep -q 'depth = 0' stage-config
grep -q 'compression = 1' stage-config
(( $(find "$MYREPO/objects/pack" -name "*.pack" | wc -l) > packs0 ))
# too little free disk: the old rule (25+ heads: no pack section)
git clone -q --bare up leaderF7.git; MYREPO=$W/leaderF7.git; G="git --git-dir=$MYREPO"; rm -f stage-config
( unset OMA_SLOT_BATCH_FASTPACK; OMA_SLOT_BATCH_FASTPACK_MIN_MB=9999999 PATH="$W/bin:$PATH" SLOT_BATCH_LIMIT=60 fetch_slot_batch "${big[@]}" )
for r in "${big[@]}"; do IFS=$'\t' read -r _ h _ <<< "$r"; [[ $($G cat-file -t "$h") == commit ]]; done
expect_no_pack "low disk"
MYREPO=$W/leader2.git; G="git --git-dir=$MYREPO"
# an explicit pack policy in the leader wins (compression too)
git clone -q --bare up leader3.git; MYREPO=$W/leader3.git; G="git --git-dir=$MYREPO"; rm -f stage-config
$G config pack.compression 9
PATH="$W/bin:$PATH" OMA_SLOT_BATCH_FASTPACK=1 SLOT_BATCH_LIMIT=60 fetch_slot_batch "${records[@]}"
expect_no_pack "leader pack policy"
# a copy stopped at its limit after the pack landed but before the shallow update: the stale lock goes and the heads
# become shallow boundaries (no walk looks for their missing parents); the copy reports the timeout
# (a shallow leader on a newer main, as on the runner: the heads' parents, an older main, are not in it)
( cd up && echo b > proofs/b.lean && git add -A && git commit -qm main2 )
git clone -q --bare --depth 1 "file://$W/up" leader4.git; MYREPO=$W/leader4.git; G="git --git-dir=$MYREPO"
# a merge head whose second parent the leader lacks (first parent: the leader's main)
git clone -q up slot5
( cd slot5 && git checkout -q -b side HEAD~1 && echo s > proofs/s.lean && git add -A && git commit -qm side &&
  git checkout -q main && git merge -q --no-ff --no-edit side )
records+=("5"$'\t'"$(git -C slot5 rev-parse HEAD)"$'\t'"$W/slot5/.git")
# the fake copy: the real fetch, then the shallow record undone and exit $FAKE_RC (as if stopped just before the
# update; git removed its own lock on TERM)
mkdir bin2 && cat > bin2/git <<EOS
#!/usr/bin/env bash
for a in "\$@"; do
  if [[ \$a == file://* ]]; then
    "$real_git" "\$@" || exit "\${FAKE_RC:-124}"
    : > "\$MYREPO/shallow"
    exit "\${FAKE_RC:-124}"
  fi
done
exec "$real_git" "\$@"
EOS
chmod +x bin2/git
mkdir w4 && cd w4
export MYREPO
PATH="$W/bin2:$PATH" SLOT_BATCH_LIMIT=60 expect_batch_failure "timeout" "${records[@]}"
[[ $(cat gm-slot-batch.rc) == 124 && ! -e $MYREPO/shallow.lock ]]
for r in "${records[@]}"; do IFS=$'\t' read -r _ h _ <<< "$r"; grep -qxF "$h" "$MYREPO/shallow"; done
for r in "${records[@]}"; do IFS=$'\t' read -r _ h _ <<< "$r"; [[ $($G rev-list --count "$h") == 1 ]]; done
# not a timeout (another git held the lock: 128): nothing repaired, the lock left alone
git clone -q --bare --depth 1 "file://$W/up" ../leader5.git; MYREPO=$W/leader5.git; G="git --git-dir=$MYREPO"
PATH="$W/bin2:$PATH" FAKE_RC=128 SLOT_BATCH_LIMIT=60 expect_batch_failure "ordinary Git error" "${records[@]}"
[[ $(cat gm-slot-batch.rc) == 128 && ! -e $MYREPO/shallow.lock && ! -s $MYREPO/shallow ]]
# a lock taken after the copy started (an outliving git): never removed, nothing repaired
git clone -q --bare --depth 1 "file://$W/up" ../leader7.git; MYREPO=$W/leader7.git; G="git --git-dir=$MYREPO"
cat > "$W/bin3-git" <<EOS
#!/usr/bin/env bash
for a in "\$@"; do
  if [[ \$a == file://* ]]; then "$real_git" "\$@"; : > "\$MYREPO/shallow"; echo theirs > "\$MYREPO/shallow.lock"; exit 124; fi
done
exec "$real_git" "\$@"
EOS
mkdir -p "$W/bin3" && mv "$W/bin3-git" "$W/bin3/git" && chmod +x "$W/bin3/git"
PATH="$W/bin3:$PATH" SLOT_BATCH_LIMIT=60 expect_batch_failure "lock acquired during copy" "${records[@]}"
[[ $(cat gm-slot-batch.rc) == 124 && $(cat "$MYREPO/shallow.lock") == theirs && ! -s $MYREPO/shallow ]]
# a lock that existed before the copy (a surviving git of an earlier review): never touched
git clone -q --bare --depth 1 "file://$W/up" ../leader6.git; MYREPO=$W/leader6.git; G="git --git-dir=$MYREPO"
echo theirs > "$MYREPO/shallow.lock"; before=$(cat "$MYREPO/shallow")
PATH="$W/bin2:$PATH" SLOT_BATCH_LIMIT=60 expect_batch_failure "pre-existing lock" "${records[@]}"
[[ $(cat gm-slot-batch.rc) == 124 && $(cat "$MYREPO/shallow.lock") == theirs && $(cat "$MYREPO/shallow") == "$before" ]]
cd "$W"
# a head no slot holds fails the batch (the caller falls back)
MYREPO=$W/leader.git; G="git --git-dir=$MYREPO"
bad=("9"$'\t'"0123456789012345678901234567890123456789"$'\t'"$W/slot1/.git")
SLOT_BATCH_LIMIT=60 expect_batch_failure "missing head" "${bad[@]}"
echo "test_git_merge_slot_batch: ok"
