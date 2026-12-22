#!/usr/bin/env bash
# The push spacing clock (/tmp/oma-last-group-push) records when a group push started, not when it ended (4 Dec): the
# gap in .github/merger-push-gap bounds how often pushes begin. Timing it from the end added the push itself (40-85 s
# on GitHub) to every cycle. A refused push still restarts the clock when it is refused (unchanged).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
Q=/tmp/oma-merge-spool
CLOCK=/tmp/oma-last-group-push
saved_clock=$(cat "$CLOCK" 2>/dev/null || :)
cleanup() { rm -rf "$fixture" "$Q"; if [[ -n $saved_clock ]]; then echo "$saved_clock" > "$CLOCK"; else rm -f "$CLOCK"; fi; }
trap cleanup EXIT
rm -rf "$Q"; rm -f "$CLOCK"
real_git=$(command -v git)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GITHUB_WORKSPACE OMA_WRITER_SPACING OMA_MERGE_ALONE || :

# A git whose push to main takes PUSH_SECONDS, like a slow GitHub answer.
mkdir -p "$fixture/bin"
cat > "$fixture/bin/git" <<EOF
#!/usr/bin/env bash
for a in "\$@"; do
  if [[ \$a == push ]]; then
    /bin/sleep "\${PUSH_SECONDS:-0}"
    # A push whose answer is lost after main was updated: GitHub reports an error, the refs check finds the chain.
    if [[ -n \${PUSH_LOST_ANSWER:-} ]]; then "$real_git" "\$@" >/dev/null 2>&1; echo "error: RPC failed; HTTP 502" >&2; exit 1; fi
    break
  fi
done
exec "$real_git" "\$@"
EOF
chmod +x "$fixture/bin/git"

git init -q --bare -b main "$fixture/origin.git"
git init -q -b main "$fixture/seed"
mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs"
cp "$here/tools/merger_spacing.sh" "$fixture/seed/tools/"
printf '0\n' > "$fixture/seed/.github/merger-push-gap"
echo base > "$fixture/seed/proofs/base.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm base
git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
git -C "$fixture/seed" checkout -q -b pr11 main
echo "theorem t11 : True := trivial" > "$fixture/seed/proofs/p11.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm p11
git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/pull/11/head"
mkdir -p "$fixture/work_1"
git clone -q "file://$fixture/origin.git" "$fixture/work_1/base"

head=$(git -C "$fixture/seed" rev-parse pr11)
before=$(date +%s)
( cd "$fixture/work_1" && env PATH="$fixture/bin:$PATH" PUSH_SECONDS=3 REPO=o/r PR=11 HEAD_SHA=$head FPATH=proofs/p11.lean \
    MODE=new TITLE=p11 bash "$here/tools/git_merge.sh" 2> "$fixture/work_1/gm.log" )
after=$(date +%s)
git --git-dir="$fixture/origin.git" cat-file -e main:proofs/p11.lean
grep -q 'group commit: 1 merges in one push' "$fixture/work_1/gm.log"
stamp=$(tr -cd '0-9' < "$CLOCK")
# Stamped before the 3 s push began: at least 2 s before the merge returned, and not before it was started.
(( stamp >= before )) || { echo "clock $stamp earlier than the start $before" >&2; exit 1; }
(( stamp <= after - 2 )) || { echo "clock $stamp is the end of the push (returned at $after), not its start" >&2; cat "$fixture/work_1/gm.log" >&2; exit 1; }

# A push confirmed only afterwards (refs-confirmed) keeps the clock at the end, as before 4 Dec: the next group must not
# start ~gap after a first attempt that GitHub struggled with (Metavert's review, 4 Dec).
git -C "$fixture/seed" checkout -q -b pr12 main
echo "theorem t12 : True := trivial" > "$fixture/seed/proofs/p12.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm p12
git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/pull/12/head"
head=$(git -C "$fixture/seed" rev-parse pr12)
rm -f "$CLOCK"
( cd "$fixture/work_1" && env PATH="$fixture/bin:$PATH" PUSH_SECONDS=3 PUSH_LOST_ANSWER=1 REPO=o/r PR=12 HEAD_SHA=$head FPATH=proofs/p12.lean \
    MODE=new TITLE=p12 bash "$here/tools/git_merge.sh" 2> "$fixture/work_1/gm2.log" )
after=$(date +%s)
git --git-dir="$fixture/origin.git" cat-file -e main:proofs/p12.lean
grep -q 'refs-confirmed\|confirmed-push' "$fixture/work_1/gm2.log" || { echo "the lost answer was not confirmed through the refs" >&2; cat "$fixture/work_1/gm2.log" >&2; exit 1; }
stamp=$(tr -cd '0-9' < "$CLOCK")
(( stamp >= after - 1 )) || { echo "clock $stamp is the start of a push that needed confirmation (returned at $after)" >&2; cat "$fixture/work_1/gm2.log" >&2; exit 1; }
echo "test_git_merge_push_clock: ok"
