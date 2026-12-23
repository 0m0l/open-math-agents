#!/usr/bin/env bash
# Intake batch (tools/merger_intake.sh, PB2): a review that checked its file as GitHub's blob at the head
# (OMA_INTAKE_BLOB, written into the slot) asks GitHub nothing about the head in tools/git_merge.sh under the paced
# writer (OMA_WRITER_SPACING=1): the group leader confirms every head live before the push and fetches the heads it
# lacks in one fetch. A head that moved after the intake read is never merged. Without the paced writer the review
# checks its head as today.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
Q=/tmp/oma-merge-spool
cleanup() { rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
real_git=$(command -v git)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset OMA_MERGE_ALONE OMA_WRITER_SPACING GITHUB_WORKSPACE || :
fail() { echo "FAIL: $*" >&2; cat "$fixture/gm.log" >&2 2>/dev/null || :; exit 1; }

# every transport operation logged
mkdir -p "$fixture/bin"
cat > "$fixture/bin/git" <<EOF
#!/usr/bin/env bash
for a in "\$@"; do case \$a in fetch|ls-remote|push) printf '%s\n' "\$*" >> "$fixture/transport"; break ;; esac; done
if [[ -e $fixture/push429 && " \$* " == *" push "* ]]; then
  echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 1
fi
if [[ -e $fixture/head-fetch-fails-once && " \$* " == *" fetch "*" refs/pull/11/head "* ]]; then
  rm -f "$fixture/head-fetch-fails-once"
  echo "fatal: unable to access: The requested URL returned error: 502" >&2; exit 128
fi
exec "$real_git" "\$@"
EOF
chmod +x "$fixture/bin/git"

git init -q --bare -b main "$fixture/origin.git"
git init -q -b main "$fixture/seed"
mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs"
# The live-ref helper rejects a file origin, exercising the real Git fallback.
cp "$here/tools/merger_spacing.sh" "$here/tools/verify_writer_head.py" "$fixture/seed/tools/"
printf '180\n' > "$fixture/seed/.github/merger-push-gap"
echo base > "$fixture/seed/proofs/base.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm base
git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
git -C "$fixture/seed" checkout -q -b pr11 main
echo "theorem t11 : True := trivial" > "$fixture/seed/proofs/p11.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm p11
git -C "$fixture/seed" checkout -q -b pr11b pr11
echo "theorem t11 : 1 = 1 := rfl" > "$fixture/seed/proofs/p11.lean"
git -C "$fixture/seed" commit -qam "p11 again"
git -C "$fixture/seed" checkout -q main
head=$(git -C "$fixture/seed" rev-parse pr11)
moved=$(git -C "$fixture/seed" rev-parse pr11b)

run() {  # $1 spacing (1 or empty), $2 the pull request's head on GitHub now ("" no pull ref). Prints the exit code.
  rm -rf "$Q" "$fixture/work_1" "$fixture/transport"
  # (the unpaced writer's push gap: a push by an earlier run of this test must not make this one wait 180 s)
  [[ -n $1 ]] || rm -f /tmp/oma-last-group-push
  git --git-dir="$fixture/origin.git" update-ref -d refs/heads/main
  git --git-dir="$fixture/origin.git" update-ref -d refs/pull/11/head 2>/dev/null || :
  git -C "$fixture/seed" push -q -f "file://$fixture/origin.git" main ${2:+"$2:refs/pull/11/head"}
  mkdir -p "$fixture/work_1"
  git clone -q "file://$fixture/origin.git" "$fixture/work_1/base"
  : > "$fixture/work_1/merger_out.txt"; : > "$fixture/transport"
  [[ -z ${OMA_TEST_BLOCK:-} ]] || : > "$fixture/work_1/writer-block-main"
  local -a pool_env=()
  if [[ -n ${OMA_TEST_POOL:-} ]]; then
    # A group-fetch slot (main's .github/merger-group-fetch) after the writer-receipt start, with the checked file in
    # the slot and in base/ (verdict_one.sh copies checked.lean there): pool_checked_addition would accept it.
    printf 'use 16 %s\n' "$(( $(date +%s) + 3600 ))" > "$fixture/work_1/base/.github/merger-group-fetch"
    printf 'use %s\n' "$(( $(date +%s) - 60 ))" > "$fixture/work_1/base/.github/merger-writer-receipts"
    git -C "$fixture/seed" show pr11:proofs/p11.lean > "$fixture/work_1/checked.lean"
    cp "$fixture/work_1/checked.lean" "$fixture/work_1/base/proofs/p11.lean"
    pool_env=(OMA_ORDER_MODE=use OMA_WRITER_READY=yes)
  fi
  # the review wrote the checked blob into its slot; the head commit is not here
  blob=$(git -C "$fixture/seed" show pr11:proofs/p11.lean | git -C "$fixture/work_1/base" hash-object -w --stdin)
  ! git -C "$fixture/work_1/base" cat-file -e "$head^{commit}" 2>/dev/null || fail "head already local"
  now=$(date +%s)
  echo "$((now - 400))" > "$fixture/clock"; echo "$((now - 400)) $((now - 390))" > "$fixture/clock.ordinary"
  local rc=0
  ( cd "$fixture/work_1" && env PATH="$fixture/bin:$PATH" "${pool_env[@]}" GITHUB_WORKSPACE="$fixture/work_1" ${1:+OMA_WRITER_SPACING=1} \
      MERGER_EARLY_MIN_GROUP=1 OMA_WRITER_CLOCK="$fixture/clock" OMA_INTAKE_BLOB="$blob" \
      OMA_INTAKE_FLAG="$fixture/work_1/intake-head.flag" REPO=o/r PR=11 HEAD_SHA=$head \
      FPATH=proofs/p11.lean MODE=new TITLE=p11 timeout 120 bash "$here/tools/git_merge.sh" > "$fixture/out" 2> "$fixture/gm.log" ) || rc=$?
  echo "$rc"
}

# 1. Paced writer, head unchanged: merged, and the review itself read nothing about its head.
rc=$(run 1 "$head")
[[ $rc == 0 ]] || fail "not merged (exit $rc)"
[[ $(git --git-dir="$fixture/origin.git" show main:proofs/p11.lean) == "theorem t11 : True := trivial" ]] || fail "wrong file merged"
[[ $(git --git-dir="$fixture/origin.git" rev-parse main^2) == "$head" ]] || fail "head is not the second parent"
! grep -q "ls-remote origin refs/pull/11/head" "$fixture/transport" || fail "the review read its head"
grep -q "ls-remote --refs origin refs/heads/main refs/pull/11/head" "$fixture/transport" || fail "the leader did not confirm the head"
[[ ! -e $fixture/work_1/intake-head.flag ]] || fail "a merged request was flagged"

# 2. The head moved after the intake read: the leader's live read refuses it; nothing lands.
rc=$(run 1 "$moved")
[[ $rc != 0 ]] || fail "a moved head merged"
! git --git-dir="$fixture/origin.git" cat-file -e main:proofs/p11.lean 2>/dev/null || fail "a moved head's file landed"

[[ -e $fixture/work_1/intake-head.flag ]] || fail "a deferred head that moved was not flagged for today's path"

# 2b. The pull ref is missing (it can be for days on a healthy pull request: today's per-review check recovers it with
# the alternate read). The deferred head cannot be confirmed by the leader: exit 3, flagged, so the review's retry
# takes today's path (verdict_one.sh drops the record) instead of deferring again and again.
rc=$(run 1 "")
[[ $rc == 3 ]] || fail "missing pull ref: exit $rc"
[[ -e $fixture/work_1/intake-head.flag ]] || fail "missing pull ref not flagged for today's path"
! git --git-dir="$fixture/origin.git" cat-file -e main:proofs/p11.lean 2>/dev/null || fail "merged without a confirmed head"

# 2c. The leader confirmed the head live, then GitHub refused the push (429): the push is deferred,
# not about the head. The record stays usable (no flag): only a head the leader could not confirm is flagged.
# (the push is asked again three times first: without the pauses here)
touch "$fixture/push429"
rc=$(MERGER_THROTTLE_PAUSE=0 run 1 "$head")
[[ $(grep -c ' push ' "$fixture/transport") == 4 ]] || fail "429 case: the push was not asked again three times"
rm -f "$fixture/push429"
grep -q "ls-remote --refs origin refs/heads/main refs/pull/11/head" "$fixture/transport" || fail "429 case: the leader did not confirm the head"
! git --git-dir="$fixture/origin.git" cat-file -e main:proofs/p11.lean 2>/dev/null || fail "429 case: merged"
[[ $rc == 3 ]] || fail "429 case: expected deferral (3), got $rc"
[[ ! -e $fixture/work_1/intake-head.flag ]] || fail "429 after a confirmed head was flagged (exit $rc)"
echo "case 2c: exit $rc" >&2

# 2d. Writer blocked (writer-block-main): deferred before any head read, for a reason that is not the head: no flag.
rc=$(OMA_TEST_BLOCK=1 run 1 "$head")
[[ $rc == 3 ]] || fail "blocked writer: exit $rc"
[[ ! -s $fixture/transport ]] || fail "blocked writer used Git transport: $(cat "$fixture/transport")"
[[ ! -e $fixture/work_1/intake-head.flag ]] || fail "a deferral for a blocked writer was flagged"

# 3. Without the paced writer: today's head check by the review.
rc=$(run "" "$head")
[[ $rc == 0 ]] || fail "not merged without the paced writer (exit $rc)"
grep -q "ls-remote origin refs/pull/11/head" "$fixture/transport" || fail "the review did not check its head"
rc=$(run "" "$moved")
[[ $rc != 0 ]] && grep -q "head moved" "$fixture/gm.log" || fail "a moved head was not refused by the review"

# 4. Group-fetch slot, new proofs/ file, deferred head; the leader's fetch of the head fails once, so it hands the
# request back alone. ensure_head must fetch the head and read its blob (merge alone), not pool it: a pooled request cannot merge
# alone (exit 3, "checked addition needs a confirmed group"), and the retry would defer the same way until the intake
# record expires.
touch "$fixture/head-fetch-fails-once"
rc=$(OMA_TEST_POOL=1 run 1 "$head")
[[ ! -e $fixture/head-fetch-fails-once ]] || fail "pool case: the leader did not fetch the head (exit $rc)"
! grep -q "checked addition needs" "$fixture/gm.log" || fail "deferred head was pooled in ensure_head (exit $rc)"
(( $(grep -c "fetch -q --no-tags --depth 1 origin refs/pull/11/head" "$fixture/transport") >= 2 )) || fail "ensure_head did not fetch the head (exit $rc)"
[[ $rc == 0 ]] || fail "pool case: not merged alone (exit $rc)"
[[ $(git --git-dir="$fixture/origin.git" show main:proofs/p11.lean) == "theorem t11 : True := trivial" ]] || fail "pool case: wrong file merged"
[[ $(git --git-dir="$fixture/origin.git" rev-parse main^2) == "$head" ]] || fail "pool case: head is not the second parent"
[[ ! -e $fixture/work_1/intake-head.flag ]] || fail "pool case: a merged request was flagged"
! ls -A "$Q/req" 2>/dev/null | grep -q . || fail "pool case: spool files left: $(ls -A "$Q/req")"

echo "test_git_merge_intake: ok"
