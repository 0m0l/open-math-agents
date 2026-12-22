#!/usr/bin/env bash
# Test the real read decision with a shared failure history, without a remote.
set -euo pipefail
cd "$(dirname "$0")/.."
eval "$(sed -n '/^git_read_note() {/,/^}/p; /^git_reads_paused() {/,/^}/p; /^merge_ref_allowed() {/,/^}/p' tools/verdict_one.sh)"
grep -q '^elif (( ! GIT_READS_PAUSED )) && merge_ref_allowed &&' tools/verdict_one.sh
GITHUB_WORKSPACE=$(mktemp -d)
trap 'rm -rf "$GITHUB_WORKSPACE"' EXIT
cd "$GITHUB_WORKSPACE"
mkdir -p base/.github
echo auto > base/.github/merger-git-reads
OMA_GITREAD_FILE=$PWD/reads
PR=17 GIT_READS_PAUSED=0 HEAD_FETCH_FAILED=0 GIT_READ_ROLE=
tick() { echo "$1" >> ticks; }
echo 'transport timeout' > head_fetch.err
git_read_note F
git_read_note F
if git_reads_paused; then exit 1; fi
HEAD_FETCH_FAILED=1
merge_ref_allowed
git_read_note F head_fetch.err
if merge_ref_allowed; then exit 1; fi
[[ $GIT_READS_PAUSED == 1 && ! -e reads.probe ]]
grep -qx gitreadreskip ticks

# The next new review still gets its probe. No in-flight probe is suppressed.
GIT_READS_PAUSED=0
if git_reads_paused; then exit 1; fi
[[ $GIT_READ_ROLE == probe && -e reads.probe ]]
merge_ref_allowed
GIT_READ_ROLE=
git_reads_paused
PR=20
if git_reads_paused; then exit 1; fi
[[ $GIT_READ_ROLE == control ]]
merge_ref_allowed

PR=17 GIT_READ_ROLE=
echo "fatal: couldn't find remote ref refs/pull/17/head" > head_fetch.err
merge_ref_allowed
: > head_fetch.err
HEAD_FETCH_FAILED=0
merge_ref_allowed
HEAD_FETCH_FAILED=1
echo off > base/.github/merger-git-reads
merge_ref_allowed
echo auto > base/.github/merger-git-reads
git_read_note S
merge_ref_allowed
[[ $GIT_READS_PAUSED == 0 ]]

# 22 Dec, 'api': no review reads Git first. Only a row whose last try ended on an undecided API file list may read the
# merge ref, and never the head.
eval "$(sed -n '/^rest_list_retry() {/,/^}/p; /^head_files() {/,/^}/p' "$OLDPWD/tools/verdict_one.sh")"
echo api > base/.github/merger-git-reads; : > base/.github/batch-head-routes; mkdir -p rows/.restwait; : > rows/r1; : > git_calls
git() { echo "$*" >> git_calls; return 1; }; timeout() { echo "$*" >> git_calls; return 1; }
export OMA_ORDER_ROW=$PWD/rows/r1
try() { PR=17 GIT_READ_ROLE='' HEAD_FETCH_FAILED=0 GIT_READS_PAUSED=0 REST_LIST_RETRY=0; git_reads_paused && GIT_READS_PAUSED=1; if head_files; then exit 1; fi; }
try; [[ $GIT_READS_PAUSED == 1 && $HEAD_FETCH_FAILED == 1 && $REST_LIST_RETRY == 0 ]]           # first try: the API only
: > rows/.restwait/r2; try; [[ $GIT_READS_PAUSED == 1 ]]               # another row's marker changes nothing
: > rows/.restwait/r1; try; [[ $GIT_READS_PAUSED == 0 && $GIT_READ_ROLE == control ]]; merge_ref_allowed
grep -qx gitreadrest ticks
[[ $REST_LIST_RETRY == 1 ]] && grep -q '{ (( REST_LIST_RETRY )) || note_failfast merge_ref.err; git_read_note F merge_ref.err; false; }' "$OLDPWD/tools/verdict_one.sh"
[[ ! -s git_calls ]]                                                   # the head was not read
before=$(wc -l < reads); echo 'transport timeout' > merge_ref.err; git_read_note F merge_ref.err; git_read_note S
[[ $(wc -l < reads) == "$before" ]]                                    # and the read counts neither way
OMA_ORDER_ROW='' ; try; [[ $GIT_READS_PAUSED == 1 ]]
unset -f git timeout

# Such a retry's merge ref can be weeks old (22 Dec, #156274: made on 30 Nov, one of its two files on main since): what has
# landed is left out, and nobody is rejected for a list that an old view or an unreadable main leaves open.
eval "$(sed -n '/^old_merge_rows() {/,/^}/p; /^absent_on_main() {/,/^}/p' "$OLDPWD/tools/verdict_one.sh")"
python3 - "$OLDPWD/tools/verdict_one.sh" > decide.py <<'PY'
import sys
t = open(sys.argv[1]).read(); i = t.index("<<'PY' > decision.txt\n"); print(t[t.index("\n", i) + 1:t.index("\nPY\n", i)])
PY
O=$PWD/old DECIDE=$PWD/decide.py
export GIT_AUTHOR_NAME=n GIT_AUTHOR_EMAIL=e GIT_COMMITTER_NAME=n GIT_COMMITTER_EMAIL=e
main() { rm -rf "$O"; mkdir -p "$O/slot"; git init -q -b main "$O/base"; mkdir "$O/base/proofs"; echo old > "$O/base/proofs/Z.lean"; git -C "$O/base" add .; git -C "$O/base" commit -qm 0; }
pull() {  # name=text ...: a pull request with these files, and its merge ref with main as it is now
  local f; git clone -q "$O/base" "$O/slot/base"; git -C "$O/slot/base" checkout -q -b pr
  for f; do echo "${f#*=}" > "$O/slot/base/proofs/${f%%=*}.lean"; done
  git -C "$O/slot/base" add .; git -C "$O/slot/base" commit -qm pr
  git -C "$O/slot/base" checkout -q main; git -C "$O/slot/base" merge -q --no-ff -m m pr; git -C "$O/slot/base" fetch -q . HEAD
}
land() { local f; for f; do echo "${f#*=}" > "$O/base/proofs/${f%%=*}.lean"; done; git -C "$O/base" add .; git -C "$O/base" commit -qm landed; }
stamp() { echo "$(( $(date +%s) - ${1:-0} )) $(git -C "$O/base" rev-parse HEAD)" > "$O/base_refreshed_at"; }
decided() {  # $1 the check's verdict; prints OLD_LIST, the verdict and the path
  local v=${1:-}; [[ -n $v ]] || v='{"verdict":"accepted"}'
  mkdir -p "$O/slot/artifact" "$O/slot/base/data"; echo "$v" > "$O/slot/artifact/verdict.json"
  echo '{"problems":[]}' > "$O/slot/base/data/catalog.json"
  ( cd "$O/slot"; export GITHUB_WORKSPACE=$O REPO=o/r; OLD_LIST=""; git -C base diff --name-status FETCH_HEAD^1 FETCH_HEAD |
      jq -Rn '[inputs | split("\t") | {filename: .[1], status: ({A: "added", M: "modified", D: "removed"}[.[0]])}]' > files.json
    old_merge_rows 2> old.err; OLD_LIST=$OLD_LIST REST_FILES=0 python3 -I "$DECIDE" > d; echo "${OLD_LIST:--} $(sed -n 1p d) $(sed -n 2p d)" )
}
tick() { :; }
# gh: main as GitHub has it now ($O/live, else the dispatcher's copy); DOWN: it refuses
gh() {
  local n=${2#*contents/}; n=${n%\?ref=main}; n=$(printf '%b' "${n//%/\\x}")
  [[ -z ${DOWN:-} ]] || { echo 'HTTP 429' >&2; return 1; }
  [[ -e $O/live/$n ]] || git -C "$O/base" cat-file -e "HEAD:$n" 2>/dev/null || { echo 'gh: Not Found (HTTP 404)' >&2; return 1; }
}
is() { [[ $1 == "$2" ]] || { echo "FAIL: $3: got '$1', want '$2'"; exit 1; }; }
main; pull A=a B=b; land A=a; stamp
is "$(decided)" "dropped accepted proofs/B.lean" "one of two files landed since"
is "$(decided '{"verdict":"rejected","reason":"a pull request must add exactly one file under proofs/"}')" "dropped noverdict proofs/B.lean" "a check that saw both files"
is "$(decided '{"verdict":"rejected","reason":"uses sorry"}')" "dropped rejected proofs/B.lean" "a check's own rejection stands"
is "$(decided '{"verdict":"accepted","problem":"A"}')" "dropped noverdict proofs/B.lean" "a check of the landed file"
stamp 400; is "$(decided)" "undecided noverdict " "the dispatcher's main is too old"
rm "$O/base_refreshed_at"; is "$(decided)" "undecided noverdict " "no main at hand"
echo "$(date +%s) $(printf 'a%.0s' {1..40})" > "$O/base_refreshed_at"; is "$(decided)" "undecided noverdict " "main cannot be read"
main; pull A=a B=b; land A=a B=b; stamp; is "$(decided)" "undecided noverdict " "both landed"
main; pull A=a B=b; land A=other; stamp; is "$(decided)" "undecided noverdict " "another file landed at a listed path"
main; pull A=a B=b; land C=c; stamp; is "$(decided)" "- rejected " "two files, neither on main: rejected as before"
is "$(DOWN=1 decided)" "undecided noverdict " "GitHub does not say what main has"
mkdir -p "$O/live/proofs"; : > "$O/live/proofs/A.lean"; is "$(decided)" "undecided noverdict " "one landed a moment ago"
main; pull "A'=a" "B'=b"; land C=c; stamp; is "$(decided)" "- rejected " "names with a quote mark are asked too"
mkdir -p "$O/live/proofs"; : > "$O/live/proofs/A'.lean"; is "$(decided)" "undecided noverdict " "and found when they landed"
main; pull Z=new B=b; land Z=new; stamp; is "$(decided)" "dropped accepted proofs/B.lean" "a shorter proof landed since"
main; pull B=b; land C=c; stamp; is "$(decided)" "- accepted proofs/B.lean" "one file: as before"
echo 'merge-ref recheck passed'
