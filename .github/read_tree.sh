#!/usr/bin/env bash
# Reads this repository's files for a workflow run, in place of actions/checkout. GitHub limits the Git reads of a whole
# repository (HTTP 429, no Retry-After), and a sparse actions/checkout makes a second, late read for the files that it
# writes, which is repeated once at most: about half of our test runs failed on 22 Dec, most of those we read there. Here each
# read is named, and repeated after random waits for up to READ_PATIENCE seconds; Git never fetches a missing file by
# itself (GIT_NO_LAZY_FETCH=1).
#   read_tree.sh share OUT       one read: the commit under test, its parents and all their files. Writes OUT/tree.tar (a
#                                repository without the Lean files) and OUT/full.tar (with them), and their SHA-256 in
#                                $GITHUB_OUTPUT (tree=, full=). The run's other jobs open them (test.yml) and read nothing
#                                from GitHub.
#   read_tree.sh sparse [COMMIT [DEPTH]]
#                                two reads: the commit and its folders, then the files that $PATTERNS (sparse-checkout
#                                lines) selects, all at once. The files are written to the current directory.
# In: GITHUB_SHA (the commit under test, the default COMMIT), GITHUB_REPOSITORY, GITHUB_SERVER_URL, GH_TOKEN. The token is
# given to Git by its environment, so it is never written to a repository or an archive. Runs no code from the files read.
set -euo pipefail
PATIENCE=${READ_PATIENCE:-900} MAX_READ=${READ_MAX:-600}   # seconds: all the tries together, one try
export GIT_TERMINAL_PROMPT=0 GIT_NO_LAZY_FETCH=1
die() { echo "::error::$*"; exit 1; }
sha=${GITHUB_SHA:?} depth=1
[[ ${1:-} != sparse ]] || sha=${2:-$sha} depth=${3:-1}
[[ $sha =~ ^[0-9a-f]{40}$ && $depth =~ ^[1-9]$ ]] || die "not a commit id and a depth"

sign_in() { # the job's own token, for this server only
  local basic
  basic=$(printf 'x-access-token:%s' "${GH_TOKEN:?}" | base64 -w0)
  echo "::add-mask::$basic"
  export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0="http.${GITHUB_SERVER_URL%/}/.extraheader" GIT_CONFIG_VALUE_0="AUTHORIZATION: basic $basic"
}

read_git() { # <standard input's file> <git fetch arguments...>: one read, repeated while GitHub refuses it
  local in=$1 n=0 gone=0 wait log rc; shift
  log=$(mktemp)
  while :; do
    n=$((n + 1)) rc=0
    # (noop: say nothing of the commit already here, or GitHub could take its missing files as here too, as for a lazy fetch)
    timeout "$MAX_READ" git -c http.lowSpeedLimit=1000 -c http.lowSpeedTime=60 -c gc.auto=0 -c maintenance.auto=false -c fetch.negotiationAlgorithm=noop \
      fetch --no-tags --no-recurse-submodules "$@" < "$in" > "$log" 2>&1 || rc=$?
    if (( rc == 0 )); then rm -f "$log"; echo "Git read done (try $n, ${SECONDS}s)."; return 0; fi
    tail -n 3 "$log"
    # (three times unknown: a pull request's old merge, already gone; no wait brings it back)
    if grep -q 'not our ref' "$log" && (( ++gone >= 3 )); then rm -f "$log"; die "GitHub no longer has $sha: push again, or run the workflow again from the pull request"; fi
    wait=$(( 15 << (n < 5 ? n - 1 : 4) ))             # 15, 30, 60, 120, 240 s,
    wait=$(( (wait + RANDOM % (wait + 1)) / 2 + 1 ))   # of which a random half to all
    if (( SECONDS + wait > PATIENCE )); then rm -f "$log"; die "GitHub refused this read $n times in ${SECONDS}s. The files were not read; no test ran."; fi
    echo "Git read refused (try $n, exit $rc). Next try in ${wait}s."
    sleep "$wait"
  done
}

share() {
  local out=$1 full small list oid
  mkdir -p "$out"; out=$(cd "$out" && pwd)
  full=$(mktemp -d) small=$(mktemp -d) list=$(mktemp)
  sign_in
  git init -q "$full"
  cd "$full"
  # (depth 2: batch_scope compares the merge under test with its first parent)
  read_git /dev/null --depth=2 "${GITHUB_SERVER_URL%/}/$GITHUB_REPOSITORY" "$sha"
  git update-ref --no-deref HEAD "$sha"
  rm -f .git/FETCH_HEAD
  # Without the Lean files: every commit and folder, and the contents of the other files of the commit under test
  git rev-list --objects --no-object-names --filter=blob:none "$sha" > "$list"
  git -c core.quotePath=false ls-tree -r "$sha" | grep -vE $'\t(proofs|statements|reductions)/' | awk '$2 == "blob" { print $3 }' >> "$list"
  git init -q "$small"
  sort -u "$list" | git pack-objects -q --stdout | git -C "$small" index-pack --stdin > /dev/null
  cp .git/shallow "$small/.git/shallow" 2> /dev/null || true
  git -C "$small" update-ref --no-deref HEAD "$sha"
  tar -cf "$out/tree.tar" -C "$small" .git
  tar -cf "$out/full.tar" -C "$full" .git
  cd "$out"
  for oid in tree full; do echo "$oid=$(sha256sum "$oid.tar" | cut -d' ' -f1)"; done | tee -a "${GITHUB_OUTPUT:-/dev/null}"
  du -m tree.tar full.tar
  rm -rf "$full" "$small" "$list"
}

case ${1:-} in
  share) share "${2:?}" ;;
  sparse)
    sign_in
    git init -q .
    git remote add origin "${GITHUB_SERVER_URL%/}/$GITHUB_REPOSITORY"
    git config remote.origin.promisor true
    git config remote.origin.partialclonefilter blob:none
    read_git /dev/null --depth="$depth" --filter=blob:none origin "$sha"
    git update-ref --no-deref HEAD "$sha"
    printf '%s\n' "${PATTERNS:?}" | git sparse-checkout set --no-cone --stdin
    # The index of the commit, each file marked in or out by the patterns, nothing written yet: the contents to read.
    git read-tree -m "$sha"
    list=$(mktemp)
    git ls-files -s -t | awk '$1 != "S" && $2 != "160000" { print $3 }' | sort -u > "$list"
    [[ -s $list ]] || die "no file matches the patterns"
    read_git "$list" --filter=blob:none --no-write-fetch-head --stdin origin
    rm -f "$list"
    git checkout -q --force --detach "$sha"   # (a file still missing is an error here, never a read)
    [[ $(git rev-parse HEAD) == "$sha" ]] || die "not the commit under test" ;;
  *) die "usage: read_tree.sh share OUT | sparse [COMMIT [DEPTH]]" ;;
esac
