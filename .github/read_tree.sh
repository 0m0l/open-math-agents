#!/usr/bin/env bash
# Reads this repository's files for a workflow run, in place of actions/checkout. GitHub limits the Git reads of a whole
# repository (HTTP 429, no Retry-After), and a sparse actions/checkout makes a second, late read for the files that it
# writes, which is repeated once at most: about half of our test runs failed on 22 Dec, most of those we read there. Here each
# read is named, and repeated after random waits for up to READ_PATIENCE seconds; Git never fetches a missing file by
# itself (GIT_NO_LAZY_FETCH=1).
#   read_tree.sh share OUT       one read: the commit under test and all its files. First from the REST API: the commit, and
#                                GitHub's archive of it, no Git read. The files must give the commit's own Git tree id, and
#                                the commit its own id, or they are not used. Every third try, or when the archive is not the
#                                commit, a Git read instead. Writes OUT/tree.tar (a repository without the Lean files), and
#                                its SHA-256 in $GITHUB_OUTPUT (tree=). The run's other jobs open it (test.yml) and read
#                                nothing from GitHub.
#                                PARENTS=true adds the commit's parents and the folders that differ from the first one's.
#   read_tree.sh whole          the same read, for a job that needs every file, with the Lean ones (1.8 GB, too large to pass
#                                from job to job): the repository and its files are written to the current directory.
#   read_tree.sh fill REPOSITORY  one try, from GitHub's archive alone: every file of GITHUB_SHA into a repository that has this
#                                commit and its folders already. Nothing else of the repository changes. Exit 1: not read.
#   read_tree.sh part REPOSITORY  one try, from GitHub's archive alone: into a repository made as a partial clone (batch-check.yml's
#                                census), what its own Git read of main brings: the commit, every folder, and of the files those
#                                that $PATTERNS selects. refs/remotes/origin/main is then GITHUB_SHA. Exit 1: no reference and no file changed.
#   read_tree.sh sparse [COMMIT [DEPTH]]
#                                two Git reads: the commit and its folders, then the files that $PATTERNS (sparse-checkout
#                                lines) selects, all at once. The files are written to the current directory.
# In: GITHUB_SHA (the commit under test, the default COMMIT), GITHUB_REPOSITORY, GITHUB_SERVER_URL, GITHUB_API_URL (share, whole, fill, part),
# GH_TOKEN. The token is given to Git by its environment and to curl by its standard input, so it is never written to a
# repository or an archive. Runs no code from the files read.
set -euo pipefail
PATIENCE=${READ_PATIENCE:-900} MAX_READ=${READ_MAX:-600}   # seconds: all the tries together, one try
# Seconds without data before a read counts as dead. GitHub says nothing while it prepares a full copy: whole reads took 105 to
# 262 s on 22 Dec, and a limit of 60 s ended five of the first seven tries.
SILENCE=300
# (as actions/checkout: a pull request's .gitattributes cannot have git-lfs, on GitHub's runners, write other contents than Git's)
export GIT_TERMINAL_PROMPT=0 GIT_NO_LAZY_FETCH=1 GIT_LFS_SKIP_SMUDGE=1
export GIT_HTTP_MAX_RETRIES=1   # (one request a try, the waits are patiently's: Git 2.54 and later then tells GitHub's Retry-After)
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

patiently() { # <read> <its arguments...>: one read, repeated while GitHub refuses it. $try is the number of the try.
  local gone=0 wait ask log rc; try=0
  log=$(mktemp)
  while :; do
    try=$((try + 1)) rc=0
    "$@" > "$log" 2>&1 || rc=$?   # (so "set -e" does not hold in a read: each checks its own steps)
    if (( rc == 0 )); then tail -n 1 "$log"; rm -f "$log"; echo "Read done (try $try, ${SECONDS}s)."; return 0; fi
    tail -n 3 "$log" | cut -c1-300
    # (three times unknown: a pull request's old merge, already gone; no wait brings it back)
    if grep -q 'not our ref' "$log" && (( ++gone >= 3 )); then rm -f "$log"; die "GitHub no longer has $sha: push again, or run the workflow again from the pull request"; fi
    if grep -qiE '(error: |HTTP )429|rate limited' "$log"; then
      # (GitHub's limit: a minute at least, as tools/batch_lib.sh git_wait; an earlier try is refused too, and counts)
      wait=$(( 60 << (try < 3 ? try - 1 : 2) ))        # 60, 120, 240 s,
      wait=$(( wait + RANDOM % (wait / 2 + 1) ))       # and up to half more; or what GitHub asks for, when Git says it
      ask=$(sed -nE 's/.*try again in ([0-9]{1,6}) seconds.*/\1/p' "$log" | tail -n 1)
      if (( 10#${ask:-0} > wait )); then wait=$(( 10#$ask + RANDOM % 30 )); fi
    else
      wait=$(( 15 << (try < 5 ? try - 1 : 4) ))         # 15, 30, 60, 120, 240 s,
      wait=$(( (wait + RANDOM % (wait + 1)) / 2 + 1 ))   # of which a random half to all
    fi
    if (( SECONDS + wait > PATIENCE )); then rm -f "$log"; die "GitHub refused this read $try times in ${SECONDS}s. The files were not read; no test ran."; fi
    echo "Read refused (try $try, exit $rc). Next try in ${wait}s."
    sleep "$wait"
  done
}

git_read() { # <standard input's file> <git fetch arguments...>: one try, in the current repository
  local in=$1; shift
  # (noop: say nothing of the commit already here, or GitHub could take its missing files as here too, as for a lazy fetch)
  timeout "$MAX_READ" git -c http.lowSpeedLimit=1 -c http.lowSpeedTime="$SILENCE" -c gc.auto=0 -c maintenance.auto=false -c fetch.negotiationAlgorithm=noop \
    fetch --no-tags --no-recurse-submodules "$@" < "$in"
}

api() { # <path> <curl arguments...>: one REST answer. The token goes to this address only, not to the one it may redirect to.
  local path=$1; shift
  curl -sSfL --connect-timeout 30 "$@" -K - "${GITHUB_API_URL%/}/repos/$GITHUB_REPOSITORY/$path" <<< "header = \"Authorization: Bearer $GH_TOKEN\""
}
few=(--retry 3 --retry-all-errors --retry-max-time 60 --max-time 60)   # (for the small answers)

read -r -d '' PY <<'EOF' || true
import calendar, gzip, hashlib, json, sys, tarfile, time
out = sys.stdout.buffer
def oid(kind, data): return hashlib.sha1(b"%s %d\0" % (kind, len(data)) + data).hexdigest()
def commit(want):
    """The commit's own bytes from the REST API's git/commits/<id>: what is written has this id, or nothing is."""
    j = json.load(sys.stdin); v = j.get("verification") or {}
    def tries():
        if v.get("payload") and v.get("signature"):
            head, body = v["payload"].split("\n\n", 1)
            for s in (v["signature"], v["signature"].rstrip("\n")):
                yield head + "\ngpgsig " + s.replace("\n", "\n ") + "\n\n" + body
        # Not signed: the API gives everything but the time zones and the message's last line end.
        who = lambda w: "%s <%s> %d" % (w["name"], w["email"], calendar.timegm(time.strptime(w["date"], "%Y-%m-%dT%H:%M:%SZ")))
        zones = ["+0000"] + ["%s%02d%02d" % (s, h, m) for h in range(15) for m in (0, 30, 45) for s in "+-"]
        for c in zones:
            for a in zones:
                for end in ("\n", ""):
                    yield "tree %s\n%sauthor %s %s\ncommitter %s %s\n\n%s" % (j["tree"]["sha"], "".join("parent %s\n" % p["sha"] for p in j["parents"]),
                                                                          who(j["author"]), a, who(j["committer"]), c, j["message"] + end)
    for t in tries():
        if oid(b"commit", t.encode()) == want: return out.write(t.encode())
    sys.exit("commit %s cannot be written again from the API's answer" % want)
def tree(want):
    """A folder's own bytes from git/trees/<id>, checked in the same way."""
    raw = b"".join(b"%s %s\0" % (e["mode"].lstrip("0").encode(), e["path"].encode()) + bytes.fromhex(e["sha"]) for e in json.load(sys.stdin)["tree"])
    if oid(b"tree", raw) != want: sys.exit("folder %s is not complete" % want)
    out.write(raw)
def files():
    """GitHub's archive (tar.gz) as a git fast-import stream, nothing written to the disk under a name of the archive."""
    out.write(b"commit refs/archive\ncommitter a <a> 0 +0000\ndata 0\n")
    # (gzip itself says when its data ends too early; tarfile takes a cut at a file's header for the end of the archive)
    with gzip.GzipFile(fileobj=sys.stdin.buffer) as data_in, tarfile.open(fileobj=data_in, mode="r|") as tar:
        for m in tar:
            path = m.name.partition("/")[2].encode("utf-8", "surrogateescape")
            tar.members = []   # (or tarfile keeps a record of each of the 175,000 files)
            if m.isfile(): mode, data = b"100755" if m.mode & 0o100 else b"100644", tar.extractfile(m).read()
            elif m.issym(): mode, data = b"120000", m.linkname.encode("utf-8", "surrogateescape")
            else: continue
            quoted = path.replace(b"\\", b"\\\\").replace(b'"', b'\\"').replace(b"\n", b"\\n")
            out.write(b'M %s inline "%s"\ndata %d\n%s\n' % (mode, quoted, len(data), data))
        while data_in.read(1 << 20): pass
    out.write(b"done\n")
globals()[sys.argv[1]](*sys.argv[2:])
EOF

put() { # <commit | tree> <id>: this object from the REST API, into the current repository
  local kind=$1 id=$2 f rc=0   # 1: no answer; 2: an answer, but not this object
  f=$(mktemp)
  api "git/${kind}s/$id" "${few[@]}" > "$f.json" || rc=1
  (( rc )) || { python3 -I -c "$PY" "$kind" "$id" < "$f.json" > "$f" && [[ $(git hash-object -t "$kind" -w "$f") == "$id" ]]; } || rc=2
  rm -f "$f" "$f.json"; return $rc
}

folder_of() { git cat-file commit "$1" | sed -n '1s/^tree //p'; }   # (also when the folder itself is not here)

archive=on
archive_files() { # the files of $sha, whose commit is here, from GitHub's archive into the current repository
  api "tarball/$sha" --max-time "$MAX_READ" --speed-limit 1 --speed-time "$SILENCE" | python3 -I -c "$PY" files \
    | git -c core.compression=1 fast-import --quiet --done --depth=0 || return 1
  # The files' names, contents and modes, all of them, or this is not the commit under test.
  local want; want=$(folder_of "$sha") && [[ $want =~ ^[0-9a-f]{40}$ ]] || return 1
  if [[ $(folder_of refs/archive) != "$want" ]]; then
    archive=off; echo "GitHub's archive is not the commit $sha: not used, Git from here on"; return 1
  fi
  git update-ref -d refs/archive
}
archive_read() { # one try, in the current, empty repository: the commit, then its files
  local rc=0; put commit "$sha" || rc=$?
  if (( rc == 2 )); then archive=off; echo "The commit $sha cannot be made again from the API's answer: Git from here on"; fi
  (( rc == 0 )) || return 1
  archive_files && echo "$sha" > .git/shallow
}

share_read() { # <dir>: one try, in a new repository
  local how=archive
  cd / && rm -rf "${1:?}" && git init -q "$1" && cd "$1" || return 1
  [[ $archive == on ]] && (( try % 3 )) || how=Git
  if [[ $how == archive ]]; then archive_read || return 1
  else git_read /dev/null --depth=1 "${GITHUB_SERVER_URL%/}/$GITHUB_REPOSITORY" "$sha" || return 1; rm -f .git/FETCH_HEAD; fi
  git update-ref --no-deref HEAD "$sha" && echo "The files of $sha, from GitHub's $how."
}

folders=0
differing() { # <the first parent's folder> [the commit's]: every folder that differs, at most 12 reads
  local mode kind id name here
  [[ $1 != "${2:-}" ]] || return 0
  (( ++folders <= 12 )) && put tree "$1" || return 1
  while read -r mode kind id name; do
    [[ $kind == tree ]] || continue
    here=; [[ -z ${2:-} ]] || here=$(git ls-tree "$2" | awk -F'\t' -v n="$name" '$2 == n { split($1, f, " "); if (f[2] == "tree") print f[3] }') || return 1
    differing "$id" "$here" || return 1
  done < <(git ls-tree "$1")
}
parents() { # for test.yml's batch_scope, which compares the merge under test with its first parent. Without them it skips nothing.
  local p all
  all=$(git cat-file commit "$sha" | sed '/^$/,$d' | sed -n 's/^parent //p') && [[ -n $all ]] || return 1
  for p in $all; do put commit "$p" || return 1; done
  differing "$(folder_of "${all%%$'\n'*}")" "$(folder_of "$sha")" || return 1
  printf '%s\n' "$all" > .git/shallow
}

share() {
  local out=$1 full small list
  mkdir -p "$out"; out=$(cd "$out" && pwd)
  full=$(mktemp -d) small=$(mktemp -d) list=$(mktemp)
  sign_in
  patiently share_read "$full"
  cd "$full"
  [[ $(git rev-parse HEAD) == "$sha" ]] || die "not the commit under test"
  if [[ ${PARENTS:-} == true ]]; then parents || echo "The commit's parents were not read: every test runs."; fi
  # Without the Lean files: every commit and folder, and the contents of the other files of the commit under test
  git rev-list --objects --no-object-names --missing=allow-any --filter=blob:none "$sha" > "$list"
  git -c core.quotePath=false ls-tree -r "$sha" | grep -vE $'\t(proofs|statements|reductions)/' | awk '$2 == "blob" { print $3 }' >> "$list"
  git init -q "$small"
  sort -u "$list" | git pack-objects -q --stdout | git -C "$small" index-pack --stdin > /dev/null
  cp .git/shallow "$small/.git/shallow"
  git -C "$small" update-ref --no-deref HEAD "$sha"
  git -C "$small" config remote.origin.promisor true   # (the Lean files' contents are left out on purpose: no error about them)
  tar -cf "$out/tree.tar" -C "$small" .git
  cd "$out"
  echo "tree=$(sha256sum tree.tar | cut -d' ' -f1)" | tee -a "${GITHUB_OUTPUT:-/dev/null}"
  du -m tree.tar
  rm -rf "$full" "$small" "$list"
}

whole() {
  local here=$PWD new
  [[ ! -e .git ]] || die "$here is a repository already"
  new=$(mktemp -d)
  sign_in
  patiently share_read "$new"
  cd "$here"
  mv "$new/.git" .git && rm -rf "$new"
  git checkout -q --force --detach "$sha"   # (a missing file is an error here, never a read)
  [[ $(git rev-parse HEAD) == "$sha" ]] || die "not the commit under test"
}

chosen() { # <file>: the ids of the contents of $sha, the current repository's HEAD, that $PATTERNS selects
  printf '%s\n' "${PATTERNS:?}" | git sparse-checkout set --no-cone --stdin || return 1
  # The index of the commit, each file marked in or out by the patterns, nothing written yet: the contents to read.
  # (read-tree alone marks every file in: without the second command, all the contents were read)
  git read-tree -m "$sha" && git sparse-checkout reapply || return 1
  git ls-files -s -t | awk '$1 != "S" && $2 != "160000" { print $3 }' | sort -u > "$1"
}

part() { # <repository>: one try. The archive is opened elsewhere: only what a partial clone would hold goes into the repository.
  local to full list rc=0
  to=$(git -C "$1" rev-parse --absolute-git-dir) || return 1
  full=$(mktemp -d) list=$(mktemp)
  # (.promisor, as after the clone's own reads: the contents left out are GitHub's to give, not an error)
  { git init -q "$full" && cd "$full" && archive_read && git update-ref --no-deref HEAD "$sha" && chosen "$list" && [[ -s $list ]] &&
      git rev-list --objects --no-object-names --filter=blob:none "$sha" >> "$list" &&
      sort -u "$list" | git pack-objects -q --stdout | git --git-dir="$to" index-pack --stdin --promisor > /dev/null &&
      { [[ ! -s $to/shallow ]] || cat "$to/shallow"; echo "$sha"; } | sort -u > "$list" && cp "$list" "$to/shallow" &&
      git --git-dir="$to" update-ref refs/remotes/origin/main "$sha"; } || rc=1
  cd / && rm -rf "$full" "$list"
  return $rc
}

case ${1:-} in
  part)
    part "${2:?}" || { echo "The files of $sha were not read from GitHub's archive."; exit 1; }
    echo "The files of $sha, from GitHub's archive (${SECONDS}s)." ;;
  fill)
    cd "${2:?}" && folder_of "$sha" > /dev/null || die "no repository with the commit $sha"
    archive_files || { git update-ref -d refs/archive || true; rm -f -- "$(git rev-parse --absolute-git-dir)"/fast_import_crash_*; echo "The files of $sha were not read from GitHub's archive."; exit 1; }
    echo "The files of $sha, from GitHub's archive (${SECONDS}s)." ;;
  share) share "${2:?}" ;;
  whole) whole ;;
  sparse)
    sign_in
    git init -q .
    git remote add origin "${GITHUB_SERVER_URL%/}/$GITHUB_REPOSITORY"
    git config remote.origin.promisor true
    git config remote.origin.partialclonefilter blob:none
    patiently git_read /dev/null --depth="$depth" --filter=blob:none origin "$sha"
    git update-ref --no-deref HEAD "$sha"
    list=$(mktemp)
    chosen "$list" || die "the files that the patterns select cannot be listed"
    [[ -s $list ]] || die "no file matches the patterns"
    patiently git_read "$list" --filter=blob:none --no-write-fetch-head --stdin origin
    rm -f "$list"
    git checkout -q --force --detach "$sha"   # (a file still missing is an error here, never a read)
    [[ $(git rev-parse HEAD) == "$sha" ]] || die "not the commit under test" ;;
  *) die "usage: read_tree.sh share OUT | whole | fill REPOSITORY | part REPOSITORY | sparse [COMMIT [DEPTH]]" ;;
esac
