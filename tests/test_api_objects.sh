#!/usr/bin/env bash
# tools/api_objects.py and .github/merger-rest-objects: when GitHub refuses the leader's Git reads, the group's main and
# heads are read through its REST API, and the same group lands. A local HTTP git server (as in test_thin_heads.sh)
# stands for GitHub's Git side, a "gh" on the PATH for its REST side; both read the same repository and count.
set -euo pipefail
unset OMA_LOCAL_NEGOTIATE OMA_MERGE_ALONE GITHUB_WORKSPACE OMA_GROUP_PACK_MIN OMA_INTAKE_BLOB OMA_GM_TICKS OMA_REST_HEADS || :
unset GIT_CONFIG_COUNT GIT_CONFIG_PARAMETERS GIT_ALTERNATE_OBJECT_DIRECTORIES http_proxy HTTP_PROXY all_proxy ALL_PROXY || :
export no_proxy=127.0.0.1 NO_PROXY=127.0.0.1
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d); Q=/tmp/oma-merge-spool; server=""; waiter=""; leader=""
cleanup() { [[ -z $server ]] || kill "$server" $waiter $leader 2>/dev/null || :; rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
rm -rf "$Q"
die() { echo "test_api_objects: $1" >&2; tail -n 25 "$fixture"/ws/merger_out.txt "$fixture"/*.log "$fixture"/*.err >&2 2>/dev/null || :; exit 1; }
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t

cat > "$fixture/server.py" <<'PY'
import gzip, http.server, os, subprocess, sys, threading
root = sys.argv[1]
backend = subprocess.check_output(['git', '--exec-path'], text=True).strip() + '/git-http-backend'

lock = threading.Lock()

def refused(kind):  # the file refuse.<kind>: how many more requests of this kind are answered 429
    with lock:
        try:
            left = int(open(f'{root}/refuse.{kind}').read())
        except (OSError, ValueError):
            return False
        if left > 0:
            with open(f'{root}/refuse.{kind}', 'w') as rest:
                rest.write(str(left - 1))
            with open(root + '/server.log', 'a') as log:
                log.write(f"refused-{kind} 0 0\n")
        return left > 0

class Handler(http.server.BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'

    def log_message(self, *args):
        pass

    def body(self):
        if self.headers.get('Transfer-Encoding', '').lower() != 'chunked':
            return self.rfile.read(int(self.headers.get('Content-Length') or 0))
        data = b''
        while size := int(self.rfile.readline().split(b';')[0], 16):
            data += self.rfile.read(size)
            self.rfile.readline()
        self.rfile.readline()
        return data

    def answer(self):
        data = self.body()
        path, _, query = self.path.partition('?')
        zipped = self.headers.get('Content-Encoding', '')
        plain = gzip.decompress(data) if zipped == 'gzip' else data
        kind = path.rsplit('/', 1)[1]
        if kind == 'git-upload-pack':
            kind = ('question' if b'wait-for-done' in plain else 'refs' if b'command=ls-refs' in plain
                    else 'thin' if b'filter blob:none' in plain else 'whole')
        if refused(kind):
            self.send_response(429)
            self.send_header('Content-Length', '0')
            self.end_headers()
            return
        env = dict(os.environ, GIT_PROJECT_ROOT=root, GIT_HTTP_EXPORT_ALL='1', PATH_INFO=path, QUERY_STRING=query,
                   REQUEST_METHOD=self.command, CONTENT_TYPE=self.headers.get('Content-Type', ''),
                   CONTENT_LENGTH=str(len(data)), HTTP_CONTENT_ENCODING=zipped, REMOTE_USER='t',
                   REMOTE_ADDR='127.0.0.1', GIT_PROTOCOL=self.headers.get('Git-Protocol', ''))
        head, _, rest = subprocess.run([backend], input=data, env=env, stdout=subprocess.PIPE).stdout.partition(b'\r\n\r\n')
        with open(root + '/server.log', 'a') as log:
            log.write(f"{kind} {len(data)} {len(rest)}\n")
        fields = [line.partition(': ')[::2] for line in head.decode().split('\r\n')]
        self.send_response(int(dict(fields).get('Status', '200').split()[0]))
        for name, value in fields:
            if name != 'Status':
                self.send_header(name, value)
        self.send_header('Content-Length', str(len(rest)))
        self.end_headers()
        self.wfile.write(rest)

    do_GET = do_POST = answer

server = http.server.ThreadingHTTPServer(('127.0.0.1', 0), Handler)
server.daemon_threads = True
with open(root + '/port.new', 'w') as port:
    port.write(str(server.server_port))
os.rename(root + '/port.new', root + '/port')
server.serve_forever()
PY

# The REST side. The file "say" changes its answers: down (every call refused), low (few calls left), wrongtree (a
# commit with another tree), short (one changed file is not listed), long (300 files listed), badblob (contents that are
# not the blob's), flaky (the first call for each object is refused), move (main moves on GitHub while it is read), nohead:<commit> (that commit is refused),
# otherblob:<path> (the path looked up at a commit gives another blob), wait:<seconds> (every call refused with that Retry-After), spent (every call
# refused, no call left in the hour), nocompare:<commit> (GitHub does not compare that commit).
mkdir -p "$fixture/bin"
cat > "$fixture/bin/gh" <<'PY'
#!/usr/bin/env python3
import base64, json, os, re, subprocess, sys, time, urllib.parse
root = os.environ["GH_STANDIN"]
def git(*a, text=True): return subprocess.run(["git", "--git-dir", root + "/origin.git", *a], capture_output=True, check=True, text=text).stdout
say = open(root + "/say").read().split() if os.path.exists(root + "/say") else []
if sys.argv[1:] == ["api", "graphql", "--hostname", "github.com", "--input", "-"]:   # (refused, but with "query" in "say")
    if "query" not in say: sys.exit(1)
    asked = re.findall(r'(b[0-9]+):object\(oid:"([0-9a-f]{40})"\)', json.load(sys.stdin)["query"])
    with open(root + "/rest.log", "a") as log: log.write("graphql\n")
    # (one of them cut short)
    print(json.dumps({"data": {"repository": {k: {"isTruncated": not i, "text": git("cat-file", "blob", o)[0 if i else 1:]} for i, (k, o) in enumerate(asked)}}}))
    sys.exit(0)
assert sys.argv[1:5] == ["api", "-i", "--hostname", "github.com"], sys.argv
path = sys.argv[5]
assert path.startswith("repos/o/r/"), path
path = path[len("repos/o/r/"):]
asked = open(root + "/rest.log").read().split("\n")
with open(root + "/rest.log", "a") as log: log.write(path + "\n")
def refuse(more=""): print("HTTP/2.0 429 Too Many Requests\n" + more + "\r\n\r\n{}"); sys.exit(1)
word = {w.partition(":")[0]: w.partition(":")[2] for w in say}
if "wait" in word: refuse("Access-Control-Expose-Headers: ETag, Retry-After\nRetry-After: " + word["wait"])
if "spent" in say: refuse("X-RateLimit-Remaining: 0\nX-RateLimit-Reset: %d" % (time.time() + 600))
if "nocompare" in word and path.startswith("compare/" + word["nocompare"]): print("HTTP/2.0 404 Not Found\r\n\r\n{}"); sys.exit(1)
if "down" in say or "flaky" in say and path not in asked or any(w.startswith("nohead:") and w[7:] in path for w in say): refuse()
def commit(oid):
    raw = git("cat-file", "commit", oid); head, _, message = raw.partition("\n\n"); out = {"parents": []}
    for line in head.split("\n"):
        key, _, value = line.partition(" ")
        if key == "tree": out["tree"] = {"sha": value}
        elif key == "parent": out["parents"].append({"sha": value})
        elif key in ("author", "committer"):
            name, email, seconds = re.fullmatch(r"(.*) <(.*)> ([0-9]+) [+-][0-9]{4}", value).groups()
            out[key] = {"name": name, "email": email, "date": subprocess.check_output(["date", "-u", "-d", "@" + seconds, "+%Y-%m-%dT%H:%M:%SZ"], text=True).strip()}
    if "wrongtree" in say: out["tree"] = {"sha": git("rev-parse", oid + "^1^{tree}").strip()}
    out["message"] = message.rstrip("\n"); out["verification"] = {"verified": False, "reason": "unsigned", "signature": None, "payload": None}
    return out
def files(old, new):
    rows, data = [], git("diff", "--raw", "--no-abbrev", "-M", "-z", old, new).split("\0")
    while len(data) > 1:
        meta = data.pop(0).split(); name = data.pop(0); row = {"sha": meta[3], "filename": name, "status": {"A": "added", "M": "modified", "D": "removed", "R": "renamed"}[meta[4][0]]}
        if meta[4][0] == "D": row["sha"] = meta[2]
        if meta[4][0] == "R": row["previous_filename"] = name; row["filename"] = data.pop(0)
        rows.append(row)
    return rows
if m := re.fullmatch(r"git/commits/([0-9a-f]{40})", path): answer = {"sha": m[1], **commit(m[1])}
elif m := re.fullmatch(r"commits/([0-9a-f]{40})", path):
    c = commit(m[1]); answer = {"sha": m[1], "parents": c.pop("parents"), "commit": c, "files": files(m[1] + "^1", m[1])}
elif m := re.fullmatch(r"compare/([0-9a-f]{40})\.\.\.([0-9a-f]{40})\?per_page=1", path):
    rows = files(m[1], m[2])
    if "short" in say: rows = rows[1:]
    if "long" in say: rows += [rows[0]] * 300; rows = rows[:300]
    answer = {"status": "ahead", "merge_base_commit": {"sha": git("merge-base", m[1], m[2]).strip()}, "files": rows}
    if "move" in say:
        os.unlink(root + "/say"); git("update-ref", "refs/heads/main", "refs/heads/moved")
elif m := re.fullmatch(r"compare/main\.\.\.([0-9a-f]{40})\?per_page=1", path):
    answer = {"status": "diverged", "files": files(git("merge-base", "main", m[1]).strip(), m[1])}
elif m := re.fullmatch(r"git/blobs/([0-9a-f]{40})", path):
    data = git("cat-file", "blob", m[1], text=False)
    answer = {"sha": m[1], "encoding": "base64", "content": base64.encodebytes(data[1:] if "badblob" in say else data).decode()}
elif m := re.fullmatch(r"contents/(.*)\?ref=([0-9a-f]{40})", path):
    name = urllib.parse.unquote(m[1]); answer = {"type": "file", "path": name, "sha": git("rev-parse", (m[2] + ":" + name) if word.get("otherblob") != name else "main:data/a.txt").strip()}
else: refuse()
print("HTTP/2.0 200 OK\nX-Ratelimit-Remaining: %d\r\n\r\n%s" % (100 if "low" in say else 9000, json.dumps(answer)))
PY
chmod +x "$fixture/bin/gh"; export PATH="$fixture/bin:$PATH" GH_STANDIN=$fixture

seed() { git -C "$fixture/seed" "$@"; }
put() { mkdir -p "$(dirname "$fixture/seed/$1")"; printf '%s\n' "$2" > "$fixture/seed/$1"; }
publish() { seed push -q "file://$fixture/origin.git" "$@"; }
git init -q --bare -b main "$fixture/origin.git"; git init -q -b main "$fixture/seed"
mkdir -p "$fixture/seed/tools" "$fixture/seed/.github"
cp "$here"/tools/{merger_spacing.sh,thin_heads.sh,group_commits.py,prooflen.py,api_objects.py} "$fixture/seed/tools/"
printf '180\n' > "$fixture/seed/.github/merger-push-gap"
for f in merger-thin-heads merger-leader-heads merger-api-refs merger-rest-objects; do echo on > "$fixture/seed/.github/$f"; done
printf 'use 56 %s\n' "$(( $(date +%s) + 7200 ))" > "$fixture/seed/.github/merger-group-build"
for i in $(seq 60); do put "proofs/f$i.lean" "theorem f$i : True := trivial"; done
printf 'theorem long : True := by\n  have h : True := trivial\n  have k : True := h\n  exact k\n' > "$fixture/seed/proofs/long.lean"
put data/a.txt one; put data/gone.txt gone; put data/old_name.txt "$(seq 40)"
seed add -A; GIT_COMMITTER_DATE="@$(( $(date +%s) - 9000 )) +0000" seed commit -qm one; one=$(seed rev-parse HEAD)
for n in {1..9}; do
  seed checkout -q -b "pr$n" "$one"
  if (( n == 4 )); then put proofs/long.lean 'theorem long : True := trivial'; else put "proofs/p$n.lean" "theorem p$n : True := trivial"; fi
  seed add -A
  # (another time zone than the committer's, a message of several lines; #5: its file is not in its last commit)
  GIT_AUTHOR_DATE="@$(( $(date +%s) - 5000 - n )) +0530" GIT_COMMITTER_DATE="@$(( $(date +%s) - 4000 )) -0800" seed commit -qm "p$n é" -m "second line"
  (( n != 5 )) || { put notes.txt later; seed add -A; seed commit -qm later; seed rm -q notes.txt; seed commit -qm "without notes"; }
  publish "HEAD:refs/pull/$n/head"
done
seed checkout -q main; put data/a.txt two; seed commit -qam two; publish main; two=$(seed rev-parse HEAD)
# What GitHub's main has that no slot has: a [site] commit, a merge of a pull request, files removed, renamed and added.
put data/a.txt three; put data/new/deep.txt new; seed add -A; seed commit -qm '[site] update'
seed checkout -q -b other "$one"; put proofs/other.lean 'theorem other : True := trivial'; seed add -A; seed commit -qm other
seed checkout -q main; seed merge -q --no-ff -m 'Merge pull request #99' other
seed rm -q data/gone.txt; seed mv data/old_name.txt data/name.txt; seed commit -qm '[site] tidy'
publish main; three=$(seed rev-parse HEAD)
put data/a.txt four; seed commit -qam '[site] moved'; publish HEAD:refs/heads/moved; moved=$(seed rev-parse HEAD)
git -C "$fixture/origin.git" config http.receivepack true
git -C "$fixture/origin.git" config uploadpack.allowFilter true
git -C "$fixture/origin.git" config uploadpack.allowAnySHA1InWant true
git -C "$fixture/origin.git" config receive.hideRefs refs/pull
python3 -I "$fixture/server.py" "$fixture" 2> "$fixture/python.log" & server=$!
for _ in $(seq 100); do [[ -s $fixture/port ]] && break; sleep 0.1; done
url=http://127.0.0.1:$(cat "$fixture/port")/origin.git

# The runner: base and slot 2 (the leader's) at main one, slot 3 at main two.
ws=$fixture/ws; mkdir -p "$ws/intake"; : > "$ws/merger_out.txt"
slot() {  # $1 directory, $2 its main
  git init -q "$ws/$1" && git -C "$ws/$1" remote add origin "$url" && git -C "$ws/$1" config gc.auto 0 &&
    git -C "$ws/$1" fetch -q --depth 1 origin "$2" && git -C "$ws/$1" checkout -q --detach FETCH_HEAD
}
slot base "$one"; slot base_2 "$one"; slot base_3 "$two"
mkdir -p "$ws/work_2" && ln -s "$ws/base_2" "$ws/work_2/base"
cat > "$fixture/live.py" <<PY
import subprocess, sys   # the live refs, as the API gives them
for ref in sys.argv[2:]:
    print(subprocess.check_output(["git", "--git-dir", "$fixture/origin.git", "rev-parse", ref], text=True).strip() + "\t" + ref)
PY
cp "$fixture/live.py" "$ws/base_2/tools/verify_writer_head.py"
cp -a "$ws" "$fixture/ws.start"; cp -a "$fixture/origin.git" "$fixture/origin.start"
sleep 900 & waiter=$!
restart() { rm -rf "$ws" "$fixture/origin.git" "$Q" "$fixture/say" "$fixture"/refuse.*; cp -a "$fixture/ws.start" "$ws"; cp -a "$fixture/origin.start" "$fixture/origin.git"; mkdir -p "$Q/req" "$Q/res"; }
path() { if [[ $1 == 4 ]]; then echo proofs/long.lean; else echo "proofs/p$1.lean"; fi; }
mode() { if [[ $1 == 4 ]]; then echo replace; else echo new; fi; }
request() {  # $1 pull request, $2 where its checked file is (- : nowhere here)
  local id; id=$(date +%s%N).$1.$waiter; : > "$Q/req/.hd.$id"
  [[ $2 == - ]] || seed show "pr$1:$(path "$1")" | git --git-dir="$2" hash-object -w --stdin > /dev/null
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$(seed rev-parse "pr$1")" "$(path "$1")" "$(mode "$1")" "$waiter" "$(printf 'p%s' "$1" | base64 -w0)" "$2" > "$Q/req/$id"
}
lead() {  # $1 the leader's pull request, $2 the others (their files in slot 3), $3 others whose file is nowhere here
  local n rc=0
  for n in $2; do request "$n" "$ws/base_3/.git"; done
  for n in ${3:-}; do request "$n" -; done
  : > "$fixture/server.log"; : > "$fixture/rest.log"; : > "$ws/merger_out.txt"; rm -f "$fixture/ticks"
  echo $(( $(date +%s) - 1000 )) > "$fixture/clock"
  seed show "pr$1:$(path "$1")" > "$ws/work_2/checked.lean"
  ( cd "$ws/work_2" && exec env GITHUB_WORKSPACE="$ws" OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK="$fixture/clock" MERGER_PUSH_KILL=60 \
      OMA_GM_TICKS="$fixture/ticks" REPO=o/r PR="$1" HEAD_SHA="$(seed rev-parse "pr$1")" FPATH="$(path "$1")" MODE="$(mode "$1")" TITLE="p$1" \
      OMA_API_BLOB="$(git -C "$ws/base_2" hash-object -w --stdin < checked.lean)" OMA_THIN_PAUSE=0 MERGER_KEEP_PAUSE=0 \
      timeout 400 bash "$here/tools/git_merge.sh" > "$fixture/out" 2> "$fixture/gm.err" ) & leader=$!
  wait "$leader" || rc=$?
  leader=""; return "$rc"
}
origin() { git --git-dir="$fixture/origin.git" "$@"; }
refuse() { local x; for x in thin whole; do echo 999 > "$fixture/refuse.$x"; done; }
count() { grep -c "$1" "$fixture/$2" || :; }
# What landed, without the times: each commit's parent on the branch, second parent, tree, author, committer and message.
history() { origin log --first-parent --reverse --format='%T %P|%an %ae %cn %ce|%B' "$1..main" | sed -E "s/^([0-9a-f]{40}) [0-9a-f]{40}/\1/"; }
landed() {  # $1 the main before, then the pull requests
  local old=$1 n; shift
  [[ $(origin rev-list --first-parent --count "$old..main") == "$#" ]] || die "$(origin rev-list --first-parent --count "$old..main") commits for $# requests"
  [[ $(origin diff --name-only "$old" main | sort) == "$(for n in "$@"; do path "$n"; done | sort)" ]] || die "main changed otherwise"
  for n in "$@"; do
    [[ $(origin rev-parse "main:$(path "$n")") == "$(seed rev-parse "pr$n:$(path "$n")")" ]] || die "#$n is not on main"
    origin merge-base --is-ancestor "$(seed rev-parse "pr$n")" main || die "#$n's head is not in main's history"
  done
  origin fsck --no-dangling --connectivity-only >/dev/null 2>&1 || die "GitHub's repository is not whole"
}
clean() {  # nothing is left over, and every main of the leader's slot is whole
  local m
  [[ -z $(find "$ws/work_2/" -maxdepth 1 \( -name 'gm-rest*' -o -name 'gm_rest*' -o -name 'gm-api*' -o -name 'gm-thin*' \)) ]] || die "leftovers"
  for m in "$one" "$two" "$three" "$moved"; do
    git -C "$ws/base_2" --no-lazy-fetch cat-file -e "$m^{commit}" 2>/dev/null || continue
    [[ -z $(GIT_NO_LAZY_FETCH=1 git -C "$ws/base_2" rev-list --objects --missing=print --no-walk "$m" | grep '^?') ]] || die "main ${m:0:12} has holes"
  done
}

# GitHub answers Git: nothing is asked through REST. This is the group that the others are compared with.
restart; lead 1 "2 3 4 5" 6 || die "the ordinary group did not land"
landed "$three" 1 2 3 4 5 6; clean; wanted=$(history "$three")
[[ ! -s $fixture/rest.log && ! -e $ws/git-refused-at ]] || die "REST was asked while Git answers"

# GitHub refuses Git: one Git try, then main and the heads through REST. The same commits land.
restart; refuse; lead 1 "2 3 4 5" 6 || die "the group did not land through REST"
landed "$three" 1 2 3 4 5 6; clean
[[ $(history "$three") == "$wanted" ]] || die "the group is not the one that Git's reads give"
grep -q 'group commit: 6 merges in one push .*builder=group main=rest heads=rest:6 thin negotiate=local' "$fixture/gm.err" || die "not one group of six: $(grep 'group commit' "$fixture/gm.err")"
[[ $(count '^refused-whole' server.log) == 1 && $(count '^refused-thin' server.log) == 0 ]] || die "Git was asked again"
# main: its commit, the comparison, three new files; six heads, each file looked up at its head, one file that is not in
# a last commit, one that is not here
rest_n=$(count . rest.log); (( rest_n == 19 )) || die "$rest_n REST calls: $(cat "$fixture/rest.log")"
[[ $(count "compare/$two" rest.log) == 1 ]] || die "main was not rebuilt from the newest one here"
[[ -e $ws/git-refused-at ]] || die "the refusal is not noted"
# The next group, less than five minutes later: REST first. Its heads are read by Git later, in the same slot.
before=$(origin rev-parse main); lead 7 "8" || die "the second group did not land"
landed "$before" 7 8; clean; [[ $(count '^refused' server.log) == 0 ]] || die "Git was asked first again"
# A leader killed after its push cleans nothing up, and its work directory is made again: the slot's next group lands.
restart; refuse; printf 'thin_forget() { :; }\n' >> "$ws/base_2/tools/thin_heads.sh"; lead 1 "2 3" || die "the group did not land"
[[ -e $ws/base_2/.git/oma-rest-tip ]] || die "the pushed commit is not noted in the slot"
rm -rf "$ws/work_2"; mkdir "$ws/work_2"; ln -s "$ws/base_2" "$ws/work_2/base"; cp "$here/tools/thin_heads.sh" "$ws/base_2/tools/"
before=$(origin rev-parse main); lead 7 "8" || die "the group after a killed leader did not land"
landed "$before" 7 8; clean; [[ ! -e $ws/base_2/.git/oma-rest-tip ]] || die "the note was left"
rm -f "$fixture"/refuse.*
( cd "$ws/work_2"; G="git -C base"; source "$here/tools/thin_heads.sh"; thin_fetch 20 refs/pull/{7,8}/head > /dev/null ) || die "a head read through REST cannot be read by Git"
for n in 7 8; do git -C "$ws/base_2" --no-lazy-fetch rev-parse -q --verify "$(seed rev-parse "pr$n"):$(path "$n")" >/dev/null || die "#$n: Git's read brought no trees"; done
touch -d '6 minutes ago' "$ws/git-refused-at"; before=$(origin rev-parse main); lead 9 "" || die "the third group did not land"
landed "$before" 9; [[ ! -s $fixture/rest.log ]] || die "REST was asked first for longer than five minutes"

# Main has many new files: one query brings them, and the one it cuts short comes through REST.
restart; for n in {1..7}; do put "data/many$n.txt" "many $n"; done; seed add -A; seed commit -qm '[site] many'; publish HEAD:main; many=$(seed rev-parse HEAD); seed reset -q --hard "$moved"
refuse; echo query > "$fixture/say"; echo query > "$ws/base/.github/merger-rest-objects"; lead 1 "2 3" || die "the group did not land with files from one query"
landed "$many" 1 2 3; clean; [[ $(count '^graphql' rest.log) == 1 && $(count '^git/blobs' rest.log) == 1 ]] || die "not one query: $(cat "$fixture/rest.log")"

# REST refuses each object once: it is asked again alone. Then the push is refused for good; the next leader, in the same
# slot, asks for no commit again.
restart; refuse; echo flaky > "$fixture/say"; echo 999 > "$fixture/refuse.git-receive-pack"
rc=0; lead 1 "2 5" 6 || rc=$?; [[ $rc != 0 && $(origin rev-parse main) == "$three" ]] || die "a refused push landed"
[[ $(sort "$fixture/rest.log" | uniq -c | awk '$1 != 2' | wc -l) == 0 ]] || die "not every refused object was asked again once: $(sort "$fixture/rest.log" | uniq -c)"
rm -f "$fixture/refuse.git-receive-pack" "$Q"/req/*; lead 1 "2 5" 6 || die "the group did not land after a refused push"
landed "$three" 1 2 5 6; clean; [[ ! -s $fixture/rest.log ]] || die "asked again for what was here: $(cat "$fixture/rest.log")"

# Answers that are not main: it is not read, and the slot has no part of it that could be taken for main.
restart
for what in wrongtree short long badblob low ""; do
  echo "$what" > "$fixture/say"; : > "$fixture/rest.log"; rc=0
  ( cd "$ws/work_2" && REPO=o/r OMA_THIN_PAUSE=0 python3 -I base/tools/api_objects.py main "$ws/base_2/.git" "$one" "$three" 60 "$ws/base_3/.git" ) 2> "$fixture/gm.err" || rc=$?
  [[ -s $fixture/rest.log ]] || die "$what: REST was not asked"
  [[ -n $what ]] || break
  [[ $rc == 1 ]] || die "$what: exit $rc"
  ! git -C "$ws/base_2" --no-lazy-fetch cat-file -e "$three^{commit}" 2>/dev/null || die "$what: a main that is not whole"
done
(( rc == 0 )) || die "the right answers are not taken"
# Both refuse: today's behaviour. Nothing lands, and the requests wait for another turn.
restart; refuse; echo down > "$fixture/say"; rc=0; lead 1 "2 3" || rc=$?
[[ $rc == 3 && $(origin rev-parse main) == "$three" ]] || die "down: exit $rc, main $(origin rev-parse main)"
grep -q 'writer requeue: [1-9].* reason=live-refs-unavailable' "$ws/merger_out.txt" || die "down: the group was not kept"
clean; [[ -s $fixture/rest.log ]] || die "down: REST was not asked"
# The switch off: Git only, as before.
restart; refuse; echo off > "$ws/base/.github/merger-rest-objects"; rc=0; lead 1 "2 3" || rc=$?
[[ $rc == 3 && ! -s $fixture/rest.log && ! -e $ws/git-refused-at ]] || die "REST was asked with the switch off"
# The switch is one exact line.
echo off > "$ws/base/.github/merger-rest-objects"
switch() { ( cd "$ws/work_2"; export GITHUB_WORKSPACE="$ws"; THIN=1; source "$here/tools/thin_heads.sh"; rest_on && echo "on$rest_query" || echo off ); }
for what in 'on\n:on0' 'on:on0' 'query\n:on1' 'On\n:off' 'ON:off' ' on\n:off' 'on \n:off' 'on\r\n:off' 'on\noff\n:off' 'on\n\n:off' '\non\n:off' 'on # x\n:off' ':off' 'off\n:off'; do
  printf "${what%:*}" > "$ws/base/.github/merger-rest-objects"
  [[ $(switch) == "${what##*:}" ]] || die "the switch '${what%:*}' is read as $(switch)"
done
rm "$ws/base/.github/merger-rest-objects"; [[ $(switch) == off ]] || die "no switch, and yet on"
# Two answers that name different blobs for a file: that request alone stays out.
restart; refuse; echo "otherblob:$(path 2)" > "$fixture/say"; lead 1 "2 3" || die "one head with two different answers stopped the group"
landed "$three" 1 3; clean
restart; refuse; echo "otherblob:$(path 5)" > "$fixture/say"; lead 1 "5 3" || die "two different answers, not in the last commit"
landed "$three" 1 3; clean
# GitHub says to wait longer than there is time for: nothing more is asked, by this leader or by the next one.
restart; refuse; echo wait:600 > "$fixture/say"; rc=0; lead 1 "2 3" || rc=$?
[[ $rc == 3 && $(origin rev-parse main) == "$three" ]] || die "wait: exit $rc"
(( $(count . rest.log) <= 8 )) || die "wait: $(count . rest.log) calls"
[[ $(< "$ws/rest-wait") -gt $(( $(date +%s) + 500 )) ]] || die "the time to wait is not kept"
grep -qE 'rest objects: GitHub says to wait 60[01] s$' "$ws/merger_out.txt" || die "the time to wait is not in the log"
rm -f "$Q"/req/* "$fixture/say"; rc=0; lead 1 "2 3" || rc=$?; [[ $rc == 3 && ! -s $fixture/rest.log ]] || die "asked before the time that GitHub gave"
echo $(( $(date +%s) - 1 )) > "$ws/rest-wait"; rm -f "$Q"/req/*; lead 1 "2 3" || die "the time to wait is over, and nothing lands"
landed "$three" 1 2 3; clean
# A refusal that says that no call is left: nothing more is asked.
restart; refuse; echo spent > "$fixture/say"; rc=0; lead 1 "2 3" || rc=$?
[[ $rc == 3 && $(count . rest.log) -le 2 ]] || die "spent: exit $rc, $(count . rest.log) calls"
# GitHub does not compare the newest main here: the next one is tried.
restart; refuse; echo "nocompare:$two" > "$fixture/say"; lead 1 "2 3" || die "one main that cannot be compared stopped the group"
landed "$three" 1 2 3; clean; [[ $(count "compare/$one" rest.log) == 1 ]] || die "the next main was not tried"
# The leader could not build its group, so its own request is merged alone: Git reads its head, trees and all.
restart; echo 1 > "$fixture/refuse.whole"; printf 'rest_blob() { return 1; }\n' >> "$ws/base_2/tools/thin_heads.sh"
lead 1 "2 3" || die "alone: exit $?: $(tail -n 1 "$fixture/gm.err")"
landed "$three" 1; clean; [[ $(count '^commits/' rest.log) == 3 && $(count '^thin' server.log) == 1 ]] || die "alone: the head was not read by both"
# One head that REST does not give: Git is asked for it, once.
restart; echo 1 > "$fixture/refuse.whole"; echo "nohead:$(seed rev-parse pr2)" > "$fixture/say"; lead 1 "2 3" || die "one unread head stopped the group"
landed "$three" 1 2 3; clean; [[ $(count '^thin' server.log) == 1 ]] || die "not one Git read for the unread head: $(cat "$fixture/server.log")"
# Git does not give it either: it alone stays out.
restart; refuse; echo "nohead:$(seed rev-parse pr2)" > "$fixture/say"; lead 1 "2 3" || die "one unread head stopped the group"
landed "$three" 1 3; clean; [[ $(count '^refused-thin' server.log) == 1 ]] || die "the unread head was not asked of Git once"
[[ $(cat "$Q"/res/*.2.* 2>/dev/null) != OK* ]] || die "the unread head was answered OK"
# Contents that are not the blob's, for a file that is not here: that request alone.
restart; refuse; git -C "$ws/base_2" fetch -q "$fixture/seed" "$three" --depth 1; echo badblob > "$fixture/say"; lead 1 3 6 || die "one wrong file stopped the group"
landed "$three" 1 3; clean
# Main moves while it is read: nothing is lost, whatever lands is on the new main.
restart; refuse; echo move > "$fixture/say"; rc=0; lead 1 "2 3" || rc=$?
origin merge-base --is-ancestor "$moved" main || die "the new main was overwritten"
if (( rc == 0 )); then landed "$moved" 1 2 3; else [[ $rc == 3 && $(origin rev-parse main) == "$moved" ]] || die "main moved: exit $rc"; fi; clean

# Commits as GitHub's API describes them: signed ones, and one that is not what was asked for.
python3 -I - "$here/tools" <<'PY'
import sys; sys.path.insert(0, sys.argv[1])
import api_objects as a
who = {"name": "n", "email": "e", "date": "2026-12-22T10:00:00Z"}
tree, parent = "1" * 40, [{"sha": "2" * 40}]
said = {"tree": {"sha": tree}, "author": who, "committer": who, "message": "m"}
body = f"tree {tree}\nparent {'2' * 40}\nauthor n <e> 1797933600 +0000\ncommitter n <e> 1797933600 +0000"
for end in ("", "\n "):
    raw = f"{body}\ngpgsig -----BEGIN\n \n x\n -----END{end}\n\nm\n".encode()
    signed = {**said, "verification": {"payload": body + "\n\nm\n", "signature": "-----BEGIN\n\nx\n-----END\n"}}
    assert a.commit_bytes(a.oid_of("commit", raw), signed, parent) == raw
raw = (body + "\n\nm\n").encode()
assert a.commit_bytes(a.oid_of("commit", raw), said, parent) == raw
for wrong in ({**said, "message": "other"}, {**said, "tree": {"sha": "3" * 40}}):
    try: a.commit_bytes(a.oid_of("commit", raw), wrong, parent)
    except a.NoAnswer: continue
    raise AssertionError(wrong)
calls = []
api = a.Api("o/r", 30, ask=lambda path, seconds: calls.append(path) or b"HTTP/2.0 200 OK\nx-ratelimit-remaining: 1999\r\n\r\n{}")
assert api.get("x") == {}
try: api.get("y"); raise AssertionError("asked below the floor")
except a.NoAnswer: assert len(calls) == 1
# A short time to wait is waited for, then the object is asked again; the words elsewhere in the headers say nothing.
import subprocess, time
def later(path, seconds):
    calls.append(time.time())
    if len(calls) == 1: raise subprocess.CalledProcessError(1, "gh", b"HTTP/2.0 403 Forbidden\r\nRetry-After: 2\r\nX-Ratelimit-Remaining: 5000\r\n\r\n{}")
    return b"HTTP/2.0 200 OK\nAccess-Control-Expose-Headers: Retry-After\r\n\r\n{}"
calls.clear(); api = a.Api("o/r", 30, ask=later)
assert api.get("x") == {} and len(calls) == 2 and 2 <= calls[1] - calls[0] < 5, calls
PY
echo "test_api_objects: ok (six requests: $rest_n REST calls)"
