#!/usr/bin/env bash
# Thin heads (tools/thin_heads.sh, .github/merger-thin-heads): the merge step reads pull request heads without the
# contents of old files. A local HTTP git server stands for GitHub and counts what it sends. Pull requests opened on an
# old main, whose data files have all changed since, are merged by several workers at once, each in its own slot, and by
# one worker alone: every file and every head lands, no old file is read or sent, and every slot's main stays whole.
set -euo pipefail
unset OMA_LOCAL_NEGOTIATE OMA_MERGE_ALONE GITHUB_WORKSPACE OMA_GROUP_PACK_MIN OMA_INTAKE_BLOB OMA_GM_TICKS || :
unset GIT_CONFIG_COUNT GIT_CONFIG_PARAMETERS GIT_TRACE2_PERF GIT_TRACE2_PERF_BRIEF http_proxy HTTP_PROXY all_proxy ALL_PROXY || :
export no_proxy=127.0.0.1 NO_PROXY=127.0.0.1
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d); Q=/tmp/oma-merge-spool; server=""; waiter=""
cleanup() { [[ -z ${KEEP:-} ]] || cp -a "$fixture"/{gm?.err,ticks?,server.log} "$KEEP" 2>/dev/null || :; [[ -z $server ]] || kill "$server" $waiter 2>/dev/null || :; rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
rm -rf "$Q"
die() { echo "test_thin_heads: $1" >&2; tail -n 25 "$fixture"/*.log "$fixture"/*.err >&2 2>/dev/null || :; exit 1; }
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

seed() { git -C "$fixture/seed" "$@"; }
data() { for i in $(seq 25); do head -c 30000 /dev/urandom | base64 > "$fixture/seed/data/$1/d$i.txt"; done; }   # 1 MB a call
git init -q --bare -b main "$fixture/origin.git"
git init -q -b main "$fixture/seed"
mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs" "$fixture/seed/data/a" "$fixture/seed/data/b"
cp "$here"/tools/{merger_spacing.sh,thin_heads.sh,group_commits.py,prooflen.py} "$fixture/seed/tools/"
printf '180\n' > "$fixture/seed/.github/merger-push-gap"
printf 'on\n' > "$fixture/seed/.github/merger-thin-heads"
printf 'use 56 %s\n' "$(( $(date +%s) + 3600 ))" > "$fixture/seed/.github/merger-group-build"
for i in $(seq 300); do echo "theorem f$i : True := trivial -- $RANDOM" > "$fixture/seed/proofs/f$i.lean"; done
printf 'theorem long : True := by\n  have h : True := trivial\n  have k : True := h\n  exact k\n' > "$fixture/seed/proofs/long.lean"
data a; data b
seed add -A; GIT_COMMITTER_DATE="@$(( $(date +%s) - 9000 )) +0000" seed commit -qm oldest
for n in 41 61; do   # two pull requests on a main older than all the others'
  seed checkout -q -b "pr$n" main; echo "theorem p$n : True := trivial" > "$fixture/seed/proofs/p$n.lean"; seed add -A
  GIT_COMMITTER_DATE="@$(( $(date +%s) - 9000 + n )) +0000" seed commit -qm "p$n" && seed push -q "file://$fixture/origin.git" "HEAD:refs/pull/$n/head"
done
seed checkout -q main; data a; data b
seed add -A && seed commit -qm old && seed push -q "file://$fixture/origin.git" main
for n in 11 12 13 14 15 16 17 18 21 22 23 24 25 26 27 28 29 {42..55} {62..91}; do
  seed checkout -q -b "pr$n" main
  if (( n == 14 )); then echo 'theorem long : True := trivial' > "$fixture/seed/proofs/long.lean"
  else echo "theorem p$n : True := trivial -- $RANDOM" > "$fixture/seed/proofs/p$n.lean"; fi
  seed add -A && seed commit -qm "p$n" && seed push -q "file://$fixture/origin.git" "HEAD:refs/pull/$n/head"
done
# Two mains later: the slots do not all sit on the same one, and the last is newer than any slot's.
seed checkout -q main
data a; seed add -A && seed commit -qm two; seed push -q "file://$fixture/origin.git" main; two=$(seed rev-parse HEAD)
data b; seed add -A && seed commit -qm three; seed push -q "file://$fixture/origin.git" main; three=$(seed rev-parse HEAD)
git -C "$fixture/origin.git" config http.receivepack true
git -C "$fixture/origin.git" config uploadpack.allowFilter true
git -C "$fixture/origin.git" config uploadpack.allowAnySHA1InWant true
git -C "$fixture/origin.git" config receive.hideRefs refs/pull
python3 -I "$fixture/server.py" "$fixture" 2> "$fixture/python.log" & server=$!
for _ in $(seq 100); do [[ -s $fixture/port ]] && break; sleep 0.1; done
url=http://127.0.0.1:$(cat "$fixture/port")/origin.git

# The runner: base, and a slot for each worker (work_N/base is base_N), at main two or three.
ws=$fixture/ws; mkdir -p "$ws" "$Q/req" "$Q/res"
git clone -q --depth 1 "$url" "$ws/base"; : > "$ws/merger_out.txt"
slot() {  # $1 number, $2 its main
  git init -q "$ws/base_$1" && git -C "$ws/base_$1" remote add origin "$url" && git -C "$ws/base_$1" config gc.auto 0 &&
    git -C "$ws/base_$1" fetch -q --depth 1 origin "$2" && git -C "$ws/base_$1" checkout -q --detach FETCH_HEAD &&
    mkdir -p "$ws/work_$1" && ln -s "$ws/base_$1" "$ws/work_$1/base"
}
slot 1 "$two"; slot 2 "$three"; slot 3 "$two"; slot 4 "$three"; slot 5 "$three"; slot 6 "$three"
data a; seed add -A && seed commit -qm four; seed push -q "file://$fixture/origin.git" main; four=$(seed rev-parse HEAD)
worker() ( exec_worker "$@" )
exec_worker() {  # $1 slot, $2 pull request, $3 path, $4 mode, then variables
  local n=$1 pr=$2 path=$3 mode=$4; shift 4
  seed show "pr$pr:$path" > "$ws/work_$n/checked.lean"
  cd "$ws/work_$n" || return 1
  exec env GITHUB_WORKSPACE="$ws" OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK="$fixture/clock" MERGER_PUSH_KILL=60 \
      OMA_GM_TICKS="$fixture/ticks$n" REPO=o/r PR="$pr" HEAD_SHA="$(seed rev-parse "pr$pr")" FPATH="$path" MODE="$mode" TITLE="p$pr" "$@" \
      timeout -k 5 150 bash "$here/tools/git_merge.sh" > "$fixture/out$n" 2> "$fixture/gm$n.err"
}
whole() {  # main in a slot has every object: no old file of a thin head was taken for one of main's
  git -C "$ws/base_$1" cat-file -e "$2^{commit}" 2>/dev/null || return 0
  [[ -z $(GIT_NO_LAZY_FETCH=1 git -C "$ws/base_$1" rev-list --objects --missing=print --no-walk "$2" | grep '^?') ]]
}
landed() {  # $1 the main before, then "pull request:path"
  local old=$1 now x; shift
  now=$(git --git-dir="$fixture/origin.git" rev-parse main)
  [[ $(git --git-dir="$fixture/origin.git" diff --name-only "$old" "$now" | sort) == "$(printf '%s\n' "${@#*:}" | sort)" ]] || die "main changed otherwise"
  for x in "$@"; do
    [[ $(git --git-dir="$fixture/origin.git" rev-parse "main:${x#*:}") == "$(seed rev-parse "pr${x%%:*}:${x#*:}")" ]] || die "#${x%%:*} is not on main"
    git --git-dir="$fixture/origin.git" merge-base --is-ancestor "$(seed rev-parse "pr${x%%:*}")" main || die "#${x%%:*}'s head is not in main's history"
  done
  git --git-dir="$fixture/origin.git" fsck --no-dangling --connectivity-only >/dev/null 2>&1 || die "GitHub's repository is not whole"
}

# Five workers at once, the turn 14 s away (time for the prefetch): two mains among the slots, a replacement, and an
# intake head that its worker does not read (left to the leader, whose slot has only the file).
: > "$fixture/server.log"; : > "$fixture/server.start"
echo $(( $(date +%s) - 166 )) > "$fixture/clock"
blob=$(seed show "pr15:proofs/p15.lean" | git -C "$ws/base_5" hash-object -w --stdin)
pids=()
worker 1 11 proofs/p11.lean new & pids+=($!)
worker 2 12 proofs/p12.lean new & pids+=($!)
worker 3 13 proofs/p13.lean new & pids+=($!)
worker 4 14 proofs/long.lean replace & pids+=($!)
worker 5 15 proofs/p15.lean new OMA_INTAKE_BLOB="$blob" & pids+=($!)
for p in "${pids[@]}"; do wait "$p" || die "a worker failed"; done
landed "$four" 11:proofs/p11.lean 12:proofs/p12.lean 13:proofs/p13.lean 14:proofs/long.lean 15:proofs/p15.lean
cat "$fixture"/gm?.err > "$fixture/gm.log"
grep -q 'group commit: 5 merges in one push .*builder=group.* negotiate=local' "$fixture/gm.log" || die "not one group of five"
! grep -q '^question' "$fixture/server.log" || die "the push asked GitHub"
read -r thin_n thin_kb < <(awk '$1 == "thin" {n++; b += $3} END {print n + 0, int(b / 1024)}' "$fixture/server.log")
(( thin_n >= 4 )) || die "the heads were not read thin"
(( thin_kb < 400 )) || die "the thin reads sent $thin_kb KB"
# (whole reads: main only. Slots 1 and 3 lack at most mains three and four, 1 MB each before base64)
whole_n=$(grep -c '^whole' "$fixture/server.log" || :); whole_kb=$(awk '$1 == "whole" && $3 > m {m = $3} END {print int(m / 1024)}' "$fixture/server.log")
(( whole_n <= 3 )) || die "$whole_n whole reads"
sent=$(awk '$1 == "git-receive-pack" && $2 > most {most = $2} END {print most + 0}' "$fixture/server.log")
(( sent > 0 && sent < 20000 )) || die "the push sent $sent bytes"
# The leader took the read heads from the other slots by linking their packs, and no slot copied its own objects again.
linked=$(cat "$fixture"/ticks? | awk '$1 == "#gmthinlink" {n += $2} END {print n + 0}')
(( linked >= 1 )) || die "no head was linked from a slot"
for n in 1 2 3 4 5; do
  for m in "$two" "$three" "$four"; do whole "$n" "$m" || die "slot $n: main ${m:0:12} has holes"; done
  [[ -z $(git -C "$ws/base_$n" for-each-ref refs/oma/req refs/oma/paced refs/oma/paced-growth) ]] || die "slot $n still names a thin head"
  [[ -z $(find "$ws/base_$n/.git" "$ws/work_$n/" -maxdepth 1 -name 'shallow.lock' -o -maxdepth 1 -name 'gm-thin.*') ]] || die "slot $n: leftovers"
  [[ -z $(find "$ws/base_$n/.git/objects/pack" -name '*.promisor') ]] || die "slot $n: a pack marked promisor"
  new_kb=$(find "$ws/base_$n/.git/objects/pack" -name '*.pack' -newer "$fixture/server.start" -printf '%s\n' | awk '{b += $1} END {print int(b / 1024)}')
  (( n == 1 || n == 3 || new_kb < 200 )) || die "slot $n: $new_kb KB of new packs"
  ! git -C "$ws/base_$n" config --get-regexp 'promisor|partialclone' || die "slot $n became a partial clone"
done
group=$(git --git-dir="$fixture/origin.git" rev-parse main)

# The reads were small because of the switch: the same head read the ordinary way sends the old files.
: > "$fixture/server.log"
git -C "$ws/base_6" fetch -q --no-tags --no-write-fetch-head --depth 1 origin refs/pull/18/head
ordinary_kb=$(awk '$1 == "whole" {b += $3} END {print int(b / 1024)}' "$fixture/server.log")
(( ordinary_kb > 1000 )) || die "the fixture does not show the difference ($ordinary_kb KB)"

# Every head left to the leader (.github/merger-leader-heads; the checked file's blob id came from GitHub): the group's
# heads come in a few reads whatever its size, a refused read and a refused push are asked again, and all five land.
# Without the switch, or with a marker for this head, a review reads its head itself.
printf 'on\n' > "$ws/base/.github/merger-leader-heads"; mkdir -p "$ws/intake"
api() { seed show "pr$2:$3" | git -C "$ws/base_$1" hash-object -w --stdin; }
: > "$fixture/server.log"; rm -f "$fixture"/ticks?
echo 2 > "$fixture/refuse.thin"; echo 1 > "$fixture/refuse.whole"; echo 1 > "$fixture/refuse.git-receive-pack"
echo $(( $(date +%s) - 166 )) > "$fixture/clock"
pids=()
for n in 1 2 3 4 5; do
  worker "$n" "2$n" "proofs/p2$n.lean" new OMA_API_BLOB="$(api "$n" "2$n" "proofs/p2$n.lean")" OMA_THIN_PAUSE=1 MERGER_THROTTLE_PAUSE=1 & pids+=($!)
done
for p in "${pids[@]}"; do wait "$p" || die "a worker failed (heads left to the leader)"; done
landed "$group" 21:proofs/p21.lean 22:proofs/p22.lean 23:proofs/p23.lean 24:proofs/p24.lean 25:proofs/p25.lean
[[ $(cat "$fixture"/ticks? | grep -c '^#gmheadleft 1') == 5 ]] || die "not every head was left to the leader"
! cat "$fixture"/ticks? | grep -q '^gmheadfetch' || die "a review read its own head"
left_n=$(grep -c '^thin' "$fixture/server.log"); (( left_n <= 3 )) || die "$left_n thin reads for one group"
for x in thin:2 whole:1 git-receive-pack:1; do [[ $(grep -c "^refused-${x%:*} " "$fixture/server.log") == "${x#*:}" ]] || die "refused reads: $x"; done
grep -q 'group push: refused by GitHub (429), asked again (try 1)' "$ws/merger_out.txt" || die "the refused push was not sent again"
group=$(git --git-dir="$fixture/origin.git" rev-parse main)
for n in 1 2 3 4 5; do whole "$n" "$group" || die "slot $n: main has holes after the leader's read"; done
# GitHub refuses every head read: the requests wait for the next turn, up to three times, then go back to the queue; none
# goes alone. (22 Dec 16:01Z: after two refusals 28 finished reviews of 33 went back.)
echo 999 > "$fixture/refuse.thin"; echo $(( $(date +%s) - 1000 )) > "$fixture/clock"; pids=()
for n in 1 2; do
  worker "$n" "2$(( n + 5 ))" "proofs/p2$(( n + 5 )).lean" new OMA_API_BLOB="$(api "$n" "2$(( n + 5 ))" "proofs/p2$(( n + 5 )).lean")" OMA_THIN_PAUSE=0 MERGER_KEEP_PAUSE=1 & pids+=($!)
done
for p in "${pids[@]}"; do rc=0; wait "$p" || rc=$?; [[ $rc == 3 ]] || die "heads refused: exit $rc"; done
kept_n=$(grep -c 'writer requeue: [1-9].* reason=live-refs-unavailable' "$ws/merger_out.txt")
(( kept_n >= 3 && kept_n <= 6 )) || die "a group without heads was kept $kept_n times"
[[ $(git --git-dir="$fixture/origin.git" rev-parse main) == "$group" ]] || die "main moved with no head read"
grep -q 'writer requeue: .* reason=live-refs-unavailable' "$ws/merger_out.txt" || die "a group without heads was not kept once"
# One head of a group cannot be read: the others land, told to GitHub as known without asking it (refused here too), and
# the light reads stay on. (22 Dec 13:01Z: they went off for the rest of the run.)
rm -f "$fixture/refuse.thin" "$ws/thin-heads-off" "$fixture"/ticks?; : > "$fixture/server.log"
: > "$ws/intake/28.$(seed rev-parse pr28).off"; echo $(( $(date +%s) - 150 )) > "$fixture/clock"
# The outer timeout runs through env. Keep nested Git timeouts in its process group for cancellation.
(
  timeout() { command timeout --foreground "$@"; }
  export -f timeout
  exec_worker 1 28 proofs/p28.lean new OMA_API_BLOB="$(api 1 28 proofs/p28.lean)" OMA_THIN_PAUSE=0
) & first=$!
# Both workers must join the same turn, due in 30 seconds.
deadline=$(( SECONDS + 30 ))
until grep -q '^gmheadgot' "$fixture/ticks1" 2>/dev/null; do
  if ! kill -0 "$first" 2>/dev/null; then
    rc=0; wait "$first" || rc=$?
    die "#28 exited $rc before gmheadgot"
  fi
  if (( SECONDS >= deadline )); then
    # The supervisor owns this group once exec_worker has finished preparing the checkout.
    kill -KILL -- "-$first" 2>/dev/null || kill "$first" 2>/dev/null || :
    wait "$first" 2>/dev/null || :
    die "#28 did not reach gmheadgot before the turn"
  fi
  sleep 0.2
done
echo 999 | tee "$fixture/refuse.thin" > "$fixture/refuse.question"
worker 2 29 proofs/p29.lean new OMA_API_BLOB="$(api 2 29 proofs/p29.lean)" OMA_THIN_PAUSE=0 & second=$!
rc=0; wait "$first" || rc=$?
peer=0; wait "$second" || peer=$?
[[ $rc == 0 ]] || die "#28 exited $rc with an unreadable peer"
[[ $peer == 1 ]] || die "#29 exited $peer, expected a failed head fetch (1)"
grep -qx 'cannot fetch the head' "$fixture/gm2.err" || die "#29 failed for the wrong reason"
grep -q '^refused-thin ' "$fixture/server.log" || die "no head read was refused"
landed "$group" 28:proofs/p28.lean
[[ ! -e $ws/thin-heads-off ]] || die "one unread head turned the light reads off"
grep -q 'group commit: .* requests=2$' "$fixture"/gm[12].err || die "the two were not one group"
group=$(git --git-dir="$fixture/origin.git" rev-parse main)
# Groups led from slot 2, the other requests waiting in the spool. Git stops asking which commits GitHub has at the first
# answer, for these thirteen after three of the fourteen: the oldest head was then to be sent whole, its old files are not
# here, and the push failed for all (22 Dec 15:31Z, 28 requests).
rm -f "$fixture"/refuse.*; sleep 600 & waiter=$!
request() {  # $1 pull request, its head left to the leader
  local id; id=$(date +%s%N).$1.$waiter; : > "$Q/req/.hd.$id"
  printf '%s\t%s\t%s\tnew\t%s\t%s\t-\n' "$1" "$(seed rev-parse "pr$1")" "proofs/p$1.lean" "$waiter" "$(printf 'p%s' "$1" | base64 -w0)" > "$Q/req/$id"
}
lead() {  # $1 what it is, $2 the leader's pull request, $3 the others, then variables
  local name=$1 pr=$2 others=$3 n; shift 3
  rm -f "$Q"/res/*; : > "$fixture/server.log"; : > "$ws/merger_out.txt"; group=$(git --git-dir="$fixture/origin.git" rev-parse main)
  for n in $others; do request "$n"; done
  echo $(( $(date +%s) - 1000 )) > "$fixture/clock"
  worker 2 "$pr" "proofs/p$pr.lean" new OMA_API_BLOB="$(api 2 "$pr" "proofs/p$pr.lean")" OMA_THIN_PAUSE=0 "$@" || die "$name: the group did not land"
  [[ ! -e $ws/thin-heads-off ]] || die "$name: the light reads went off"
  [[ -n ${kept:-} ]] || ! grep -q 'requeue' "$ws/merger_out.txt" || die "$name: the group was kept for another turn"
}
together() { local n; landed "$group" $(for n in "$@"; do echo "$n:proofs/p$n.lean"; done); }
answer() { [[ $(cat "$Q"/res/*."$1".* 2>/dev/null) == "$2"* ]] || die "#$1 was not answered $2"; }
lead "an old head" 29 "$(echo {41..52})"
together 29 {41..52}
grep -q 'group commit: 13 merges in one push .* negotiate=local' "$fixture/gm2.err" || die "not one group of thirteen"
sent=$(awk '$1 == "git-receive-pack" && $2 > most {most = $2} END {print most + 0}' "$fixture/server.log")
(( sent > 0 && sent < 40000 )) || die "the push of thirteen sent $sent bytes"
# What happens in the spool while the leader works: "live" runs at its live read, "built" after its builder.
tools=$ws/base_2/tools; mv "$tools/group_commits.py" "$tools/real_commits.py"
printf 'import subprocess, sys\nsys.exit(subprocess.call(["bash", "%s/live", *sys.argv[2:]]))\n' "$fixture" > "$tools/verify_writer_head.py"
printf 'import subprocess, sys\ncode = subprocess.call([sys.executable, "-I", "%s/real_commits.py", *sys.argv[1:]])\nsubprocess.call(["bash", "%s/built"])\nsys.exit(code)\n' \
  "$tools" "$fixture" > "$tools/group_commits.py"
hook() { printf '%s\n' "${2:-exit 1}" > "$fixture/$1"; }
# Two workers die and take their requests away: before the live read, that request alone is dropped; after the build, its
# commit can no longer be asked whether it was proved meanwhile, so the group is built again without it.
hook live "rm -f $Q/req/*.62.*; exit 1"; hook built "rm -f $Q/req/*.63.*"
lead "workers that died" 53 "54 55 62 63"
together 53 54 55; answer 62 DEFER
# A request that names another head than the one confirmed live: it goes back alone, and that head does not land.
seed checkout -q -b other pr61~1; echo 'theorem p61 : True := by trivial' > "$fixture/seed/proofs/p61.lean"; seed add -A; seed commit -qm other
other=$(seed rev-parse other); git --git-dir="$fixture/origin.git" fetch -q "$fixture/seed" other:refs/pull/961/head; seed checkout -q main
( cd "$ws/work_2"; G="git -C base"; source "$here/tools/thin_heads.sh"; thin_fetch 20 refs/pull/961/head > /dev/null )
seed show other:proofs/p61.lean | git -C "$ws/base_2" hash-object -w --stdin > /dev/null
hook live "exit 1"; hook built "exit 0"
sed -i "1i import glob, re\nfor row in glob.glob('$Q/req/*.61.*'):\n    text = open(row).read()\n    open(row, 'w').write(re.sub('[0-9a-f]{40}', '$other', text, count=1))" "$tools/group_commits.py"
lead "a head nobody confirmed" 64 "65 66 61"
together 64 65 66; answer 61 DEFER
# A pull request whose ref is gone from GitHub: that request alone goes back, whether the group's live read finds it (the
# advertisement refused, so the refs are fetched) or the read of the heads does. A refused read says nothing of a ref.
git --git-dir="$fixture/origin.git" update-ref -d refs/pull/70/head; echo 1 > "$fixture/refuse.refs"
lead "a missing ref" 67 "68 70 69"
together 67 68 69; answer 70 DEFER
grep -q '^refused-refs' "$fixture/server.log" || die "the advertisement was not refused"
git --git-dir="$fixture/origin.git" update-ref -d refs/pull/74/head; echo 1 > "$fixture/refuse.thin"
hook live "for r in \"\$@\"; do n=\${r//[^0-9]/}; if [[ -n \$n ]]; then echo \"\$(git -C $fixture/seed rev-parse pr\$n) \$r\"; else echo \"\$(git --git-dir=$fixture/origin.git rev-parse main) \$r\"; fi; done"
lead "a ref that goes missing" 71 "72 74 73"
together 71 72 73; answer 74 DEFER
grep -q '^refused-thin' "$fixture/server.log" || die "no read of the heads was refused"
( cd "$ws/work_2"; G="git -C base"; source "$here/tools/thin_heads.sh"
  thin_fetch 20 refs/pull/75/head refs/pull/74/head > "$fixture/got" 2>/dev/null || die "a missing ref stopped the read of another"
  [[ $(sort "$fixture/got") == "$(printf -- '-\trefs/pull/74/head\n%s\trefs/pull/75/head' "$(seed rev-parse pr75)")" ]] || die "the read does not name the missing ref"
  for x in refs thin; do
    echo 1 > "$fixture/refuse.$x"; ! thin_fetch 20 refs/pull/75/head refs/pull/11/head > "$fixture/got" 2>/dev/null || die "a refused read passed"
    [[ ! -s $fixture/got ]] || die "a refused read named a missing ref"
  done )
# The check before the push (stray_heads) decides on every try. On the last one a head nobody confirmed still goes back
# alone, and the others wait for the next group: nothing is pushed.
swap() {  # $1 pull request: its request names another head, read here thin, once the live read has confirmed the group
  seed checkout -q -b "swap$1" pr61~1; echo "theorem p$1 : True := by trivial" > "$fixture/seed/proofs/p$1.lean"; seed add -A; seed commit -qm "swap$1"
  git --git-dir="$fixture/origin.git" fetch -q "$fixture/seed" "swap$1:refs/pull/9$1/head"; seed checkout -q main
  ( cd "$ws/work_2"; G="git -C base"; source "$here/tools/thin_heads.sh"; thin_fetch 20 "refs/pull/9$1/head" > /dev/null )
  seed show "swap$1:proofs/p$1.lean" | git -C "$ws/base_2" hash-object -w --stdin > /dev/null
  sed -i "1i import glob, re\nfor row in glob.glob('$Q/req/*.$1.*'):\n    text = open(row).read()\n    open(row, 'w').write(re.sub('[0-9a-f]{40}', '$(seed rev-parse "swap$1")', text, count=1))" "$tools/group_commits.py"
}
swap 79; mkdir -p "$fixture/last/tools" "$fixture/last/data" "$fixture/bin"; main_tools=$here
cp "$here/tools/proved_ahead.py" "$fixture/last/tools/"; cp "$here/data/twins.json" "$fixture/last/data/"
sed 's/for (( TRY=1; TRY<=10; TRY++ ))/for (( TRY=10; TRY<=10; TRY++ ))/' "$here/tools/git_merge.sh" > "$fixture/last/tools/git_merge.sh"
! cmp -s "$here/tools/git_merge.sh" "$fixture/last/tools/git_merge.sh" || die "the last try is not set up"
here=$fixture/last; kept=1 lead "the last try" 76 "77 79 78"; here=$main_tools
together 76 77 78; answer 79 DEFER
grep -q 'writer requeue: 3/3 .* reason=unchecked-heads' "$ws/merger_out.txt" || die "the last try: the others were not kept"
# A check that fails stops the push as well: the group is built again, and its next answer counts.
printf '#!/usr/bin/env bash\ncase " $* " in *" rev-list --ignore-missing --parents "*)\n  n=$(cat "%s"); if (( n )); then echo $(( n - 1 )) > "%s"; exit 128; fi ;;\nesac\nexec "%s" "$@"\n' \
  "$fixture/cut" "$fixture/cut" "$(command -v git)" > "$fixture/bin/git"; chmod +x "$fixture/bin/git"
swap 83; echo 1 > "$fixture/cut"
lead "a check that failed once" 80 "81 83 82" PATH="$fixture/bin:$PATH"
together 80 81 82; answer 83 DEFER
# One that keeps failing: nothing is pushed, and whole heads are read for a while, which need no such check.
echo 999 > "$fixture/cut"; group=$(git --git-dir="$fixture/origin.git" rev-parse main); echo $(( $(date +%s) - 1000 )) > "$fixture/clock"
rc=0; worker 2 84 proofs/p84.lean new OMA_API_BLOB="$(api 2 84 proofs/p84.lean)" OMA_THIN_PAUSE=0 PATH="$fixture/bin:$PATH" || rc=$?
[[ $rc == 3 && $(git --git-dir="$fixture/origin.git" rev-parse main) == "$group" && -e $ws/thin-heads-off ]] || die "pushed with no check (exit $rc)"
rm -f "$ws/thin-heads-off"
# A missing ref that is the only one left to read (the others' heads are here): that request alone goes back, noted "head".
( cd "$ws/work_2"; G="git -C base"; source "$here/tools/thin_heads.sh"; thin_fetch 20 refs/pull/{85,86,88}/head > /dev/null )
git --git-dir="$fixture/origin.git" update-ref -d refs/pull/87/head
lead "only a missing ref to read" 85 "86 87 88"
together 85 86 88; answer 87 $'DEFER\thead'
# The refs refused to the live read, then the heads too: the missing one goes back at once, the others wait.
hook live "exit 1"; git --git-dir="$fixture/origin.git" update-ref -d refs/pull/90/head; echo 1 > "$fixture/refuse.refs"; echo 999 > "$fixture/refuse.thin"
quiet() {  # $1 the pull request: its worker ends with exit 3
  local rc=0; : > "$ws/merger_out.txt"; echo $(( $(date +%s) - 1000 )) > "$fixture/clock"
  worker 2 "$1" "proofs/p$1.lean" new OMA_API_BLOB="$(api 2 "$1" "proofs/p$1.lean")" OMA_THIN_PAUSE=0 MERGER_KEEP_PAUSE=0 || rc=$?
  [[ $rc == 3 ]] || die "#$1: exit $rc"
}
request 90; quiet 89; answer 90 $'DEFER\thead'
[[ $(grep -m1 -o 'requeue: [0-9/]* kept' "$ws/merger_out.txt") == 'requeue: 1/1 kept' ]] || die "a missing ref was kept with the others"
# No ref left at all: back at once, no other turn.
rm -f "$fixture"/refuse.*; echo 1 > "$fixture/refuse.refs"; git --git-dir="$fixture/origin.git" update-ref -d refs/pull/91/head
quiet 91; ! grep -q requeue "$ws/merger_out.txt" || die "a request without a ref was kept"
( cd "$ws/work_2"; G="git -C base"; source "$here/tools/thin_heads.sh"; gm_count() { :; }
  thin_fetch 20 refs/pull/{70,74,87,90,91}/head > "$fixture/got" 2>/dev/null && (( $(grep -c '^-' "$fixture/got") == 5 )) || die "missing refs only: not all named"
  echo 999 > "$fixture/refuse.thin"; ! OMA_THIN_PAUSE=0 thin_ask 12 thin_fetch refs/pull/{11,74}/head > "$fixture/got" 2>/dev/null || die "a refused read passed"
  [[ $(< "$fixture/got") == $'-\trefs/pull/74/head' ]] || die "a refused read does not name the missing ref"
  PR=74 HEAD_SHA=$(seed rev-parse pr74); ! thin_head 2>/dev/null || die "a review without a ref read its head" )
rm -f "$fixture"/refuse.*
# A ref that GitHub never updated: missing, or still at an earlier commit of its pull request. The head is read by its id
# once the API names it, in the leader's live read right before the push. Everything else goes back, as before: a ref at a
# commit that is not the pull request's (a newer push?), another head or a closed pull request in the API's answer, an id
# that GitHub does not give, no answer from the API. (22 Dec 23:58Z: 65 of 630 queued rows; each of their reviews was made again.)
printf 'on\n' > "$ws/base/.github/merger-api-refs"; asked=$fixture/late.asked
github() { git --git-dir="$fixture/origin.git" fetch -q "$fixture/seed" "$(seed rev-parse "${1%%:*}"):${1#*:}"; }   # a ref as GitHub has it
late() {  # $1 number, $2 what its ref gives: missing, older or other. The head is on GitHub under another name
  seed checkout -q -b "pr$1" main; echo "theorem p$1 : True := trivial -- first" > "$fixture/seed/proofs/p$1.lean"; seed add -A; seed commit -qm "p$1 first"
  echo "theorem p$1 : True := trivial" > "$fixture/seed/proofs/p$1.lean"; seed add -A; seed commit -qm "p$1"; seed checkout -q main
  case $2 in older) github "pr$1~1:refs/pull/$1/head" ;; other) github "pr61:refs/pull/$1/head" ;; esac
  [[ ${3:-} == unread ]] || github "pr$1:refs/forks/$1"
  say "$1" "$(seed rev-parse "pr$1")"
}
say() { printf '%s %s %s %s\n' "$2" "${3:-OPEN}" "${4:-$2}" "$(seed rev-parse "pr$1~1")" > "$fixture/pull.$1"; }   # the API's answer: head, state, the branch's commit
seed fetch -q "file://$fixture/origin.git" main && seed checkout -q main && seed reset -q --hard FETCH_HEAD
late 193 missing; late 194 older; late 195 other; late 196 missing; late 197 missing; late 198 missing unread
say 196 "$(seed rev-parse pr61)"; say 197 "$(seed rev-parse pr197)" CLOSED
for n in 201 203 204 205 206 209 210; do late "$n" missing; done; late 202 older; late 207 older; late 208 missing
for n in 191 211 212 213 214 215 216; do late "$n" missing; github "pr$n:refs/pull/$n/head"; done
cat > "$fixture/verify.py" <<PY
import importlib.util, json, os, re, sys
spec = importlib.util.spec_from_file_location("real", "$here/tools/verify_writer_head.py"); real = importlib.util.module_from_spec(spec); spec.loader.exec_module(real)
def answer(body):
    data = {"nameWithOwner": "o/r", "main": {"name": "main", "target": {"__typename": "Commit", "oid": "0" * 40}}}
    for n in re.findall(r"pullRequest\(number:(\d+)\)", json.loads(body)["query"]):
        try: head, state, branch, older = open(f"$fixture/pull.{n}").read().split()
        except OSError: data[f"p{n}"] = None; continue
        data[f"p{n}"] = {"number": int(n), "state": state, "isDraft": False, "baseRefName": "main", "headRefOid": head, "headRefName": "b",
                         "headRef": {"name": "b", "target": {"__typename": "Commit", "oid": branch}}, "commits": {"nodes": [{"commit": {"oid": o}} for o in (older, head)]}}
    return json.dumps({"data": {"repository": data}})
if sys.argv[1] == "--late-refs" or os.path.exists("$fixture/api.all"):   # (api.all: the ordinary question counts too)
    open("$asked", "a").write(sys.argv[1] + " " + " ".join(sys.argv[2:]) + "\n")
    calls = sum(1 for _ in open("$asked"))
    if os.path.exists(f"$fixture/api.moved.{calls}"):   # this answer names another head
        n, head = open(f"$fixture/api.moved.{calls}").read().split(); open(f"$fixture/pull.{n}", "w").write(f"{head} OPEN {head} {head}")
    if os.path.exists("$fixture/api.down") or os.path.exists(f"$fixture/api.down.{calls}"): sys.exit(1)
if sys.argv[1] == "--late-refs":
    for ref, head in real.late_refs("https://github.com/o/r", "o/r", sys.argv[2:], answer).items(): print(f"{head}\t{ref}")
elif sys.argv[1] == "--api-refs":
    for ref, head in real.api_refs("https://github.com/o/r", "o/r", sys.argv[2:], answer).items(): print(f"{head}\t{ref}")
else: sys.exit(1)
PY
for n in 1 2; do cp "$fixture/verify.py" "$ws/base_$n/tools/verify_writer_head.py"; done
rm -f "$fixture/live"; hook built "exit 0"; : > "$asked"
none_read() { ! git -C "$ws/base_$1" --no-lazy-fetch cat-file -e "$(seed rev-parse "pr$2")^{commit}" 2>/dev/null || die "#$2: its head was read"; }
lead "refs never updated" 191 "193 195 194 196 197 198"
together 191 193 194; for n in 195 196 197 198; do answer "$n" $'DEFER\thead'; done; for n in 195 196 197; do none_read 2 "$n"; done
[[ $(grep -c . "$asked") == 1 ]] || die "the API was asked $(grep -c . "$asked") times for one group"
[[ $(git --git-dir="$fixture/origin.git" log --first-parent --format=%s -3 main | tac | xargs) == "p193 p194 p191"* ]] || die "the order changed"
# No answer from the API, the API budget low, or switched off: as before, nothing is read by its id and nobody is refused.
for how in down budget off; do
  : > "$asked"; case $how in down) : > "$fixture/api.down" ;; budget) : > "$ws/budget_low" ;; off) echo off > "$ws/base/.github/merger-late-refs" ;; esac
  case $how in down) x=211 ;; budget) x=212 ;; off) x=213 ;; esac
  lead "late refs: $how" "$x" 201; together "$x"; answer 201 $'DEFER\thead'; none_read 2 201
  [[ $how == down || ! -s $asked ]] || die "late refs, $how: the API was asked"
  rm -f "$fixture/api.down" "$ws/budget_low" "$ws/base/.github/merger-late-refs"
done
# A review that reads its own head (marked), and one that merges alone: the same, and a merge alone asks again under the
# lock. A head that changed meanwhile, or that the API no longer confirms, does not land.
own() {  # $1 pull request, $2 the exit code wanted, then variables; "$fixture/ticks1" and gm1.err are its own
  local n=$1 want=$2 rc=0; shift 2
  rm -f "$fixture/ticks1" "$Q"/res/*; : > "$asked"; [[ ${own:-} == lead ]] || : > "$ws/intake/$n.$(seed rev-parse "pr$n").off"
  echo $(( $(date +%s) - 1000 )) > "$fixture/clock"; group=$(git --git-dir="$fixture/origin.git" rev-parse main)
  worker 1 "$n" "proofs/p$n.lean" new OMA_API_BLOB="$(api 1 "$n" "proofs/p$n.lean")" OMA_THIN_PAUSE=0 "$@" || rc=$?
  [[ $rc == "$want" ]] || die "#$n: exit $rc, not $want: $(tail -n 3 "$fixture/gm1.err")"
  if (( want )); then [[ $(git --git-dir="$fixture/origin.git" rev-parse main) == "$group" ]] || die "#$n landed"; else landed "$group" "$n:proofs/p$n.lean"; fi
}
own 201 0; grep -q '^#gmlatehead 1' "$fixture/ticks1" || die "a missing ref: the head was not read by its id"
own 202 0; grep -q '^#gmlatehead 1' "$fixture/ticks1" || die "a late ref: the head was not read by its id"
own 203 0 OMA_MERGE_ALONE=1; grep -q 'single push: rc=0' "$fixture/gm1.err" && [[ $(grep -c . "$asked") == 2 ]] || die "a merge alone did not ask again before its push"
: > "$fixture/api.down.2"; own 204 3 OMA_MERGE_ALONE=1; rm -f "$fixture/api.down.2"; grep -q 'could not be confirmed again' "$fixture/gm1.err" || die "a head changed before the push"
# (the leader's own head, read for its group; the group cannot build it and hands it back to be merged alone)
: > "$fixture/api.all"; mkdir -p "$fixture/once"; cat > "$fixture/once/git" <<GIT
#!/usr/bin/env bash
[[ " \$* " != *" commit-tree "* ]] || ! rm "$fixture/once/fail" 2>/dev/null || exit 1
exec "$(command -v git)" "\$@"
GIT
chmod +x "$fixture/once/git"; own=lead
for n in 207 214; do   # (214: its ref is right)
  : > "$fixture/once/fail"; own "$n" 0 PATH="$fixture/once:$PATH"; ! [[ -e $fixture/once/fail ]] || die "#$n: its group built it"
  grep -q 'single push: rc=0' "$fixture/gm1.err" && [[ $(tail -n 1 "$asked") == "--api-refs refs/pull/$n/head" && $(grep -c "^--api-refs refs/pull/$n/head" "$asked") == 2 ]] ||
    die "a group's head merged alone: not asked again before its push"
done
: > "$fixture/once/fail"; : > "$fixture/api.down.4"; own 208 3 PATH="$fixture/once:$PATH"; rm -f "$fixture/api.down.4" "$fixture/api.all"; own=""
grep -q 'could not be confirmed again' "$fixture/gm1.err" || die "a group's head changed before it was merged alone"
# (a head that the slot has from an earlier try: asked again all the same)
have() { git -C "$ws/base_1" fetch -q --no-tags --depth 1 "$fixture/seed" "$(seed rev-parse "pr$1")"; }
: > "$fixture/api.all"; have 209; own 209 0 OMA_MERGE_ALONE=1; [[ $(grep -c api "$asked") == 2 ]] || die "a merge alone did not ask again for a head it had"
# (its ref still gives the checked head. The API names a newer one: not landed. The API does not answer: the ref decides)
have 215; echo "215 $(seed rev-parse pr61)" > "$fixture/api.moved.2"; own 215 3 OMA_MERGE_ALONE=1; rm -f "$fixture/api.moved.2"
grep -q 'could not be confirmed again' "$fixture/gm1.err" && [[ $(grep -c . "$asked") == 2 ]] || die "a newer head in the API's answer, its ref late"
[[ $(git --git-dir="$fixture/origin.git" rev-parse refs/pull/215/head) == "$(seed rev-parse pr215)" ]] || die "#215: its ref is not the checked head"
have 216; : > "$fixture/api.down.2"; own 216 0 OMA_MERGE_ALONE=1; rm -f "$fixture/api.down.2"
have 210; : > "$fixture/api.down.2"; own 210 3 OMA_MERGE_ALONE=1; rm -f "$fixture/api.down.2" "$fixture/api.all"
grep -q 'could not be confirmed again' "$fixture/gm1.err" || die "a head it had changed before the push"
: > "$fixture/api.down"; own 205 1; none_read 1 205; rm -f "$fixture/api.down"
own 198 1; own 206 1 MERGER_LATE_REFS=0; none_read 1 206
say 206 "$(seed rev-parse pr61)"; own 206 1; none_read 1 206
rm -f "$ws/base/.github/merger-api-refs"; hook live "exit 1"
kill "$waiter"; waiter=""; rm -f "$fixture"/refuse.* "$Q"/res/*
group=$(git --git-dir="$fixture/origin.git" rev-parse main)
rm -f "$fixture"/refuse.*; : > "$fixture/server.log"; rm -f "$fixture/ticks1"
: > "$ws/intake/26.$(seed rev-parse pr26).off"; echo $(( $(date +%s) - 1000 )) > "$fixture/clock"
worker 1 26 proofs/p26.lean new OMA_API_BLOB="$(api 1 26 proofs/p26.lean)" || die "the worker failed (marked head)"
landed "$group" 26:proofs/p26.lean
grep -q '^gmheadfetch' "$fixture/ticks1" || die "a marked head was left to the leader"
rm -f "$ws/base/.github/merger-leader-heads" "$fixture/ticks2"; echo $(( $(date +%s) - 1000 )) > "$fixture/clock"
group=$(git --git-dir="$fixture/origin.git" rev-parse main)
worker 2 27 proofs/p27.lean new OMA_API_BLOB="$(api 2 27 proofs/p27.lean)" || die "the worker failed (no switch)"
landed "$group" 27:proofs/p27.lean
grep -q '^gmheadfetch' "$fixture/ticks2" || die "a head was left to the leader without the switch"
group=$(git --git-dir="$fixture/origin.git" rev-parse main)

# One worker alone.
: > "$fixture/server.log"; echo $(( $(date +%s) - 1000 )) > "$fixture/clock"
worker 6 16 proofs/p16.lean new OMA_MERGE_ALONE=1 || die "the merge alone failed"
landed "$group" 16:proofs/p16.lean
grep -q 'single push: rc=0 .*negotiate=local' "$fixture/gm6.err" || die "the merge alone did not name its head"
sent=$(awk '$1 == "git-receive-pack" && $2 > most {most = $2} END {print most + 0}' "$fixture/server.log")
(( sent > 0 && sent < 20000 )) || die "the merge alone sent $sent bytes"
whole 6 "$group" || die "slot 6: main has holes"

# Switched off: the ordinary reads, and the same result.
printf 'off\n' > "$ws/base/.github/merger-thin-heads"
: > "$fixture/server.log"; echo $(( $(date +%s) - 1000 )) > "$fixture/clock"; before=$(git --git-dir="$fixture/origin.git" rev-parse main)
worker 2 17 proofs/p17.lean new || die "the worker failed (switch off)"
landed "$before" 17:proofs/p17.lean
! grep -q '^thin' "$fixture/server.log" || die "a thin read while switched off"

# The switch alone: where a push does not name its heads as known, no head is thin.
cd "$ws/work_1"; G="git -C base"; export GITHUB_WORKSPACE=$ws OMA_WRITER_SPACING=1; source "$here/tools/thin_heads.sh"
! thin_heads_on || die "on while the switch is off"
printf 'on\n' > "$ws/base/.github/merger-thin-heads"; thin_heads_on || die "not on"
! ( OMA_WRITER_SPACING=0; thin_heads_on ) || die "on without writer spacing"
! ( OMA_LOCAL_NEGOTIATE=0; thin_heads_on ) || die "on without known commits"
for f in merger-writer-handoff merger-writer-receipts merger-filtered-groups; do
  : > "$ws/base/.github/$f"; ! thin_heads_on || die "on with $f"; rm -f "$ws/base/.github/$f"
done
$G remote set-url origin "file://$fixture/origin.git"; ! thin_heads_on || die "on with a URL that is not http"; $G remote set-url origin "$url"
! thin_refused "HTTP 429" && thin_heads_on || die "off after a throttled push"
! thin_refused "error: 429 fatal: unable to read 1234" && thin_heads_on || die "off after a throttled push that said more"
thin_refused "fatal: unable to read 1234" && ! thin_heads_on && grep -q 'thin heads: off' "$ws/merger_out.txt" || die "still on after a push that lacked an object"
touch -d '9 minutes ago' "$ws/thin-heads-off"; ! thin_heads_on || die "on again too early"
touch -d '12 minutes ago' "$ws/thin-heads-off"; thin_heads_on || die "off for longer than ten minutes"
rm -f "$ws/thin-heads-off"
# A ref GitHub does not have, and a read that something here stops.
rc=0; thin_fetch 20 refs/pull/999/head > "$fixture/none" 2> "$fixture/none.txt" || rc=$?; [[ $rc == 0 && $(< "$fixture/none") == $'-\trefs/pull/999/head' ]] || die "a missing ref: rc=$rc"
rc=0; ( mktemp() { return 1; }; thin_fetch 20 refs/pull/18/head > /dev/null 2>&1 ) || rc=$?; [[ $rc == 2 ]] || die "no room here: rc=$rc"
# fetch_head: a refused thin read is asked again; one stopped here takes the ordinary read at once.
eval "$(sed -n '/^fetch_head() {/,/^}/p' "$here/tools/git_merge.sh")"
( THIN=1 pool_allowed=1 PR=18; note_failfast() { :; }; gm_count() { :; }; sleep() { :; }; tries_seen=0
  thin_head() { tries_seen=$(( tries_seen + 1 )); (( tries_seen > 2 )) || { echo 'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429' >&2; return 1; }; }
  G=false; fetch_head 2> /dev/null && (( tries_seen == 3 )) ) || die "a refused read was not asked again"
( THIN=1 pool_allowed=1 PR=18; note_failfast() { :; }; gm_count() { :; }; thin_head() { return 2; }; G=true; fetch_head ) || die "no ordinary read after a failure here"
echo "test_thin_heads: ok (five heads: $thin_n thin reads, $thin_kb KB in all; one head the ordinary way: $ordinary_kb KB; push $sent bytes)"
