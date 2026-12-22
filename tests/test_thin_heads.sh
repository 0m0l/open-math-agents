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
fixture=$(mktemp -d); Q=/tmp/oma-merge-spool; server=""
cleanup() { [[ -z ${KEEP:-} ]] || cp -a "$fixture"/{gm?.err,ticks?,server.log} "$KEEP" 2>/dev/null || :; [[ -z $server ]] || kill "$server" 2>/dev/null || :; rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
rm -rf "$Q"
die() { echo "test_thin_heads: $1" >&2; tail -n 25 "$fixture"/*.log "$fixture"/*.err >&2 2>/dev/null || :; exit 1; }
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t

cat > "$fixture/server.py" <<'PY'
import gzip, http.server, os, subprocess, sys
root = sys.argv[1]
backend = subprocess.check_output(['git', '--exec-path'], text=True).strip() + '/git-http-backend'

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
        env = dict(os.environ, GIT_PROJECT_ROOT=root, GIT_HTTP_EXPORT_ALL='1', PATH_INFO=path, QUERY_STRING=query,
                   REQUEST_METHOD=self.command, CONTENT_TYPE=self.headers.get('Content-Type', ''),
                   CONTENT_LENGTH=str(len(data)), HTTP_CONTENT_ENCODING=zipped, REMOTE_USER='t',
                   REMOTE_ADDR='127.0.0.1', GIT_PROTOCOL=self.headers.get('Git-Protocol', ''))
        head, _, rest = subprocess.run([backend], input=data, env=env, stdout=subprocess.PIPE).stdout.partition(b'\r\n\r\n')
        kind = path.rsplit('/', 1)[1]
        if kind == 'git-upload-pack':
            kind = ('question' if b'wait-for-done' in plain else 'refs' if b'command=ls-refs' in plain
                    else 'thin' if b'filter blob:none' in plain else 'whole')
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
seed add -A && seed commit -qm old && seed push -q "file://$fixture/origin.git" main
for n in 11 12 13 14 15 16 17 18; do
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
worker() {  # $1 slot, $2 pull request, $3 path, $4 mode, then variables
  local n=$1 pr=$2 path=$3 mode=$4; shift 4
  seed show "pr$pr:$path" > "$ws/work_$n/checked.lean"
  ( cd "$ws/work_$n" && env GITHUB_WORKSPACE="$ws" OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK="$fixture/clock" MERGER_PUSH_KILL=60 \
      OMA_GM_TICKS="$fixture/ticks$n" REPO=o/r PR="$pr" HEAD_SHA="$(seed rev-parse "pr$pr")" FPATH="$path" MODE="$mode" TITLE="p$pr" "$@" \
      timeout 150 bash "$here/tools/git_merge.sh" > "$fixture/out$n" 2> "$fixture/gm$n.err" )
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
thin_refused "fatal: unable to read 1234" && ! thin_heads_on && grep -q 'thin heads: off' "$ws/merger_out.txt" || die "still on after a push that lacked an object"
rm -f "$ws/thin-heads-off"
# A read GitHub refuses, and one that something here stops.
rc=0; thin_fetch 20 refs/pull/999/head > "$fixture/none" 2> "$fixture/none.txt" || rc=$?; [[ $rc == 1 && ! -s $fixture/none ]] || die "a missing ref: rc=$rc"
rc=0; ( mktemp() { return 1; }; thin_fetch 20 refs/pull/18/head > /dev/null 2>&1 ) || rc=$?; [[ $rc == 2 ]] || die "no room here: rc=$rc"
# fetch_head: a refused thin read is asked again; one stopped here takes the ordinary read at once.
eval "$(sed -n '/^fetch_head() {/,/^}/p' "$here/tools/git_merge.sh")"
( THIN=1 pool_allowed=1 PR=18; note_failfast() { :; }; gm_count() { :; }; sleep() { :; }; tries_seen=0
  thin_head() { tries_seen=$(( tries_seen + 1 )); (( tries_seen > 2 )) || { echo 'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429' >&2; return 1; }; }
  G=false; fetch_head 2> /dev/null && (( tries_seen == 3 )) ) || die "a refused read was not asked again"
( THIN=1 pool_allowed=1 PR=18; note_failfast() { :; }; gm_count() { :; }; thin_head() { return 2; }; G=true; fetch_head ) || die "no ordinary read after a failure here"
echo "test_thin_heads: ok (five heads: $thin_n thin reads, $thin_kb KB in all; one head the ordinary way: $ordinary_kb KB; push $sent bytes)"
