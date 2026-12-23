#!/usr/bin/env bash
# The group push does not wait for GitHub to say which commits it has (known_commits, 21 Dec: 15 group pushes hung there
# to their limit in six hours). A local HTTP git server leaves that question (push.negotiate) unanswered, as GitHub
# did, and answers everything else: the group must land at once, with a pack that carries none of the heads' objects.
set -euo pipefail
unset OMA_LOCAL_NEGOTIATE OMA_MERGE_ALONE GITHUB_WORKSPACE OMA_GROUP_PACK_MIN || :
unset GIT_CONFIG_COUNT GIT_CONFIG_PARAMETERS GIT_TRACE2_PERF GIT_TRACE2_PERF_BRIEF http_proxy HTTP_PROXY all_proxy ALL_PROXY || :
export no_proxy=127.0.0.1 NO_PROXY=127.0.0.1
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d); Q=/tmp/oma-merge-spool; server=""; waiter=""
cleanup() { [[ -z $server ]] || kill "$server" 2>/dev/null || :; [[ -z $waiter ]] || kill "$waiter" 2>/dev/null || :; rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
rm -rf "$Q"
die() { echo "test_git_merge_negotiate: $1" >&2; tail -n 40 "$fixture"/*.log >&2 2>/dev/null || :; exit 1; }
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t

cat > "$fixture/server.py" <<'PY'
import gzip, http.server, os, subprocess, sys, time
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
        asked = path.endswith('/git-upload-pack') and b'wait-for-done' in plain
        with open(root + '/server.log', 'a') as log:
            log.write(f"{'negotiation' if asked else path.rsplit('/', 1)[1]} {len(data)}\n")
        if asked:
            time.sleep(600)
        env = dict(os.environ, GIT_PROJECT_ROOT=root, GIT_HTTP_EXPORT_ALL='1', PATH_INFO=path, QUERY_STRING=query,
                   REQUEST_METHOD=self.command, CONTENT_TYPE=self.headers.get('Content-Type', ''),
                   CONTENT_LENGTH=str(len(data)), HTTP_CONTENT_ENCODING=zipped, REMOTE_USER='t',
                   REMOTE_ADDR='127.0.0.1', GIT_PROTOCOL=self.headers.get('Git-Protocol', ''))
        head, _, rest = subprocess.run([backend], input=data, env=env, stdout=subprocess.PIPE).stdout.partition(b'\r\n\r\n')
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

# Main, and six pull requests opened on an older main (50 files changed since), each with 40 KB that no pack can shrink.
git init -q --bare -b main "$fixture/origin.git"
git init -q -b main "$fixture/seed"
mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs"
cp "$here/tools/merger_spacing.sh" "$fixture/seed/tools/"
printf '180\n' > "$fixture/seed/.github/merger-push-gap"
for i in $(seq 400); do echo "theorem f$i : True := trivial -- $RANDOM" > "$fixture/seed/proofs/f$i.lean"; done
seed() { git -C "$fixture/seed" "$@"; }
seed add -A && seed commit -qm old
for n in 11 12 13 14 15 16; do
  seed checkout -q -b "pr$n" main
  head -c 30000 /dev/urandom | base64 > "$fixture/seed/proofs/p$n.lean"
  seed add -A && seed commit -qm "p$n"
  if (( n == 13 )); then   # a commit fsck would refuse (contributors' heads are not ours to choose)
    odd=$(seed cat-file commit HEAD | sed 's/^author .*/author t <t@t> 0 +051800/' | seed hash-object --literally -w -t commit --stdin)
    seed reset -q --hard "$odd"
  fi
  seed push -q "file://$fixture/origin.git" "HEAD:refs/pull/$n/head"
done
seed checkout -q main
for i in $(seq 50); do echo "theorem f$i : True := by trivial -- $RANDOM" > "$fixture/seed/proofs/f$i.lean"; done
seed add -A && seed commit -qm new && seed push -q "file://$fixture/origin.git" main
# As on GitHub: a push is not told about the pull requests' heads.
git -C "$fixture/origin.git" config http.receivepack true
git -C "$fixture/origin.git" config receive.hideRefs refs/pull
python3 -I "$fixture/server.py" "$fixture" 2> "$fixture/python.log" & server=$!
for _ in $(seq 100); do [[ -s $fixture/port ]] && break; sleep 0.1; done
url=http://127.0.0.1:$(cat "$fixture/port")/origin.git

# One group of five, led by #11, from a shallow slot.
work=$fixture/work_1; mkdir -p "$work" "$Q/req" "$Q/res"
git clone -q --depth 1 "$url" "$work/base"
: > "$work/merger_out.txt"; : > "$fixture/server.log"
echo $(( $(date +%s) - 1000 )) > "$fixture/clock"
sleep 600 & waiter=$!
for n in 12 13 14 15; do
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$n" "$(seed rev-parse "pr$n")" "proofs/p$n.lean" new "$waiter" \
    "$(printf 'p%s (#%s)' "$n" "$n" | base64 -w0)" - > "$Q/req/$(date +%s%N).$n.$waiter"
done
old=$(git --git-dir="$fixture/origin.git" rev-parse main); start=$(date +%s)
( cd "$work" && GITHUB_WORKSPACE="$work" OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK="$fixture/clock" MERGER_PUSH_KILL=60 \
    REPO=o/r PR=11 HEAD_SHA=$(seed rev-parse pr11) FPATH=proofs/p11.lean MODE=new TITLE=p11 \
    timeout 150 bash "$here/tools/git_merge.sh" > "$fixture/out" 2> "$fixture/gm.log" ) ||
  die "the group did not land while GitHub left the push's question open"
took=$(( $(date +%s) - start ))
main=$(git --git-dir="$fixture/origin.git" rev-parse main)
[[ $main != "$old" ]] || die "main did not move"
for n in 11 12 13 14 15; do
  [[ $(git --git-dir="$fixture/origin.git" rev-parse "main:proofs/p$n.lean") == "$(seed rev-parse "pr$n:proofs/p$n.lean")" ]] || die "#$n is not on main"
  git --git-dir="$fixture/origin.git" merge-base --is-ancestor "$(seed rev-parse "pr$n")" main || die "#$n's head is not in main's history"
done
grep -q 'group commit: 5 merges in one push .* negotiate=local' "$fixture/gm.log" || die "the group commit line does not say negotiate=local"
! grep -q '^negotiation' "$fixture/server.log" || die "the push asked the server"
sent=$(awk '$1 == "git-receive-pack" && $2 > most {most = $2} END {print most + 0}' "$fixture/server.log")
(( sent > 0 && sent < 20000 )) || die "the push sent $sent bytes: the heads' objects were sent again"
grep -Eq 'group push stages: requests=5 rc=0 .*negotiate-ms=([0-9]+|-) ' "$fixture/gm.log" || die "no push stages"
(( took < 45 )) || die "the group took ${took}s"

# The function alone: what it answers, and when it leaves the push as before.
cd "$work"
eval "$(sed -n '/^known_commits() {/,/^}/p' "$here/tools/git_merge.sh")"
set -o pipefail; G="git -C base"; MAIN=$main; REQS=(1.12.1 .2.16.1.alt); TIP=$main
$G fetch -q --depth 1 origin main refs/pull/12/head refs/pull/16/head
declare -A confirmed=([1.12.1]="$(seed rev-parse pr12)")   # (no request file: the worker may be gone)
named() { timeout 20 $G "${push_known[@]}" fetch --negotiate-only "--negotiation-tip=$TIP" "$url" | sort; }
known_commits || die "known_commits failed"
[[ $(named) == "$(printf '%s\n' "$MAIN" "$(seed rev-parse pr12)" | sort)" ]] || die "it names more or less than main and the live heads"
[[ $($G "${push_known[@]}" remote get-url --push origin) == "$url" ]] || die "the push would not go to the checkout's own URL"
as_before() { push_known=(x); ! known_commits || die "$1"; (( ${#push_known[@]} == 0 )) || die "$1: options left"; }
OMA_LOCAL_NEGOTIATE=0 as_before "switched off"
( $G config remote.origin.pushurl "$url"; as_before "a push URL of its own"; $G config --unset remote.origin.pushurl )
( $G config url.https://other.invalid/.insteadOf http://127.0.0.1; as_before "a redirection of this URL"; $G config --remove-section url.https://other.invalid/ )
( $G config url.http://127.0.0.1/.insteadOf git@other.invalid:; known_commits || die "a redirection of other URLs"; $G config --remove-section url.http://127.0.0.1/ )
( $G remote set-url origin "file://$fixture/origin.git"; as_before "not an HTTP origin"; $G remote set-url origin "$url" )
( confirmed=([1.12.1]=not-a-commit); as_before "a malformed head" )
( confirmed=(); as_before "a head that was not confirmed" )
( MAIN=$(printf '%040d' 1); as_before "a main that is not here" )
# (a head that is not here is in no commit of the group: left out, the others are still named)
confirmed=([1.12.1]="$(printf '%040d' 1)"); known_commits || die "a head that is not here"
[[ $(named) == "$MAIN" ]] || die "it names a head that is not here"
# Sixty heads, all older than the group's own merges: every one is named (git's own way stops after the first answer).
tree=$($G rev-parse "$MAIN^{tree}"); REQS=(); TIP=$MAIN; want=$MAIN
for n in $(seq 60); do
  head=$(GIT_COMMITTER_DATE="@$(( $(date +%s) - 9000 - n * 60 )) +0000" $G commit-tree "$tree" -m "h$n"); want+=$'\n'$head
  REQS+=("$n.1.1"); confirmed[$n.1.1]=$head; TIP=$($G commit-tree "$tree" -p "$TIP" -p "$head" -m "m$n")
done
known_commits || die "known_commits failed (sixty heads)"
[[ $(named) == "$(sort <<< "$want")" ]] || die "$(named | wc -l) of 61 commits named"

# A wrong answer (a head the server never had) is refused by the server and moves nothing.
seed checkout -q -b ghost main; echo ghost > "$fixture/seed/proofs/ghost.lean"; seed add -A; seed commit -qm ghost
ghost=$(seed rev-parse ghost); $G fetch -q --depth 1 "file://$fixture/seed" ghost
confirmed=([3.17.1]="$ghost"); REQS=(3.17.1); known_commits || die "known_commits failed (ghost)"
tip=$($G commit-tree "$($G rev-parse "$ghost^{tree}")" -p "$MAIN" -p "$ghost" -m bad)
rc=0
timeout 60 $G "${push_known[@]}" -c push.negotiate=true push -q origin "$tip:refs/heads/main" 2> "$fixture/ghost.log" || rc=$?
[[ $rc == 1 ]] || die "expected a rejected push, got exit $rc"
# The server must have tried to read this missing parent. A local or HTTP failure can also leave main unchanged.
grep -qF "$ghost" "$fixture/python.log" || die "the server did not report the missing head"
[[ $(git --git-dir="$fixture/origin.git" rev-parse main) == "$main" ]] || die "main moved on a wrong answer"
echo "test_git_merge_negotiate: ok (${took}s, $sent bytes for 5 merges)"
