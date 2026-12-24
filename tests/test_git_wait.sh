#!/usr/bin/env bash
# How the lanes and the workflows wait before they ask GitHub again for a Git read (tools/batch_lib.sh git_told, git_wait,
# land_pause, _git_broke): after a refusal (HTTP 429) 60 s at least, doubled each time, up to half more at random, never
# less than GitHub asks for (its Retry-After, asked of a real git against a local server), and no try that would begin
# past the caller's time; a landing gives up after ten minutes of refusals in a row; a server that fails (5xx) is not asked for
# each half of a chunk at once; the shared list and heads are read in one request; no workflow asks again sooner.
# Nothing is read from the network. Run: bash tests/test_git_wait.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'kill ${srv:-} 2>/dev/null; rm -rf "$T"' EXIT
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null HOME=$T no_proxy=127.0.0.1 NO_PROXY=127.0.0.1
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GH_TOKEN GIT_NO_LAZY_FETCH LAND_REFUSED_SECONDS LAND_REFUSED_SLEEP GIT_HTTP_MAX_RETRIES
source "$here/tools/batch_lib.sh"
range() { # <what> <least> <most> <git_wait's arguments...>: 12 waits, all within, not all the same
  local what=$1 lo=$2 hi=$3 i w seen=""; shift 3
  for (( i = 0; i < 12; i++ )); do
    w=$(git_wait "$@") || { fail "$what: no wait"; return; }
    (( w >= lo && w <= hi )) || { fail "$what: $w s, want $lo to $hi"; return; }
    seen+="$w"$'\n'
  done
  (( lo == hi || $(sort -u <<< "$seen" | grep -c .) > 1 )) || fail "$what: no part at random"
}
# 1. the waits
echo "fatal: unable to access 'https://github.com/o/r/': The requested URL returned error: 429" > "$T/429"
printf 'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429\nfatal: expected flush after ref listing\n' > "$T/rpc429"
echo "fatal: unable to access 'x': The requested URL returned error: 503" > "$T/503"; : > "$T/none"
for f in 429 rpc429; do
  range "1: $f, first" 60 90 1 "$T/$f" 10 0; range "1: $f, second" 120 180 2 "$T/$f" 10 0
  range "1: $f, third" 240 360 3 "$T/$f" 10 0; range "1: $f, ninth" 240 360 9 "$T/$f" 10 0
done
range "1: 503" 10 15 1 "$T/503" 10 0; range "1: 503, second" 20 30 2 "$T/503" 10 0; range "1: cut off" 10 15 1 "$T/none" 10 0
range "1: a shorter longest" 120 180 5 "$T/429" 60 0 120
range "1: no waits asked for" 0 0 3 "$T/429" 0 0
now=$(date +%s)
range "1: enough time" 60 90 1 "$T/429" 10 $(( now + 200 ))
git_wait 1 "$T/429" 10 $(( now + 50 )) > "$T/out" && fail "1: a try past the caller's time"; [[ ! -s $T/out ]] || fail "1: printed"
# 2. what GitHub asks for, as git tells it
python3 -I - "$T/port" > /dev/null 2>&1 <<'PY' &
import http.server, sys
class H(http.server.BaseHTTPRequestHandler):
    def do_GET(s):
        s.send_response(429)
        if "/wait/" in s.path: s.send_header("Retry-After", s.path.split("/")[2])
        s.send_header("Content-Length", "0"); s.end_headers()
    def log_message(*a): pass
h = http.server.HTTPServer(("127.0.0.1", 0), H)
open(sys.argv[1], "w").write(str(h.server_port)); h.serve_forever()
PY
srv=$!; for _ in $(seq 100); do [[ -s $T/port ]] && break; sleep 0.1; done
ask() { git_told "$T/err" git ls-remote "http://127.0.0.1:$(cat "$T/port")/$1/x.git" > /dev/null 2> "$T/shown" && fail "2: $1 answered"; }
ask none; _map_throttled "$T/err" && grep -q 429 "$T/shown" || fail "2: a refusal not seen: $(cat "$T/err" "$T/shown")"; range "2: no Retry-After" 60 90 1 "$T/err" 10 0
ask wait/200; _map_throttled "$T/err" && grep -q 429 "$T/shown" || fail "2: a refusal not seen: $(cat "$T/err" "$T/shown")"
if grep -q 'try again in 200 seconds' "$T/err"; then range "2: Retry-After: 200" 200 229 1 "$T/err" 10 0; else echo "(this git does not tell Retry-After)"; range "2: Retry-After not told" 60 90 1 "$T/err" 10 0; fi
echo "Retry-After: 75" > "$T/h"; echo "error: 429" >> "$T/h"; range "2: a header" 75 104 1 "$T/h" 10 0
ask wait/4000; ! grep -q 'try again in' "$T/err" || ! git_wait 1 "$T/err" 10 0 > /dev/null || fail "2: over 15 minutes waited for"
kill "$srv"; srv=""
git_told "$T/none/x" true || fail "2: git not run when its errors cannot be kept"
# 3. a landing
LAND_REFUSED=0 LAND_WAITED=0
land_pause "$T/503" && [[ $LAND_PAUSE == 5 ]] || fail "3: another failure: $LAND_PAUSE"
land_pause "$T/429" && (( LAND_PAUSE >= 60 && LAND_PAUSE <= 90 )) || fail "3: refused: $LAND_PAUSE"
n=1; while land_pause "$T/429"; do n=$(( n + 1 )); (( LAND_PAUSE >= 120 && LAND_PAUSE <= 180 )) || fail "3: refused again: $LAND_PAUSE"; (( n < 20 )) || break; done
(( n >= 3 && n <= 5 )) || fail "3: $n refusals waited for within 600 s"
# (in a row: once main was read, the next refusal is a first one. The site landing's own fetch, and each fetch of [batch]'s)
lu=$(sed -n '/^lu_fetch() {/,/^}/p' "$here/tools/site_batch.sh"); [[ $lu == *git_told* ]] || fail "3: lu_fetch not found"
( eval "$lu"; main_tips() { MAIN_TIPS=(); }; lu_cap() { echo 5; }; BC=$T/lu; land_until=0; G=(false); LAND_REFUSED=4 LAND_WAITED=500
  ! lu_fetch && [[ $LAND_REFUSED == 4 && $LAND_WAITED == 500 ]] || exit 1
  G=(true); lu_fetch && [[ $LAND_REFUSED == 0 && $LAND_WAITED == 0 ]] || exit 1
  G=(false); land_until=1; LAND_REFUSED=4; timeout() { shift 3; "$@"; }; ! lu_fetch && [[ $LAND_REFUSED == 4 ]] || exit 1
  G=(true); lu_fetch && [[ $LAND_REFUSED == 0 ]] || exit 1
  land_pause "$T/429" && (( LAND_PAUSE >= 60 && LAND_PAUSE <= 90 )) ) || fail "3: a read of main does not set the waits back (site)"
n=$(grep -A1 'fetch -q .*land_pause "$BC.main.err"' "$here/tools/batch_pr.sh" | grep -c '^ *LAND_REFUSED=0 LAND_WAITED=0$')
[[ $n == 3 ]] || fail "3: $n of the 3 fetches of [batch] landings set the waits back"
# 4. the heads: a server that fails is asked again after longer and longer pauses, within the map's budget; every head
# not read is unread (it holds later files; nothing is turned away for it)
git init -q --bare -b main "$T/o.git"; git -C "$T/o.git" config uploadpack.allowFilter true; git -C "$T/o.git" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$T/s"; echo a > "$T/s/README"; git -C "$T/s" add -A; git -C "$T/s" commit -qm base; git -C "$T/s" push -q "$T/o.git" main
git clone -q --filter=blob:none --no-checkout "file://$T/o.git" "$T/ws"
for n in $(seq 101 220); do
  c=$(git -C "$T/s" commit-tree "main^{tree}" -p main -m "p$n"); echo "create refs/heads/p$n $c"; done | git -C "$T/s" update-ref --stdin
git -C "$T/s" push -q "$T/o.git" $(for n in $(seq 101 220); do echo "p$n:refs/pull/$n/head"; done)
for n in $(seq 101 220); do echo "$n u$n 2026-12-01T00:00:00Z"; done > "$T/q"
real=$(command -v git); mkdir -p "$T/bin"
cat > "$T/bin/git" <<EOF
#!/usr/bin/env bash
case " \$* " in *" fetch "*refs/pull/*) echo x >> "$T/asked"; echo "fatal: unable to access 'x': The requested URL returned error: 503" >&2; exit 128 ;; esac
exec "$real" "\$@"
EOF
printf '#!/usr/bin/env bash\necho "$1" >> "%s"\n' "$T/slept" > "$T/bin/sleep"; chmod +x "$T/bin/git" "$T/bin/sleep"
( export PATH="$T/bin:$PATH"; WS=$T/ws BATCH_MAP_REST=0 BATCH_MAP_KEEP=$T/keep build_open_paths "$T/q" "$T/m" ) 2> "$T/log" || fail "4: no map: $(cat "$T/log")"
awk 'NR == 1 && ($1 < 10 || $1 > 15) || NR == 2 && ($1 < 20 || $1 > 30) || NR == 3 && ($1 < 40 || $1 > 60) { bad = 1 } END { exit bad || NR < 3 }' "$T/slept" || fail "4: pauses $(xargs < "$T/slept")"
(( $(wc -l < "$T/asked") <= 7 )) || fail "4: $(wc -l < "$T/asked") fetches of a server that fails"
[[ $(sort -u "$T/m.missing" | wc -l) == 120 && ! -s $T/m && ! -s $T/m.nohead && -e $T/m.partial ]] || fail "4: $(wc -l < "$T/m.missing") unread, want 120"
# 5. the shared list of open batches: one request, its three files with it, in a clone that leaves files out
at=$(( $(date +%s) - 30 )); w=$T/pub; git init -q "$w"
( cd "$w"; echo "at $at count 1" > meta; echo "101 u101 2026-12-01T00:00:00Z" > queue; printf '101\tproofs/a.lean\n' > paths; git add -A; git commit -qm "open batches listed at $at: 1"; git push -q "$T/o.git" "HEAD:refs/tags/oma-open-batches/list/$at" )
WS=$T/ws GIT_TRACE=$T/trace _sob_fetch "$at" "$T/list" 2> "$T/log" || fail "5: the list not read: $(cat "$T/log")"
[[ $(cat "$T/list") == "101 u101 2026-12-01T00:00:00Z" && $(cat "$T/list.paths") == $'101\tproofs/a.lean' ]] || fail "5: the list"
[[ $(grep -c "run_command:.*git-upload-pack" "$T/trace") == 1 ]] || fail "5: $(grep -c "run_command:.*git-upload-pack" "$T/trace") requests, want 1"
grep -q -- '--no-filter origin "+refs/tags/oma-open-batches/heads/' "$here/tools/batch_lib.sh" || fail "5: the shared heads"
# 6. the workflows' own loops and git's own tries
python3 -I - "$here/.github/workflows" <<'PY' || fail "6: a workflow asks again within a minute"
import pathlib, re, sys
bad = []
for p in sorted(pathlib.Path(sys.argv[1]).glob("*.yml")):
    lines = p.read_text(encoding="utf-8").splitlines()
    for n, line in enumerate(lines, 1):
        m = re.search(r"for pause in ([0-9 ]+);", line)
        reads = any(re.search(r"\bgit\b.* (fetch|clone|pull|ls-remote) ", x) for x in lines[n:n + 6])   # (not a start of another run)
        if m and reads and any(int(x) < 60 for x in m[1].split()[:-1]): bad.append(f"{p.name}:{n}: {m[0]}")
        m = re.search(r"GIT_HTTP_RETRY_AFTER: '?([0-9]+)", line)
        if m and int(m[1]) < 60: bad.append(f"{p.name}:{n}: {m[0]}")
print("\n".join(bad)); sys.exit(bool(bad))
PY
! grep -nE '(fetch|ls-remote).*\|\| \{ sleep [0-9] *;' "$here/tools/batch_pr.sh" "$here/tools/site_batch.sh" "$here/tools/batch_lib.sh" || fail "6: a landing asks again within seconds"
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "git waits: all checks passed"
