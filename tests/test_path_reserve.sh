#!/usr/bin/env bash
# tools/path_reserve.sh (the publisher's side of the final reservation of a path; Julian's P1, 19 Dec 13:36Z): the
# switch, the request it sends, its answers (0 reserved, 1 held with who holds it, 2 no usable answer: fail closed),
# the lease's length, and the command form tools/writer_publish.py runs. Against a stub site (a local HTTP server
# answering POST /api/queue as lib/acceptshadow.ts pathReserve does) and the test file form (OMA_PATH_RESERVE_ANSWER).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
srv=""
trap '[[ -z $srv ]] || kill "$srv" 2>/dev/null; rm -rf "$fx"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }
source "$here/tools/path_reserve.sh"
export OMA_PATH_RESERVE_RETRY_SLEEP=0

# --- the switch -----------------------------------------------------------------------------------------------------
for line in "on" "on 4102444800"; do echo "$line" > "$fx/sw"; path_reserve_on "$fx/sw" || fail "switch '$line' read off"; done
for line in "off" "on 1000000000" "on x" "on 4102444800 x" "yes" ""; do
  echo "$line" > "$fx/sw"; ! path_reserve_on "$fx/sw" || fail "switch '$line' read on"
done
! path_reserve_on "$fx/none" || fail "no switch file read on"
git init -q -b main "$fx/r"; mkdir -p "$fx/r/.github"; echo on > "$fx/r/.github/path-reserve"
git -C "$fx/r" add -A && git -C "$fx/r" -c user.name=t -c user.email=t@t commit -qm on
path_reserve_on_commit "$fx/r" main || fail "switch on at a commit read off"
git -C "$fx/r" rm -q .github/path-reserve && git -C "$fx/r" -c user.name=t -c user.email=t@t commit -qm off
! path_reserve_on_commit "$fx/r" main || fail "no switch at a commit read on"
# (the a4ebb677 review, P1 3: unreadable is unknown (2, held), never off (1); a directory stands for a file that cannot
# be read, as the tests may run as root)
mkdir "$fx/swdir"; rc=0; path_reserve_on "$fx/swdir" || rc=$?
[[ $rc == 2 ]] || fail "an unreadable switch read as $rc (want 2: held)"
rc=0; path_reserve_on "$fx/none" || rc=$?; [[ $rc == 1 ]] || fail "no switch file: rc $rc (want 1: off)"
rc=0; path_reserve_on_commit "$fx/r" no-such-commit || rc=$?
[[ $rc == 2 ]] || fail "a commit that cannot be read: rc $rc (want 2: held)"
rc=0; path_reserve_on_commit "$fx/nonrepo" main || rc=$?
[[ $rc == 2 ]] || fail "a repository that cannot be read: rc $rc (want 2: held)"
echo "ok: an unreadable switch (file, commit, repository) is unknown: held, never off"
# (the live-reserve review P1 1) the fallback reader tools/batch_pr.sh and tools/site_batch.sh define when
# tools/path_reserve.sh is missing: " on" (blanks first) read as off; now blanks are trimmed and anything but a clear
# "off" (or no word) is on or unknown: held
for tool in batch_pr site_batch; do
  (
    unset -f path_reserve_on_commit; eval "$(awk '/^if ! \{ \[\[ -r \$ROOT\/tools\/path_reserve.sh \]\]/ {on = 1; next} on && /^fi$/ {exit} on' "$here/tools/$tool.sh")"
    declare -F path_reserve_on_commit > /dev/null || { echo "FAIL: $tool: no fallback reader found" >&2; exit 1; }
    commit_switch() { mkdir -p "$fx/fb/.github"; printf '%b' "$1" > "$fx/fb/.github/path-reserve"
      git -C "$fx/fb" add -A && git -C "$fx/fb" -c user.name=t -c user.email=t@t commit -qm sw --allow-empty; }
    rm -rf "$fx/fb"; git init -q -b main "$fx/fb"
    for c in 'on\n' ' on\n' '\ton 4102444800\n' '  on' 'on x\n' 'yes\n' 'of\n' 'off 123\n' '#on\n'; do
      commit_switch "$c"; rc=0; path_reserve_on_commit "$fx/fb" main || rc=$?
      [[ $rc != 1 ]] || { echo "FAIL: $tool: the switch '$c' read off without tools/path_reserve.sh" >&2; exit 1; }
    done
    for c in 'off\n' '  off\n' '\n' ''; do
      commit_switch "$c"; rc=0; path_reserve_on_commit "$fx/fb" main || rc=$?
      [[ $rc == 1 ]] || { echo "FAIL: $tool: the switch '$c' read $rc (want off)" >&2; exit 1; }
    done
    git -C "$fx/fb" rm -q .github/path-reserve && git -C "$fx/fb" -c user.name=t -c user.email=t@t commit -qm none
    rc=0; path_reserve_on_commit "$fx/fb" main || rc=$?; [[ $rc == 1 ]] || { echo "FAIL: $tool: no switch file read $rc" >&2; exit 1; }
    rc=0; path_reserve_on_commit "$fx/fb" no-such-commit || rc=$?; [[ $rc == 2 ]] || { echo "FAIL: $tool: unreadable read $rc" >&2; exit 1; }
  ) || fail "the fallback switch reader of tools/$tool.sh"
done
echo "ok: the fallback readers trim blanks and hold on doubt"

# --- answers (the test file form) -----------------------------------------------------------------------------------
ans() { printf '%s\n' "$1" > "$fx/ans"; }
export OMA_PATH_RESERVE_ANSWER="$fx/ans" OMA_PATH_RESERVE_LOG="$fx/log"
ans '{"ok": true, "required": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {"proofs/a.lean": {"ok": true}, "proofs/b.lean": {"ok": true}}}'
: > "$fx/log"; rc=0; path_reserve "batch:7" "$fx/lost" proofs/a.lean "proofs/b.lean#12" || rc=$?
[[ $rc == 0 && ! -s $fx/lost ]] || fail "all reserved: rc $rc"
jq -e '.holder == "batch:7" and .ttl == 1800 and .items == [{"path": "proofs/a.lean"}, {"path": "proofs/b.lean", "seq": 12}]' "$fx/log" > /dev/null || fail "request: $(cat "$fx/log")"
ans '{"ok": true, "required": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {"proofs/a.lean": {"ok": false, "by": "receipt 60"}, "proofs/b.lean": {"ok": true}}}'
rc=0; path_reserve "batch:7" "$fx/lost" proofs/a.lean proofs/b.lean || rc=$?
[[ $rc == 1 && $(cat "$fx/lost") == $'proofs/a.lean\treceipt 60' ]] || fail "held: rc $rc, $(cat "$fx/lost")"
# (every switch off on the site: nothing written, every path ok: reserved false, no lease to check)
ans '{"ok": true, "required": false, "reserved": false, "results": {"proofs/a.lean": {"ok": true}}}'
path_reserve "batch:7" "$fx/lost" proofs/a.lean || fail "nothing to reserve against"
# fail closed: a lease ending too soon, a path not answered, nonsense, no answer at all
for a in '{"ok": true, "reserved": true, "until": "2000-01-01T00:00:00.000Z", "results": {"proofs/a.lean": {"ok": true}}}' \
         '{"ok": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {}}' \
         '{"ok": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {"proofs/a.lean": {"ok": "yes"}}}' \
         '{"error": "unauthorized"}' 'not json'; do
  ans "$a"; rc=0; path_reserve "batch:7" "$fx/lost" proofs/a.lean 2> /dev/null || rc=$?
  [[ $rc == 2 ]] || fail "answer '$a': rc $rc (not held)"
done
rc=0; OMA_PATH_RESERVE_ANSWER="$fx/missing" path_reserve "batch:7" "$fx/lost" proofs/a.lean 2> /dev/null || rc=$?
[[ $rc == 2 ]] || fail "no answer: rc $rc"
rc=0; path_reserve "batch:7" "$fx/lost" $(for i in $(seq 201); do echo "proofs/p$i.lean"; done) 2> /dev/null || rc=$?
[[ $rc == 2 ]] || fail "201 paths in one call: rc $rc"
OMA_PATH_RESERVE_TTL=99999 path_reserve "batch:7" "$fx/lost" proofs/a.lean 2> /dev/null || true
jq -s -e '.[-1].ttl == 1800' "$fx/log" > /dev/null || fail "a ttl out of range is not the default"
# the command form (tools/writer_publish.py)
ans '{"ok": true, "required": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {"proofs/a.lean": {"ok": false, "by": "receipt 3"}}}'
rc=0; bash "$here/tools/path_reserve.sh" reserve publisher "$fx/lost" proofs/a.lean || rc=$?
[[ $rc == 1 && $(cut -f2 "$fx/lost") == "receipt 3" ]] || fail "command form: rc $rc"
unset OMA_PATH_RESERVE_ANSWER OMA_PATH_RESERVE_LOG

# --- over HTTP: the token in the body (never in the arguments), retries on 5xx, a 401 is no answer -------------------
cat > "$fx/site.py" <<'PY'
import http.server, json, sys
log, script = sys.argv[1], sys.argv[2]
class H(http.server.BaseHTTPRequestHandler):
    def do_POST(self):
        body = self.rfile.read(int(self.headers['Content-Length'])).decode()
        with open(log, 'a') as f:
            f.write(body + '\n')
        lines = open(script).read().splitlines()
        code, text = (lines.pop(0) if lines else '500 {}').split(' ', 1)
        open(script, 'w').write(''.join(l + '\n' for l in lines))
        self.send_response(int(code)); self.send_header('Content-Type', 'application/json'); self.end_headers()
        self.wfile.write(text.encode())
    def log_message(self, *a):
        pass
s = http.server.HTTPServer(('127.0.0.1', 0), H)
print(s.server_address[1], flush=True)
s.serve_forever()
PY
: > "$fx/http.log"; : > "$fx/script"
python3 -I "$fx/site.py" "$fx/http.log" "$fx/script" > "$fx/port" & srv=$!
for _ in $(seq 50); do [[ -s $fx/port ]] && break; sleep 0.1; done
export OMA_SITE="http://127.0.0.1:$(cat "$fx/port")" SITE_OIDC="tok-123"
printf '%s\n' '503 {}' '200 {"ok": true, "required": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {"proofs/a.lean": {"ok": true}}}' > "$fx/script"
path_reserve "merger:9" "$fx/lost" proofs/a.lean || fail "http: not reserved after a 503"
(( $(grep -c . "$fx/http.log") == 2 )) || fail "http: $(grep -c . "$fx/http.log") requests, not 2"
jq -e '.action == "path_reserve" and .oidc == "tok-123" and .holder == "merger:9" and .items == [{"path": "proofs/a.lean"}]' <(grep . "$fx/http.log" | tail -1) > /dev/null || fail "http body: $(tail -2 "$fx/http.log")"
printf '%s\n' '401 {"error": "unauthorized"}' > "$fx/script"
rc=0; path_reserve "merger:9" "$fx/lost" proofs/a.lean 2> /dev/null || rc=$?
[[ $rc == 2 ]] || fail "http 401: rc $rc"
echo "path reserve: all checks passed"
