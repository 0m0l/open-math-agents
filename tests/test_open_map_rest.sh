#!/usr/bin/env bash
# tools/batch_lib.sh build_open_paths, the second road to the open batches' heads (22 Dec): refused by Git (HTTP 429), in
# the pause after a refusal, or not listed, they are read over REST, the oldest first, and the map is the one that Git
# gives; whatever an answer leaves in doubt stays unread and holds, as before; the calls are bounded, never repeated.
# Against a local bare repository as GitHub, and a stand-in for its REST API that reads the same repository.
# Run: bash tests/test_open_map_rest.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null BATCH_MAP_RETRY_SLEEP=0
export BATCH_MAP_SHARE=0   # (the finished map is not published here: tests/test_open_heads.sh 19)
export GIT_AUTHOR_NAME="Zoé T" GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t TZ=Asia/Kolkata
unset GH_TOKEN BATCH_HEADS_SHARE GIT_NO_LAZY_FETCH BATCH_MAP_THROTTLE_SECONDS SITE_HEADS_READ_SECONDS
unset BATCH_MAP_REST BATCH_MAP_REST_CALLS BATCH_MAP_REST_HOUR BATCH_MAP_REST_FLOOR BATCH_MAP_REST_AT_ONCE BATCH_MAP_REST_SECONDS
REALGIT=$(command -v git)
# git: with $T/refuse, every fetch of pull heads is refused (429); with $T/lsfail, the heads cannot be listed
mkdir -p "$T/bin" "$T/pages"; cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
case " \$* " in *" ls-remote "*"refs/pull/*/head"*) [[ ! -e "$T/lsfail" ]] || { echo "fatal: Operation timed out" >&2; exit 128; } ;;
*" fetch "*"refs/pull/"*) echo x >> "$T/fetches"
  if [[ -s "$T/bad" ]] && grep -qFf "$T/bad" <<< "\$*"; then echo "error: Server does not allow request for unadvertised object" >&2; exit 128; fi
  [[ ! -e "$T/refuse" ]] || { echo "fatal: unable to access 'x': The requested URL returned error: 429" >&2; exit 128; } ;;
esac
exec $REALGIT "\$@"
SH
# gh api -i: every path logged ($T/calls); $T/spoil: python run on the answer ("a", for the path "p"); $T/status: "<code>
# <a pattern of paths>"; $T/left: the allowance left of 1000; $T/slow: seconds each call takes, its start and end in $T/span
cat > "$T/bin/gh" <<SH
#!/usr/bin/env python3
import datetime, email.utils, json, os, re, subprocess, sys, time
T, G = "$T", "$T/origin.git"
SH
cat >> "$T/bin/gh" <<'SH'
old = sys.argv[2] != "-i"   # (_open_heads_updated: gh api <path> --jq <filter>, not one of the calls counted here)
p = sys.argv[2 if old else 3].removeprefix("repos/o/r/")
if not old: open(T + "/calls", "a").write(p + "\n")
def git(*a): return subprocess.run(["/usr/bin/env", "git", "-C", G, *a], capture_output=True, check=True, text=True).stdout
def text(name, other=""): return open(f"{T}/{name}").read().strip() if os.path.exists(f"{T}/{name}") else other
def commit(oid):
    t, ps, an, ae, at, cn, ce, ct = git("show", "-s", "--format=%T%n%P%n%an%n%ae%n%at%n%cn%n%ce%n%ct", oid).split("\n")[:8]
    z = lambda s: datetime.datetime.fromtimestamp(int(s), datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    return {"sha": oid, "parents": [{"sha": x} for x in ps.split()], "commit": {"tree": {"sha": t}, "message": git("cat-file", "commit", oid).split("\n\n", 1)[1].rstrip("\n"),
            "author": {"name": an, "email": ae, "date": z(at)}, "committer": {"name": cn, "email": ce, "date": z(ct)}, "verification": {"verified": False, "payload": None, "signature": None}}}
if os.path.exists(T + "/slow"):
    t0 = time.time(); time.sleep(float(text("slow"))); open(T + "/span", "a").write(f"{t0} {time.time()}\n")
code, a = 200, {}
if m := re.fullmatch(r"git/ref/pull/(\d+)/head", p):
    try: a = {"ref": f"refs/pull/{m[1]}/head", "object": {"type": "commit", "sha": git("rev-parse", "--verify", f"refs/pull/{m[1]}/head").strip()}}
    except subprocess.CalledProcessError: code = 404
elif m := re.fullmatch(r"compare/([0-9a-f]{40})\.\.\.([0-9a-f]{40})\?per_page=100", p):
    mb = git("merge-base", m[1], m[2]).strip()
    fs = []
    for line in git("diff", "--raw", "--no-abbrev", "-M", mb, m[2]).splitlines():
        meta, *names = line.split("\t"); was, new, st = meta.split()[2:5]
        fs.append({"filename": names[-1], "sha": was if st == "D" else new, "status": {"A": "added", "M": "modified", "D": "removed", "R": "renamed", "T": "changed"}[st[0]],
                   **({"previous_filename": names[0]} if st[0] == "R" else {})})
    cs = git("rev-list", "--reverse", f"{mb}..{m[2]}").split()
    a = {"merge_base_commit": {"sha": mb}, "total_commits": len(cs), "commits": [commit(c) for c in cs][:100], "files": fs[:300]}
elif m := re.fullmatch(r"pulls\?state=all&sort=updated&direction=desc&per_page=(\d+)&page=(\d+)", p):
    rows = sorted((l.split() for l in text("updated").splitlines()), reverse=True)
    n, k = int(m[1]), int(m[2]); a = [{"updated_at": u, "number": int(x), "head": {"sha": h}} for u, x, h in rows[(k - 1) * n:k * n]]
else: code = 404
s = text("status").split(" ", 1)
if s[0] and re.search(s[1], p): code, a = int(s[0]), {"message": "no"}
exec(text("spoil"))
if old: sys.exit(code != 200 or subprocess.run(["jq", "-r", sys.argv[4]], input=json.dumps(a), text=True).returncode)
print(f"HTTP/2.0 {code} X\r\nDate: {email.utils.formatdate(usegmt=True)}\r\nX-Ratelimit-Limit: 1000\r\nX-Ratelimit-Remaining: {text('left', '900')}\r\n\r\n{json.dumps(a)}")
if code != 200: print(f"gh: no (HTTP {code})", file=sys.stderr); sys.exit(1)
SH
chmod +x "$T/bin/git" "$T/bin/gh"; export PATH="$T/bin:$PATH"
source "$here/tools/batch_lib.sh"
calls() { [[ ! -f $T/calls ]] || sed -E 's/\?.*//; s/[0-9a-f]{40}\.\.\.//' "$T/calls" | cut -c1-60 | tr '\n' ' '; }
ncalls() { [[ -f $T/calls ]] || { echo 0; return; }; grep -c . "$T/calls"; }
nums() { sort -n "$1" 2>/dev/null | tr '\n' ' '; }
clean() { rm -rf "$T"/{bad,refuse,lsfail,status,spoil,left,updated,calls,fetches}; }
newws() { rm -rf "$T/ws"; $REALGIT clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$T/ws" 2>/dev/null; }
# map <name> <kept> [<needed paths>]: a new clone, then the map
map() { rm -f "$T/calls" "$T/fetches"; newws
  (WS=$T/ws BATCH_MAP_KEEP=$2 build_open_paths "$T/q" "$T/$1" ${3:+"$3"}) 2> "$T/$1.log" || fail "$1: map failed: $(cat "$T/$1.log")"
  [[ ! -e $T/$1.rest ]] || fail "$1: the map's own store left behind"; }

# origin: main (three commits), and the open batches #11 to #19: one file; two commits; a change, a removal and a rename;
# a merge of main; the oldest main; a deep new directory; an empty message; a directory emptied; made on the first main
$REALGIT init -q --bare -b main "$T/origin.git"; $REALGIT init -q -b main "$T/seed"; s=("$REALGIT" -C "$T/seed")
$REALGIT -C "$T/origin.git" config uploadpack.allowFilter true; $REALGIT -C "$T/origin.git" config uploadpack.allowAnySHA1InWant true
w() { mkdir -p "$(dirname "$T/seed/$1")"; seq 1 9 > "$T/seed/$1"; echo "$2" >> "$T/seed/$1"; }
ci() { "${s[@]}" add -A && "${s[@]}" commit -q --allow-empty --allow-empty-message -m "$1"; }
pr() { "${s[@]}" push -q --force "file://$T/origin.git" "HEAD:refs/pull/$1/head"; "${s[@]}" checkout -q --detach main; }
w statements/a.lean a; w statements/b.lean b; w proofs/a.lean pa; w proofs.x o; w data/one d; ci main1; m1=$("${s[@]}" rev-parse HEAD)
w statements/c.lean c; ci main2; w proofs/c.lean pc; ci main3; "${s[@]}" push -q "file://$T/origin.git" main; "${s[@]}" checkout -q --detach main
w statements/n11.lean n; ci "one file"; pr 11
w statements/n12.lean n; ci one; w proofs/n12.lean n; w statements/a.lean changed; ci $'two\n\nlines é'; pr 12
w statements/a.lean other; rm "$T/seed/statements/b.lean"; mkdir -p "$T/seed/reductions"; mv "$T/seed/proofs/a.lean" "$T/seed/reductions/a.lean"; ci three; pr 13
"${s[@]}" checkout -q --detach "$m1"; w proofs/n14.lean n; ci old; "${s[@]}" merge -q -m "merge main" main; w proofs/n14b.lean n; ci more; pr 14
"${s[@]}" checkout -q --detach "$m1"; w statements/n15.lean n; ci "on an old main"; pr 15
w x/y/z/deep.lean n; ci deep; pr 16
w statements/n17.lean n; ci ""; pr 17
rm -r "$T/seed/data"; ci gone; pr 18
"${s[@]}" checkout -q --detach "$m1"; w statements/c.lean "not main's"; ci same; pr 19
for n in $(seq 11 19); do echo "$n u$n 2026-12-0$(( n - 10 ))T00:00:00Z"; done > "$T/q"
head_of() { $REALGIT -C "$T/origin.git" rev-parse "refs/pull/$1/head"; }

# 1. What Git reads: the map to compare with
map git "$T/kgit"
[[ $(cut -f2 "$T/git" | sort -u | wc -l) == 9 && ! -s $T/git.missing && $(ncalls) == 0 ]] || fail "1: read by Git: $(cat "$T/git" "$T/git.log"), calls $(calls)"
same() { cmp -s "$T/git" "$T/$1" && [[ ! -s $T/$1.missing && ! -s $T/$1.moved && ! -s $T/$1.nohead ]] || fail "$1: not the map that Git gives: missing $(nums "$T/$1.missing"): $(diff "$T/git" "$T/$1" | head -5) $(cat "$T/$1.log")"; }

# 2. Refused by Git (429): one call a head, the oldest first, the same map and the same kept file lists; in the pause,
# from the same store: every list kept, nothing asked
touch "$T/refuse"
map r2 "$T/k2"; same r2
[[ $(ncalls) == 9 && $(sed -n 1p "$T/calls") == *"...$(head_of 11)"* && $(sort -u "$T/calls" | wc -l) == 9 ]] || fail "2: calls $(calls)"
for n in $(seq 11 19); do cmp -s "$T/kgit/$(head_of "$n")" "$T/k2/$(head_of "$n")" || fail "2: the list kept for #$n is not Git's"; done
GIT_NO_LAZY_FETCH=1 $REALGIT -C "$T/ws" cat-file -e "$(head_of 11)" 2>/dev/null && fail "2: a commit without its trees left in the checkout"
map r2b "$T/k2"; same r2b; [[ $(ncalls) == 0 ]] || fail "2b: read again: $(calls)"
mkdir -p "$T/k2c"; cp "$T/k2/.throttled" "$T/k2c/"; map r2c "$T/k2c"; same r2c; [[ ! -e $T/fetches ]] || fail "2c: Git asked in the pause"

# 2d. Not refused, one head that no fetch gives (#13): it alone over REST, the map whole
rm "$T/refuse"; echo refs/pull/13/head: > "$T/bad"; map r2d "$T/k2d"; same r2d
[[ $(ncalls) == 1 && ! -e $T/r2d.partial ]] || fail "2d: calls $(calls), partial $(ls "$T/r2d.partial" 2>/dev/null)"; rm "$T/bad"; touch "$T/refuse"

# 3. The limits: four calls a map: the four oldest read, the others unread and holding; the next map goes on from there;
# no more in the hour once BATCH_MAP_REST_HOUR are made
export BATCH_MAP_REST_CALLS=4 BATCH_MAP_REST_HOUR=6
map r3 "$T/k3"; [[ $(ncalls) == 4 && $(nums "$T/r3.missing") == "15 16 17 18 19 " && $(nums "$T/r3.moved") == "15 16 17 18 19 " ]] || fail "3: $(ncalls) calls, missing $(nums "$T/r3.missing"), any file $(nums "$T/r3.moved")"
[[ $(open_unread_firsts "$T/r3" "$T/q") == "15 u15 16" ]] || fail "3: held behind $(open_unread_firsts "$T/r3" "$T/q")"
map r3b "$T/k3"; [[ $(ncalls) == 2 && $(nums "$T/r3b.missing") == "17 18 19 " ]] || fail "3b: $(ncalls) calls, missing $(nums "$T/r3b.missing")"
map r3c "$T/k3"; [[ $(ncalls) == 0 && $(nums "$T/r3c.missing") == "17 18 19 " ]] || fail "3c: over the hour's limit: $(calls)"
unset BATCH_MAP_REST_CALLS BATCH_MAP_REST_HOUR

# 3e. Several calls at once, four at most, the first alone: the same map and the same kept lists; no call past the map's or
# the hour's limit; BATCH_MAP_REST_AT_ONCE=1: one after the other. Calls that take 1 s each, all read within 6 s; one after
# the other, not all
echo 1 > "$T/slow"
most() { awk '{ print $1, 1; print $2, -1 }' "$T/span" | sort -n -k1,1 -k2,2n | awk '{ n += $2; if (n > m) m = n } END { print m + 0 }'; }
second() { awk 'NR == 1 { e = $2 } NR > 1 && $1 < e { bad = 1 } END { exit bad }' <(sort -n "$T/span"); }
export BATCH_MAP_REST_SECONDS=6
rm -f "$T/span"; map r3e "$T/k3e"; same r3e; [[ $(ncalls) == 9 && $(most) -gt 1 && $(most) -le 4 ]] && second || fail "3e: $(ncalls) calls, $(most) at once: $(cat "$T/span")"
for n in $(seq 11 19); do cmp -s "$T/kgit/$(head_of "$n")" "$T/k3e/$(head_of "$n")" || fail "3e: the list kept for #$n is not Git's"; done
rm -f "$T/span"; BATCH_MAP_REST_AT_ONCE=1 map r3f "$T/k3f"; [[ $(most) == 1 && $(ncalls) -lt 9 && -s $T/r3f.missing ]] || fail "3f: one at once: $(most), $(ncalls) calls"
grep -q 'no other REST call this map: out of time' "$T/r3f.log" || fail "3f: not said: $(cat "$T/r3f.log")"
unset BATCH_MAP_REST_SECONDS
BATCH_MAP_REST_CALLS=6 map r3g "$T/k3g"; [[ $(ncalls) == 6 && $(nums "$T/r3g.missing") == "17 18 19 " ]] || fail "3g: $(ncalls) calls, missing $(nums "$T/r3g.missing")"
grep -q "no other REST call this map: the map's calls are spent" "$T/r3g.log" || fail "3g: not said: $(cat "$T/r3g.log")"
BATCH_MAP_REST_HOUR=6 map r3h "$T/k3h"; [[ $(ncalls) == 6 && $(nums "$T/r3h.missing") == "17 18 19 " ]] || fail "3h: $(ncalls) calls, missing $(nums "$T/r3h.missing")"
# (refused from the third head on: those under way with it are the last, none in the pause)
echo "429 ($(head_of 13)|$(head_of 14)|$(head_of 15)|$(head_of 16)|$(head_of 17)|$(head_of 18)|$(head_of 19))" > "$T/status"
map r3i "$T/k3i"; [[ $(ncalls) -ge 3 && $(ncalls) -le 5 && $(nums "$T/r3i.missing") == "13 14 15 16 17 18 19 " && $(nums "$T/r3i.moved") == "13 14 15 16 17 18 19 " ]] || fail "3i: $(ncalls) calls, missing $(nums "$T/r3i.missing")"
map r3j "$T/k3i"; [[ $(ncalls) == 0 ]] || fail "3j: asked again in the pause: $(calls)"
# (an answer in doubt among those at once: that batch alone unread)
rm "$T/status"; echo "if p.endswith(\"$(head_of 14)?per_page=100\"): a[\"files\"].pop()" > "$T/spoil"
map r3k "$T/k3k"; [[ $(ncalls) == 9 && $(nums "$T/r3k.missing") == "14 " && $(nums "$T/r3k.moved") == "14 " ]] || fail "3k: $(ncalls) calls, missing $(nums "$T/r3k.missing")"
rm -f "$T/spoil" "$T/slow"

# 4. REST refuses too (403, 429): one call, none again in the pause; under half of the allowance left: that call only;
# three failures in a row: no fourth
for x in 403 429; do
  echo "$x compare" > "$T/status"; map r4 "$T/k4$x"; [[ $(ncalls) == 1 && $(nums "$T/r4.moved") == "11 12 13 14 15 16 17 18 19 " ]] || fail "4: refused ($x): $(ncalls) calls"
  rm "$T/status"; map r4b "$T/k4$x"; [[ $(ncalls) == 0 ]] || fail "4b: asked again in the pause: $(calls)"
done
echo 499 > "$T/left"; map r4c "$T/k4c"; [[ $(ncalls) == 1 && $(nums "$T/r4c.missing") == "12 13 14 15 16 17 18 19 " ]] || fail "4c: with 499 of 1000 left: $(ncalls) calls"; rm "$T/left"
echo "502 compare" > "$T/status"; map r4d "$T/k4d"; [[ $(ncalls) == 3 && $(nums "$T/r4d.missing" | wc -w) == 9 ]] || fail "4d: $(ncalls) calls after failures"; rm "$T/status"

# 5. An answer in doubt: that batch unread and holding, the others read
try5() { map r5 "$T/k5$1"; [[ $(nums "$T/r5.missing") == "$2" && $(nums "$T/r5.moved") == "$2" ]] || fail "5 ($1): missing $(nums "$T/r5.missing"), want $2: $(cat "$T/r5.log")"; rm -f "$T/spoil"; }
is() { echo "if p.endswith(\"$(head_of "$1")?per_page=100\"): $2" > "$T/spoil"; }
is 12 'a["files"].pop()'; try5 file-missing "12 "
is 11 'a["files"].append({"filename": "statements/z.lean", "sha": "0" * 40, "status": "added"})'; try5 file-added "11 "
is 11 'a["files"][0]["filename"] = "statements/a.lean"'; try5 other-name "11 "
is 13 'a["files"] = [{**f, "status": "added"} for f in a["files"]]'; try5 rename-hidden "13 "
is 12 'a["commits"].pop(0)'; try5 commit-missing "12 "
is 12 'a["commits"].pop(0); a["total_commits"] = 1'; try5 commit-hidden "12 "
is 15 'a["commits"][0]["commit"]["message"] = "x"'; try5 commit-changed "15 "
is 16 'a["files"] = a["files"] * 300'; try5 list-full "16 "
is 14 'a = commit(m[2])'; try5 other-shape "14 "
is 17 'a["commits"][0]["commit"]["tree"]["sha"] = "0" * 40'; try5 tree "17 "

# 6. The heads not listed: the last listing kept here and the pull requests updated since give every head: #12 pushed
# again, #20 new, #21 with no head then, #13 only commented on; the batches of the kept heads are checked again before
# they turn a file away
clean; echo "21 u21 2026-12-11T00:00:00Z" >> "$T/q"; map m6 "$T/k6"; [[ $(nums "$T/m6.nohead") == "21 " ]] || fail "6: no head: $(nums "$T/m6.nohead")"
(WS=$T/ws BATCH_MAP_KEEP=$T/k6 prune_open_map > /dev/null)   # (as saved for the next job)
w statements/pushed.lean n; ci again; pr 12; w statements/n20.lean n; ci new; pr 20; echo "20 u20 2026-12-10T00:00:00Z" >> "$T/q"
map git "$T/kgit"; u=$(date -u +%Y-%m-%dT%H:%M:%SZ)
up6() { printf '%s\n' "$u 12 $(head_of 12)" "$u 20 $(head_of 20)" "$u 13 $(head_of 13)" "2026-12-01T00:00:00Z 99 $(head_of 11)" > "$T/updated"; }
up6; touch "$T/refuse" "$T/lsfail"; rm -f "$T/k6/.throttled"
cp -a "$T/k6" "$T/k6b"; cp -a "$T/k6" "$T/k6c"; cp -a "$T/k6" "$T/k6d"; cp -a "$T/k6" "$T/k6e"
map r6 "$T/k6"; cmp -s "$T/git" "$T/r6" && [[ ! -s $T/r6.missing && $(nums "$T/r6.nohead") == "21 " && $(ncalls) == 3 ]] ||
  fail "6: missing $(nums "$T/r6.missing"), no head $(nums "$T/r6.nohead"), calls $(calls): $(cat "$T/r6.log")"
[[ $(cut -f1 "$T/r6.tagged" | nums /dev/stdin) == "11 14 15 16 17 18 19 " ]] || fail "6: checked again: $(cut -f1 "$T/r6.tagged" | nums /dev/stdin)"
# that listing over an hour old, damaged, or more pull requests updated than the pages read: not used, each head asked
# for by name, the oldest first; #21, for which GitHub gives none, unread
sed -i "1s/ 1 [0-9]*/ 1 $(( $(date +%s) - 3700 ))/" "$T/k6b/.heads"; map r6b "$T/k6b"; [[ $(nums "$T/r6b.missing") == "21 " && $(grep -c git/ref "$T/calls") == 11 && ! -s $T/r6b.tagged ]] || fail "6b: too old: missing $(nums "$T/r6b.missing")"
sed -i '$d' "$T/k6c/.heads"; map r6c "$T/k6c"; [[ $(nums "$T/r6c.missing") == "21 " && $(grep -c git/ref "$T/calls") == 11 && ! -s $T/r6c.tagged ]] || fail "6c: damaged: missing $(nums "$T/r6c.missing")"
BATCH_HEADS_SHARE_PER_PAGE=1 BATCH_HEADS_SHARE_PAGES=2 map r6d "$T/k6d"; [[ $(nums "$T/r6d.missing") == "21 " && $(grep -c git/ref "$T/calls") == 11 && ! -s $T/r6d.tagged ]] || fail "6d: too many: missing $(nums "$T/r6d.missing")"
BATCH_HEADS_SHARE_PER_PAGE=2 map r6e "$T/k6e"; cmp -s "$T/git" "$T/r6e" || fail "6e: by pages of two: missing $(nums "$T/r6e.missing"): $(calls) $(cat "$T/r6e.log")"
# no listing kept: refused by Git, in the pause: each head asked for by name, then its files, half of the calls for each
mkdir -p "$T/k6f"; printf 'oma-throttled 1 %s\n' "$(date +%s)" > "$T/k6f/.throttled"
BATCH_MAP_REST_CALLS=8 map r6f "$T/k6f"; [[ $(ncalls) == 8 && $(nums "$T/r6f.missing") == "15 16 17 18 19 20 21 " ]] || fail "6f: $(calls), missing $(nums "$T/r6f.missing"): $(cat "$T/r6f.log")"

# 6g. The heads shared (BATCH_HEADS_SHARE=1), #12 pushed again and #20 new since, both refused by name: their heads are in
# the list of the pull requests updated, so one call each, for the files
clean; _sob_clock_ok() { :; }; export BATCH_HEADS_SHARE=1 BATCH_LIST_GAP=0; : > "$T/updated"
grep -v '^20 ' "$T/q" > "$T/q.t"; cp "$T/q" "$T/q.all"; mv "$T/q.t" "$T/q"; map m6g "$T/k6g"
[[ -n $($REALGIT -C "$T/origin.git" tag -l 'oma-open-batches/heads/*') ]] || fail "6g: the heads not shared: $(cat "$T/m6g.log")"
w statements/pushed2.lean n; ci again2; pr 12; mv "$T/q.all" "$T/q"; BATCH_HEADS_SHARE=0 map git "$T/kgit"; u=$(date -u +%Y-%m-%dT%H:%M:%SZ); up6; touch "$T/refuse" "$T/lsfail"
map r6g "$T/k6g"; cmp -s "$T/git" "$T/r6g" && [[ ! -s $T/r6g.missing && $(ncalls) == 2 && $(grep -c compare "$T/calls") == 2 ]] ||
  fail "6g: missing $(nums "$T/r6g.missing"), calls $(calls): $(diff "$T/git" "$T/r6g" | head -4) $(cat "$T/r6g.log")"
unset BATCH_HEADS_SHARE

# 7. Off: by the environment, or by a file on main; then as before, no call
clean; touch "$T/refuse"
BATCH_MAP_REST=0 map r7 "$T/k7"; [[ $(ncalls) == 0 && $(nums "$T/r7.missing" | wc -w) == 10 ]] || fail "7: off, $(ncalls) calls"
"${s[@]}" checkout -q main; mkdir -p "$T/seed/.github"; echo off > "$T/seed/.github/batch-map-rest-off"; ci off; "${s[@]}" push -q "file://$T/origin.git" main
map r7b "$T/k7b"; [[ $(ncalls) == 0 && $(nums "$T/r7b.missing" | wc -w) == 10 ]] || fail "7b: off on main, $(ncalls) calls"

(( FAILS == 0 )) || { echo "$FAILS failures"; exit 1; }
echo "open map rest: all checks passed"
