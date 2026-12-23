#!/usr/bin/env bash
# The batch lanes when GitHub refuses Git's reads (tools/lane_rest.sh, tools/api_commits.py): a batch is taken and
# checked from the REST API's answers, a wrong or cut answer is no answer, and a check reads none of main's proofs.
# LANE_TEST_TOOLS: another tools/ to test (main's: the whole batches of parts 1 and 2 fail there).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); tools=${LANE_TEST_TOOLS:-$here/tools}
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
bad=0; fail() { echo "FAIL: $*" >&2; bad=1; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_CONFIG_NOSYSTEM=1 HOME=$T
export REPO=o/r GH_TOKEN=x OMA_SITE=http://127.0.0.1:9 OMA_RAW_URL=http://127.0.0.1:9 OMA_THIN_PAUSE=0 GH_GET_PAUSE=0 BATCH_LIST_SHARE=0
export BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 BATCH_MAP_RETRY_SLEEP=0 BATCH_MAP_LS_RETRY_SLEEP=0 STUB_LOG=$T/log STUB_ORIGIN=$T/o PR_JSON=$T/pr.json FX=$T
export GITHUB_API_URL=https://api.invalid GITHUB_REPOSITORY=o/r
mkdir -p "$T/bin" "$T/root/tools" "$T/root/.github"; cp "$here/.github/read_tree.sh" "$T/root/.github/"; cp "$tools"/*.sh "$tools"/*.py "$T/root/tools/"
cp "$here/tests/lane_api_stub.py" "$T/bin/rest"; chmod +x "$T/bin/rest"
cat > "$T/bin/gh" <<'STUB'
#!/usr/bin/env bash
case " $* " in
  *" -X POST "*"/comments "*) for (( i = 1; i <= $#; i++ )); do [[ ${!i} != --input ]] || { j=$(( i + 1 )); cp "${!j}" "$FX/comment.json"; }; done; echo '{}'; exit 0 ;;
  *" -X PATCH "*) echo closed >> "$FX/closed"; echo '{}'; exit 0 ;;
  *"/comments"*) echo '[]'; exit 0 ;;
  *"search/issues"*) echo 7; exit 0 ;;
  *"repos/o/r/pulls/7 "*) cat "$PR_JSON"; exit 0 ;;
esac
exec "$FX/bin/rest" "$@"
STUB
cat > "$T/bin/curl" <<'STUB'
#!/usr/bin/env bash
cat > /dev/null; url=${!#}   # (the token)
exec "$FX/bin/rest" "repos/${url##*/repos/}"
STUB
chmod +x "$T/bin/curl"
# the checker: what the commit adds, unless it says sorry or its statement is not in the checked work tree
cat > "$T/check.sh" <<'STUB'
#!/usr/bin/env bash
export GIT_NO_LAZY_FETCH=1
f=$(git -C "$WS" diff --name-only "$4^" "$4") && text=$(git -C "$WS" show "$4:$f") || { echo '{"verdict":"fault","reason":"file not here"}'; exit 0; }
if [[ $f == proofs/* && ! -s $WS/statements/${f#proofs/} ]]; then echo '{"verdict":"rejected","reason":"no statement"}'
elif [[ $text == *sorry* ]]; then echo '{"verdict":"rejected","reason":"uses sorry"}'
else echo '{"verdict":"accepted","reason":""}'; fi
# (the last file: Git answers again from here on, for the landing)
[[ $f != proofs/p2.lean ]] || git -C "$WS" config remote.origin.url "file://$FX/o"
STUB
chmod +x "$T/bin/gh" "$T/check.sh"; export PATH="$T/bin:$PATH" CHECK="$T/check.sh"
echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}' > "$T/order.json"; echo '{"earliest": {}}' > "$T/receipts.json"
export BATCH_ORDER_FILE="$T/order.json" BATCH_RECEIPTS_FILE="$T/receipts.json"

O() { git --git-dir="$T/o" "$@"; }
say() { mkdir -p "$(dirname "$T/seed/$1")"; echo "$2" > "$T/seed/$1"; }
commit() { git -C "$T/seed" add -A; git -C "$T/seed" commit -qm "$1"; }
publish() { git -C "$T/seed" push -qf "$T/o" "HEAD:$1"; }
setup() {  # main: base, two, a merge of #9, five; the lane's clone has base. #7: two commits from base
  rm -rf -- "$T/o" "$T/seed" "$T/ws" "$T/bc" "$T/bc.last-push" "$T/closed" "$T/comment.json"; : > "$T/log"; unset STUB_LIE STUB_FILES STUB_COMMITS STUB_NO_PATCH
  git init -q --bare -b main "$T/o"; O config uploadpack.allowFilter true; O config uploadpack.allowAnySHA1InWant true
  git init -q -b main "$T/seed"
  for i in $(seq 40); do say "proofs/p$i.lean" "proof $i"; say "statements/p$i.lean" "statement $i"; done
  say tools/credit.sh 'echo "{\"ok\":true}"'; say data/catalog.json '{}'; say README.md hi; say reductions/r.lean r; commit base; publish main
  git clone -q --filter=blob:none --no-checkout "file://$T/o" "$T/ws"
  git -C "$T/ws" sparse-checkout set tools data reductions statements .github; git -C "$T/ws" checkout -q main
  git -C "$T/ws" update-ref refs/batch/main main; base=$(O rev-parse main)
  say proofs/two.lean two; say statements/two.lean "statement two"; commit two
  git -C "$T/seed" checkout -qb nine "$base"; say proofs/nine.lean nine; commit "a file"
  git -C "$T/seed" checkout -q main; git -C "$T/seed" merge -q --no-ff -m "merge nine" nine; mb=$(git -C "$T/seed" rev-parse HEAD)
  git -C "$T/seed" checkout -qb batch "$base"; say proofs/new.lean "proof of new"; say statements/new.lean "statement of new"; commit "[batch] one"
  say proofs/p1.lean short; say proofs/p2.lean sorry; say notes.md notes; commit "[batch] two"; publish refs/pull/7/head; head=$(git -C "$T/seed" rev-parse HEAD)
  git -C "$T/seed" checkout -q main; say statements/five.lean five; git -C "$T/seed" rm -q proofs/p3.lean; commit five; publish main; now=$(O rev-parse main)
  jq -n --arg h "$head" '{number: 7, state: "open", title: "[batch] files", user: {login: "Alice"}, base: {ref: "main"}, head: {sha: $h},
    html_url: "https://github.com/o/r/pull/7", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$PR_JSON"
}
refuse() {  # Git's reads of GitHub fail; its pushes go through
  git -C "$T/ws" config remote.origin.pushurl "file://$T/o"; git -C "$T/ws" config remote.origin.url "file://$T/refused"
}
batch() { rc=0; WS="$T/ws" BC="$T/bc" LANES=2 bash "$T/root/tools/batch_pr.sh" 7 > "$T/out" 2> "$T/err" || rc=$?; }
blobs() { git -C "$T/ws" cat-file --batch-all-objects --batch-check='%(objecttype)' | grep -c blob; }
landed() { O diff --name-only "$now" main | sort | xargs; }

# 1. Every Git read refused until the checks are made: the batch is taken, checked and landed, as it is when Git answers.
setup; batch; [[ $rc == 0 && $(landed) == "proofs/new.lean proofs/p1.lean statements/new.lean" ]] || fail "1: Git answers: rc $rc, $(landed), $(tail -3 "$T/err")"
said=$(jq -r .body "$T/comment.json" | grep '^|' | sed 's/held until.*/held/')
setup; refuse; batch
[[ $rc == 0 && $(landed) == "proofs/new.lean proofs/p1.lean statements/new.lean" ]] || fail "1: Git refused: rc $rc, landed '$(landed)', $(tail -3 "$T/err")"
[[ $(jq -r .body "$T/comment.json" 2>/dev/null | grep '^|' | sed 's/held until.*/held/') == "$said" ]] || fail "1: another report over REST"
[[ $(O rev-parse main^1) == "$now" && $(O rev-parse main^2) == "$head" ]] || fail "1: the landed commit's parents"
O fsck --connectivity-only > /dev/null 2>&1 || fail "1: main is not whole after the push"

# 2. A check reads none of main's proofs, with Git answering: the clone gets the batch's files and the work tree's, no more.
setup; before=$(blobs); batch
(( $(blobs) - before <= 14 )) || fail "2: $(( $(blobs) - before )) files read for a batch of 5"
# Refused in the middle of a batch: the work tree still moves to main as it is, with its new statement.
setup; batch=1; refuse; batch; [[ -s $T/ws/statements/five.lean && $(cat "$T/ws/statements/two.lean") == "statement two" ]] || fail "2: the work tree has not main's new files"

[[ -r $tools/lane_rest.sh ]] || { echo "no tools/lane_rest.sh: parts 1 and 2 only" >&2; exit 1; }
WS=$T/ws ROOT=$T/root BC=$T/bc; export WS
source "$T/root/tools/batch_lib.sh"; source "$T/root/tools/lane_rest.sh"; set +e +u
ref() { GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "$1" 2>/dev/null; }
take() { rc=0; lane_take "${1:-7}" "${2:-$head}" > "$T/out" 2> "$T/err" || rc=$?; }
files() { GIT_NO_LAZY_FETCH=1 git -C "$WS" ls-tree -r "$1" 2>&1; }
got() { [[ $rc == 0 && $LANE_MAIN == "$now" && $(files "$LANE_START") == "$(O ls-tree -r "$now")" && $(ref refs/batch/head) == "${1:-$head}" ]]; }
nothing() {  # <case>: nothing taken, no ref moved, no object written
  [[ $rc != 0 && -z $LANE_START && $(ref refs/batch/main) == "$base" && -z $(ref refs/batch/head) ]] || fail "$1: taken all the same (rc $rc)"
  ! git --no-lazy-fetch -C "$WS" cat-file -e "$head" 2>/dev/null || fail "$1: objects left"
}
closed() {  # <case>: every commit here is whole, folders and history: nothing for a later read to stumble on
  local c n; n=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file --batch-all-objects --batch-check='%(objecttype) %(objectname)' | awk '$1 == "commit" { print $2 }')
  for c in $n; do GIT_NO_LAZY_FETCH=1 git -C "$WS" ls-tree -r "$c" > /dev/null 2>&1 && GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-list "$c" > /dev/null 2>&1 || fail "$1: the commit $c is not whole"; done
}

# 3. What is taken is exactly what Git gives: main's files, the head's commits, folders, files. The main that Git gave stays.
setup; refuse; take; got || fail "3: not taken: $(cat "$T/err")"; closed 3
[[ $(ref refs/batch/main) == "$base" && $(ref "$LANE_START^") == "$base" && -z $(ref "$now^{commit}") ]] || fail "3: main's own commit is here, or the main here moved"
for c in "$head" "$head^"; do [[ $(files "$c") == "$(O ls-tree -r "$c")" ]] || fail "3: folders of $c"; done
[[ $(GIT_NO_LAZY_FETCH=1 git -C "$WS" log --format=%H%P "$head") == "$(O log --format=%H%P "$head")" ]] || fail "3: history"
[[ $(GIT_NO_LAZY_FETCH=1 git -C "$WS" merge-base "$LANE_START" "$head") == "$(O merge-base "$now" "$head")" ]] || fail "3: merge-base"
for p in proofs/new.lean proofs/p1.lean notes.md; do [[ $(GIT_NO_LAZY_FETCH=1 git -C "$WS" show "$head:$p") == "$(O show "$head:$p")" ]] || fail "3: $p"; done
(( $(wc -l < "$T/log") <= 8 )) || fail "3: $(wc -l < "$T/log") calls for one batch"
# again, with main unmoved and the head here: no new commit of main's, the same files
take; got || fail "3: again: $(cat "$T/err")"; closed "3: again"
# main moved: the way from the last read, not from the main that Git gave (its files made from the wrong start would be refused)
say statements/more.lean more; commit more; publish main; now=$(O rev-parse main); : > "$T/log"; take; got || fail "3: from the last read: $(cat "$T/err")"; closed "3: from the last read"
grep -q "compare/$(O rev-parse "$now^")[.]" "$T/log" && ! grep -q "compare/$base[.]" "$T/log" && [[ $(ref "$LANE_START^") == "$base" ]] || fail "3: all the way again: $(cat "$T/log")"
# main here is main now: that commit itself
setup; git -C "$WS" fetch -q origin main:refs/batch/main; refuse; take; got && [[ $LANE_START == "$now" ]] || fail "3: main here already: $LANE_START, $(cat "$T/err")"

# 4. A wrong, cut or refused answer: nothing is taken, and nothing is said of the batch.
for lie in files history head tree blob refuse low; do setup; refuse; export STUB_LIE=$lie; [[ $lie != low ]] || export LANE_API_FLOOR=3000; take; nothing "4: $lie"; done
# a merge in the pull request, and the commit it brought left out: not taken with a hole in its history; whole, taken
for lie in side ""; do
  setup; git -C "$T/seed" checkout -qb side "$base"; say proofs/side.lean side; commit side; git -C "$T/seed" checkout -q batch; git -C "$T/seed" merge -q --no-ff -m "merge side" side
  publish refs/pull/7/head; head=$(git -C "$T/seed" rev-parse HEAD); git -C "$T/seed" checkout -q main; refuse; export STUB_LIE=$lie; take
  if [[ -n $lie ]]; then nothing "4: side"; else got || fail "4: a merge in the pull request: $(cat "$T/err")"; closed "4: a merge"; fi; unset STUB_LIE
done
unset STUB_LIE
setup; refuse; export STUB_LIE=tree; batch; unset STUB_LIE
[[ $rc == 1 && ! -e $T/closed && ! -e $T/comment.json && $(O rev-parse main) == "$now" ]] || fail "4: a batch not read was reported, closed or landed (rc $rc)"
# the head moved: not this batch any more
setup; refuse; O update-ref refs/pull/7/head "$mb"; take; nothing "4: head moved"
# a late answer for main: the main here stands, never an older one
setup; git -C "$WS" fetch -q origin main:refs/batch/main; refuse; export STUB_LIE=late; take
got && [[ $(ref refs/batch/main) == "$now" ]] || fail "4: main went back"
# a batch from a main newer than the one here: its files cannot be told from main's own, so not taken; also when Git read its head
new() { git -C "$T/seed" checkout -qb eight "$now~1"; say statements/eight.lean "statement 8"; commit "[batch] eight"; publish refs/pull/8/head; h8=$(git -C "$T/seed" rev-parse HEAD); git -C "$T/seed" checkout -q main; }
setup; new; refuse; take 8 "$h8"; [[ $rc != 0 && -z $(ref refs/batch/head) && -z $(ref "$h8^{commit}") ]] || fail "4: a newer main: taken (rc $rc)"
setup; new; git -C "$WS" fetch -q origin refs/pull/8/head; refuse; take 8 "$h8"; [[ $rc != 0 && -z $(ref refs/batch/head) ]] || fail "4: a newer main, the head here: taken (rc $rc)"

# 5. Long ways: commits over several pages, more files than one comparison lists, a list with no patches.
setup; refuse; export STUB_COMMITS=1; take; got || fail "5: pages: $(cat "$T/err")"
setup; refuse; sed -i 's/^PAGES = 10 .*/PAGES = 10/; s/BAD, FILES, OID/BAD, OID/; s/^NOTES = /FILES = 4\nNOTES = /' "$T/root/tools/api_commits.py"; export STUB_FILES=4 STUB_NO_PATCH=1
take; got || fail "5: steps: $(cat "$T/err")"; closed "5: steps"
cp "$tools/api_commits.py" "$T/root/tools/"

# A new script that can be run, and a link: the list of changed files does not say so.
setup; say tools/x/run.sh "echo x"; chmod +x "$T/seed/tools/x/run.sh" "$T/seed/tools/credit.sh"; ln -s run.sh "$T/seed/tools/x/link"; commit script; publish main; now=$(O rev-parse main); refuse; take
got || fail "5: a script's mode: $(cat "$T/err")"

# 6. After a REST read every other read in this clone finds what it finds without it. GitHub's Git with an index of what
# each commit leads to (a bitmap): it leaves out all that a commit said to be here leads to. #8 is from a main in between.
eight() {
  setup; O config repack.writeBitmaps true; git -C "$T/seed" checkout -qb eight "$now~2"; say statements/eight.lean "statement 8"; commit "[batch] eight"
  publish refs/pull/8/head; h8=$(git -C "$T/seed" rev-parse HEAD); git -C "$T/seed" checkout -q main; refuse; take; got || fail "6: not taken"
  O repack -adbq; [[ -n $(find "$T/o/objects/pack" -name '*.bitmap') ]] || fail "6: no bitmap: the case is not tested"
  git -C "$WS" config remote.origin.url "file://$T/o"
}
for how in "" "--negotiation-tip=refs/batch/main --negotiation-tip=HEAD"; do  # the open batches' map: heads by name
  eight; git -C "$WS" fetch -q --no-tags $how origin +refs/pull/8/head:refs/batch/open/8 && [[ $(files "$h8") == "$(O ls-tree -r "$h8")" ]] || fail "6: #8 in the map ($how)"; closed "6: map"
done
eight; take 8 "$h8"; got "$h8" && [[ $LANE_START == "$now" && $(ref refs/batch/main) == "$now" ]] || fail "6: #8 with Git: $(cat "$T/err")"; closed "6: Git"
# the credit reads main's history since: with no read at all once Git has read main
[[ $(GIT_NO_LAZY_FETCH=1 git -C "$WS" log --no-renames --first-parent --name-only --format=%H "$now" 2>&1) == "$(O log --no-renames --first-parent --name-only --format=%H "$now")" ]] || fail "6: main's history"
# Git answers for main and the head, then neither gives anything more: not "changes no file", no report, still open.
once() {  # the reads after that one are refused
  mkdir -p "$WS/.git/hooks"; printf '#!/bin/sh\n[ "$1" = committed ] && grep -q refs/batch/head && git -C "%s" config remote.origin.url "file://%s/refused"\nexit 0\n' "$WS" "$T" > "$WS/.git/hooks/reference-transaction"
  chmod +x "$WS/.git/hooks/reference-transaction"; git -C "$WS" config remote.origin.pushurl "file://$T/o"; export STUB_LIE=refuse
}
later() { [[ $rc != 0 && $rc != 3 && ! -e $T/closed && ! -e $T/comment.json && $(O rev-parse main) == "$now" ]] && grep -q "$2" "$T/err" || fail "6: $1: rc $rc, $(tail -n 2 "$T/err")"; }
setup; once; batch; later "the files" "cannot read the pull request's files"; unset STUB_LIE
# (a head whose folders cannot be read: the list of files is not empty, it is unknown)
setup; printf '#!/usr/bin/env bash\n[[ " $* " != *" diff --name-status "* ]] || exit 128\nexec %q "$@"\n' "$(command -v git)" > "$T/bin/git"; chmod +x "$T/bin/git"; batch; rm -f -- "$T/bin/git"; later "the list of files" "cannot read which files"
# a credit-only run asks Git alone, whatever was refused
setup; refuse; : > "$T/log"; CREDIT_ONLY=1 batch; [[ $rc != 0 ]] && ! grep -q compare "$T/log" || fail "6: a credit-only run over REST (rc $rc)"

# (the reader's other two questions, for any clone)
setup; refuse; lane_notes; [[ $(lane_mains | lane_api 60 main 2> /dev/null) == "$now $(O rev-parse "$now^{tree}") $base" && $(lane_api 60 head 7 2> /dev/null < /dev/null) == "$head" ]] || fail "6: main or a head alone"
[[ $(files "$(O rev-parse "$now^{tree}")") == "$(O ls-tree -r "$now")" ]] || fail "6: main alone is not whole"

# 7. After a refusal (429) REST goes first, for LANE_GIT_PAUSE s; Git is asked again when REST gives nothing.
setup; lane_notes; date +%s > "$LANE_NOTES/git-refused"; : > "$T/log"; take; [[ $rc == 0 && -s $T/log ]] || fail "7: REST did not go first"
setup; lane_notes; date +%s > "$LANE_NOTES/git-refused"; export STUB_LIE=refuse; take; unset STUB_LIE; [[ $rc == 0 ]] || fail "7: Git was not asked when REST gave nothing"
setup; lane_notes; echo $(( $(date +%s) - 400 )) > "$LANE_NOTES/git-refused"; : > "$T/log"; take; [[ $rc == 0 && ! -s $T/log ]] || fail "7: a refusal of 400 s ago still counts"
printf '#!/usr/bin/env bash\ncase " $* " in *" fetch "*) echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128 ;; esac\nexec %q "$@"\n' "$(command -v git)" > "$T/bin/git"; chmod +x "$T/bin/git"; hash -r
setup_=$PATH; rm -f "$WS/.git/oma-lane/git-refused"; lane_git 20 fetch origin 2> /dev/null; rm -f "$T/bin/git"; hash -r; lane_git_refused || fail "7: a 429 was not noted"

# 8. Limits: the hour's calls are the job's, what GitHub says to wait holds for the next read, few files one by one.
setup; refuse; OMA_LANE_HOUR=3 take; nothing "8: hour"; [[ $(wc -l < "$T/log") == 3 ]] || fail "8: $(wc -l < "$T/log") calls, not 3"
setup; refuse; export STUB_LIE=refuse; take; unset STUB_LIE; n=$(wc -l < "$T/log"); take; nothing "8: wait"; [[ $(wc -l < "$T/log") == "$n" ]] || fail "8: GitHub was asked before the time it gave"
setup; refuse; O ls-tree -r "$base" proofs/ | awk -v c="$base" '{ print $3 "\t" c "\t" $4 }' > "$T/rows"; : > "$T/log"
LANE_BLOBS_MAX=39 lane_blobs < "$T/rows" 2> /dev/null && fail "8: 40 files read one by one, over the limit of 39"; [[ ! -s $T/log ]] || fail "8: asked all the same"
lane_blobs < "$T/rows" 2> "$T/err" || fail "8: 40 files not read: $(cat "$T/err")"
# the raw host: asked first, never again once it refuses
cat > "$T/raw.py" <<'PY'
import http.server, sys
class H(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        open(sys.argv[1], "a").write(self.path + "\n"); self.send_response(429); self.send_header("Retry-After", "600"); self.end_headers()
    def log_message(self, *a): pass
s = http.server.HTTPServer(("127.0.0.1", 0), H); print(s.server_port, flush=True); s.serve_forever()
PY
exec 7< <(exec python3 "$T/raw.py" "$T/rawlog"); raw_pid=$!; read -r port <&7
setup; refuse; OMA_RAW_URL=http://127.0.0.1:$port lane_blobs < "$T/rows" 2> /dev/null || fail "8: not read past the raw host's refusal"
n=$(wc -l < "$T/rawlog"); (( n >= 1 && n <= 8 )) || fail "8: the raw host was asked $n times"
O ls-tree -r "$now" statements/ | awk -v c="$now" '{ print $3 "\t" c "\t" $4 }' > "$T/rows2"
OMA_RAW_URL=http://127.0.0.1:$port lane_blobs < "$T/rows2" 2> /dev/null; [[ $(wc -l < "$T/rawlog") == "$n" ]] || fail "8: the raw host was asked again before its time"
kill "$raw_pid" 2>/dev/null; exec 7<&-

# 9. A job's first work tree, by the workflow's own step: GitHub's archive in one call when Git is refused, the few files it
# lacks one by one; cut, too much is left for that: no work tree, never one with a file missing.
yml=${LANE_TEST_YML:-$here/.github/workflows/batch-pr.yml}
python3 -c '
import sys, yaml
steps = [s for j in yaml.safe_load(open(sys.argv[1]))["jobs"].values() for s in j.get("steps", [])]
step, = [s for s in steps if s.get("name") == "Main\x27s work tree, for the checks and the batch commit"]
open(sys.argv[2], "w").write(step["run"].replace("for pause in 60 120 240 0", "for pause in 0"))' "$yml" "$T/step.sh"
first() {  # a clone with no file; <"refused"> Git's reads fail
  setup; say .gitattributes "statements/p2.lean export-ignore"; say statements/p5.lean '$Format:%H$'; echo "statements/p5.lean export-subst" >> "$T/seed/.gitattributes"
  commit attributes; publish main; now=$(O rev-parse main)
  rm -rf -- "$T/ws"; git clone -q --filter=blob:none --no-checkout "file://$T/o" "$T/ws"; refuse; : > "$T/log"
}
step() { rc=0; (cd "$T/root" && LANE_BLOBS_MAX=5 bash -e "$T/step.sh") > "$T/out" 2> "$T/err" || rc=$?; }
first; step
[[ $rc == 0 && -z $(GIT_NO_LAZY_FETCH=1 git -C "$WS" status --porcelain 2>&1) && $(cat "$T/ws/statements/p2.lean") == "statement 2" && $(cat "$T/ws/statements/p5.lean") == '$Format:%H$' ]] ||
  fail "9: no whole work tree from the archive (rc $rc): $(cat "$T/err")"
[[ $(grep -c tarball "$T/log") == 1 && $(grep -c git/blobs "$T/log") == 2 ]] || fail "9: calls: $(sort "$T/log" | uniq -c)"
[[ ! -e $T/ws/proofs ]] || fail "9: proofs/ in the work tree"
first; export STUB_LIE=cut; step; unset STUB_LIE; [[ $rc != 0 && ! -e $T/ws/statements/p9.lean ]] || fail "9: a work tree from half an archive"
step; [[ $rc == 0 && $(cat "$T/ws/statements/p9.lean") == "statement 9" ]] || fail "9: not made at the next try: $(cat "$T/err")"
first; git -C "$WS" config remote.origin.url "file://$T/o"; step; [[ $rc == 0 && ! -s $T/log ]] || fail "9: REST was asked though Git answered"
setup; say .github/lanes-rest-off off; commit off; publish main; rm -rf -- "$T/ws"; git clone -q --filter=blob:none --no-checkout "file://$T/o" "$T/ws"; refuse; : > "$T/log"
step; [[ $rc != 0 && ! -s $T/log ]] || fail "9: REST was asked with the file on main"
first; LANES_REST=0 step; [[ $rc != 0 && ! -s $T/log ]] || fail "9: REST was asked with LANES_REST=0"

# 10. Off, by the variable or by the file on main: today's reads, no call to the API.
setup; refuse; LANES_REST=0 take; nothing "10: variable"; [[ ! -s $T/log ]] || fail "10: the API was asked with LANES_REST=0"
setup; say .github/lanes-rest-off off; commit off; publish main; git -C "$WS" fetch -q origin main:refs/batch/main; base=$(ref refs/batch/main); refuse
take; nothing "10: file"; [[ ! -s $T/log ]] || fail "10: the API was asked with the file on main"
# the file put on main while Git is refused: the read that brings it is the last one over REST
setup; say .github/lanes-rest-off off; commit off; publish main; now=$(O rev-parse main); refuse
take; [[ $rc != 0 && -z $LANE_START && -z $LANE_MAIN ]] || fail "10: taken over REST with the file on main now"
: > "$T/log"; take; [[ $rc != 0 && -z $LANE_START && ! -s $T/log ]] || fail "10: the API was asked again: $(cat "$T/log")"
batch; [[ $rc != 0 && ! -s $T/log && ! -e $T/closed && ! -e $T/comment.json && $(O rev-parse main) == "$now" ]] || fail "10: a batch with the file on main (rc $rc)"
# removed, and Git answers: on again at its next refusal, though the last main read over REST had the file
git -C "$T/seed" rm -q .github/lanes-rest-off; commit on; publish main; git -C "$WS" config remote.origin.url "file://$T/o"; rm -f -- "$WS/.git/oma-lane/git-refused"; now=$(O rev-parse main); take; got || fail "10: Git again: $(cat "$T/err")"
say statements/on.lean on; commit more; publish main; now=$(O rev-parse main); refuse; take; got && [[ -s $T/log ]] || fail "10: still off once the file is gone: $(cat "$T/err")"
# 11. The file on main counts wherever this clone has main: no refs/batch/main yet (a job's first read, a run for one batch),
# an older one than origin/main, the job's own checkout with an older clone from the cache. No main at all: off.
quiet() { [[ $rc != 0 && -z $LANE_START && ! -s $T/log ]] || fail "$1: the API was asked: $(cat "$T/log")"; }
offmain() { setup; say .github/lanes-rest-off off; commit off; publish main; now=$(O rev-parse main); }
offmain; git -C "$WS" fetch -q origin main:refs/remotes/origin/main; git -C "$WS" update-ref -d refs/batch/main; refuse; take; quiet "11: only origin/main"
offmain; git -C "$WS" fetch -q origin main:refs/remotes/origin/main; refuse; take; quiet "11: an older refs/batch/main"
offmain; git -C "$WS" update-ref -d refs/batch/main; refuse
take; [[ $rc != 0 && -z $LANE_START ]] || fail "11: taken over REST with the file on main now, no refs/batch/main"
: > "$T/log"; take; quiet "11: no refs/batch/main, after a read over REST"
setup; git -C "$WS" update-ref -d refs/batch/main; refuse; take; got && [[ -s $T/log ]] || fail "11: off though the file is nowhere: $(cat "$T/err")"
setup; git -C "$WS" update-ref -d refs/batch/main; git -C "$WS" update-ref -d refs/remotes/origin/main; refuse; take; quiet "11: no main here"
setup; mkdir -p "$WS/.git/refs/remotes/origin"; printf '%040d\n' 7 > "$WS/.git/refs/remotes/origin/main"; refuse; take; quiet "11: a main whose commit is not here"
offmain; git -C "$WS" fetch -q origin main:refs/batch/main; git -C "$WS" update-ref refs/heads/first "$base"; git -C "$WS" update-ref refs/remotes/origin/main "$base"
if BATCH_MAIN_REF=refs/heads/first lane_rest_on; then fail "11: only refs/batch/main has the file, another main ref is asked for"; fi
setup; echo off > "$T/root/.github/lanes-rest-off"; refuse; take; quiet "11: the job's own checkout"
first; : > "$T/log"; step; rm -f -- "$T/root/.github/lanes-rest-off"; [[ $rc != 0 && ! -s $T/log ]] || fail "11: the first work tree over REST, an older clone, the file in the job's checkout"
(( ! bad )) && echo "test_lane_rest: ok"; exit "$bad"
