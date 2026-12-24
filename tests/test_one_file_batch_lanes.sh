#!/usr/bin/env bash
# A one-file "[batch]" pull request can be landed by the merger (tools/verdict_one.sh + tools/git_merge.sh, switch
# .github/merger-one-file-batch) and by the batch job (tools/batch_pr.sh). Both real scripts against one local origin, in the
# worst orders: one lands while the other checks, one lands right before the other's push, and both at once. GitHub's
# answers stay "open" throughout (as when they lag). Each time: one commit on main adds the file, one credit under one
# link, and running both again (with the batch job's credit pass) adds nothing. LANE_ROUNDS: the unsynchronised rounds (3).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); V=${LANE_VERDICT_ONE:-$here/tools/verdict_one.sh}
top=$(mktemp -d); [[ -n ${LANE_KEEP:-} ]] || trap 'rm -rf -- "$top"' EXIT
real_git=$(command -v git)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=push.negotiate GIT_CONFIG_VALUE_0=false
export REPO=o/r OMA_SITE=http://127.0.0.1:9 BATCH_LIST_SHARE=0 BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 GH_GET_PAUSE=0
unset CHECK_MEM_ALONE CHECK_MEM OMA_MERGE_ALONE OMA_ORDER_ROW OMA_ORDER_TICKET OMA_LATE_CREDIT_ONLY CREDIT_RETRY_FILE
bad=0

setup() {  # $1 name: a new origin whose main has s2's statement; pull request 7 adds proofs/s2.lean
  fx=$top/$1; export fx; mkdir -p "$fx/bin" "$fx/seed" "$fx/gw/base/.github" "$fx/work_1/artifact" "$fx/repo/tools" "$fx/repo/.github"
  "$real_git" init -q --bare -b main "$fx/origin.git"
  "$real_git" -C "$fx/origin.git" config uploadpack.allowFilter true; "$real_git" -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
  "$real_git" init -q -b main "$fx/seed"; mkdir -p "$fx/seed"/{tools,data,statements,proofs,reductions,content,.github}
  # (its spool and stamps in /tmp are this fixture's own)
  for f in git_merge.sh merger_spacing.sh gh_get.sh; do sed "s#/tmp/oma-#$fx/oma-#g" "$here/tools/$f" > "$fx/seed/tools/$f"; done
  cp "$here/tools/proved_ahead.py" "$fx/seed/tools/"; cp "$here/data/twins.json" "$fx/seed/data/"
  echo "-- proved before" > "$fx/seed/proofs/s0.lean"   # (main always has proofs: an empty list reads as a failed one)
  : > "$fx/seed/tools/merge_by_git"; echo '{"problems": []}' > "$fx/seed/data/catalog.json"
  printf '0\n' > "$fx/seed/.github/merger-push-gap"
  echo '{"flagged": {}}' > "$fx/seed/content/open_review.json"; echo '{}' > "$fx/seed/content/community_review.json"
  cat > "$fx/seed/tools/credit.sh" <<'C'
#!/usr/bin/env bash
echo "$(jq -r .html_url "$CREDIT_PR") $MERGE_SHA $(jq -r '.[0].filename' "$CREDIT_FILES")" >> "$fx/credits.log"; echo '{"ok":true}'
C
  cat > "$fx/seed/tools/lint.py" <<'C'
import json, os, subprocess
hook = os.environ.get("LINT_HOOK")
if hook and not os.path.exists(hook + ".done"):
    open(hook + ".done", "w").close(); subprocess.run(["bash", hook], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
print(json.dumps({"ok": True, "errors": [], "polarity": "proof", "type": "proof", "kind": "open"}))
C
  echo s2 > "$fx/seed/statements/s2.lean"; : > "$fx/seed/reductions/.keep"
  "$real_git" -C "$fx/seed" add -A; GIT_COMMITTER_DATE=2026-11-01T00:00:00Z "$real_git" -C "$fx/seed" commit -qm main
  "$real_git" -C "$fx/seed" push -q "file://$fx/origin.git" main
  "$real_git" -C "$fx/seed" checkout -qb pr; echo "proof of s2" > "$fx/seed/proofs/s2.lean"
  "$real_git" -C "$fx/seed" add -A; "$real_git" -C "$fx/seed" commit -qm "a proof"
  "$real_git" -C "$fx/seed" push -q "file://$fx/origin.git" HEAD:refs/pull/7/head
  HEAD7=$("$real_git" -C "$fx/seed" rev-parse HEAD); export HEAD7
  "$real_git" -C "$fx/seed" push -q "file://$fx/origin.git" \
    "$("$real_git" -C "$fx/seed" commit-tree 'pr^{tree}' -p main -p pr -m merge):refs/pull/7/merge"
  jq -n --arg h "$HEAD7" '{number: 7, state: "open", title: "[batch] 1 files: s2", user: {login: "alice"}, draft: false, labels: [], body: "",
    base: {ref: "main", repo: {full_name: "o/r"}}, head: {sha: $h, repo: {full_name: "alice/r"}}, changed_files: 1,
    html_url: "https://github.com/o/r/pull/7", created_at: "2026-12-01T00:00:00Z"}' > "$fx/pr.json"
  jq -n --arg h "$HEAD7" '[{filename: "proofs/s2.lean", status: "added", contents_url: "https://api/x?ref=\($h)"}]' > "$fx/files.json"
  cat > "$fx/bin/gh" <<'C'
#!/usr/bin/env bash
a=" $* "; echo "$*" >> "$fx/gh.log"
case "$a" in
  *" -X POST "*|*"/comments -f body="*) echo '{}' ;;
  *" -X PATCH "*) echo closed >> "$fx/closed"; jq '.state = "closed"' "$fx/pr.json" ;;
  *"repos/o/r/pulls/7/files "*) cat "$fx/files.json" ;;
  *"repos/o/r/pulls/7 "*) cat "$fx/pr.json" ;;
  *"repos/o/r/issues/7/comments"*) echo '[]' ;;
  *"repos/o/r/commits?"*) echo "0 -" ;;
  # the open batches (tools/batch_lib.sh list_open_batches): this pull request alone, read with the caller's own --jq. A
  # batch run by itself waits (exit 4) while that list cannot be read
  *" -X GET search/issues "*) jq '{total_count: 1, incomplete_results: false, items: [. + {updated_at: .created_at}]}' "$fx/pr.json" | jq -r "${!#}" ;;
  *"/git/matching-refs/tags/oma-open-batches "*) printf '[{"ref":"refs/tags/oma-open-batches/list/%s","object":{"type":"commit","sha":"c0"}},{"ref":"refs/tags/oma-open-batches/map/%s","object":{"type":"commit","sha":"m0"}}]' "$(cat "$fx/list-at")" "$(cat "$fx/list-at")" ;;
  *"/git/commits/c0 "*) echo '{"tree":{"sha":"t0"}}' ;;
  *"/git/commits/m0 "*) echo '{"tree":{"sha":"t1"}}' ;;
  *"/git/trees/t1 "*) for k in meta read nohead files; do printf '%s %s\n' "$k" "$(/usr/bin/git hash-object "$fx/map-$k")"; done | jq -Rn '{tree: [inputs | split(" ") | {path: .[0], type: "blob", sha: .[1]}]}' ;;
  *"/git/trees/t0 "*) for k in meta queue paths; do printf '%s %s\n' "$k" "$(/usr/bin/git hash-object "$fx/list-$k")"; done | jq -Rn '{tree: [inputs | split(" ") | {path: .[0], type: "blob", sha: .[1]}]}' ;;
  *"/git/blobs/"*) for k in list-meta list-queue list-paths map-meta map-read map-nohead map-files; do case "$*" in *"/$(/usr/bin/git hash-object "$fx/$k") "*) cat "$fx/$k"; break ;; esac; done ;;
  *) echo "gh: Not Found (HTTP 404)" >&2; exit 1 ;;
esac
C
  # git: PUSH_HOOK runs once, right before this lane's first push to main
  cat > "$fx/bin/git" <<C
#!/usr/bin/env bash
if [[ -n \${PUSH_HOOK:-} && " \$* " == *" push "* && " \$* " == *"refs/heads/main"* ]] && mkdir "\$PUSH_HOOK.done" 2>/dev/null; then
  h=\$PUSH_HOOK; env -u PUSH_HOOK -u LINT_HOOK bash "\$h" >/dev/null 2>&1
fi
exec "$real_git" "\$@"
C
  # (the filing order's lists, when this verdict_one.sh reads them: no older pull request)
  echo $(( $(date +%s) - 600 )) > "$fx/list-at"; echo "at $(cat "$fx/list-at") count 1" > "$fx/list-meta"
  echo "7 alice 2026-12-01T00:00:00Z" > "$fx/list-queue"; printf '7\tproofs/s2.lean\n' > "$fx/list-paths"
  cp "$fx/list-paths" "$fx/map-files"; echo "7 $HEAD7" > "$fx/map-read"; : > "$fx/map-nohead"; echo "map at $(cat "$fx/list-at") read 1 nohead 0 files 1" > "$fx/map-meta"
  printf '#!/bin/sh\ncase "$*" in *"/api/pending?view=earliest&"*) echo "{\\"asOf\\":\\"$(date -u +%%Y-%%m-%%dT%%H:%%M:%%SZ)\\",\\"earliest\\":{}}" ;; *"/api/queue?view=earliest&"*) printf "{\\"live\\":true,\\"earliest\\":{}}\\n200" ;; *) exit 7 ;; esac\n' > "$fx/bin/curl"
  chmod +x "$fx/bin/gh" "$fx/bin/git" "$fx/bin/curl"
  cat > "$fx/check.sh" <<'C'
#!/usr/bin/env bash
if [[ -n ${CHECK_HOOK:-} ]] && mkdir "$CHECK_HOOK.done" 2>/dev/null; then h=$CHECK_HOOK; env -u CHECK_HOOK bash "$h" >/dev/null 2>&1; fi
echo 'check times: wall=0.50 cpu=0.40 maxrss_mb=12 lint=0.10 total=0.45' >&2; echo '{"verdict":"accepted","reason":""}'
C
  echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}' > "$fx/order.json"; echo '{"earliest": {}}' > "$fx/receipts.json"
  "$real_git" clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws"
  "$real_git" -C "$fx/ws" sparse-checkout set tools data reductions statements content; "$real_git" -C "$fx/ws" checkout -q main
  cp "$here"/tools/{batch_pr.sh,batch_lib.sh,gh_get.sh,path_reserve.sh} "$fx/repo/tools/"
  "$real_git" clone -q "file://$fx/origin.git" "$fx/work_1/base"
  echo "${SWITCH:-proofs}" > "$fx/gw/base/.github/merger-one-file-batch"; : > "$fx/gw/merger_out.txt"
  echo 7 > "$fx/work_1/artifact/pr.txt"; echo '{"verdict":"accepted","reason":"kernel accepted","problem":"s2","kind":"open","polarity":"proof"}' > "$fx/work_1/artifact/verdict.json"
  cat > "$fx/merger.sh" <<C
echo 0 > "$fx/clock"
cd "$fx/work_1" && rm -f decision.txt reason.txt *.flag && env PATH="$fx/bin:\$PATH" GITHUB_WORKSPACE="$fx/gw" VERDICT_MODE=batch HEAD_SHA=$HEAD7 \
  RUN_ID=b7-${HEAD7:0:12} RUN_ATTEMPT=3 RUN_URL=https://example.invalid/r RELINT="$fx/work_1/relint.json" OMA_WRITER_SPACING=1 MERGER_EARLY_MIN_GROUP=1 \
  OMA_WRITER_CLOCK="$fx/clock" timeout 150 bash "$V" >> "$fx/merger.log" 2>&1; echo "merger exit \$?" >> "$fx/merger.log"
C
  cat > "$fx/batch.sh" <<C
env PATH="$fx/bin:\$PATH" WS="$fx/ws" BC="$fx/bc\${N:-}" LANES=1 CHECK="$fx/check.sh" PR_JSON="$fx/pr.json" BATCH_ORDER_FILE="$fx/order.json" \
  BATCH_RECEIPTS_FILE="$fx/receipts.json" timeout 150 bash "$fx/repo/tools/batch_pr.sh" 7 >> "$fx/batch.log" 2>&1; echo "batch exit \$?" >> "$fx/batch.log"
C
}
landed() { "$real_git" --git-dir="$fx/origin.git" log --first-parent --format='%h %s' main -- proofs/s2.lean; }
check() {  # $1 case, $2 who must have landed it (merger|batch|either)
  local n c links who
  n=$(landed | grep -c .) || :; c=$(sort -u "$fx/credits.log" 2>/dev/null | cut -d' ' -f1 | sort -u | grep -c .) || :
  who=merger; [[ $(landed) == *'[batch]'* ]] && who=batch
  links=$(cut -d' ' -f1 "$fx/credits.log" 2>/dev/null | sort | uniq -c | tr '\n' ' ') || :
  if [[ $n == 1 && $c == 1 && ( $2 == either || $2 == "$who" ) ]] &&
     [[ $who == batch && $links == *"/pull/7#proofs/s2.lean"* || $who == merger && $links != *"#"* ]]; then
    echo "ok   $1: landed once by the $who lane ($(landed)); credit:$links"
  else
    echo "FAIL $1: $n landings [$(landed | tr '\n' ';')], $c links, by $who (expected $2); credit:$links"; bad=1
    tail -n 12 "$fx/merger.log" "$fx/batch.log" 2>/dev/null | cut -c1-300 >&2 || :
  fi
}
again() {  # both lanes once more, then the batch job's credit pass: nothing may be added
  bash "$fx/merger.sh"; N=.again bash "$fx/batch.sh"; CREDIT_ONLY=1 N=.credit bash "$fx/batch.sh"
}
one() {  # $1 case, $2 first lane, $3 hook variable, $4 lane run inside it, $5 who lands
  setup "$1"
  if [[ -n $3 ]]; then env "$3=$fx/$4.sh" bash "$fx/$2.sh"; else bash "$fx/$2.sh"; fi
  check "$1" "$5"; again; check "$1, both again" "$5"
}
want=${LANE_CASES:-all}
run() { [[ $want == all || " $want " == *" $1 "* ]] || return 0; one "$@"; }
run merger-alone merger "" "" merger
run batch-alone batch "" "" batch
run merger-lands-during-the-batch-check batch CHECK_HOOK merger merger
run batch-lands-during-the-merger-lint merger LINT_HOOK batch batch
run merger-lands-before-the-batch-push batch PUSH_HOOK merger merger
run batch-lands-before-the-merger-push merger PUSH_HOOK batch batch
if [[ $want == all ]]; then
  for (( k = 1; k <= ${LANE_ROUNDS:-3}; k++ )); do
    setup "at-once-$k"; bash "$fx/merger.sh" & a=$!; bash "$fx/batch.sh" & b=$!; wait "$a" "$b" || :
    check "at-once-$k" either; again; check "at-once-$k, both again" either
  done
fi
(( ! bad )) || exit 1
echo "test_one_file_batch_lanes: ok"
