#!/usr/bin/env bash
# Tells the site that pull request $1 was merged. Run only by the trusted verdict workflow (never on PR code).
# It reads the pull request with the workflow's own GitHub token and sends it with an OIDC token that proves to the
# site where the request comes from, so the site needs no GitHub API call of its own (anonymous calls are rate-limited).
set -euo pipefail
if [[ ${1:-} == --batch ]]; then
  [[ ${OMA_CREDIT_BATCH:-0} == 1 ]] || { echo 'batch credit requires OMA_CREDIT_BATCH=1' >&2; exit 1; }
  exec python3 -I "$(dirname "$0")/credit_batch.py" send "$2" "$3"
fi
PR="$1"
# An API, payload or authentication error can exit early under set -e.
# Keep the PR retryable on every nonterminal exit.
trap 'if (( $? != 0 )); then echo "$PR" >> "${CREDIT_RETRY_FILE:-/dev/null}"; fi' EXIT
SITE="${OMA_SITE:-https://lefttosolve.com}"
# Bound each GitHub read without bypassing the merger's exported gh function.
# Its inner timeout must not create another process group that outlives this deadline.
github_read() {
  local timer
  for timer in timeout gtimeout gnutimeout; do
    # Some timeout implementations do not kill the process group on the kill grace.
    if [[ $("$timer" --version 2>/dev/null) == *"GNU coreutils"* ]]; then
      "$timer" -k 1 15 bash -c '
        inner_timer=$1; shift
        timeout() { command "$inner_timer" --foreground "$@"; }
        # If gh exits on TERM while a descendant still holds stdout, keep this
        # supervisor alive past the one-second kill grace so GNU timeout kills the group.
        deadline_term() { trap "" TERM; sleep 2; exit 124; }
        trap deadline_term TERM
        gh api "$@"
      ' _ "$timer" "$@"
      return $?
    fi
  done
  echo "credit #$PR: GNU timeout unavailable for GitHub read; will retry" >&2
  return 1
}
# The caller may pass the pull request it already read (CREDIT_PR) and the merge commit it just made (MERGE_SHA):
# then no API call is needed here (the GitHub API budget is shared by every job of the repository).
if [[ -n ${CREDIT_EXPECT_HEAD:-}${CREDIT_EXPECT_MERGE:-} ]]; then
  # Recover only the merge that the atomic writer published. GitHub may
  # still show an open PR or a synthetic merge SHA while processing the push.
  pr=$(github_read "repos/$REPO/pulls/$PR")
  jq -e --argjson number "$PR" --arg head "$CREDIT_EXPECT_HEAD" --arg sha "$CREDIT_EXPECT_MERGE" \
    '.number == $number and .merged == true and .base.ref == "main" and
     .head.sha == $head and .merge_commit_sha == $sha and .changed_files == 1' \
    <<< "$pr" >/dev/null || exit 1
elif [ -n "${CREDIT_PR:-}" ] && [ -s "${CREDIT_PR}" ] && [ -n "${MERGE_SHA:-}" ]; then
  # When the merge reached main (the site scores the credit at that time, lib/points.ts pointsAtMerge, as the ledger
  # does): the pull request's merged_at when the caller has it, else the merge commit's time from this checkout, else
  # now (as tools/ledger_entry.py would). The pull request the merger read before merging has no merged_at.
  at=$(timeout 20 git -C "$(dirname "$0")/.." log -1 --format=%ct "$MERGE_SHA" 2>/dev/null) || at=""
  if [[ $at =~ ^[0-9]+$ ]]; then at=$(date -u -d "@$at" +%Y-%m-%dT%H:%M:%SZ); else at=$(date -u +%Y-%m-%dT%H:%M:%SZ); fi
  pr=$(jq --arg sha "$MERGE_SHA" --arg at "$at" '.merged = true | .merge_commit_sha = $sha | .merged_at = (.merged_at // $at)' "$CREDIT_PR")
else
  # right after a merge through GraphQL (gh pr merge) the REST API can still say merged=false for a few seconds, and
  # the site then refuses the credit (not_merged): wait for GitHub to agree, then send
  for TRY in 1 2 3; do
    pr=$(github_read "repos/$REPO/pulls/$PR") || pr=""
    if jq -e '.merged == true' <<< "$pr" >/dev/null 2>&1; then break; fi
    if [[ $TRY == 3 ]]; then
      echo "#$PR: GitHub has not confirmed the merge" >&2
      exit 1
    fi
    sleep 4
  done
  own_merge_check=1
fi
merge_sha=$(jq -r '.merge_commit_sha // ""' <<< "$pr"); head_sha=$(jq -r '.head.sha // ""' <<< "$pr")
[[ $merge_sha =~ ^[0-9a-f]{40}$ ]] || merge_sha=""; [[ $head_sha =~ ^[0-9a-f]{40}$ ]] || head_sha=""
commit=""
# The merge commit as GitHub describes it (parents, and each changed file with its blob id and patch): read once.
merge_commit() { [ -n "$commit" ] || { [ -n "$merge_sha" ] && commit=$(github_read "repos/$REPO/commits/$merge_sha"); } || commit=""; [ -n "$commit" ]; }

# --- Default mode only (no CREDIT_PR/MERGE_SHA, no CREDIT_EXPECT_*): the pull request needs a merge commit of its own.
# GitHub's merged flag follows the head commit: it is also true for a pull request that only reuses the head of another
# one merged on main, and verdict.yml would then credit it with its OIDC token. So the merge commit GitHub names must be
# this pull request's: a squash (one parent, not the head itself) whose subject ends " (#N)", or a merge whose second
# parent is the head and whose subject ends " (#N)" (tools/git_merge.sh) or starts "Merge pull request #N from ".
# A failure is final (exit 0, nothing sent, no ledger line) only once that commit is on main, so it cannot change any
# more; before that (GitHub may name a provisional merge commit for a few seconds), or if GitHub cannot be read, the
# pull request stays on the retry list (exit 1). The other modes are given a pull request the merger itself merged.
if [[ ${own_merge_check:-} == 1 ]]; then
  merge_commit || exit 1
  if ! jq -e --argjson n "$PR" --arg head "$head_sha" --arg merge "$merge_sha" '
      (.commit.message // "" | split("\n")[0]) as $subject | (.parents // []) as $parents
      | ($parents | length) as $count | ($subject | endswith(" (#\($n))")) as $numbered
      | ($count == 1 and $merge != $head and $numbered)
        or ($count == 2 and $head != "" and $parents[1].sha == $head
            and ($numbered or ($subject | startswith("Merge pull request #\($n) from "))))' <<< "$commit" >/dev/null; then
    on_main=$(github_read "repos/$REPO/compare/main...$merge_sha" --jq .status 2>/dev/null) || on_main=""
    if [[ $on_main == behind || $on_main == identical ]]; then
      echo "#$PR: not credited: merge commit $merge_sha is not this pull request's own merge (its head was merged by another pull request)"
      exit 0
    fi
    exit 1
  fi
fi
# --- end of the default-mode check
# the caller may pass the file list it already fetched for this same pull request (saves an API call)
if [ -n "${CREDIT_FILES:-}" ] && [ -s "${CREDIT_FILES}" ]; then files=$(cat "$CREDIT_FILES")
elif ! files=$(github_read "repos/$REPO/pulls/$PR/files"); then
  # Since 30 Nov GitHub answers most /pulls/N/files calls with 500/502, and every retried credit stopped here. The
  # change the merge put on main is the merge commit's change against its first parent: the same file list, taken only
  # from a squash commit (one parent) or from a merge commit whose second parent is the pull request's head.
  merge_commit || exit 1
  files=$(jq -ce --arg head "$head_sha" '
    select((.parents | length) == 1 or ((.parents | length) == 2 and $head != "" and .parents[1].sha == $head))
    | [.files[] | {filename, status}]' <<< "$commit") || exit 1
fi
# A proof that replaced main's longer copy but was filed before it (tools/verdict_one.sh added_as_replacement): GitHub's
# list of the pull request says "added" for good, and the credit is a replacement's, now and at every later try.
if [[ -n ${GITHUB_WORKSPACE:-} && -e $GITHUB_WORKSPACE/done/asreplace.$PR.$head_sha ]]; then
  files=$(jq -c 'if length == 1 and .[0].status == "added" and (.[0].filename | startswith("proofs/")) then .[0].status = "modified" else . end' <<< "$files")
fi
# The merged file itself, for the site when it cannot read GitHub (lib/mergedsource.ts): only a new proof or reduction
# needs it, sent with its git blob id. From this checkout when it holds the merge commit, or the head (a new file is
# merged as exactly the head's blob: tools/git_merge.sh), else rebuilt from the merge commit's patch and kept only if
# it hashes to the blob id GitHub gives for that file. Without it the site reads GitHub as before.
: > merged_source; blob=""
file=$(jq -r 'if length == 1 and .[0].status == "added" then .[0].filename else "" end' <<< "$files" 2>/dev/null) || file=""
if [[ $file =~ ^(proofs|reductions)/[A-Za-z0-9_.\'-]+\.lean$ && -n $merge_sha ]]; then
  git=(timeout 20 git -C "$(dirname "$0")/..")
  for rev in "$merge_sha" "$head_sha"; do
    [ -n "$rev" ] && blob=$("${git[@]}" rev-parse -q --verify "$rev:$file" 2>/dev/null) \
      && "${git[@]}" cat-file blob "$blob" > merged_source 2>/dev/null && break
    blob=""
  done
  # The merger's intake (tools/merger_intake.sh): the review wrote the checked blob into this checkout, its bytes hashed
  # to the id GitHub gave for the file at the head, and git_merge.sh merges exactly that blob. A slot that did not lead
  # the group commit has neither the merge commit nor the head here: the blob stands for them, with no GitHub read.
  if [[ -z $blob && ${CREDIT_SOURCE_BLOB:-} =~ ^[0-9a-f]{40}$ ]] &&
     [[ $("${git[@]}" cat-file -t "$CREDIT_SOURCE_BLOB" 2>/dev/null) == blob ]] &&
     "${git[@]}" cat-file blob "$CREDIT_SOURCE_BLOB" > merged_source 2>/dev/null; then
    blob=$CREDIT_SOURCE_BLOB
  fi
  # tools/writer_credit.py read the merged file in bulk (one GraphQL query for 100 credits: the blob at
  # <merge>:<path>): its bytes stand for the merge commit's REST read when they hash to the blob id GitHub gave with them.
  if [[ -z $blob && ${CREDIT_SOURCE_BLOB:-} =~ ^[0-9a-f]{40}$ && -n ${CREDIT_SOURCE_FILE:-} && -f ${CREDIT_SOURCE_FILE:-} ]] &&
     [[ $(git hash-object --no-filters "$CREDIT_SOURCE_FILE" 2>/dev/null) == "$CREDIT_SOURCE_BLOB" ]] &&
     cp -- "$CREDIT_SOURCE_FILE" merged_source; then
    blob=$CREDIT_SOURCE_BLOB
  fi
  if [ -z "$blob" ] && merge_commit; then
    blob=$(jq -r --arg f "$file" '[(.files // [])[] | select(.filename == $f and .status == "added")][0].sha // ""' <<< "$commit" 2>/dev/null) || blob=""
    jq -j --arg f "$file" '[(.files // [])[] | select(.filename == $f and .status == "added")][0].patch // ""
      | split("\n") | select(length > 1 and (.[0] | startswith("@@ -0,0 +1"))) | .[1:]
      | (if .[-1] == "\\ No newline at end of file" then [.[:-1], ""] else [., "\n"] end) as [$lines, $end]
      | select($lines | all(startswith("+"))) | ($lines | map(.[1:]) | join("\n")) + $end' <<< "$commit" > merged_source 2>/dev/null || : > merged_source
  fi
  [[ $blob =~ ^[0-9a-f]{40}$ && $(git hash-object merged_source) == "$blob" ]] || { blob=""; : > merged_source; }
fi
# The credit ledger (lib/ledgercore.ts): one line per merged pull request in $LEDGER_FILE (set by the merger, which
# posts the lines to the site's /api/ledger), so the credit shows even if the site's database loses it. Never in the
# way of the credit itself here (the default and single modes ignore its status): its first argument caps it
# (seconds). In preparation (round 3), the merged file checked above (merged_source, when it hashed to its blob id)
# spares ledger_entry.py its raw.githubusercontent.com read. Its status: 0 once the line is written or not needed;
# 3 (round 5) when its raw read did not end by its third argument (LEDGER_READ_UNTIL_US), with no line written.
ledger() {
  [ -n "${LEDGER_FILE:-}" ] || return 0
  local source=""
  if [[ ${2:-} == prepare && -n $blob ]]; then source="$PWD/merged_source"; fi
  { printf '%s' "$pr" > ledger_pr.json && printf '%s' "$files" > ledger_files.json \
    && LEDGER_SOURCE="$source" LEDGER_READ_UNTIL_US="${3:-}" \
      timeout "$1" python3 -I "$(dirname "$0")/ledger_entry.py" ledger_pr.json ledger_files.json; } >/dev/null 2>&1
}
payload() {
  # Keep large GitHub responses off argv and parse each response separately.
  jq -ne --rawfile pr_json /dev/fd/3 --rawfile files_json /dev/fd/4 \
    --arg oidc "$oidc" --rawfile source merged_source --arg blob "$blob" '
    (try ($pr_json | fromjson) catch error("Invalid GitHub PR response JSON")) as $pr
    | (try ($files_json | fromjson) catch error("Invalid GitHub files response JSON")) as $files
    | select(($pr | type) == "object" and ($files | type) == "array") | {
    pr: $pr.number, oidc: $oidc, merged: $pr.merged, base: $pr.base.ref, handle: $pr.user.login, body: ($pr.body // ""),
    mergeSha: $pr.merge_commit_sha, url: $pr.html_url, openedAt: ($pr.created_at // null), mergedAt: ($pr.merged_at // null),
    files: [$files[] | {filename, status}]
  } + (if $blob == "" then {} else {source: $source, sourceBlob: $blob} end)' 3<<< "$pr" 4<<< "$files" > credit.json
}
oidc=""
# Preparation (tools/writer_credit.py) performs the same ownership/source checks, but neither authenticates nor sends
# credit. Round 4: the item is handed over ($CREDIT_PREPARE, whole: a rename) only after its ledger step is done, with
# a marker ($CREDIT_PREPARE.ledger: written, or not_needed without LEDGER_FILE) written before it, so the caller never
# sends a credit whose ledger line is missing (lib/ledgercore.ts holds a reduction's points back only from its line).
# With the merged file checked above (merged_source), the step reads nothing from the network (milliseconds): it always
# runs, whatever time is left. Without it, the step may need ledger_entry.py's raw read, given only the time left
# before the caller stops this script (CREDIT_PREPARE_UNTIL_US, epoch microseconds, less a second; at most 40 s). No
# time, a failure, a timeout or a kill leaves no item (exit 75): the row stays claimed and a later pass prepares it.
# Round 5: the raw read itself ends a second before that (LEDGER_READ_UNTIL_US, 2 s before the caller's cap):
# ledger_entry.py then writes no line and exits 3 on its own, and this script exits 75 at once, before the caller's
# cap and `timeout` would have to kill anything ("read timed out").
if [[ ${OMA_CREDIT_BATCH:-0} == 1 && -n ${CREDIT_PREPARE:-} ]]; then
  payload
  rm -f -- "$CREDIT_PREPARE" "$CREDIT_PREPARE.ledger"
  done_ledger=not_needed
  if [ -n "${LEDGER_FILE:-}" ]; then
    left=40 read_until=""
    if [[ -z $blob && ${CREDIT_PREPARE_UNTIL_US:-} =~ ^[0-9]{1,20}$ ]]; then
      us=$(( CREDIT_PREPARE_UNTIL_US - ${EPOCHREALTIME//[!0-9]/} - 1000000 ))
      if (( us >= 40000000 )); then left=40; elif (( us >= 100000 )); then left=$(printf '%d.%06d' $(( us / 1000000 )) $(( us % 1000000 ))); else left=""; fi
      read_until=$(( CREDIT_PREPARE_UNTIL_US - 2000000 ))
    fi
    if [ -z "$left" ]; then echo '{"prepared":false,"ledger":"no time"}'; exit 75; fi
    status=0; ledger "$left" prepare "$read_until" || status=$?
    if (( status == 3 )); then echo '{"prepared":false,"ledger":"read timed out"}'; exit 75; fi
    if (( status != 0 )); then echo '{"prepared":false,"ledger":"failed"}'; exit 75; fi
    done_ledger=written
  fi
  printf '%s\n' "$done_ledger" > "$CREDIT_PREPARE.ledger"
  cp credit.json "$CREDIT_PREPARE.part" && mv -f "$CREDIT_PREPARE.part" "$CREDIT_PREPARE"
  echo '{"prepared":true}'
  exit 0
fi
ledger 40 || true
if [[ ${OMA_CREDIT_BATCH:-0} != 1 && -n ${ACTIONS_ID_TOKEN_REQUEST_URL:-} ]]; then
  oidc=$(curl -sS -m 30 -H "Authorization: bearer $ACTIONS_ID_TOKEN_REQUEST_TOKEN" "$ACTIONS_ID_TOKEN_REQUEST_URL&audience=lefttosolve.com" | jq -r '.value // ""')
fi
payload
if [[ ${OMA_CREDIT_BATCH:-0} == 1 ]]; then
  python3 -I "$(dirname "$0")/credit_batch.py" single credit.json
  exit $?
fi
# An incomplete transfer must reach the retry trap even if curl printed a complete JSON object.
# Try once per merger slot. Only success or a permanent refusal ends retries.
OUT=$(curl -sS -m 15 -X POST "$SITE/api/verdict" -H "Content-Type: application/json" --data @credit.json)
# Keep stdout usable by callers checking for the compact success marker.
if ! RESULT=$(jq -res '
  def final_errors:
    ["unknown_problem", "unknown_step", "unknown_target", "bad_reduction", "too_many_reductions",
     "not_a_single_new_file", "not_a_proof", "hyps_out_of_range", "bad_request"];
  if length != 1 or (.[0] | type) != "object" then empty
  else .[0] |
    if .ok == true and .error == null then @json
    elif (.ok == false or (has("ok") | not)) and (.error | type == "string" and test("^[a-z_]{1,40}$")) then
      .error as $err | if any(final_errors[]; . == $err) then {error} | @json else "retry " + $err end
    else empty end
  end
' <<< "$OUT"); then
  echo "credit #$PR: no complete acknowledgment or permanent refusal; will retry" >&2
  exit 1
fi
if [[ $RESULT == "retry "* ]]; then
  # Preserve the validated reason for existing callers, but signal a retry.
  printf '{"error":"%s"}\n' "${RESULT#retry }"
  exit 1
fi
printf '%s\n' "$RESULT"
