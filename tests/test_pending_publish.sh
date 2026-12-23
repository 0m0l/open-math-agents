#!/usr/bin/env bash
# Exercise the live publisher without GitHub, OIDC or a network write.
set -euo pipefail
unset BAD_INDEX PENDING_ACK GRAPH_BUDGET FAIL_PAGE
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); trap 'rm -rf -- "$ROOT"' EXIT
REPO=sample/test; export ROOT REPO
mkdir -p "$ROOT/work" "$ROOT/base/tools" "$ROOT/done"; cd "$ROOT/work"
cp "$repo"/tools/pending_{states,items,index}.py "$ROOT/base/tools/"
sed -n '/^list_pending_pulls()/,/^}/p; /^publish_pending()/,/^}/p' "$repo/tools/merger_loop.sh" > publish.sh
source publish.sh
iso() { echo '2020-01-01T00:00:00Z'; }
gh() {
  case "$2" in
    graphql)
      if [[ $3 == --input ]]; then  # pending_index.py passes the query on stdin
        local order
        case $(jq -r .query) in
          *CREATED_AT*) order=census ;;
          *UPDATED_AT*) order=delta ;;
          *) return 1 ;;
        esac
        echo "$order" >> "$ROOT/calls"
        if [[ ${BAD_INDEX:-0} == 1 ]]; then echo '{}'; return; fi
        jq -cn --arg order "$order" --argjson remaining "${GRAPH_BUDGET:-1000}" '{
          data:{rateLimit:{remaining:$remaining}, repository:{pullRequests:{
            pageInfo:{hasNextPage:false},
            nodes:(if $order == "delta" then [] else [{
              number:777,fullDatabaseId:777,state:"OPEN",title:"proof: p-777",createdAt:"2021-01-01",
              author:{login:"submitter"},labels:{nodes:[],pageInfo:{hasNextPage:false}}
            }] end)
          }}}}'
        return
      fi
      echo page >> "$ROOT/calls"
      local first=1
      [[ " $* " != *" after=p100 "* ]] || first=0
      if (( first )); then
        head -100 "$ROOT/open"
      elif [[ ${FAIL_PAGE:-0} == 1 ]]; then return 1
      elif [[ ${FLAKY_PAGE:-0} == 1 && ! -e "$ROOT/retried" ]]; then
        touch "$ROOT/retried"; echo 'HTTP 503' >&2; return 1
      else tail -n +101 "$ROOT/open"; fi > "$ROOT/page"
      jq -s --argjson first "$first" --argjson remaining "${GRAPH_BUDGET:-1000}" '{
        data:{rateLimit:{remaining:$remaining}, repository:{pullRequests:{
          pageInfo:{hasNextPage:($first == 1),endCursor:"p100"},
          nodes:map({number,title,headRefOid:.head,createdAt:.created_at,author:{login:.by,__typename:"User"},
            labels:{nodes:[],pageInfo:{hasNextPage:.review}}})
        }}}}' "$ROOT/page" ;;
    */issues/103/labels*) printf 'false\ntrue\n' ;;   # two pages of labels; never pulls/<n> (it computes mergeability)
    *'status=queued'*) echo 123 ;;
    *) return 1 ;;
  esac
}
export -f gh
curl() {
  case " $* " in
    *"audience=lefttosolve.com"*) echo '{"value":"fixture"}' ;;
    *" @recover_post.json "*)
      echo call >> "$ROOT/recovery_calls"
      cp "$ROOT/old_publication" recovered.jsonl ;;
    *" @pending_post.json "*)
      echo post >> "$ROOT/calls"
      cp pending_post.json "$ROOT/posted" || return 1
      printf '{"ok":%s}\n' "${PENDING_ACK:-true}" ;;
    *) return 1 ;;
  esac
}
awk 'BEGIN {for (i=1;i<=103;i++) printf "{\"number\":%d,\"title\":\"proof: p-%d\",\"created_at\":\"2021-01-01\",\"by\":\"submitter\",\"review\":%s}\n",i,i,(i==103?"true":"false")}' > "$ROOT/open"
{ seq 10000 45000; echo 1; echo 2; echo 3; } > "$ROOT/rejected.txt"
printf '11\tx\t1\turl\ttime\tsuccess\tcheck-proof #1\n' > "$ROOT/prev_inprog.tsv"
printf 'b2\tx\t3\turl\ttime\tsuccess\tbatch #2\n' > "$ROOT/queue.tsv"
printf '{"pr":3,"reason":"fix this"}\n' > "$ROOT/reasons.jsonl"
touch "$ROOT/verdicts.log"
sleep() { :; }
FLAKY_PAGE=1 publish_pending
[[ -e "$ROOT/retried" ]]
jq -e '(.items|length) == 100 and (.prs|length) == 103 and
       .prs[0].st == "checking" and .prs[1].st == "verdict" and
       .prs[2].reason == "fix this" and .prs[102].st == "review" and
       .items[0].id == "p-4" and .queue.queued == 123' "$ROOT/posted" >/dev/null
# each desk row names its author; no batch list (tools/taken_batches.sh absent): no batchesAt, as an older merger
jq -e '(.items|all(.by == "submitter")) and (has("batchesAt")|not) and (.items|all(has("f")|not))' "$ROOT/posted" >/dev/null
# A new revision has its own checking, queue and desk status. Rows carried
# over from an old index keep their previous behavior until refreshed.
sha=$(printf '%040d' 123)
older=$(printf '%040d' 456)
# Only the submission prefix is case insensitive. Both published lists keep the exact id.
jq -c --arg h "$sha" '
  if .number <= 3 then .head=$h
  elif .number == 4 then .title="Statement: A-4"
  elif .number == 5 then .title="Reduction: A-5.R1"
  elif .number == 6 then .title="Disproof: A-6"
  elif .number == 7 then .title="Step: A-7.R1.H2"
  elif .number == 8 then .title="PrOoF : A-8"
  elif .number == 9 then .title="Reduce: A-9"
  elif .number == 10 then .title="Formalize: A-10"
  elif .number == 11 then .title="D\u0130sproof: A-11"
  elif .number == 12 then .title="\u017ftatement: A-12"
  else . end' "$ROOT/open" > "$ROOT/revised"
mv "$ROOT/revised" "$ROOT/open"
touch "$ROOT/done/pr.1.$older" "$ROOT/done/pr.2.$older" "$ROOT/done/pr.3.$older" "$ROOT/done/pr.3.$sha"
printf '10\t%s\t1\turl\ttime\tsuccess\tcheck-proof #1\n' "$older" > "$ROOT/prev_inprog.tsv"
printf '12\t%s\t1\turl\ttime\tsuccess\tcheck-proof #2\n' "$sha" > "$ROOT/queue.tsv"
publish_pending
jq -e '["A-4","A-5.R1","A-6","A-7.R1.H2","A-8","A-9","A-10"] as $ids |
       ([.prs[] | select(.pr == 11 or .pr == 12) | .id] == ["D\u0130sproof: A-11","\u017ftatement: A-12"]) and
       (.items | all(.pr != 11 and .pr != 12)) and
       ([.prs, .items] | all([.[] | select(.pr >= 4 and .pr <= 10) | .id] == $ids))' "$ROOT/posted" >/dev/null
jq -e '(.items|map(.pr)|index(1)) != null and (.items|map(.pr)|index(2)) != null and
       (.items|map(.pr)|index(3)) == null and (.prs[0]|has("st")|not) and
       .prs[1].st == "verdict" and .prs[2].st == "rejected"' "$ROOT/posted" >/dev/null
# A cold publisher can recover verified reasons without writing to the queue.
# A truncated recovery retains the prior publication for one retry, and a
# prolonged failure still lets fresh submissions through.
unset FLAKY_PAGE
ACTIONS_ID_TOKEN_REQUEST_URL=https://fixture.invalid; ACTIONS_ID_TOKEN_REQUEST_TOKEN=fixture
rm "$ROOT/posted"
echo '{"pr":3,"reason":"incomplete"}' > "$ROOT/old_publication"
if publish_pending; then exit 1; fi
[[ ! -e "$ROOT/posted" ]]
publish_pending
[[ -s "$ROOT/posted" && ! -e "$ROOT/reasons.recovered.jsonl" ]]
jq -e '.prs[2].st == "rejected" and (.prs[2]|has("reason")|not)' "$ROOT/posted" >/dev/null

# The same PR number and the same head must match independently. Legacy
# journal rows are still readable but cannot acquire a recovery binding.
jq -cn --arg head "$older" '{pr:1,head:$head,reason:"previous revision"}' > "$ROOT/old_publication"
jq -cn --arg head "$sha" '{pr:3,head:$head,reason:"verified older worker"}' >> "$ROOT/old_publication"
echo '{"complete":2}' >> "$ROOT/old_publication"
publish_pending
jq -e --arg h "$sha" '.prs[2].reason=="verified older worker" and .prs[2].reasonHead==$h and
    (.prs[0]|has("reason")|not)' "$ROOT/posted" >/dev/null
[[ $(wc -l < "$ROOT/recovery_calls") -eq 3 ]]
jq -cn --arg head "$sha" '{pr:3,head:$head,reason:"updated feedback"}' >> "$ROOT/reasons.jsonl"
publish_pending
jq -e '.prs[2].reason=="updated feedback"' "$ROOT/posted" >/dev/null
[[ $(wc -l < "$ROOT/recovery_calls") -eq 3 ]]

# A later reviewed revision can have a receipt but no recorded reason yet.
third=$(printf '%040d' 789)
jq -c --arg h "$third" 'if .number==3 then .head=$h else . end' "$ROOT/open" > "$ROOT/new"
mv "$ROOT/new" "$ROOT/open"
touch "$ROOT/done/pr.3.$third"
publish_pending
jq -e '.prs[2].st=="rejected" and (.prs[2]|has("reason")|not)' "$ROOT/posted" >/dev/null
unset ACTIONS_ID_TOKEN_REQUEST_URL ACTIONS_ID_TOKEN_REQUEST_TOKEN
rm "$ROOT/posted"
FAIL_PAGE=1; if publish_pending; then exit 1; fi
[[ ! -e "$ROOT/posted" ]]
FAIL_PAGE=0
if GRAPH_BUDGET=100 publish_pending; then exit 1; fi
[[ ! -e "$ROOT/posted" ]]
touch "$ROOT/budget_low"
if publish_pending; then exit 1; fi
[[ ! -e "$ROOT/posted" ]]
rm -f "$ROOT/budget_low"

# A budget pause retains the snapshot. Only an unavailable index falls back to the full listing.
mkdir -p "$ROOT/base/.github"
touch "$ROOT/base/.github/pending-incremental"
check_index() {
  local rc=0 calls
  rm -f "$ROOT/posted"
  : > "$ROOT/calls"
  publish_pending || rc=$?
  calls=$(paste -sd, "$ROOT/calls")
  [[ $rc == "$1" && $calls == "$2" ]] || {
    echo "expected status $1 and $2, got $rc and $calls" >&2; return 1; }
}
GRAPH_BUDGET=119 check_index 1 census
[[ ! -e "$ROOT/posted" ]]
check_index 0 census,delta,post
jq -e '(.prs|map(.pr)) == [777] and (.items|map(.id)) == ["p-777"]' "$ROOT/posted" >/dev/null
PENDING_ACK=false check_index 1 delta,post
BAD_INDEX=1 check_index 0 delta,page,page,post
jq -e '(.prs|length) == 103 and .prs[0].pr == 1' "$ROOT/posted" >/dev/null
rm "$ROOT/base/.github/pending-incremental"

# The desk's taken list (12 Dec): a "[batch]" pull request counts file by file from the batch job's shared list (only a
# batch still open in the listing), a passed check holds its problem whatever its age, and batchesAt is posted.
printf '{"number":200,"title":"[batch] 2 files","created_at":"2021-01-01","by":"batcher","review":false}\n' >> "$ROOT/open"
cat > "$ROOT/base/tools/taken_batches.sh" <<'SH'
printf '200 batcher 1600000000\n201 gone 1600000000\n' > "$2"
printf '200\tproofs/q-1.lean\n200\tstatements/q-2.lean\n201\tproofs/q-9.lean\n' > "$2.paths"
echo 1765540000 > "$2.at"
SH
publish_pending
jq -e '.batchesAt == "2025-12-12T11:46:40Z" and
       ([.items[] | select(.pr == 200) | [.id, .f, .by]] == [["q-1", "proofs/q-1.lean", "batcher"], ["q-2", "statements/q-2.lean", "batcher"]]) and
       ([.items[] | select(.id == "q-9")] == []) and
       ([.prs[] | select(.pr == 200)] | length) == 1' "$ROOT/posted" >/dev/null
# a failing batch list: published without batch rows nor batchesAt (fail open)
printf 'exit 1\n' > "$ROOT/base/tools/taken_batches.sh"
publish_pending
jq -e '(has("batchesAt")|not) and ([.items[] | select(.pr == 200)] == [])' "$ROOT/posted" >/dev/null
echo 'Complete paginated reports, status precedence, large rejection sets and failed reads passed.'
