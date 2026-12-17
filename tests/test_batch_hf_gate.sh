#!/usr/bin/env bash
# Synthetic main, no network, no Lean. Exercise the hook independently of signatures.
set -euo pipefail
unset BATCH_HF_HOLD BATCH_HF_CAMPAIGN_SHA256 BATCH_HF_INDEX_SHA256 BATCH_HF_LOCAL_HOLD
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
export BC="$T/bc" WS="$T/ws" BATCH_CENSUS="$T/census" SHARD=0 SHARDS=1 LANES=1 OMA_FC="$T/fc"
mkdir -p "$BC" "$WS/tools" "$BATCH_CENSUS"
cp "$repo/tools/batch_routes.py" "$WS/tools/"
source <(sed '/^case "$CMD" in/,$d' "$repo/tools/batch_check.sh")
H=$(printf '%040d' 1)
M=$(printf '%040d' 2)
W="$T/work"
git init -q "$WS"
# Remote receipts require an audited checkout. Use the actual switch and
# stop lookup rather than mocking the worker's readiness check.
mkdir -p "$WS/.github"
printf 'shadow\n' > "$WS/.github/land-audit"
git -C "$WS" add .github/land-audit
git -C "$WS" -c user.name=test -c user.email=t@example.org commit --allow-empty -qm base
BASE=$(git -C "$WS" rev-parse HEAD)
export HF_TEST_BASE="$BASE" HF_TEST_HEAD="$H" HF_TEST_MERGE="$M" HF_TEST_LOG="$T/calls"
cat > "$WS/tools/hf_gate.py" <<'PY'
import os, sys, json
from pathlib import Path
w,p,h,ws,fc,m,mode,partial=sys.argv[1:]
assert p=='42' and ws==os.environ['WS'] and fc==os.environ['OMA_FC']
assert m==os.environ['HF_TEST_MERGE']
assert (Path(w)/'hf_base').read_text().strip()==os.environ['HF_TEST_BASE']
with open(os.environ['HF_TEST_LOG'],'a') as log:
    print(mode,partial,file=log)
if h!=os.environ['HF_TEST_HEAD']:sys.exit(10)
kind=os.environ.get('HF_TEST_KIND','hold')
if kind=='hold':sys.exit(20)
if kind=='error':sys.exit(1)
lint=json.loads((Path(w)/'lint.json').read_text())
lint.update(verdict='accepted',reason='',checker='remote')
if kind=='wrong':lint['file']='proofs/other.lean'
if kind=='reject':lint['verdict']='rejected'
if kind=='twice':print(json.dumps(lint))
print(json.dumps(lint))
PY
fixture() {
  local d=$1
  mkdir -p "$d/root/tools"
  cp "$WS/tools/hf_gate.py" "$d/root/tools/"
  printf '%s' 'proofs/a.lean' > "$d/file"
  printf '%s\n' '{"file":"proofs/a.lean","ok":true,"errors":[],"type":"proof"}' > "$d/lint.json"
  printf ' 42 1001 \n' > "$d/root/tools/hf_scope.txt"
}
expect() {
  local rc=0
  hf_route "$W" "$2" "$3" "$M" "$4" "$5" || rc=$?
  [[ $rc == "$1" ]] || { echo "unexpected route $rc for $*" >&2; exit 1; }
  if (( rc )); then [[ ! -e "$W/verdict.json" ]]; else jq -e '.verdict == "accepted" and .checker == "remote"' "$W/verdict.json" >/dev/null; fi
}
fixture "$W"
expect 10 4 "$H" worker 0
expect 10 142 "$H" worker 0
: > "$W/root/tools/hf_scope.txt"
expect 10 42 "$H" worker 0
# An entire batch shares separators. Verify both ends and every inner entry.
(
  export BATCH_HF_HOLD='|'
  for n in {41..56}; do BATCH_HF_HOLD+="$n@$(printf '%040x' "$n")|"; done
  for n in {41..56}; do
    rev=$(printf '%040x' "$n")
    expect 20 "$n" "$rev" worker 0
    expect 10 "$n" "$H" worker 0
    expect 10 "1$n" "$rev" worker 0
    expect 10 "$n" "$(printf '%040x' "$((n + 1))")" worker 0
  done
  [[ ! -e $HF_TEST_LOG ]]
)
# A run-level hold protects the exact head even during propagation or a checkout refresh.
export BATCH_HF_HOLD="|99@$M|42@$H|"
for mode in worker early solo single; do expect 20 42 "$H" "$mode" 0; done
expect 10 142 "$H" worker 0
expect 10 42 "$M" worker 0
rm "$W/root/tools/hf_scope.txt"
expect 20 42 "$H" worker 0
fixture "$W"
HF_TEST_KIND=ok expect 20 42 "$H" worker 1
[[ ! -e $HF_TEST_LOG ]]
touch "$BC/main-refresh-failed"
HF_TEST_KIND=ok expect 20 42 "$H" worker 0
[[ ! -e $W/remote.accept && ! -e $HF_TEST_LOG ]]
rm "$BC/main-refresh-failed"
HF_TEST_KIND=ok expect 0 42 "$H" worker 0
[[ $(<"$W/remote.accept") == "$BASE" ]]
  rm "$W/remote.accept" "$W/verdict.json" "$HF_TEST_LOG"
BATCH_HF_HOLD="|42@$M|" expect 20 42 "$M" worker 0
rm "$HF_TEST_LOG"
unset BATCH_HF_HOLD
[[ ! -e $HF_TEST_LOG ]]
fixture "$W"
expect 10 42 "$M" worker 0
for kind in hold error wrong reject twice; do HF_TEST_KIND=$kind expect 20 42 "$H" worker 0; done
HF_TEST_KIND=ok expect 20 42 "$H" worker 1
for mode in worker early solo single; do
  HF_TEST_KIND=ok expect 0 42 "$H" "$mode" 0
  [[ $(<"$W/remote.accept") == "$BASE" ]]
  rm "$W/remote.accept" "$W/verdict.json"
done
rm "$W/root/tools/hf_gate.py"
expect 20 42 "$H" worker 0

# A pending older head blocks its file only. After expiry the same oldest
# filing is selected again. A new head is independent of the old hold.
declare -a LANE_ITEM=()
printf '42 %s m1\n43 %s m2\n44 %s m3\n' "$H" "$M" "$H" > "$BC/open.txt"
printf 'm1\t%s\t1\t1\tproofs/a.lean\t1\nm2\t%s\t2\t1\tproofs/a.lean\t1\nm3\t%s\t3\t1\tproofs/b.lean\t1\n' \
    "$H" "$M" "$H" > "$BC/meta.tsv"
[[ $(pick 2) == "42 $H m1" ]]
# Receipt delivery can only use an ordinary, currently available filing.
(
  export BATCH_HF_HOLD="|43@$M|"
  [[ -z $(pick 0 receipt) ]]   # 42 filed first on this same path
  export BATCH_HF_HOLD="|42@$H|"
  [[ $(pick 0 receipt) == "42 $H m1" && $(pick 0) == "44 $H m3" ]]
  printf '%s\n42\t%s\n' "$(date -u +%s)" "$H" > "$BATCH_CENSUS/green-queue.tsv"
  [[ -z $(pick 0 receipt) && -z $(pick 2 receipt) ]]
  rm "$BATCH_CENSUS/green-queue.tsv"
  printf '1970-01-01T00:15:02Z\n' > "$BATCH_CENSUS/cursor"
  BATCH_HF_HOLD="|44@$H|"
  [[ -z $(pick 0 receipt) && $(pick 1) == "42 $H m1" ]]
  BATCH_HF_HOLD="|42@$H|"
  [[ $(pick 0 receipt) == "42 $H m1" ]]
  rm "$BATCH_CENSUS/cursor"
  printf '42\t%s\t1\n' "$H" > "$BC/recheck.tsv"
  [[ -z $(pick 0 receipt) && $(pick 0) == "44 $H m3" ]]
  rm "$BC/recheck.tsv"
  mkdir "$BC/hf-record.42.$H"
  [[ $(pick 0 receipt) == "42 $H m1" ]]
  echo damaged > "$BC/hf-record.42.$H/committed"
  [[ -z $(pick 0 receipt) && $(pick 0) == "44 $H m3" ]]
  rm "$BC/hf-record.42.$H/committed"
  rmdir "$BC/hf-record.42.$H"
  LANE_ITEM[1]="43 $M m2"
  [[ -z $(pick 0 receipt) ]]
  unset "LANE_ITEM[1]"
  printf '42\t%s\n' "$H" > "$BC/reviewed.tsv"
  [[ -z $(pick 0 receipt) ]]
  rm "$BC/reviewed.tsv"
  printf '42\t%s\t1\tfailed\n' "$H" > "$BC/done.tsv"
  [[ -z $(pick 0 receipt) ]]
  : > "$BC/done.tsv"
  printf '42\t%s\n' "$H" > "$BC/deferred.tsv"
  [[ -z $(pick 0 receipt) ]]
  rm "$BC/deferred.tsv"
  export BATCH_HF_MODE=reuse BATCH_HF_CAMPAIGN_SHA256="$(printf '%064x' 1)"
  export BATCH_DESCRIBE_MAX=2
  printf '1 %s a\n2 %s b\n42 %s c\n42 %s d\n' "$H" "$M" "$M" "$H" > "$BC/new.txt"
  describe_window
  [[ $(cat "$BC/new.txt") == "$(printf '1 %s a\n2 %s b\n42 %s d' "$H" "$M" "$H")" ]]
  # Missing packet, mismatched head, read error and local early verdict are
  # all non-decisions. The receipt opportunity never enters a Lean lane.
  prepare() { fixture "$1"; : > "$1/root/tools/hf_scope.txt"; return "${PREPARE_RC:-1}"; }
  sandbox() { touch "$T/compiled"; }
  record() { touch "$T/record"; }
  sed "s/ m1$/ $M/" "$BC/open.txt" > "$T/known"
  mv "$T/known" "$BC/open.txt"
  sed "s/^m1/$M/" "$BC/meta.tsv" > "$T/known"
  mv "$T/known" "$BC/meta.tsv"
  for kind in hold wrong reject error; do
    HF_TEST_KIND=$kind hf_delivery_tick
    [[ -s $BC/hf-wait.tsv && ! -e $T/compiled && ! -e $T/record ]]
    : > "$BC/hf-wait.tsv"
  done
  PREPARE_RC=0 HF_TEST_KIND=ok hf_delivery_tick
  [[ -s $BC/hf-wait.tsv && ! -e $T/compiled && ! -e $T/record ]]
  : > "$BC/hf-wait.tsv"
  sed "s/ $M$/ m1/" "$BC/open.txt" > "$T/known"
  mv "$T/known" "$BC/open.txt"
  sed "s/^$M/m1/" "$BC/meta.tsv" > "$T/known"
  mv "$T/known" "$BC/meta.tsv"
)
hf_hold 42 "$H" "$W"
[[ $(pick 2) == "44 $H m3" && ! -s $BC/done.tsv && ! -s $BC/verdicts.jsonl ]]
sed 's/ m1$/ refreshed/' "$BC/open.txt" > "$T/refresh"
mv "$T/refresh" "$BC/open.txt"
[[ $(pick 2) == "44 $H m3" ]]
sed 's/ refreshed$/ m1/' "$BC/open.txt" > "$T/refresh"
mv "$T/refresh" "$BC/open.txt"
printf '42\t%s\t1\n' "$H" > "$BC/hf-wait.tsv"
[[ $(pick 2) == "42 $H m1" ]]
hf_hold 42 "$M" "$W"
[[ $(pick 2) == "42 $H m1" ]]

# Indexed runs never dispatch a held revision to a different owner. All
# normal ordering, settled, green, review and active-lane checks still apply.
(
  fixture "$W"
  : > "$W/root/tools/hf_scope.txt"
  export BATCH_HF_HOLD="|42@$H|43@$M|44@$H|" BATCH_HF_MODE=reuse
  export BATCH_HF_INDEX_SHA256="$(printf '%064x' 8)" BATCH_HF_LOCAL_HOLD="|43@$M|"
  [[ -z $(pick 0 receipt) ]]
  HF_TEST_KIND=ok expect 20 42 "$H" worker 0
  export BATCH_HF_LOCAL_HOLD="|42@$H|"
  BATCH_HF_CAMPAIGN_SHA256="$BATCH_HF_INDEX_SHA256" HF_TEST_KIND=ok expect 20 42 "$H" worker 0
  HF_TEST_KIND=ok expect 0 42 "$H" worker 0
  [[ $(<"$W/remote.accept") == "$BASE" ]]
  rm "$W/remote.accept" "$W/verdict.json"
  [[ $(pick 0 receipt) == "42 $H m1" ]]
  printf '%s\n42\t%s\n' "$(date -u +%s)" "$H" > "$BATCH_CENSUS/green-queue.tsv"
  [[ -z $(pick 0 receipt) ]]
  rm "$BATCH_CENSUS/green-queue.tsv"
  LANE_ITEM[1]="43 $M m2"
  [[ -z $(pick 2 receipt) ]]
  unset "LANE_ITEM[1]"
  printf '42\t%s\n' "$H" > "$BC/reviewed.tsv"
  [[ -z $(pick 0 receipt) ]]
  rm "$BC/reviewed.tsv"
  printf '1970-01-01T00:15:02Z\n' > "$BATCH_CENSUS/cursor"
  BATCH_HF_LOCAL_HOLD="|44@$H|"
  [[ -z $(pick 0 receipt) ]]
  rm "$BATCH_CENSUS/cursor"
  # 42 was already tried, 43 is a later filing on that same file. 44
  # must get its own first opportunity before a second attempt on 42.
  export BATCH_HF_LOCAL_HOLD="$BATCH_HF_HOLD"
  printf '42\t%s\t1\tproofs/a.lean\n' "$H" > "$BC/hf-wait.tsv"
  [[ $(pick 0 receipt) == "44 $H m3" && $(pick 2) == "42 $H m1" ]]
  printf '44\t%s\t2\tproofs/b.lean\n' "$H" >> "$BC/hf-wait.tsv"
  [[ $(pick 0 receipt) == "42 $H m1" ]]
  : > "$BC/hf-wait.tsv"
)
# Only a local exact head can extend the ordinary 400 rows. A malformed
# remainder cannot suppress or reorder any ordinary row.
(
  export BC="$T/windows" BATCH_HF_MODE=reuse BATCH_HF_INDEX_SHA256="$(printf '%064x' 8)"
  export BATCH_HF_HOLD='|' BATCH_HF_LOCAL_HOLD='|'
  mkdir "$BC"
  for ((n=1; n<=500; n++)); do
    printf '%d %040x %040x\n' "$n" "$n" "$((n+1000))"
    if (( n>400 )); then
      printf -v head '%040x' "$n"
      BATCH_HF_HOLD+="$n@$head|"
      if (( n>452 )); then BATCH_HF_LOCAL_HOLD+="$n@$head|"; fi
    fi
  done > "$BC/all"
  head -n 400 "$BC/all" > "$BC/ordinary"
  verify_window() {
    : > "$BC/describe_tried.txt"
    describe_window
    head -n 400 "$BC/new.txt" | cmp - "$BC/ordinary"
    [[ $(wc -l < "$BC/new.txt") -eq $1 ]]
  }
  cp "$BC/all" "$BC/new.txt"; verify_window 448
  tail -n 48 "$BC/new.txt" | cmp - <(tail -n 48 "$BC/all")
  cp "$BC/all" "$BC/new.txt"; BATCH_HF_LOCAL_HOLD='|' verify_window 400
  cp "$BC/all" "$BC/new.txt"; BATCH_HF_LOCAL_HOLD="$BATCH_HF_HOLD" verify_window 400
  cp "$BC/all" "$BC/new.txt"; BATCH_HF_HOLD="|499@$(printf '%040x' 499)|500@$M|" verify_window 401
  cp "$BC/all" "$BC/new.txt"; tail -1 "$BC/all" >> "$BC/new.txt"; verify_window 400
  cp "$BC/all" "$BC/new.txt"; echo '501 invalid' >> "$BC/new.txt"; verify_window 400
)
# Bound bursts even on a busy runner. Yield to completed lanes, shutdown,
# empty eligibility or the original one-packet mode.
(
  declare -A LANE_PID=([1]=$$)
  export BC="$T/burst" BATCH_HF_INDEX_SHA256="$(printf '%064x' 8)"
  mkdir "$BC"
  BATCH_DEADLINE=$(( EPOCHSECONDS + 60 ))
  busy() { echo "${ACTIVE:-1}"; }
  hf_delivery_tick() { HF_RECEIPT_SELECTED=${AVAILABLE:-1}; count=$(( count+1 )); }
  check_wave() { count=0; hf_delivery_wave; [[ $count == "$1" ]]; }
  check_wave 4
  AVAILABLE=0 check_wave 1
  ACTIVE=0 check_wave 1
  BATCH_HF_INDEX_SHA256='' check_wave 1
  LANE_PID[1]=999999999
  check_wave 1
  LANE_PID[1]=$$
  touch "$BC/stop"; check_wave 1
)
# Drive the actual worker. A hold creates no verdict, a verified acceptance
# reaches record exactly once, and neither path starts the original sandbox.
export BATCH_DEADLINE=$(( $(date +%s) + 60 ))
read_open_refs() { return 1; }
refresh_worker_main() { return 1; }
load_worker_routes() { DESCRIBE_MORE=0; }
prepare() { fixture "$1"; return 1; }
pick() { if [[ ! -e $BC/picked ]]; then touch "$BC/picked"; echo "42 $HF_TEST_HEAD $HF_TEST_MERGE"; else touch "$BC/stop"; fi; }
sandbox() { touch "$T/compiled"; }
record() { [[ $5 == hf && $(<"$1/remote.accept") == "$BASE" ]] || return 1; RECORDED=1; jq -e '.verdict=="accepted" and .checker=="remote"' "$1/verdict.json" >> "$T/record"; }
sleep() { :; }
# Neither a checkout mismatch nor a short-circuit local result is publishable for a held head.
(
  export BATCH_HF_HOLD="|42@$H|"
  prepare() { fixture "$1"; rm "$1/root/tools/hf_scope.txt"; return 1; }
  worker
  [[ ! -e $T/record && ! -e $T/compiled && ! -s $BC/done.tsv && ! -s $BC/verdicts.jsonl ]]
  rm "$BC/stop" "$BC/picked"
  prepare() { fixture "$1"; return 0; }
  worker
  [[ ! -e $T/record && ! -e $T/compiled && ! -s $BC/done.tsv && ! -s $BC/verdicts.jsonl ]]
  rm "$BC/stop" "$BC/picked"
)
HF_TEST_KIND=hold worker
[[ ! -e $T/record && ! -e $T/compiled && ! -s $BC/done.tsv && ! -s $BC/verdicts.jsonl ]]
rm "$BC/stop" "$BC/picked"
HF_TEST_KIND=ok worker
[[ $(cat "$T/record") == true && ! -e $T/compiled ]]
# An actual [batch] PR gets a hold before its first synthetic commit. A
# site sequence with the same integer does not pass through this route.
mkdir -p "$T/multi/tools"
cp "$repo/tools/batch_pr.sh" "$T/multi/tools/"
: > "$T/multi/tools/batch_lib.sh"
cat > "$T/multi/tools/gh_get.sh" <<'STUB'
gh_get() {
  jq -n --arg head "$HF_TEST_HEAD" \
    '{state:"open",title:"[batch] fixture",user:{login:"fixture"},base:{ref:"main"},head:{sha:$head}}' > "$2"
}
STUB
printf '42\n' > "$T/multi/tools/hf_scope.txt"
jq -n --arg head "$H" '{cases:{"42":{head:$head}}}' > "$T/multi/tools/hf_campaign.json"
rc=0
REPO=test/repo BC="$T/multi-work" bash "$T/multi/tools/batch_pr.sh" 42 2> "$T/multi.log" || rc=$?
[[ $rc == 75 ]] && grep -q 'HF review pending' "$T/multi.log" || exit 1
rm "$T/multi/tools/hf_scope.txt" "$T/multi/tools/hf_campaign.json"
rc=0
BATCH_HF_HOLD="|42@$H|" REPO=test/repo BC="$T/multi-work" bash "$T/multi/tools/batch_pr.sh" 42 2> "$T/multi.log" || rc=$?
[[ $rc == 75 ]] && grep -q 'HF review pending' "$T/multi.log" || exit 1
grep -Fq 'vars.BATCH_HF_HOLD' "$repo/.github/workflows/check-proof.yml"
grep -Fq 'github.event.pull_request.head.sha' "$repo/.github/workflows/check-proof.yml"
grep -Fq 'BATCH_HF_HOLD:' "$repo/.github/workflows/batch-pr.yml"
grep -Fq 'BATCH_HF_HOLD:' "$repo/.github/workflows/batch-check.yml"
grep -Fq 'vars.BATCH_HF_CAMPAIGN_SHA256' "$repo/.github/workflows/batch-check.yml"
echo "HF gate routes, fail-closed holds, priority and worker reuse passed."
