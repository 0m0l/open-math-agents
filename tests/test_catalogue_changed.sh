#!/usr/bin/env bash
# tools/batch_lib.sh catalogue_changed: a statement or proof whose problem's catalogue file (an accepted proposal, or a
# Lean-contract physics problem: tools/lint.py extra problems) changed on main while it was checked is not landed as
# checked, by the site lanes (site_batch.sh plan) or the batch lane (batch_pr.sh). Run: bash tests/test_catalogue_changed.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
fail=0
ok() { echo "ok: $1"; }
bad() { echo "FAIL: $1"; fail=1; }
eval "$(sed -n '/^catalogue_files() {/,/^}/p; /^catalogue_changed() {/,/^}/p; /^root_of() {/p; /^prerequisite_of() {/,/^}/p' "$ROOT/tools/batch_lib.sh")"
ch=$'proofs/other.lean\ncontent/physics/problems/two-qubit-x.json\ncontent/proposals/my-prob.json'
catalogue_changed statements/two-qubit-x.lean "$ch" && ok "physics problem file changed: statement re-checked" || bad "physics statement"
catalogue_changed proofs/two-qubit-x.lean "$ch" && ok "physics problem file changed: proof re-checked" || bad "physics proof"
catalogue_changed statements/my-prob.lean "$ch" && ok "proposal changed: statement re-checked" || bad "proposal"
! catalogue_changed statements/two-qubit.lean "$ch" && ok "another id: not matched (whole name)" || bad "prefix matched"
! catalogue_changed proofs/Erdos1.lean "" && ok "nothing changed: lands" || bad "empty"
! catalogue_changed proofs/two-qubit-x.lean "content/physics/problems/two-qubit-x.json.bak" && ok "whole line only" || bad "partial line"
catalogue_changed reductions/two-qubit-x.R1.lean "$ch" && ok "root reduction: re-checked (root_of)" || bad "root reduction"
catalogue_changed proofs/two-qubit-x.R1.H2.lean "$ch" && catalogue_changed reductions/two-qubit-x.R1.H2.R3.lean "$ch" && ok "steps and nested reductions map to the root" || bad "nested"
[[ $(catalogue_files proofs/my-prob.R2.H1.lean) == $'content/proposals/my-prob.json\ncontent/physics/problems/my-prob.json' ]] && ok "catalogue_files: both files of the root" || bad "catalogue_files"
grep -q 'statements/\* || $p == reductions/\* || $p == proofs/\* ]] && catalogue_changed "$p" "$changed"; then' "$ROOT/tools/site_batch.sh" && ok "site lanes: reductions guarded too" || bad "site reductions"
grep -q 'statements/\* || $p == reductions/\* || $p == proofs/\* ]] && catalogue_changed "$p" "$changed"; then' "$ROOT/tools/batch_pr.sh" && ok "batch lane: reductions guarded too" || bad "batch reductions"
grep -q 'changed=$("${G\[@\]}" diff --no-renames --name-only "$START" "$live") || {' "$ROOT/tools/batch_pr.sh" && ok "batch lane: no renames, a failed diff lands nothing" || bad "batch diff"
grep -qF 'p=${PATHS[$i]}; printf '"'%s\\n'"' "$p"; catalogue_files "$p"' "$ROOT/tools/site_batch.sh" && grep -qF 'grep -qxF -f "$BC/plan.watch" <<< "$ch"' "$ROOT/tools/site_batch.sh" &&
  (( $(grep -cE '^  plan_holds "\$(LIVE|KEPT_ON)" ' "$ROOT/tools/site_batch.sh") == 2 )) && ok "retip and a kept plan watch the catalogue files" || bad "retip watch"
grep -q 'watch+=$.\\n."$p"$.\\n."$(catalogue_files "$p")"' "$ROOT/tools/batch_lib.sh" && ok "group_rebase watches the catalogue files" || bad "group_rebase watch"

# real trees: r_ctx_same (the checking server's env_commit vs main and START) and accept_admit
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
git init -q -b main "$t"; mkdir -p "$t/statements" "$t/content/physics/problems" "$t/tools"
echo s > "$t/statements/foo.lean"; echo '{"verify":"lean"}' > "$t/content/physics/problems/foo.json"; echo l > "$t/tools/lint.py"
git -C "$t" add -A; git -C "$t" -c user.name=t -c user.email=t@t commit -qm a; c0=$(git -C "$t" rev-parse HEAD)
echo '{"verify":"certified"}' > "$t/content/physics/problems/foo.json"; git -C "$t" -c user.name=t -c user.email=t@t commit -qam b; c1=$(git -C "$t" rev-parse HEAD)
git -C "$t" mv content/physics/problems/foo.json content/physics/problems/bar.json; git -C "$t" -c user.name=t -c user.email=t@t commit -qm c; c2=$(git -C "$t" rev-parse HEAD)
G=(git -C "$t"); BLOB=(); proof_rules=(tools/lint.py)
eval "$(sed -n '/^r_blob() {/,/^}/p; /^r_ctx_same() {/,/^}/p' "$ROOT/tools/site_batch_remote.sh")"
eval "$(sed -n '/^accept_admit() {/,/^}/p; /^index_of() {/p; /^on_tree() {/p' "$ROOT/tools/site_batch.sh")"
tree_ready() { return 0; }; index_of() { return 1; }; land_stop_at() { return 1; }; flagged_on() { return 1; }; headers_kept() { return 0; }
on_tree() { local o; o=$("${G[@]}" ls-tree "$1" -- "$2") || return 2; [[ -n $o ]]; }
N=1; PATHS=(reductions/foo.R1.lean); KIND=(reductions); declare -A ENVC=()
ENVC[0]=$c0; START=$c0; r_ctx_same 0 "$c0"; [[ $? == 0 ]] && ok "r_ctx_same: same catalogue: 0" || bad "r_ctx_same same"
r_ctx_same 0 "$c1"; [[ $? == 1 ]] && ok "r_ctx_same: contract changed after the server's check: 1 (checked again)" || bad "r_ctx_same changed"
ENVC[0]=$c1; r_ctx_same 0 "$c1"; [[ $? == 3 ]] && ok "r_ctx_same: server saw a contract that reached main after START: 3" || bad "r_ctx_same start"
ENVC[0]=$c1; START=$c1; r_ctx_same 0 "$c2"; [[ $? == 1 ]] && ok "r_ctx_same: catalogue file renamed away: 1" || bad "r_ctx_same rename"
[[ $(accept_admit 0 "$c0" "$c0") == ok ]] && ok "accept_admit: same catalogue: ok" || bad "admit ok: $(accept_admit 0 "$c0" "$c0")"
[[ $(accept_admit 0 "$c0" "$c1") == catalogue_changed && $(accept_admit 0 "$c1" "$c2") == catalogue_changed ]] && ok "accept_admit: changed or removed contract: catalogue_changed" || bad "admit changed"
# verdict_one.sh catalogue_reset: a reused slot drops a catalogue file main deleted (checkout <c> -- <dir> is overlay)
w=$(mktemp -d); mkdir -p "$w/base/content/physics/problems" "$w/base/content/proposals"
git init -q -b main "$w/base"; echo '{}' > "$w/base/content/physics/problems/foo.json"; echo '{}' > "$w/base/content/proposals/bar.json"
git -C "$w/base" add -A; git -C "$w/base" -c user.name=t -c user.email=t@t commit -qm a
git -C "$w/base" rm -q content/physics/problems/foo.json; mkdir -p "$w/base/content/physics/problems"; echo '{}' > "$w/base/content/physics/problems/baz.json"; git -C "$w/base" add -A
git -C "$w/base" -c user.name=t -c user.email=t@t commit -qm b; m2=$(git -C "$w/base" rev-parse HEAD)
git -C "$w/base" checkout -q HEAD~1 -- content/physics/problems   # (the slot as an earlier lint left it: foo.json back)
eval "$(sed -n '/^catalogue_reset() {/,/^}/p' "$ROOT/tools/verdict_one.sh")"
( cd "$w" && catalogue_reset git && git -C base checkout -q "$m2" -- content/proposals content/physics/problems )
[[ ! -e $w/base/content/physics/problems/foo.json && -e $w/base/content/physics/problems/baz.json && -e $w/base/content/proposals/bar.json ]] &&
  [[ -z $(git -C "$w/base" ls-files content/physics/problems/foo.json) ]] && ok "catalogue_reset: a file main deleted is gone from the slot (disk and index)" || bad "catalogue_reset"
rm -rf "$w"
# the single-PR merger: verdict_one.sh catalogue_pin (from the slot's tree), git_merge.sh catalogue_pin_ok on the main
# it builds on, catalogue_pin_physics (checked on the main it lands on, never through the merge API)
eval "$(sed -n '/^catalogue_pin() {/,/^}/p' "$ROOT/tools/verdict_one.sh")"
eval "$(sed -n '/^catalogue_pin_ok() {/,/^}/p; /^catalogue_pin_physics() {/,/^}/p' "$ROOT/tools/git_merge.sh")"
w=$(mktemp -d); mkdir -p "$w/base/content/physics/problems"; echo '{"verify":"lean"}' > "$w/base/content/physics/problems/foo.json"
pin=$(cd "$w" && FPATH=reductions/foo.R1.H2.R1.lean catalogue_pin)
fb=$(git hash-object "$w/base/content/physics/problems/foo.json")
[[ $pin == "content/proposals/foo.json=- content/physics/problems/foo.json=$fb" ]] && ok "catalogue_pin: both files of the root, from the slot" || bad "catalogue_pin: $pin"
G="git -C $t"
OMA_CATALOGUE_PIN="content/proposals/foo.json=- content/physics/problems/foo.json=$(git -C "$t" rev-parse "$c0:content/physics/problems/foo.json")"
catalogue_pin_ok "$c0" && ! catalogue_pin_ok "$c1" && ! catalogue_pin_ok "$c2" && ok "catalogue_pin_ok: same main lands; a changed or removed contract does not" || bad "catalogue_pin_ok"
catalogue_pin_physics && ok "catalogue_pin_physics: a physics problem's file is known by its pin" || bad "pin physics"
OMA_CATALOGUE_PIN=unknown; ! catalogue_pin_ok "$c0" && catalogue_pin_physics && ok "catalogue_pin unknown: never lands" || bad "pin unknown"
OMA_CATALOGUE_PIN="content/proposals/x.json=- content/physics/problems/x.json=-"; ! catalogue_pin_physics && catalogue_pin_ok "$c1" && ok "a maths file: grouped as before" || bad "pin maths"
unset OMA_CATALOGUE_PIN; catalogue_pin_ok "$c1" && ok "no pin (an older caller): no change" || bad "no pin"
grep -q 'catalogue_pin_ok "$MAIN" || fail' "$ROOT/tools/git_merge.sh" && grep -q 'OMA_CATALOGUE_PIN="$OMA_CATALOGUE_PIN"' "$ROOT/tools/verdict_one.sh" &&
  grep -q 'never goes through the merge API' "$ROOT/tools/verdict_one.sh" && ok "merger: wired (merge_alone, the call, no merge API)" || bad "merger wiring"
rm -rf "$w"
grep -q 'catalogue_changed "$p" "$changed"; then' "$ROOT/tools/site_batch.sh" && ok "site lanes: wired in plan" || bad "site_batch.sh wiring"
grep -q 'catalogue_changed "$p" "$changed"; then' "$ROOT/tools/batch_pr.sh" && ok "batch lane: wired" || bad "batch_pr.sh wiring"
(( fail == 0 )) && echo "catalogue_changed: all checks passed"
exit $fail
