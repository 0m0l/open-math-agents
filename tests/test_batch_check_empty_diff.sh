#!/usr/bin/env bash
# tools/batch_check.sh prepare(): a pull request whose merge changes nothing (its file reached main another way, word for
# word) is told so; two files keep the old text. Run: bash tests/test_batch_check_empty_diff.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=commit.gpgsign GIT_CONFIG_VALUE_0=false
sed -n '/^prepare() {/,/^}/p' "$here/tools/batch_check.sh" > "$T/prepare.sh"
[[ -s $T/prepare.sh ]] || { echo "FAIL: prepare() not found" >&2; exit 1; }
judged_commit() { printf '%s' "$1"; }
source "$T/prepare.sh"
WS="$T/ws"; git init -q -b main "$WS"; mkdir -p "$WS/proofs"; g() { git -C "$WS" "$@"; }
echo base > "$WS/README"; g add -A; g commit -qm base; base=$(g rev-parse HEAD)
merge() {   # $1 main's commit, $2 the head: the merge commit GitHub makes (tree: the head's files on top of main's)
  g checkout -q --detach "$1"; g merge -q --no-ff -m merge "$2"; g rev-parse HEAD
}
want() {   # $1 name, $2 merge commit, $3 the reason
  prepare "$T/w" 1 "$2"
  got=$(jq -r '.verdict + " " + .reason' "$T/w/verdict.json")
  [[ $got == "rejected $3" ]] || { echo "FAIL: $1: $got" >&2; exit 1; }
}
one="a pull request must add exactly one file under proofs/, reductions/ or statements/ and change nothing else"
echo p > "$WS/proofs/a.lean"; g add -A; g commit -qm head; head=$(g rev-parse HEAD)
g checkout -q --detach "$base"; mkdir -p "$WS/proofs"; echo p > "$WS/proofs/a.lean"; g add -A; g commit -qm "same file, on main"; main=$(g rev-parse HEAD)
want "nothing changed" "$(merge "$main" "$head")" "already on main: this pull request changes nothing that main does not have"
g checkout -q --detach "$base"; mkdir -p "$WS/proofs"; echo p > "$WS/proofs/a.lean"; echo q > "$WS/proofs/b.lean"; g add -A; g commit -qm two; two=$(g rev-parse HEAD)
g checkout -q --detach "$base"; echo x > "$WS/other"; g add -A; g commit -qm "main moves"; main2=$(g rev-parse HEAD)
want "two files" "$(merge "$main2" "$two")" "$one"
echo "ok: a pull request that changes nothing is told so"
