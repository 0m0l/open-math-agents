#!/usr/bin/env bash
# tools/site_batch.sh tree_ready: in a tree-less clone (the rented work job's), a commit's whole tree is fetched in one
# request and then read without lazy fetches (GIT_NO_LAZY_FETCH, as r_blob); noted in $BC (a second call fetches
# nothing); a failed fetch is noted and not tried again; in a blob-less clone, no fetch at all
set -uo pipefail
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf -- "$fx"' EXIT
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$(( FAILS + 1 )); }
eval "$(sed -n '/^tree_ready() {/,/^}/p' "$here/tools/site_batch.sh")"
declare -F tree_ready > /dev/null || { echo "tree_ready not found in tools/site_batch.sh" >&2; exit 2; }
git init -q --bare -b main "$fx/o.git"; git -C "$fx/o.git" config uploadpack.allowFilter true
git -C "$fx/o.git" config uploadpack.allowAnySHA1InWant true   # (GitHub serves a reachable tree by id: checked 9 Dec)
git init -q -b main "$fx/s"; mkdir -p "$fx/s/proofs/a/b" "$fx/s/statements"
echo p > "$fx/s/proofs/a/b/x.lean"; echo s > "$fx/s/statements/y.lean"
git -C "$fx/s" add -A && git -C "$fx/s" commit -qm one && git -C "$fx/s" push -q "file://$fx/o.git" main 2>/dev/null || exit 2
echo p2 > "$fx/s/proofs/a/b/z.lean"; git -C "$fx/s" add -A && git -C "$fx/s" commit -qm two || exit 2
echo p3 > "$fx/s/proofs/a/b/w.lean"; git -C "$fx/s" add -A && git -C "$fx/s" commit -qm three && git -C "$fx/s" push -q "file://$fx/o.git" main 2>/dev/null || exit 2
git clone -q --filter=tree:0 --no-checkout "file://$fx/o.git" "$fx/w" 2>/dev/null || exit 2
WS="$fx/w"; G=(git -C "$WS"); BC="$fx/bc"; mkdir -p "$BC"; deadline=0
# (a commit other than main's tip: its tree is asked for by id, nothing of HEAD's fetched instead; the fetches counted)
c=$(git -C "$fx/w" rev-parse origin/main~1)
GIT_NO_LAZY_FETCH=1 git -C "$fx/w" ls-tree "$c" -- proofs/a/b/z.lean > /dev/null 2>&1 && fail "the tree-less clone already had the tree"
export GIT_TRACE2_EVENT="$fx/trace"
tree_ready "$c" || fail "tree_ready failed in a tree-less clone"
o=$(GIT_NO_LAZY_FETCH=1 git -C "$fx/w" ls-tree "$c" -- proofs/a/b/z.lean 2>/dev/null) && [[ $o == *" blob "* ]] || fail "the tree not readable after tree_ready: $o"
ls "$BC"/tree-ready.*.ok > /dev/null 2>&1 || fail "not noted"
unset GIT_TRACE2_EVENT
n=$(grep -c '"argv":\["git-upload-pack\|"argv":\["git","upload-pack\|upload-pack' "$fx/trace" 2>/dev/null); (( n >= 1 )) || fail "no fetch seen"
GIT_NO_LAZY_FETCH=1 git -C "$fx/w" ls-tree origin/main -- proofs/a/b/w.lean > /dev/null 2>&1 && fail "HEAD's tree was fetched too (want the asked tree only)"
# (noted: a second call fetches nothing, even with origin gone)
mv "$fx/o.git" "$fx/o.gone"; tree_ready "$c" || fail "a noted tree fetched again"
# (a fetch that fails: 1, noted, not tried again)
c1=$(git -C "$fx/w" rev-parse origin/main~2)
tree_ready "$c1" && fail "tree_ready succeeded with origin gone"
ls "$BC"/tree-ready.*."$c1".bad > /dev/null 2>&1 || fail "a failed fetch not noted"
mv "$fx/o.gone" "$fx/o.git"; tree_ready "$c1" && fail "a failed fetch tried again"
# (a blob-less clone: every tree here, no fetch)
git clone -q --filter=blob:none --no-checkout "file://$fx/o.git" "$fx/b" 2>/dev/null
WS="$fx/b"; G=(git -C "$WS"); rm -rf "$BC"; mkdir -p "$BC"
mv "$fx/o.git" "$fx/o.gone"; tree_ready "$(git -C "$fx/b" rev-parse origin/main~1)" || fail "a blob-less clone needed a fetch"
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "tree_ready: all checks passed"
