#!/usr/bin/env bash
# The dispatcher's background read of main (tools/merger_loop.sh main_prefetch_fetch) through GitHub's REST API, after a
# refused Git read and with .github/merger-rest-objects on: the same whole main, for base's own fetch.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
die() { echo "test_merger_main_rest: $1" >&2; cat "$W"/*.log "$W"/new/why >&2 2>/dev/null || :; exit 1; }
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_THIN_PAUSE=0 MERGER_MAIN_PREFETCH_PAUSE=0 GH_STANDIN=$W ROOT=$W/ws; : > "$W/rest.log"
mkdir -p "$W/bin" "$ROOT"
sed -n "/^cat > \"\$fixture\/bin\/gh\"/,/^PY$/p" "$here/tests/test_api_objects.sh" | sed '1d;$d' > "$W/bin/gh"; chmod +x "$W/bin/gh"
eval "$(sed -n '/^main_from_slots() {/,/^}/p;/^main_from_rest() {/,/^}/p;/^main_prefetch_fetch() {/,/^}/p' "$here/tools/merger_loop.sh")"
git init -q -b main "$W/up"; mkdir -p "$W/up/.github" "$W/up/tools" "$W/up/proofs"; cp "$here/tools/api_objects.py" "$W/up/tools/"
echo on > "$W/up/.github/merger-rest-objects"; for i in {1..9}; do echo "$i" > "$W/up/proofs/$i.lean"; done
save() { git -C "$W/up" add -A; GIT_COMMITTER_DATE="@$(( 1700000000 + ++saved )) +0000" git -C "$W/up" commit -qm "$1"; }; saved=0
save one; git clone -q --bare "$W/up" "$W/origin.git"; git clone -q --depth 1 "file://$W/origin.git" "$ROOT/base"
echo two > "$W/up/proofs/2.lean"; save two; git -C "$W/up" push -q "$W/origin.git" main; git clone -q --depth 1 "file://$W/origin.git" "$ROOT/base_1"
echo three > "$W/up/proofs/new.lean"; rm "$W/up/proofs/3.lean"; save three; git -C "$W/up" push -q "$W/origin.git" main; live=$(git -C "$W/up" rev-parse HEAD)
git -C "$ROOT/base" remote set-url origin "file://$W/none.git"   # (Git's read is refused)
export PATH="$W/bin:$PATH"
fetch() { rm -rf "$W/new"; mkdir "$W/new"; main_prefetch_fetch "$W/new" "$1" > "$W/fetch.log" 2>&1; }
fetch "$live" || die "main was not read through REST"
[[ -e $W/new/from-rest && $(git --git-dir="$W/new" rev-parse refs/heads/main) == "$live" ]] || die "not the live main"
grep -q "compare/$(git -C "$ROOT/base_1" rev-parse HEAD)" "$W/rest.log" || die "not from the newest main here"
git -C "$ROOT/base" fetch -q --no-tags --depth 1 "file://$W/new" refs/heads/main || die "base cannot take it"
[[ $(git -C "$ROOT/base" rev-parse FETCH_HEAD) == "$live" && -z $(GIT_NO_LAZY_FETCH=1 git -C "$ROOT/base" rev-list --objects --missing=print --no-walk "$live" | grep '^?') ]] || die "main has holes in base"
git clone -q --depth 1 "file://$W/origin.git" "$ROOT/other"; rm -rf "$ROOT/base/.git"; mv "$ROOT/other/.git" "$ROOT/base/.git"; git -C "$ROOT/base" remote set-url origin "file://$W/none.git"
echo four > "$W/up/proofs/4.lean"; save four; git -C "$W/up" push -q "$W/origin.git" main; live=$(git -C "$W/up" rev-parse HEAD)
# A failed REST read must not be repeated on every Git retry.
echo ON > "$ROOT/base/.github/merger-rest-objects"
: > "$W/rest.log"; echo short > "$W/say"; ! fetch "$live" || die "a list with a file missing was taken"
[[ $(grep -Fxc "git/commits/$live" "$W/rest.log") == 1 ]] || die "expected one REST attempt with ON"
rm "$W/say"
echo query > "$ROOT/base/.github/merger-rest-objects"
: > "$W/rest.log"; touch "$ROOT/budget_low"
! fetch "$live" || die "read with a low budget"
[[ ! -s $W/rest.log ]] || die "REST was asked with a low budget"
rm "$ROOT/budget_low"
fetch "$live" || die "query mode did not read main"
[[ -e $W/new/from-rest && $(git --git-dir="$W/new" rev-parse refs/heads/main) == "$live" ]] || die "wrong main in query mode"
echo off > "$ROOT/base/.github/merger-rest-objects"; : > "$W/rest.log"; ! fetch "$live" || die "read with the switch off"
[[ ! -s $W/rest.log ]] || die "REST was asked with the switch off"
echo on > "$ROOT/base/.github/merger-rest-objects"; ! fetch "" || die "read with no live commit named"
[[ ! -s $W/rest.log ]] || die "REST was asked with no live commit named"
echo "test_merger_main_rest: ok"
