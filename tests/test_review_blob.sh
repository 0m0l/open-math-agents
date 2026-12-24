#!/usr/bin/env bash
# The review files read in a blob-less clone (tools/batch_lib.sh review_blob, flags_of, flagged_on): with Git; when Git's
# read hangs or is refused, cut in time and read over REST, used only when its Git id is the one asked for; read by
# neither: unknown (2), never "not flagged". No network.
# Run: bash tests/test_review_blob.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
REAL=$(command -v git); O=$T/o.git; git init -q --bare -b main "$O"; git -C "$O" config uploadpack.allowFilter true; git -C "$O" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$T/s"; mkdir -p "$T/s/content" "$T/s/.github"
put() { git -C "$T/s" add -A; git -C "$T/s" commit -qm "$1"; git -C "$T/s" push -q "$O" main; }
echo '{"flagged": {"held": {"why": "x"}}}' > "$T/s/content/open_review.json"; echo '{"flagged": {}}' > "$T/s/content/community_review.json"; put one
one=$(git -C "$T/s" rev-parse HEAD); echo off > "$T/s/.github/lanes-rest-off"; put off; off=$(git -C "$T/s" rev-parse HEAD)
mkdir -p "$T/bin" "$T/root"
# git: a read that may fetch a file hangs ($T/hang) or is refused ($T/refuse); gh: the blob of the seed, or what $T/rest says
cat > "$T/bin/git" <<E2
#!/usr/bin/env bash
if [[ " \$* " == *" cat-file "* && \${GIT_NO_LAZY_FETCH:-} != 1 ]]; then
  [[ ! -e $T/hang ]] || sleep 60; [[ ! -e $T/refuse ]] || { echo "error: 429" >&2; exit 128; }
fi
exec $REAL "\$@"
E2
cat > "$T/bin/gh" <<E2
#!/usr/bin/env bash
echo "\$2" >> $T/calls
case \$(cat $T/rest) in good) exec $REAL -C $T/s cat-file blob "\${2##*/}" ;; wrong) echo '{"flagged": {}}   ' ;; hang) sleep 60 ;; *) echo refused >&2; exit 1 ;; esac
E2
chmod +x "$T/bin/git" "$T/bin/gh"; export PATH="$T/bin:$PATH"; hash -r
REPO=o/r ROOT=$T/root BC=$T/bc WS=$T/ws; source "$here/tools/batch_lib.sh"
new() {  # <how REST answers> [hang|refuse]: a fresh clone without any file
  rm -rf "$WS" "$BC" "$T/hang" "$T/refuse"; : > "$T/calls"; mkdir -p "$BC"; echo "$1" > "$T/rest"
  $REAL clone -q --filter=blob:none --no-checkout "file://$O" "$WS"; G=(git -C "$WS"); [[ -z ${2:-} ]] || : > "$T/$2"; }
is() {  # <commit> <id> <want> <what>
  local rc=0; flagged_on "$1" "$2" 2>/dev/null || rc=$?; [[ $rc == "$3" ]] || fail "$4: $2: $rc, want $3"; }
calls() { local n; n=$(grep -c . "$T/calls"); [[ $n == "$1" ]] || fail "$2: $n REST reads, want $1"; }
new good; is "$one" held 0 "Git"; is "$one" free 1 "Git"; calls 0 "Git"
new good refuse; is "$one" held 0 "Git refused"; is "$one" free 1 "Git refused"; calls 2 "Git refused (two files, once each)"
is "$(git -C "$WS" commit-tree "$one^{tree}" -p "$one" -m next)" held 0 "the same files on the next main"; calls 2 "the next main, the same files"
export REVIEW_GIT_SECONDS=1
new good hang; SECONDS=0; is "$one" held 0 "Git hangs"; (( SECONDS <= 8 )) || fail "Git hangs: ${SECONDS}s"
# read by neither: unknown, for the flagged id and any other; REST is not asked again at once
new wrong refuse; is "$one" held 2 "a wrong answer"; is "$one" free 2 "a wrong answer"; calls 1 "a wrong answer, asked again at once"
[[ ! -e $BC/flags.$one ]] || fail "a wrong answer was kept"
echo good > "$T/rest"; is "$one" held 2 "within 120 s of a refusal"; echo $(( $(date +%s) - 121 )) > "$BC/review.rest-failed"; is "$one" held 0 "120 s later"
new refused hang; is "$one" held 2 "both refused"; is "$one" free 2 "both refused"
# REST off
new good refuse; LANES_REST=0 is "$one" held 2 "LANES_REST=0"; is "$off" held 2 "lanes-rest-off on main"
mkdir -p "$ROOT/.github"; : > "$ROOT/.github/lanes-rest-off"; is "$one" held 2 "lanes-rest-off in the checkout"; calls 0 "REST off"
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "review files: all checks passed"
