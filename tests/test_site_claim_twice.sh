#!/usr/bin/env bash
# .github/site-claim-twice on main (tools/site_batch.sh): the line "2" lets a claim ask for twice the checking server's
# room, 120 files at most and never fewer than the room; anything else, or check mode: the room. SITE_BATCH_MAX still caps it. The lines
# are taken from the script itself and run on a repository of the test's own. No network.
# Run: bash tests/test_site_claim_twice.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
code=$(sed -n '/^    claim_cap=\$room$/,/claiming up to \$claim_n"$/p' "$here/tools/site_batch.sh")
[[ $(grep -c . <<< "$code") == 6 ]] || { echo "FAIL: the lines were not found in tools/site_batch.sh" >&2; exit 1; }
git init -q -b main "$T/ws"; G=(git -C "$T/ws"); MAIN_REF=refs/heads/main; log() { :; }
put() { mkdir -p "$T/ws/.github"; rm -f "$T/ws/.github/site-claim-twice"; [[ $1 == - ]] || printf -- "$1" > "$T/ws/.github/site-claim-twice"; "${G[@]}" add -A; "${G[@]}" commit -q --allow-empty -m m; }
asks() { local room=$1 claim_n=${2:-200} claim_cap; eval "$code"; echo "$claim_n"; }   # <room> [<SITE_BATCH_MAX>]
is() { local g; g=$(asks "$1" "$2"); [[ $g == "$3" ]] || fail "$4: room $1, max $2: asks $g, want $3"; }
SITE_REMOTE_ACCEPT=land
put -; is 22 200 22 "no file"; is 60 200 60 "no file"; is 60 10 10 "no file"; is 300 200 200 "no file"
put '2\n'; is 22 200 44 "2"; is 60 200 120 "2"; is 80 200 120 "2"; is 150 200 150 "2"; is 300 200 200 "2"; is 60 10 10 "2"; is 60 100 100 "2"; is 1 200 2 "2"
# check mode (also what a land audit stop sets): the files are checked here too, never more than the room
SITE_REMOTE_ACCEPT=check; is 22 200 22 "check mode"; is 60 200 60 "check mode"; unset SITE_REMOTE_ACCEPT; is 22 200 22 "mode not set"; SITE_REMOTE_ACCEPT=land
for v in '' '2' '3\n' '10\n' 'off\n' '2 \n' '2\n\n'; do put "$v"; is 22 200 22 "[$v]"; done
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "site claim twice: all checks passed"
