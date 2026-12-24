#!/usr/bin/env bash
# tools/main_sync.py's facts (the last chunk's "facts", lib/mainindex.ts MainFacts; read by the site's admission of the
# accept lane's files, lib/acceptadmit.ts): landStop and rules from the tree (ls-tree, nothing fetched), flagged from the
# review files' blobs only when they are already in the clone (a blob-less clone: left out, never fetched), a review file
# that is not JSON or whose "flagged" is not an object: flagged left out; on the last chunk only; parsed by the site as
# sent (lib/mainindex.ts parseMainFacts, through node); bounded (r8): flagged past its byte budget left out, the facts on
# a chunk of their own when the last chunk has no room for them.
# Run: bash tests/test_main_sync_facts.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
trap 'rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
git init -q --bare -b main "$fx/origin.git"
git -C "$fx/origin.git" config uploadpack.allowFilter true
git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$fx/seed"; mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/tools" "$fx/seed/content" "$fx/seed/.github"
commit() { git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "$1" && git -C "$fx/seed" push -q "file://$fx/origin.git" main; git -C "$fx/seed" rev-parse HEAD; }
sync() {   # <ws> <commit> <outdir> [env...]: a full load's bodies; prints the last body's facts (or null)
  rm -rf "$3"; env "${@:4}" python3 -I "$here/tools/main_sync.py" "$1" "$2" - "$3" sync-facts-1 2026-12-19T10:00:00Z > /dev/null || { echo "ERR"; return; }
  jq -c '.facts // null' "$(ls "$3"/*.json | sort | tail -1)"
}
echo "theorem s1 : True" > "$fx/seed/statements/s1.lean"
echo "theorem s2 : True" > "$fx/seed/statements/s2.lean"
echo "theorem p : True := trivial" > "$fx/seed/proofs/s1.lean"
echo "# lint" > "$fx/seed/tools/lint.py"
echo '{"flagged": {"s2": {"reason": "vacuous"}}, "confirmed": {}}' > "$fx/seed/content/open_review.json"
echo '{"flagged": {"s9": {"reason": "x"}, "s1": {"reason": "y"}}}' > "$fx/seed/content/community_review.json"
c1=$(commit one)
lint=$(git -C "$fx/seed" rev-parse "$c1:tools/lint.py")

# 1. a full clone: everything read; large_proofs.txt absent (null); no stop; the flags of both files, sorted, once each
got=$(sync "$fx/seed" "$c1" "$fx/o1")
want=$(jq -nc --arg l "$lint" '{landStop: false, rules: {"tools/lint.py": $l, "tools/large_proofs.txt": null}, flagged: ["s1", "s2", "s9"]}')
[[ $(jq -S . <<< "$got") == "$(jq -S . <<< "$want")" ]] || fail "1. full clone: $got"

# 2. the stop on main, large_proofs.txt added, a review file whose "flagged" is not an object: flagged left out
: > "$fx/seed/.github/land-audit-stop"; echo "x 1" > "$fx/seed/tools/large_proofs.txt"
echo '{"flagged": ["s2"]}' > "$fx/seed/content/open_review.json"
c2=$(commit two)
got=$(sync "$fx/seed" "$c2" "$fx/o2")
jq -e --arg g "$(git -C "$fx/seed" rev-parse "$c2:tools/large_proofs.txt")" '.landStop == true and .rules["tools/large_proofs.txt"] == $g and (has("flagged") | not)' <<< "$got" > /dev/null ||
  fail "2. stop, rules, flags unreadable: $got"
echo 'not json' > "$fx/seed/content/open_review.json"; c3=$(commit three)
jq -e 'has("flagged") | not' <<< "$(sync "$fx/seed" "$c3" "$fx/o3")" > /dev/null || fail "3. a review file that is not JSON: flagged sent"
# (no "flagged" key, or null: nothing flagged there, as jq's .flagged // {})
echo '{"flagged": null}' > "$fx/seed/content/open_review.json"; git -C "$fx/seed" rm -q content/community_review.json; c4=$(commit four)
jq -e '.flagged == []' <<< "$(sync "$fx/seed" "$c4" "$fx/o4")" > /dev/null || fail "4. flagged null, the other file absent: not []"

# 5. a blob-less clone: the tree's facts, the review blob not fetched (flagged left out), nothing fetched at all
git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
[[ $(git -C "$fx/ws" config --get remote.origin.promisor) == true ]] || fail "the test clone is not a partial clone"
# (the review blobs, by id: in the clone or not, never fetched to tell)
here_blob() { GIT_NO_LAZY_FETCH=1 git -C "$fx/ws" cat-file -e "$(git -C "$fx/seed" rev-parse "$c1:$1")" 2> /dev/null; }
here_blob content/open_review.json && fail "5. the review blob is in the blob-less clone before the sync"
got=$(sync "$fx/ws" "$c1" "$fx/o5")
jq -e --arg l "$lint" '.landStop == false and .rules["tools/lint.py"] == $l and (has("flagged") | not)' <<< "$got" > /dev/null || fail "5. blob-less: $got"
here_blob content/open_review.json || here_blob content/community_review.json && fail "5. a review blob was fetched for the facts"
# ... and once the review blobs are in the clone (another read fetched them), flagged is sent
for p in content/open_review.json content/community_review.json; do git -C "$fx/ws" cat-file blob "$c1:$p" > /dev/null 2>&1; done
jq -e '.flagged == ["s1", "s2", "s9"]' <<< "$(sync "$fx/ws" "$c1" "$fx/o6")" > /dev/null || fail "6. blobs present: flagged not sent"

# 7. the last chunk only, in chunks of 1 entry
MAIN_SYNC_CHUNK=1 python3 -I "$here/tools/main_sync.py" "$fx/seed" "$c1" - "$fx/o7" sync-facts-7 2026-12-19T10:00:00Z > /dev/null
n=$(ls "$fx/o7"/*.json | wc -l)
(( n >= 3 )) || fail "7. not chunked: $n"
[[ $(jq -s '[.[] | has("facts")] | map(if . then 1 else 0 end) | add' "$fx"/o7/*.json) == 1 ]] && jq -e 'has("facts")' "$(ls "$fx/o7"/*.json | sort | tail -1)" > /dev/null ||
  fail "7. facts on another chunk than the last"

# 8. the site parses them as sent (lib/mainindex.ts parseMainSync)
if node --version > /dev/null 2>&1; then
  site=$(node --experimental-strip-types --no-warnings -e '
    import("'"$here"'/lib/mainindex.ts").then((m) => { const b = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
      console.log(JSON.stringify(m.parseMainSync(b).facts)); });' "$(ls "$fx/o1"/*.json | sort | tail -1)" 2>&1)
  [[ $(jq -c . <<< "$site") == "$(jq -nc --arg l "$lint" '{landStop: false, rules: ("tools/lint.py=" + $l + ";tools/large_proofs.txt=-"), flagged: ["s1", "s2", "s9"]}')" ]] ||
    fail "8. the site's parse: $site"
fi

# 9. (r8, review r7 P2) bounded: Codex's 5,000 flags of 128 characters (655 KB on the last chunk in r7, past the site's
# 512,000-byte call): flagged left out (unknown: the site defers a new proof, never credits it), the other facts sent, and
# no body near the site's limit
ids() { python3 -I -c 'import json, sys; n, l = int(sys.argv[1]), int(sys.argv[2]); print(json.dumps({"flagged": {("s" + str(i).zfill(l - 1)): {"reason": "r"} for i in range(n)}}))' "$1" "$2"; }
ids 5000 128 > "$fx/seed/content/open_review.json"; c9=$(commit nine)
got=$(sync "$fx/seed" "$c9" "$fx/o9")
jq -e '.landStop == true and (.rules | type == "object") and (has("flagged") | not)' <<< "$got" > /dev/null || fail "9. 5,000 flags of 128 characters: $(head -c 300 <<< "$got")"
big=0; for f in "$fx"/o9/*.json; do (( $(wc -c < "$f") > 400000 )) && big=1; done
(( big == 0 )) || fail "9. a body past 400,000 bytes: $(wc -c "$fx"/o9/*.json | tail -1)"
# 10. flags within the budget (1,500 of 128 characters, 196,500 bytes) but no room left on the last chunk within
# MAIN_SYNC_BYTES: the facts on a chunk of their own after it (no entries), the last; the entries' chunks without facts
ids 1500 128 > "$fx/seed/content/open_review.json"; c10=$(commit ten)
got=$(sync "$fx/seed" "$c10" "$fx/o10" MAIN_SYNC_BYTES=100000)
[[ $(jq '.flagged | length' <<< "$got") == 1500 ]] || fail "10. 1,500 flags within the budget: not sent"
last=$(ls "$fx"/o10/*.json | sort | tail -1)
jq -e '(.added | length) == 0 and (.removed | length) == 0 and .more == false and .seq >= 2 and has("facts")' "$last" > /dev/null || fail "10. the facts not on a chunk of their own"
[[ $(jq -s '[.[] | select(has("facts"))] | length' "$fx"/o10/*.json) == 1 ]] || fail "10. facts on more than one chunk"
jq -e '.more == true and (has("facts") | not) and ((.added | length) > 0)' "$(ls "$fx"/o10/*.json | sort | tail -2 | head -1)" > /dev/null || fail "10. the entries' last chunk"
big=0; for f in "$fx"/o10/*.json; do (( $(wc -c < "$f") > 400000 )) && big=1; done
(( big == 0 )) || fail "10. a body past 400,000 bytes"
# ... and the site takes that chunk (lib/mainindex.ts parseMainSync: no entries, the facts as sent)
if node --version > /dev/null 2>&1; then
  site=$(node --experimental-strip-types --no-warnings -e '
    import("'"$here"'/lib/mainindex.ts").then((m) => { const b = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
      const r = m.parseMainSync(b); console.log(JSON.stringify([r.error ?? null, r.facts && r.facts.flagged && r.facts.flagged.length])); });' "$last" 2>&1)
  [[ $site == '[null,1500]' ]] || fail "10. the site's parse of the facts' own chunk: $site"
fi

if (( FAILS )); then echo "main sync facts: $FAILS FAILED"; exit 1; fi
echo "main sync facts: all checks passed"
