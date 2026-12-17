#!/usr/bin/env bash
# tools/check.sh used to join trusted-file paths with ":" and split them the same way.
# A Windows path (C:/...) then made Python open "C". A checkout path that itself contains ":"
# is the same split. The insert must still read oma_guard.lean and, for a value question, oma_audit.lean.
# Run: bash tests/test_check_windows_colon.sh
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }

R="$T/C:/repo"
mkdir -p "$R/tools" "$R/data" "$R/proofs" "$T/bin" "$T/fc"
cp "$repo/tools/check.sh" "$repo/tools/oma_guard.lean" "$repo/tools/oma_audit.lean" "$R/tools/"
git init -q "$T/fc" && git -C "$T/fc" -c user.name=t -c user.email=t@t commit -q --allow-empty -m pin
jq -n --arg c "$(git -C "$T/fc" rev-parse HEAD)" '{meta: {upstreamCommit: $c}}' > "$R/data/catalog.json"
echo 'import Mathlib' > "$R/proofs/x.lean"
cat > "$R/tools/lint.py" <<'EOF'
import json, os, sys
d = {"ok": True, "file": sys.argv[1], "errors": [], "type": "proof", "theorem": "OMA.solution",
     "target": "type_of% @Foo.bar", "imports": "Mathlib"}
if os.environ.get("VALUE"):
    d["skipAxiomsOf"] = ["Foo.placeholder"]
print(json.dumps(d))
EOF
cat > "$T/bin/lake" <<'EOF'
#!/usr/bin/env bash
[[ $1 == build ]] && exit 0
src=${!#}
cp "$src" "${SAVE_SUB:?}"
exit 0
EOF
chmod +x "$T/bin/lake"

run() {
  rm -f "$T/v.json" "$T/sub.lean"
  (cd "$R" && env "$@" OMA_FC="$T/fc" SAVE_SUB="$T/sub.lean" PATH="$T/bin:$PATH" \
    bash tools/check.sh proofs/x.lean "$T/v.json") >"$T/out" 2>"$T/err"
}

run
reason=$(jq -r .reason "$T/v.json" 2>/dev/null || echo missing)
[[ $reason != *could\ not\ insert* ]] || fail "guard insert: $reason ($(cat "$T/err"))"
grep -q 'OMA statement guard' "$T/sub.lean" || fail "oma_guard.lean was not inserted"
grep -q 'skipping' "$T/sub.lean" && fail "audit command present without a value question"

run VALUE=1
reason=$(jq -r .reason "$T/v.json" 2>/dev/null || echo missing)
[[ $reason != *could\ not\ insert* ]] || fail "guard+audit insert: $reason"
grep -q 'OMA statement guard' "$T/sub.lean" || fail "guard missing when both files are inserted"
grep -q 'value question' "$T/sub.lean" || fail "oma_audit.lean was not inserted"
# The two paths must not have been split on the colon inside C:/.
grep -q "open('C')" "$T/err" && fail "python still opened drive letter C"

[[ $FAILS -eq 0 ]] && echo "ok" || { echo "$FAILS failed"; exit 1; }
