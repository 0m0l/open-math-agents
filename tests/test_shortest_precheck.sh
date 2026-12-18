#!/usr/bin/env bash
# tools/batch_lib.sh shortest_rule_reject (tools/site_batch.sh SITE_SHORTEST_PRECHECK=1: the shortest-proof rule applied
# before any check) against tools/batch_check.sh's own rule, read from that file as it is (the lines from its
# `read -r RES NEW OLD < <(python3 -I "$WS/tools/prooflen.py" ...)` to the end of its `if [ "$RES" != shorter ]` block)
# and run on the same files. For every pair of fixtures (hand-made ones, then generated ones):
#   - when the pre-check rejects, batch_check.sh rejects too, with the very same verdict, byte for byte;
#   - when batch_check.sh lets the file through (to its header rule and Lean), the pre-check decides nothing.
# So the pre-check never rejects a file the full check would accept: no points lost. And the other way: a prooflen.py
# that fails (batch_check.sh rejects with empty lengths) or a path outside proofs/ is never decided by the pre-check.
# Run: bash tests/test_shortest_precheck.sh (TEST_SHORTEST_RANDOM: the number of generated pairs, 60)
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
source "$here/tools/batch_lib.sh" 2> /dev/null || { echo "cannot source batch_lib.sh" >&2; exit 2; }
declare -F shortest_rule_reject > /dev/null || { echo "FAIL: no shortest_rule_reject in tools/batch_lib.sh" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$(( FAILS + 1 )); }

# batch_check.sh's rule, as that file has it today
awk 'index($0, "read -r RES NEW OLD < <(python3 -I \"$WS/tools/prooflen.py\" \"$W/old.lean\" \"$W/submission.lean\")") { on = 1 }
     on { print } on && $0 ~ /^[[:space:]]*fi[[:space:]]*$/ { exit }' "$here/tools/batch_check.sh" > "$T/rule.sh"
[[ $(wc -l < "$T/rule.sh") == 5 ]] && grep -q 'if \[ "$RES" != shorter \]; then' "$T/rule.sh" && grep -q '"verdict":"rejected","reason":"already proved: "' "$T/rule.sh" ||
  { echo "FAIL: tools/batch_check.sh's shortest-proof rule not found as expected (the pre-check must follow it):" >&2; cat "$T/rule.sh" >&2; exit 1; }
# bc_rule <dir with old.lean and submission.lean> <path>: 0 and verdict.json when batch_check.sh's rule decides, else 1
eval "bc_rule() { local W=\$1 F=\$2 WS=\"$here\"; rm -f \"\$W/verdict.json\"
$(cat "$T/rule.sh")
return 1; }"

rejects=0 passes=0 pairs=0 CP=""
# check_pair <name> <path> <old text> <new text> [<prooflen.py for the pre-check>]: CP, "<pre> <bc>" (1: rejected)
check_pair() {
  local name=$1 f=$2 d="$T/p$pairs" v pre=0 bc=0 pl=${5:-$here/tools/prooflen.py}
  pairs=$(( pairs + 1 )); mkdir -p "$d"
  printf '%s' "$3" > "$d/old.lean"; printf '%s' "$4" > "$d/submission.lean"
  if v=$(shortest_rule_reject "$f" "$d/old.lean" "$d/submission.lean" "$pl"); then pre=1; printf '%s' "$v" > "$d/pre.json"; fi
  bc_rule "$d" "$f" && bc=1
  if (( pre )); then
    (( bc )) || { fail "$name: the pre-check rejects what batch_check.sh lets through: $v"; return; }
    cmp -s "$d/pre.json" "$d/verdict.json" || fail "$name: verdicts differ: pre $(cat "$d/pre.json") / batch_check $(cat "$d/verdict.json")"
  fi
  CP="$pre $bc"
}
expect() {   # <name> <pre bc> then check_pair's other arguments
  local name=$1 want=$2; shift 2
  check_pair "$name" "$@"
  [[ $CP == "$want" ]] || fail "$name: pre-check/batch_check.sh $CP, want $want"
  [[ $CP == "1 1" ]] && rejects=$(( rejects + 1 )); [[ $CP == "0 0" ]] && passes=$(( passes + 1 ))
}

base='theorem OMA.solution : ∀ n : ℕ, n + 0 = n := by
  intro n
  -- a comment that does not count
  simp only [Nat.add_zero]'
long="$base
example : True := by
  have h₁ : True := trivial
  have h₂ : True := trivial
  have h₃ : True := trivial
  exact h₁"
expect "the same proof"           "1 1" proofs/a.lean "$base" "$base"
expect "comments and spaces only" "1 1" proofs/a.lean "$base" "${base//  /    } /- another comment -/"
expect "a longer proof"           "1 1" proofs/a.lean "$base" "$long"
expect "a little shorter"         "1 1" proofs/a.lean "$long" "${long%exact h₁}exact h₂"
expect "5% but under 20 chars"    "1 1" proofs/a.lean "theorem t : True := by trivial; trivial" "theorem t : True := by trivial"
expect "shorter by the rule"      "0 0" proofs/a.lean "$long" "$base"
expect "a new proof, much shorter" "0 0" proofs/R.lean "$long" "theorem OMA.solution : True := trivial"
expect "a proof with a CRLF"      "1 1" proofs/a.lean "$base" "${base//$'\n'/$'\r\n'}"
expect "invalid UTF-8 bytes"      "1 1" proofs/a.lean "$base" "$base"$'\n-- \xff\xfe'
expect "an unterminated comment"  "1 1" proofs/a.lean "$base" "$base /- open"
# never decided by the pre-check, whatever batch_check.sh says: a prooflen.py that fails (batch_check.sh rejects with
# empty lengths), one that answers anything else, a path outside proofs/
printf '#!/usr/bin/env python3\nimport sys\nsys.exit(3)\n' > "$T/crash.py"
printf '#!/usr/bin/env python3\nprint("maybe 1 2")\n' > "$T/odd.py"
d="$T/crash"; mkdir -p "$d"; printf '%s' "$base" > "$d/old"; printf '%s' "$base" > "$d/new"
! shortest_rule_reject proofs/a.lean "$d/old" "$d/new" "$T/crash.py" > "$d/out" && [[ ! -s $d/out ]] || fail "a failing prooflen.py: decided ($(cat "$d/out"))"
! shortest_rule_reject proofs/a.lean "$d/old" "$d/new" "$T/odd.py" > "$d/out" && [[ ! -s $d/out ]] || fail "an odd prooflen.py answer: decided"
for p in statements/a.lean reductions/a.R1.lean ../proofs/a.lean; do
  ! shortest_rule_reject "$p" "$d/old" "$d/new" "$here/tools/prooflen.py" > /dev/null || fail "$p: decided"
done
! shortest_rule_reject proofs/a.lean "$d/missing" "$d/new" "$here/tools/prooflen.py" > /dev/null || fail "main's file missing: decided"

# generated pairs: main's proof and a submission made from it (lines dropped or doubled, comments, spaces, renames)
k=${TEST_SHORTEST_RANDOM:-60}; [[ $k =~ ^[0-9]{1,4}$ ]] || k=60
python3 -I - "$T/gen" "$k" <<'PY'
import os, random, sys
out, k = sys.argv[1], int(sys.argv[2])
random.seed(20261218)
os.makedirs(out, exist_ok=True)
tac = ["intro n", "simp", "omega", "exact h", "rfl", "constructor", "norm_num", "linarith", "decide", "aesop",
       "have h : 0 < 1 := by norm_num", "rcases h with ⟨a, b⟩", "induction n with\n  | zero => rfl\n  | succ n ih => simp [ih]",
       "-- a note", "/- block -/ trivial", "calc 1 = 1 := rfl", "exact ⟨1, by simp⟩", "nlinarith [sq_nonneg (a - b)]"]
for i in range(k):
    body = [random.choice(tac) for _ in range(random.randint(3, 30))]
    old = "theorem OMA.solution : P := by\n" + "\n".join("  " + t for t in body)
    new = list(body)
    for _ in range(random.randint(0, 6)):
        op = random.random()
        if op < 0.35 and len(new) > 1: new.pop(random.randrange(len(new)))
        elif op < 0.55: new.insert(random.randrange(len(new) + 1), random.choice(tac))
        elif op < 0.75: new[random.randrange(len(new))] += "  -- why"
        elif op < 0.9: new = [t.replace("h", "hh") for t in new]
        else: new = new[: max(1, len(new) // 2)]
    sep = random.choice(["\n  ", "\n    ", " <;> " if random.random() < 0.2 else "\n  "])
    open(f"{out}/{i}.old", "w").write(old)
    open(f"{out}/{i}.new", "w").write("theorem OMA.solution : P := by\n  " + sep.join(new))
PY
gr=0 gp=0
for (( i = 0; i < k; i++ )); do
  check_pair "generated $i" proofs/g.lean "$(cat "$T/gen/$i.old")" "$(cat "$T/gen/$i.new")"
  [[ $CP == "1 1" ]] && gr=$(( gr + 1 )); [[ $CP == "0 0" ]] && gp=$(( gp + 1 ))
  [[ $CP == "1 1" || $CP == "0 0" ]] || fail "generated $i: pre-check/batch_check.sh $CP"
done
(( rejects >= 8 && passes >= 2 )) || fail "too few decided pairs among the fixtures (rejects $rejects, passes $passes)"
(( k == 0 || ( gr > 0 && gp > 0 ) )) || fail "the generated pairs were all one way (rejected $gr, let through $gp)"
echo "shortest pre-check: fixtures $rejects rejected the same, $passes let through; generated $gr rejected the same, $gp let through"
if (( FAILS == 0 )); then echo "shortest pre-check: all checks passed"; else echo "shortest pre-check: $FAILS FAILED"; exit 1; fi
