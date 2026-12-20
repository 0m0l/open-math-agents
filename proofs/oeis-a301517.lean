import OMAStatements.S_oeis_a301517

open OMA.S_oeis_a301517

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/oeis-a301517.lean#L5-L24 (via LTS Wiki)
-- The four prime powers generate exactly the divisor set of the witness.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301517.main) := by
  intro h
  apply (by norm_num : ¬ Nat.Prime 268)
  apply h (8 * 9 * 125 * 2197) 268 (by decide) (by decide)
  simp only [nonsquarefreeSum, squarefreeSum, Nat.divisors_mul]
  decide +kernel
