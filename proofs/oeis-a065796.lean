import OMAStatements.S_oeis_a065796

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a065796.lean#L3-L12 (via LTS Wiki)
-- Each alternating digit sum is congruent to a square modulo 11.
open Nat OMA.S_oeis_a065796 in
theorem OMA.solution : type_of% @OMA.S_oeis_a065796.main := by
  have h (l : List ℕ) : ((ofDigits 10 l : ℕ) : ℤ) % 11 = alternatingSum l % 11 := by
    induction l <;> simp [ofDigits_cons, alternatingSum]
    omega
  refine Set.infinite_of_forall_exists_gt fun z => ⟨11 * max z 0 + 2, ?_, by omega⟩
  intro n _ e
  have t := h (digits 10 (n ^ 2))
  rw [ofDigits_digits, ← a, e] at t
  have m : (n % 11) ^ 2 % 11 = 2 := by rw [← Nat.pow_mod]; omega
  have := mod_lt n (by decide : 0 < 11)
  interval_cases n % 11 <;> norm_num at m
