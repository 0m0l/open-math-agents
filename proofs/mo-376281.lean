import OMAStatements.S_mo_376281

/-!
Source: https://mathoverflow.net/questions/376281
Credit: @Kay0k1

Positive translation ray at z=i and j=1: absolute values are comparable to the harmonic series; a norm inverse Hecke factor gives summability. Not the full modular sum or continuation.
-/

open OMA.S_mo_376281

theorem OMA.solution : type_of% @OMA.S_mo_376281.main := by
  constructor
  · intro h
    apply Real.not_summable_one_div_natCast
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ (h.mul_left 2)
    intro n
    cases n with
    | zero => norm_num
    | succ n =>
      rw [one_div, ← div_eq_mul_inv, ← one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul]
      apply Real.sqrt_le_iff.mpr
      push_cast
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2) |>.update 0 1)
    intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [Function.update_of_ne hn, inv_pow, Real.sq_sqrt (by positivity), ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
