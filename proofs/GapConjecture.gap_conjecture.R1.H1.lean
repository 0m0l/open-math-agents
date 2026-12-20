import OMAReductions.R_GapConjecture_gap_conjecture_R1
-- Credit: @LordMike

/-!
Exponential growth beats exp(sqrt n): take C = 1. If c > 1 and n ≥ (1 / log c) ^ 2, then
sqrt n * log c ≥ 1, so sqrt n ≤ sqrt n * sqrt n * log c = n * log c, and
exp(sqrt n) ≤ exp(n * log c) = c ^ n ≤ GrowthFunction S n.
-/

open Filter GromovPolynomialGrowth in
theorem OMA.solution : OMA.R_GapConjecture_gap_conjecture_R1.H1 := by
  intro G _ S _ _ _ ⟨c, hc, hev⟩
  have hl := Real.log_pos hc
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hev, eventually_ge_atTop ⌈(1 / Real.log c) ^ 2⌉₊] with n hn hN
  rw [one_mul]
  refine le_trans ?_ hn
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.2
  have := (div_le_iff₀ hl).1 ((Real.sqrt_sq (one_div_pos.2 hl).le).symm.le.trans (Real.sqrt_le_sqrt (Nat.ceil_le.1 hN)))
  nlinarith [mul_nonneg (Real.sqrt_nonneg n) (sub_nonneg.2 this), Real.mul_self_sqrt (Nat.cast_nonneg n)]
