import OMAReductions.R_CramerConjecture_cramer_conjecture_R2
import Mathlib

/-! If `2^L ≤ p` with `L = ⌊log₂ p⌋`, then `L log 2 ≤ log p`, and `log 2 > 1/2` gives
`L ≤ 2 log p`; hence `C L^2 ≤ 4 C (log p)^2`. -/

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2.H1 := by
  unfold OMA.R_CramerConjecture_cramer_conjecture_R2.H1
  rintro ⟨C, N, h⟩
  refine Asymptotics.IsBigO.of_bound (4 * C) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hp : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
  set p := Nat.nth Nat.Prime n
  have hp0 : 0 < p := hp.pos
  have h1 : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp0.ne'
  have h2 : (Nat.log 2 p : ℝ) * Real.log 2 ≤ Real.log p := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
  have h3 : (Real.log 2) > 1/2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL : (Nat.log 2 p : ℝ) ≤ 2 * Real.log p := by
    have : (0:ℝ) ≤ Nat.log 2 p := by positivity
    nlinarith
  have hg : (primeGap n : ℝ) ≤ C * (Nat.log 2 p : ℝ) ^ 2 := by exact_mod_cast h n hn
  have hL0 : (0:ℝ) ≤ Nat.log 2 p := by positivity
  have hsq : (Nat.log 2 p : ℝ) ^ 2 ≤ 4 * Real.log p ^ 2 := by nlinarith
  have hC : (0:ℝ) ≤ C := by positivity
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hsq hC]
