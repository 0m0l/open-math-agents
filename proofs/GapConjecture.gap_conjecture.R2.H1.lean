import OMAReductions.R_GapConjecture_gap_conjecture_R2
import Mathlib
open Real Nat

open Filter GromovPolynomialGrowth in
theorem OMA.solution : OMA.R_GapConjecture_gap_conjecture_R2.H1 := by
  intro h G _ S hS hcl hsp
  obtain ⟨C, hC, hev⟩ := h G S hS hcl hsp
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  set γ := GrowthFunction S (C * n) with hγdef
  set L := log 3 γ with hLdef
  have hL : 1 ≤ L := by
    by_contra h0
    have : L = 0 := by omega
    rw [this] at hn
    omega
  have hγ : γ ≠ 0 := by
    intro h0
    rw [hLdef, h0, log_zero_right] at hL
    omega
  have h3 : 3 ^ L ≤ γ := pow_log_le_self 3 hγ
  have hsq : √ (n : ℝ) ≤ L := by
    have : (n : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hn
    calc √ (n : ℝ) ≤ √ ((L : ℝ) ^ 2) := sqrt_le_sqrt this
      _ = L := sqrt_sq (by positivity)
  have he : exp 1 ≤ 3 := by
    have := exp_one_lt_d9; linarith
  calc exp (√ (n : ℝ)) ≤ exp (L : ℝ) := exp_le_exp.2 hsq
    _ = exp 1 ^ L := by rw [← exp_nat_mul, mul_one]
    _ ≤ 3 ^ L := pow_le_pow_left₀ (exp_pos 1).le he L
    _ ≤ (γ : ℝ) := by exact_mod_cast h3
