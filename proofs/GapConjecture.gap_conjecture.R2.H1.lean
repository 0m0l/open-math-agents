import OMAReductions.R_GapConjecture_gap_conjecture_R2
import Mathlib

open Filter GromovPolynomialGrowth in
theorem OMA.solution : OMA.R_GapConjecture_gap_conjecture_R2.H1 := by
  intro h G _ S hS hcl hsp
  obtain ⟨C, hC, hev⟩ := h G S hS hcl hsp
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  set γ := GrowthFunction S (C * n) with hγdef
  set L := Nat.log 3 γ with hLdef
  have hL : 1 ≤ L := by
    by_contra h0
    have : L = 0 := by omega
    rw [this] at hn
    omega
  have hγ : γ ≠ 0 := by
    intro h0
    rw [hLdef, h0, Nat.log_zero_right] at hL
    omega
  have h3 : 3 ^ L ≤ γ := Nat.pow_log_le_self 3 hγ
  have hsq : Real.sqrt (n : ℝ) ≤ L := by
    have : (n : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hn
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((L : ℝ) ^ 2) := Real.sqrt_le_sqrt this
      _ = L := Real.sqrt_sq (by positivity)
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  calc Real.exp (Real.sqrt (n : ℝ)) ≤ Real.exp (L : ℝ) := Real.exp_le_exp.2 hsq
    _ = Real.exp 1 ^ L := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 3 ^ L := pow_le_pow_left₀ (Real.exp_pos 1).le he L
    _ ≤ (γ : ℝ) := by exact_mod_cast h3
