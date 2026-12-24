import OMAReductions.R_oeis_a096537_R2
import Mathlib
open Finset Filter Polynomial OMA.S_oeis_a096537

open Real Stirling

theorem OMA.solution : OMA.R_oeis_a096537_R2.H3 := by
  intro f L h
  have aux := (h.mul (tendsto_stirlingSeq_sqrt_pi.div_const (√π))).div_const (√(2*π))
  rw [div_self (by positivity),mul_one] at aux
  apply aux.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have ep : 0 < exp 1 - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num))
  have pexp : (n : ℝ) ^ (2 * (n : ℝ) + 1/2) = ((n : ℝ) ^ n)^2 * √(n : ℝ) := by
    rw [Real.rpow_add np,← Real.sqrt_eq_rpow,show 2 * (n : ℝ) = ↑(n*2 : ℕ) by push_cast; ring,
      Real.rpow_natCast,pow_mul]
  have en : exp (n : ℝ) = exp 1 ^ n := by simpa using Real.exp_nat_mul 1 n
  dsimp only [stirlingSeq]
  rw [pexp,en,Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)) (n : ℝ),
    Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)) π,div_pow,div_pow]
  field_simp
  <;> ring_nf
  <;> simp [Real.sq_sqrt,Real.pi_pos.le]
  <;> ring
