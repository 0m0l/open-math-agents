import OMAStatements.S_mo_371152
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open OMA.S_mo_371152
open MeasureTheory Real Set

theorem OMA.solution : type_of% @OMA.S_mo_371152.main := by
  intro c hc
  calc
    (∫ t in Ioi (0 : ℝ), exp (-t * c) / sqrt t) =
        ∫ t : ℝ in Ioi 0, t ^ ((1 / 2 : ℝ) - 1) * exp (-(c * t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      dsimp only
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        rpow_neg ht0, ← sqrt_eq_rpow, neg_mul, mul_comm c t, div_eq_mul_inv, mul_comm]
    _ = (1 / c) ^ (1 / 2 : ℝ) * Gamma (1 / 2) :=
      integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hc
    _ = sqrt (π / c) := by
      rw [← sqrt_eq_rpow, Gamma_one_half_eq, sqrt_div zero_le_one,
        sqrt_div pi_pos.le, sqrt_one, one_div, mul_comm, ← div_eq_mul_inv]
