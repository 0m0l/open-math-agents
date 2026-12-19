import OMAStatements.S_mo_238554
import Mathlib

/-!
Rewrite the integrand as `x ^ ((n + 1) - 1) * exp (-(m * x))` and apply the Gamma integral
`Real.integral_rpow_mul_exp_neg_mul_Ioi`, which gives `(1 / m) ^ (n + 1) * Gamma (n + 1)`; then
`Gamma (n + 1) = n!`.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have hint : (∫ x : ℝ in Ioi 0, x ^ n * (Real.exp (-x)) ^ m) =
      ∫ x : ℝ in Ioi 0, x ^ ((n : ℝ) + 1 - 1) * Real.exp (-((m : ℝ) * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [add_sub_cancel_right, Real.rpow_natCast, ← Real.exp_nat_mul, mul_neg]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [hint, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hm',
    Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast, one_div, inv_pow]
  ring
