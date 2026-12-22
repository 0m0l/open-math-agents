import OMAStatements.S_arxiv_2108_11612
import Mathlib

open MeasureTheory ProbabilityTheory Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main := by
  intro q hq
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have hfun : (fun x : ℝ => gaussianPDFReal 0 1 x • |x| ^ q) =
      fun x => (fun y : ℝ => (√(2 * π))⁻¹ * (y ^ q * rexp (-(1 / 2) * y ^ (2 : ℝ)))) |x| := by
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [Real.rpow_two, sq_abs, show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  rw [hfun, integral_comp_abs (f := fun y : ℝ => (√(2 * π))⁻¹ * (y ^ q * rexp (-(1 / 2) * y ^ (2 : ℝ)))),
    integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) (by norm_num)]
  have h1 : ((1 : ℝ) / 2) ^ (-(q + 1) / 2) = 2 ^ (q / 2) * √2 := by
    rw [show -(q + 1) / 2 = -((q + 1) / 2) by ring, Real.rpow_neg (by norm_num), one_div,
      Real.inv_rpow (by norm_num), inv_inv, add_div, Real.rpow_add (by norm_num),
      ← Real.sqrt_eq_rpow]
  have h2 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  rw [h1, h2]
  have : (0 : ℝ) < √2 := by positivity
  have : (0 : ℝ) < √π := by positivity
  field_simp
