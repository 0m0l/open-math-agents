import OMAStatements.S_arxiv_1907_11633
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  congr 1
  have hax : 0 < |x| := abs_pos.mpr hx
  set b := |x| / ε with hbdef
  have hb : 0 < b := by positivity
  have hset : {y : ℝ | |x| > ε * y} = Iio b := by
    ext y
    simp only [mem_setOf_eq, mem_Iio, gt_iff_lt, hbdef]
    rw [lt_div_iff₀ hε, mul_comm]
  rw [hset, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_const_mul]
  have hderiv : ∀ y ∈ uIcc 0 b, HasDerivAt (fun y : ℝ => -(1 + y ^ 2)⁻¹) (2 * y / (1 + y ^ 2) ^ 2) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    have h2 := (h1.inv (by positivity)).neg
    refine h2.congr_deriv ?_
    ring
  have hcont : Continuous (fun y : ℝ => 2 * y / (1 + y ^ 2) ^ 2) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hb2 : b ^ 2 = x ^ 2 / ε ^ 2 := by rw [hbdef, div_pow, sq_abs]
  have hden : (1 + b ^ 2) ≠ 0 := by positivity
  rw [hb2]
  field_simp
  ring
