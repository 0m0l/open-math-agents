import OMAStatements.S_mo_65973
import Mathlib

-- Credit: @deepqntm

open MeasureTheory ProbabilityTheory Set OMA.S_mo_65973
open scoped NNReal

private theorem nominal_four : (99 : ℝ) / 100 < nominalConfidence 4 := by
  let μ := gaussianReal 0 1
  have up : μ.real (Ici 4) ≤ Real.exp (-8) := by
    have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := id) 4 (show (0 : ℝ) ≤ 4 by norm_num)
      (integrable_exp_mul_gaussianReal 4)
    norm_num [μ, mgf_id_gaussianReal, ← Real.exp_add] at h
    exact h
  have down : μ.real (Iic (-4)) ≤ Real.exp (-8) := by
    have h := measure_le_le_exp_mul_mgf (μ := μ) (X := id) (-4) (show (-4 : ℝ) ≤ 0 by norm_num)
      (integrable_exp_mul_gaussianReal (-4))
    norm_num [μ, mgf_id_gaussianReal, ← Real.exp_add] at h
    exact h
  have outside : (Ioc (-4 : ℝ) 4)ᶜ ⊆ Iic (-4) ∪ Ici 4 := by
    intro x hx
    simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ici] at *
    grind
  have tail := (measureReal_mono (μ := μ) outside).trans
    (measureReal_union_le (Iic (-4)) (Ici 4))
  rw [probReal_compl_eq_one_sub measurableSet_Ioc] at tail
  have he : (2 : ℝ) ^ 8 ≤ Real.exp 8 := by
    have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 8).trans_eq
      (Real.exp_nat_mul 1 8).symm
  have he' : Real.exp (-8) ≤ (1 : ℝ) / 256 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at he; exact he)
  have interval : nominalConfidence 4 = μ.real (Ioc (-4) 4) := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]
    unfold nominalConfidence
    rw [intervalIntegral.integral_of_le (by norm_num)]
    simp [gaussianPDFReal]
  rw [interval]
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65973.main) := by
  intro h
  have hc := h 1 (by decide) 4 (by norm_num) (1 / 100) (by norm_num) (by norm_num)
  have root : Real.sqrt 17 ≤ 33 / 8 := by
    apply (Real.sqrt_le_iff).2
    norm_num
  have miss : ¬ wilsonCCLower 1 1 4 ≤ 1 / 100 := by
    unfold wilsonCCLower
    norm_num
    linarith
  have hit : wilsonCCLower 1 0 4 ≤ 1 / 100 ∧ 1 / 100 ≤ wilsonCCUpper 1 0 4 := by
    norm_num [wilsonCCLower, wilsonCCUpper]
    linarith [Real.sqrt_nonneg 17]
  have coverage : wilsonCCCoverage 1 4 (1 / 100) = 99 / 100 := by
    classical
    norm_num [wilsonCCCoverage, Finset.sum_filter, Finset.sum_range_succ, hit.1, hit.2, miss]
  rw [coverage] at hc
  exact (not_lt_of_ge hc) nominal_four

