import OMAStatements.S_mo_449249
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open OMA.S_mo_449249
open MeasureTheory Set

namespace OMA.P_mo_449249

lemma exp_le_sqrt (s : ℝ) (hs : 0 < s) :
    Real.exp (-(8 / s)) ≤ Real.sqrt (2 * Real.pi * s ^ 3) := by
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hcube : s ^ 3 ≤ 2 * Real.pi * s ^ 3 := by
    simpa using mul_le_mul_of_nonneg_right hpi (pow_nonneg hs.le 3)
  by_cases hsmall : s ≤ 1
  · have hexp : 4 / s ≤ Real.exp (4 / s) := by
      linarith [Real.add_one_le_exp (4 / s)]
    have hscaled : (4 : ℝ) ≤ Real.exp (4 / s) * s :=
      (div_le_iff₀ hs).mp hexp
    have hrecip : Real.exp (-(4 / s)) ≤ s := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    have hdouble : -(8 / s) = -(4 / s) + -(4 / s) := by ring
    rw [hdouble, Real.exp_add]
    calc
      Real.exp (-(4 / s)) * Real.exp (-(4 / s)) ≤ s ^ 2 := by
        simpa [pow_two] using mul_le_mul hrecip hrecip (Real.exp_nonneg _) hs.le
      _ ≤ Real.sqrt (2 * Real.pi * s ^ 3) := by
        apply Real.le_sqrt_of_sq_le
        exact (by
          rw [← pow_mul]
          norm_num
          rw [show s ^ 4 = s * s ^ 3 by ring]
          simpa using mul_le_mul_of_nonneg_right hsmall (pow_nonneg hs.le 3)
          : (s ^ 2) ^ 2 ≤ s ^ 3).trans hcube
  · calc
      Real.exp (-(8 / s)) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (neg_nonpos.mpr (by positivity))
      _ ≤ Real.sqrt (2 * Real.pi * s ^ 3) := by
        apply Real.le_sqrt_of_sq_le
        simpa using (one_le_pow₀ (le_of_lt (lt_of_not_ge hsmall)) : 1 ≤ s ^ 3).trans hcube

end OMA.P_mo_449249

open OMA.P_mo_449249

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449249.main) := by
  intro h
  have h4 := h 4 (by norm_num)
  have hrate : (-1 / 2 : ℝ) < 0 := by norm_num
  have hbound :
      (∫ s in Ioi (0 : ℝ),
        4 * Real.exp (-(4 + s) ^ 2 / (2 * s)) / Real.sqrt (2 * Real.pi * s ^ 3))
      ≤ ∫ s in Ioi (0 : ℝ), (4 * Real.exp (-4)) * Real.exp ((-1 / 2) * s) := by
    apply setIntegral_mono_of_nonneg
    · intro s hs
      have hs' : 0 < s := hs
      positivity
    · intro s hs
      have hs' : 0 < s := hs
      have hd : 0 < Real.sqrt (2 * Real.pi * s ^ 3) := by positivity
      have he :
          -(4 + s) ^ 2 / (2 * s) = (-4 + (-1 / 2) * s) + -(8 / s) := by
        field_simp
        <;> ring
      rw [he, Real.exp_add, Real.exp_add, div_le_iff₀ hd]
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (exp_le_sqrt s hs') (by positivity)
    · exact (integrableOn_exp_mul_Ioi hrate 0).const_mul _
  rw [integral_const_mul, integral_exp_mul_Ioi hrate, h4] at hbound
  norm_num at hbound
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hnine : (9 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    simpa only [show (3 : ℝ) * 3 = 9 by norm_num] using mul_le_mul hthree hthree (by norm_num) (Real.exp_nonneg _)
  have hneg : Real.exp (-4) ≤ 1 / 9 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hnine
  linarith
