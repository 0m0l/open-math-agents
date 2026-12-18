import OMAStatements.S_mo_311348
import Mathlib

namespace OMA.W224B

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

theorem batch_eq (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    OMA.S_mo_311348.batchSum (gaussianReal m v) k = gaussianReal (k * m) (k * v) := by
  induction k with
  | zero => simp [OMA.S_mo_311348.batchSum, gaussianReal_zero_var]
  | succ k ih =>
    rw [OMA.S_mo_311348.batchSum, ih, gaussianReal_conv_gaussianReal]
    congr 1
    · push_cast; ring
    · push_cast; ring

theorem part1 (m : ℝ) (v : ℝ≥0) (S : Set ℝ) (hS : MeasurableSet S) (x : ℝ≥0) :
    OMA.S_mo_311348.siteLaw x (gaussianReal m v) S =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-x) * (x : ℝ) ^ k / k.factorial) *
        gaussianReal (k * m) (k * v) S := by
  rw [OMA.S_mo_311348.siteLaw, Measure.sum_apply _ hS]
  congr 1
  ext k
  rw [Measure.smul_apply, poissonMeasure_singleton, batch_eq, smul_eq_mul]

theorem deriv_F (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x => -Real.exp (-x) * OMA.S_mo_311348.partialExp k x)
      (Real.exp (-x) * x ^ k / k.factorial) x := by
  induction k with
  | zero =>
    have h := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg
    have hf : (fun y => -Real.exp (-y) * OMA.S_mo_311348.partialExp 0 y) =
        fun y => -(Real.exp ∘ Neg.neg) y := by
      ext y; simp [OMA.S_mo_311348.partialExp]
    rw [hf]
    refine h.congr_deriv ?_
    simp
  | succ k ih =>
    have hp : ∀ y, OMA.S_mo_311348.partialExp (k + 1) y =
        OMA.S_mo_311348.partialExp k y + y ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      intro y
      rw [OMA.S_mo_311348.partialExp, Finset.sum_range_succ]
      rfl
    have hf : (fun y => -Real.exp (-y) * OMA.S_mo_311348.partialExp (k + 1) y) =
        (fun y => -Real.exp (-y) * OMA.S_mo_311348.partialExp k y) +
          fun y => -Real.exp (-y) * (y ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      ext y; simp only [Pi.add_apply, hp]; ring
    rw [hf]
    have h2 : HasDerivAt (fun y : ℝ => -Real.exp (-y) * (y ^ (k + 1) / ((k + 1).factorial : ℝ)))
        (Real.exp (-x) * (x ^ (k + 1) / ((k + 1).factorial : ℝ)) -
          Real.exp (-x) * ((k + 1 : ℕ) * x ^ k / ((k + 1).factorial : ℝ))) x := by
      have he := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg
      have hq := (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
      refine (he.mul hq).congr_deriv ?_
      simp only [Pi.neg_apply, Function.comp_apply, Nat.add_sub_cancel]
      push_cast
      ring
    refine (ih.add h2).congr_deriv ?_
    rw [Nat.factorial_succ]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem integral_g (k : ℕ) (r : ℝ) (hr : 0 < r) :
    ∫ x in Ioc 0 r, Real.exp (-x) * x ^ k / k.factorial =
      1 - Real.exp (-r) * OMA.S_mo_311348.partialExp k r := by
  rw [← intervalIntegral.integral_of_le hr.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv_F k x)]
  · have : OMA.S_mo_311348.partialExp k 0 = 1 := by
      simp [OMA.S_mo_311348.partialExp, Finset.sum_range_succ', zero_pow_eq]
    simp [this]
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

theorem OMA_main : type_of% @OMA.S_mo_311348.main := by
  intro m v S hS
  refine ⟨part1 m v S hS, ?_⟩
  intro r hr
  have hcongr : ∫⁻ x in Ioc 0 r, OMA.S_mo_311348.siteLaw x.toNNReal (gaussianReal m v) S =
      ∫⁻ x in Ioc 0 r, ∑' k : ℕ, ENNReal.ofReal (Real.exp (-x) * x ^ k / k.factorial) *
        gaussianReal (k * m) (k * v) S := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    rw [part1 m v S hS, Real.coe_toNNReal _ hx.1.le]
  rw [hcongr, lintegral_tsum (fun k => by fun_prop), ← ENNReal.tsum_mul_left]
  congr 1
  ext k
  rw [lintegral_mul_const _ (by fun_prop), ← mul_assoc]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_g k r hr,
    ENNReal.ofReal_div_of_pos hr, div_eq_mul_inv, mul_comm]
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have := hx.1.le
    positivity

end OMA.W224B

theorem OMA.solution : type_of% @OMA.S_mo_311348.main := OMA.W224B.OMA_main
