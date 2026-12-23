import OMAStatements.S_mo_154163
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open scoped RealInnerProductSpace
open OMA.S_mo_154163 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_154163.main := by
  intro H _ _ A v f T hT hsymm hdiss hv hv' hv0 heq
  have hf_eq : ∀ t : ℝ, f t = deriv v t - A (v t) := fun t => by
    have h := heq t
    exact eq_sub_of_add_eq' h.symm
  have hAv_cont : Continuous (fun t => A (v t)) := A.continuous.comp hv.continuous
  have hnorm_v'_cont : Continuous (fun t => ‖deriv v t‖ ^ 2) := (hv'.norm).pow 2
  have hnorm_Av_cont : Continuous (fun t => ‖A (v t)‖ ^ 2) := (hAv_cont.norm).pow 2
  have hcross_cont : Continuous (fun t => -2 * ⟪deriv v t, A (v t)⟫) :=
    continuous_const.mul (hv'.inner hAv_cont)
  have hE_deriv : ∀ t : ℝ, HasDerivAt (fun s => ⟪-A (v s), v s⟫) (-2 * ⟪deriv v t, A (v t)⟫) t := by
    intro t
    have hAv_d : HasDerivAt (fun s => A (v s)) (A (deriv v t)) t :=
      A.hasFDerivAt.comp_hasDerivAt t (hv t).hasDerivAt
    have hneg : HasDerivAt (fun s => -A (v s)) (-A (deriv v t)) t := hAv_d.neg
    have hinner := hneg.inner ℝ (hv t).hasDerivAt
    have hval : ⟪-A (v t), deriv v t⟫ + ⟪-A (deriv v t), v t⟫ = -2 * ⟪deriv v t, A (v t)⟫ := by
      rw [inner_neg_left, inner_neg_left]
      linarith [real_inner_comm (A (v t)) (deriv v t), hsymm (deriv v t) (v t)]
    rw [← hval]
    exact hinner
  have hFTC : ∫ t in (0 : ℝ)..T, (-2 * ⟪deriv v t, A (v t)⟫) = ⟪-A (v T), v T⟫ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => ⟪-A (v s), v s⟫)
      (f' := fun s => -2 * ⟪deriv v s, A (v s)⟫)
      (fun t _ => hE_deriv t)
      (hcross_cont.intervalIntegrable 0 T)
    simpa [hv0] using h
  have hf_norm : ∀ t : ℝ, ‖f t‖ ^ 2 =
      (‖deriv v t‖ ^ 2 + ‖A (v t)‖ ^ 2) + (-2 * ⟪deriv v t, A (v t)⟫) := by
    intro t
    rw [hf_eq t, norm_sub_sq_real]
    ring
  have hInt_v' : IntervalIntegrable (fun t => ‖deriv v t‖ ^ 2) volume 0 T :=
    hnorm_v'_cont.intervalIntegrable 0 T
  have hInt_Av : IntervalIntegrable (fun t => ‖A (v t)‖ ^ 2) volume 0 T :=
    hnorm_Av_cont.intervalIntegrable 0 T
  have hInt_cross : IntervalIntegrable (fun t => -2 * ⟪deriv v t, A (v t)⟫) volume 0 T :=
    hcross_cont.intervalIntegrable 0 T
  have henergy :
      (∫ t in (0 : ℝ)..T, ‖deriv v t‖ ^ 2) +
        (∫ t in (0 : ℝ)..T, ‖A (v t)‖ ^ 2) +
        ⟪-A (v T), v T⟫ =
      ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
    have hfun : (fun t => ‖f t‖ ^ 2) =
        fun t => (‖deriv v t‖ ^ 2 + ‖A (v t)‖ ^ 2) + (-2 * ⟪deriv v t, A (v t)⟫) :=
      funext hf_norm
    rw [hfun, intervalIntegral.integral_add (hInt_v'.add hInt_Av) hInt_cross,
      intervalIntegral.integral_add hInt_v' hInt_Av, hFTC]
  refine ⟨henergy, ?_⟩
  have hI1_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ‖deriv v t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ => sq_nonneg _
  have hI2_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ‖A (v t)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ => sq_nonneg _
  have hI3_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ => sq_nonneg _
  have hE_nonneg : 0 ≤ ⟪-A (v T), v T⟫ := by
    rw [inner_neg_left]
    linarith [hdiss (v T)]
  set a := Real.sqrt (∫ t in (0 : ℝ)..T, ‖deriv v t‖ ^ 2)
  set b := Real.sqrt (∫ t in (0 : ℝ)..T, ‖A (v t)‖ ^ 2)
  set c := Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2)
  have ha2 : a ^ 2 = ∫ t in (0 : ℝ)..T, ‖deriv v t‖ ^ 2 := Real.sq_sqrt hI1_nonneg
  have hb2 : b ^ 2 = ∫ t in (0 : ℝ)..T, ‖A (v t)‖ ^ 2 := Real.sq_sqrt hI2_nonneg
  have hc2 : c ^ 2 = ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := Real.sq_sqrt hI3_nonneg
  have hsum_sq : a ^ 2 + b ^ 2 ≤ c ^ 2 := by linarith
  have hsq : (a + b) ^ 2 ≤ (Real.sqrt 2 * c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (a - b)]
  have hL_nonneg : 0 ≤ a + b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hR_nonneg : 0 ≤ Real.sqrt 2 * c := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith
