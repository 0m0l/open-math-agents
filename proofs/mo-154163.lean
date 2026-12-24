import OMAStatements.S_mo_154163
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open OMA.S_mo_154163
open scoped RealInnerProductSpace
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_154163.main := by
  intro H _ _ A v f T hT hsym hneg hv hd hv0 heq
  let p : ℝ → ℝ := fun t => ‖deriv v t‖ ^ 2
  let q : ℝ → ℝ := fun t => ‖A (v t)‖ ^ 2
  let r : ℝ → ℝ := fun t => -2 * ⟪deriv v t, A (v t)⟫
  let e : ℝ → ℝ := fun t => -⟪A (v t), v t⟫
  have hAv : Continuous (fun t => A (v t)) := A.continuous.comp hv.continuous
  have hp : IntervalIntegrable p volume 0 T :=
    (hd.norm.pow 2).intervalIntegrable 0 T
  have hq : IntervalIntegrable q volume 0 T :=
    (hAv.norm.pow 2).intervalIntegrable 0 T
  have hr : IntervalIntegrable r volume 0 T :=
    (continuous_const.mul (hd.inner hAv)).intervalIntegrable 0 T
  have henergy (t : ℝ) : HasDerivAt e (r t) t := by
    have hvt := (hv t).hasDerivAt
    have hAt : HasDerivAt (fun s => A (v s)) (A (deriv v t)) t :=
      A.hasFDerivAt.comp_hasDerivAt t hvt
    have h := (hAt.inner ℝ hvt).neg
    change HasDerivAt e (-(⟪A (v t), deriv v t⟫ + ⟪A (deriv v t), v t⟫)) t at h
    convert h using 1
    dsimp [r]
    rw [real_inner_comm (deriv v t) (A (v t)), hsym (deriv v t) (v t)]
    ring
  have he0 : e 0 = 0 := by simp [e, hv0]
  have hint : (∫ t in (0 : ℝ)..T, r t) = e T := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => henergy t) hr, he0, sub_zero]
  have hexpand (t : ℝ) : p t + q t + r t = ‖f t‖ ^ 2 := by
    have hsub : deriv v t - A (v t) = f t := by
      rw [heq t, add_comm, add_sub_cancel_right]
    rw [← hsub, norm_sub_sq_real]
    dsimp [p, q, r]
    ring
  have hid : (∫ t in (0 : ℝ)..T, p t) + (∫ t in (0 : ℝ)..T, q t) + e T =
      ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
    rw [← hint, ← intervalIntegral.integral_add hp hq,
      ← intervalIntegral.integral_add (hp.add hq) hr]
    exact intervalIntegral.integral_congr (fun t _ => hexpand t)
  constructor
  · simpa only [p, q, e, inner_neg_left] using hid
  · let a := ∫ t in (0 : ℝ)..T, p t
    let b := ∫ t in (0 : ℝ)..T, q t
    let c := ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2
    change Real.sqrt a + Real.sqrt b ≤ Real.sqrt 2 * Real.sqrt c
    have ha : 0 ≤ a :=
      intervalIntegral.integral_nonneg_of_forall hT (fun t => sq_nonneg ‖deriv v t‖)
    have hb : 0 ≤ b :=
      intervalIntegral.integral_nonneg_of_forall hT (fun t => sq_nonneg ‖A (v t)‖)
    have hc : 0 ≤ c :=
      intervalIntegral.integral_nonneg_of_forall hT (fun t => sq_nonneg ‖f t‖)
    have he : 0 ≤ e T := neg_nonneg.mpr (hneg (v T))
    have habc : a + b ≤ c := by
      change a + b + e T = c at hid
      linarith
    apply (sq_le_sq₀ (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
      (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg c))).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hc]
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]
