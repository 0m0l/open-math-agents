import OMAStatements.S_mo_327608
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_327608.main := by
  intro E U _ _ _ _ a b hab A B x y u v L F D p q hD hF hx hy hi hp hadj hstat
  intro l k d r s gap hk hl hd
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t => p t (y t - x t)) (-d t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have h1 := (hp t ht).clm_apply ((hy t ht).sub (hx t ht))
    have h2 : HasDerivAt (fun t => p t (y t - x t))
        (q t (y t - x t) + p t (A t (y t) + B t (v t) - (A t (x t) + B t (u t)))) t := h1
    refine h2.congr_deriv ?_
    have e2 := hstat t ht (v t - u t)
    have e3 : D t (y t - x t, v t - u t) = D t (y t - x t, 0) + D t (0, v t - u t) := by
      rw [← map_add]; simp
    show _ = -(D t (y t - x t, v t - u t))
    rw [hadj t ht (y t - x t), e3]
    have e4 : A t (y t) + B t (v t) - (A t (x t) + B t (u t)) =
        A t (y t - x t) + B t (v t - u t) := by
      simp only [map_sub]; abel
    rw [e4, map_add]
    linarith
  have hint : ∫ t in a..b, -d t = p b (y b - x b) - p a (y a - x a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hd.neg
  rw [intervalIntegral.integral_neg, hi, sub_self, map_zero, sub_zero] at hint
  have hr : IntervalIntegrable r volume a b := (hk.sub hl).sub hd
  have hrint : ∫ t in a..b, r t =
      (∫ t in a..b, k t) - (∫ t in a..b, l t) - ∫ t in a..b, d t := by
    simp only [r]
    rw [intervalIntegral.integral_sub (hk.sub hl) hd, intervalIntegral.integral_sub hk hl]
  have hgap : gap = (∫ t in a..b, r t) + s := by
    simp only [gap, s]
    rw [hrint]
    linarith
  refine ⟨hgap, ?_⟩
  intro lo up hlo hup hbd
  have h1 : ∫ t in a..b, lo t ≤ ∫ t in a..b, r t :=
    intervalIntegral.integral_mono_on hab hlo hr (fun t ht => (hbd t ht).1)
  have h2 : ∫ t in a..b, r t ≤ ∫ t in a..b, up t :=
    intervalIntegral.integral_mono_on hab hr hup (fun t ht => (hbd t ht).2)
  constructor <;> linarith
