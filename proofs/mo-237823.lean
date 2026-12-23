import OMAStatements.S_mo_237823
import Mathlib

open Complex Filter Asymptotics

private lemma reflDiff (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℂ f (star z)) : DifferentiableAt ℂ (fun w => f (star w)) z ↔ deriv f (star z) = 0 := by
  have h := hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have c := h.comp z Complex.conjCLE.hasFDerivAt
  constructor
  · intro hd
    have e := c.unique (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have a := DFunLike.congr_fun e 1
    have b := DFunLike.congr_fun e I
    simp at a b
    rw [← a] at b
    have t : I * deriv f ((starRingEnd ℂ) z) = 0 := by linear_combination -b / 2
    exact (mul_eq_zero.mp t).resolve_left I_ne_zero
  · intro hz
    apply HasFDerivAt.differentiableAt (f' := (0 : ℂ →L[ℂ] ℂ))
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at c ⊢
    simp_all

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z h k a b
  dsimp only
  constructor
  · rw [star_star]; field_simp
  · rw [← reflDiff f z k]
    constructor
    · intro d
      have q := h.div d (div_ne_zero a b)
      apply q.congr_of_eventuallyEq
      filter_upwards [h.continuousAt.eventually_ne a] with w hw
      simp [hw]
    · exact fun d => h.div d b
