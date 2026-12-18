import OMAStatements.S_mo_270683
import Mathlib

/-!
Direct verification: monotonicity and the pointwise bounds follow from linear arithmetic, and
the ratio equals a - x⁻¹ for positive x, which tends to a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_270683.main := by
  intro a ha
  refine ⟨fun x y hxy => ?_, fun x hx => ⟨by nlinarith, by linarith, by linarith [Real.sqrt_nonneg x]⟩, ?_⟩
  · show a * x - 1 < a * y - 1
    nlinarith
  · have h : Filter.Tendsto (fun x : ℝ => a - x⁻¹) Filter.atTop (nhds (a - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [eq_div_iff hx.ne', sub_mul, inv_mul_cancel₀ hx.ne']
