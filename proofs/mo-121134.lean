import OMAStatements.S_mo_121134
import Mathlib
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  intro h
  have hc : ContinuousOn (fun x : ℝ => -(1+x)) (uIcc (1/2 : ℝ) (3/2)) := by fun_prop
  have hm := h.continuousOn_mul hc
  have he : (fun x : ℝ => -(1+x) * (1/(1-x^2))) =ᵐ[volume.restrict (uIoc (1/2 : ℝ) (3/2))] (fun x => (x-1)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hp : 0 < 1+x := by linarith [hx.1]
    by_cases heq : x = 1
    · subst x; norm_num
    · have h₁ : x-1 ≠ 0 := sub_ne_zero.mpr heq
      have h₂ : 1-x^2 ≠ 0 := by rw [show 1-x^2 = -(x-1)*(1+x) by ring]; exact mul_ne_zero (neg_ne_zero.mpr h₁) hp.ne'
      field_simp; ring
  have hi := hm.congr_ae he
  norm_num at *
