import OMAStatements.S_mo_57962
import Mathlib

open OMA.S_mo_57962 in
theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  have hq : 0 < b * c / (d * a) := by positivity
  have hs0 : 0 < Real.sqrt (b * c / (d * a)) := Real.sqrt_pos.2 hq
  have hss : Real.sqrt (b * c / (d * a)) ^ 2 = b * c / (d * a) := Real.sq_sqrt hq.le
  set s := Real.sqrt (b * c / (d * a)) with hsdef
  have hbc : b * c = s ^ 2 * (d * a) := by
    rw [hss]; field_simp
  constructor
  · refine ⟨1 / (2 * (1 + s)) / a, s / (2 * (1 + s)) / c, 1, s * a / b,
      by positivity, by positivity, one_pos, by positivity, ?_, ?_, ?_, ?_⟩
    all_goals
      field_simp
      all_goals first | ring1 | linear_combination (-1 : ℝ) * hbc | linear_combination hbc
  · intro l m α β hl hm hα hβ ⟨h1, h2, h3, h4⟩
    have hy : l * β * b = 1 / 2 - l * α * a := by linarith
    have hz : m * α * c = 1 / 2 - l * α * a := by linarith
    have hw : m * β * d = l * α * a := by linarith
    have hX : 0 < l * α * a := by positivity
    have hY : 0 < 1 / 2 - l * α * a := by rw [← hy]; positivity
    have e1 : (l * α * a) * (m * β * d) * (b * c) = (l * β * b) * (m * α * c) * (a * d) := by ring
    rw [hy, hz, hw, hbc] at e1
    have e2 : ((l * α * a) * s) ^ 2 = (1 / 2 - l * α * a) ^ 2 := by
      have hda : 0 < d * a := by positivity
      have : ((l * α * a) * s) ^ 2 * (d * a) = (1 / 2 - l * α * a) ^ 2 * (d * a) := by
        linear_combination e1
      exact mul_right_cancel₀ hda.ne' this
    have e3 : (l * α * a) * s = 1 / 2 - l * α * a := by
      have hprod : ((l * α * a) * s - (1 / 2 - l * α * a)) *
          ((l * α * a) * s + (1 / 2 - l * α * a)) = 0 := by
        linear_combination e2
      rcases mul_eq_zero.1 hprod with h | h
      · linarith
      · have : 0 < (l * α * a) * s + (1 / 2 - l * α * a) := by positivity
        linarith
    refine ⟨?_, by rw [hy, hz], by rw [hw]⟩
    rw [eq_div_iff (by positivity)]
    linear_combination 2 * e3
