import OMAStatements.S_mo_181824
import Mathlib

private lemma positiveDirection (a b : EuclideanSpace ℝ (Fin 3)) (h : a ≠ b) : ∃ x, ‖x‖ = 1 ∧ inner ℝ a x > inner ℝ b x := by
  let d := a - b
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  refine ⟨‖d‖⁻¹ • d, ?_, ?_⟩
  · simp [norm_smul, Real.norm_eq_abs, abs_of_pos hn, hn.ne']
  · apply sub_pos.mp
    rw [← inner_sub_left]
    change 0 < inner ℝ d (‖d‖⁻¹ • d)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    positivity

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b h
  refine ⟨?_, positiveDirection a b h, positiveDirection b a h.symm⟩
  intro x
  rw [inner_sub_left, sub_pos]
