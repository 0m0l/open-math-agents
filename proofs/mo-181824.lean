import OMAStatements.S_mo_181824
import Mathlib

/-!
The first part is linearity of the inner product in its first argument. For the other two
parts take the unit vector x in the direction of a - b, which gives a positive value of
the inner product with a - b, and its opposite -x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have hv : a - b ≠ 0 := sub_ne_zero.mpr hab
  have key : ∀ x, (inner ℝ a x > inner ℝ b x ↔ 0 < inner ℝ (a - b) x) := by
    intro x
    rw [inner_sub_left, sub_pos]
  have hp : 0 < ‖a - b‖ := norm_pos_iff.mpr hv
  have hn : ‖(‖a - b‖⁻¹ : ℝ) • (a - b)‖ = 1 := norm_smul_inv_norm hv
  have hpos : 0 < inner ℝ (a - b) ((‖a - b‖⁻¹ : ℝ) • (a - b)) := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr hp) (pow_pos hp 2)
  refine ⟨key, ⟨_, hn, (key _).mpr hpos⟩, ⟨-((‖a - b‖⁻¹ : ℝ) • (a - b)), ?_, ?_⟩⟩
  · rw [norm_neg, hn]
  · rw [inner_neg_right, inner_neg_right, neg_lt_neg_iff]
    exact (key _).mpr hpos
