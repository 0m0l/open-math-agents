import OMAStatements.S_mo_181824
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b h
  have v := sub_ne_zero.2 h
  have k : ∀ x, (inner ℝ a x > inner ℝ b x ↔ 0 < inner ℝ (a-b) x) := fun x => by rw [inner_sub_left, sub_pos]
  have n := norm_smul_inv_norm (𝕜 := ℝ) v
  have p : 0 < inner ℝ (a-b) ((‖a-b‖⁻¹ : ℝ) • (a-b)) := by simp [real_inner_smul_right, v]
  exact ⟨k, ⟨_, n, (k _).2 p⟩, -(‖a-b‖⁻¹ • (a-b)), (norm_neg _).trans n, by have := (k _).2 p; simp only [inner_neg_right]; linarith⟩
