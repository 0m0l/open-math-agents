import OMAStatements.S_arxiv_2111_08611
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08611.main := by
  intro d n _ v a b
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ‖∑ i, v i‖ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖v i‖)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    calc ‖∑ i, v i‖ ^ 2 ≤ (∑ i, ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  · have h := norm_sub_le (a + b) b
    rw [add_sub_cancel_right] at h
    have h2 : ‖a‖ ^ 2 ≤ (‖a + b‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖a + b‖ - ‖b‖)]
  · rw [norm_sub_sq_real]; ring
