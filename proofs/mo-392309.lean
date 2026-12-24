import OMAStatements.S_mo_392309
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_392309.main := by
  intro R _ α n hn
  have h1 : (1 - α) * (∑ i ∈ Finset.range n, α ^ i) = 1 := by
    rw [mul_neg_geom_sum, hn, sub_zero]
  have h2 : (∑ i ∈ Finset.range n, α ^ i) * (1 - α) = 1 := by
    rw [geom_sum_mul_neg, hn, sub_zero]
  refine ⟨⟨⟨1 - α, _, h1, h2⟩, rfl⟩, h1, h2, ?_⟩
  intro M _ _ m
  rw [hn, zero_smul]
