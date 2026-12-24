import OMAStatements.S_mo_392309
import Mathlib.Algebra.Ring.GeomSum

theorem OMA.solution : type_of% @OMA.S_mo_392309.main := by
  intro R _ α n h
  have hl : (1 - α) * (∑ i ∈ Finset.range n, α ^ i) = 1 := by
    rw [← neg_sub α 1, neg_mul, mul_geom_sum, h, zero_sub, neg_neg]
  have hr : (∑ i ∈ Finset.range n, α ^ i) * (1 - α) = 1 := by
    rw [geom_sum_mul_neg, h, sub_zero]
  refine ⟨⟨⟨1 - α, ∑ i ∈ Finset.range n, α ^ i, hl, hr⟩, rfl⟩, hl, hr, ?_⟩
  intro M _ _ m
  rw [h, zero_smul]
