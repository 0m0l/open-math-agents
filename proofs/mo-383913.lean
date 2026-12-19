import OMAStatements.S_mo_383913

/-!
# Counting edge and triangle configurations by their inventory

Source: https://mathoverflow.net/questions/383913
Credit: @pq321
-/

open OMA.S_mo_383913 AddMonoidAlgebra

-- Expand the inventory into single terms by simp, then every clause is a simp call
-- (support membership, Finsupp.sum over a finite sum of singles).
theorem OMA.solution : type_of% @OMA.S_mo_383913.main := by
  intro n m t a b
  have E : inventory n m t = ∑ u : EdgeSlots n m, ∑ v : TriangleSlots n t, single (tally u v) 1 := by
    simp [inventory, Fintype.sum_pow, Finset.sum_mul_sum, prod_single, tally]
  have T : ∀ s, coeffTotal m t a b s = slotTotal m t a b s := fun s => by
    simp [coeffTotal, slotTotal, E, ← Finsupp.sum_finsetSum_index, add_mul]
  exact ⟨fun f g => by simp [graphs, E, Finsupp.single_apply], T, by simp [T]⟩
