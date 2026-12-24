import OMAStatements.S_arxiv_2012_02617

open OMA.S_arxiv_2012_02617 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main := by
  intro m n b r c _ _ _ hrb _ hsum
  constructor
  · intro h k hk _
    exact h k hk
  · intro h k hk
    by_cases hkb : k ≤ b
    · exact h k hk hkb
    · -- for k > b the conjugate prefix sum is the total
      have hz : ∀ j : Fin n, ¬ j.val < k → conjugate r j = 0 := by
        intro j hj
        unfold conjugate
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have := hrb i
        omega
      have h1 : prefixSum (conjugate (n := n) r) k = ∑ j, conjugate (n := n) r j := by
        unfold prefixSum
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs with hj
        · rfl
        · rw [hz j hj]
      have h2 : prefixSum c k ≤ ∑ j, c j := by
        unfold prefixSum
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      rw [h1, ← hsum]
      exact h2
