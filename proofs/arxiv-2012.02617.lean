import OMAStatements.S_arxiv_2012_02617

open OMA.S_arxiv_2012_02617

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main := by
  intro m n b r c _ _ _ hrb _ hsum
  constructor
  · intro h k hkn _
    exact h k hkn
  · intro h k hkn
    by_cases hkb : k ≤ b
    · exact h k hkn hkb
    · push_neg at hkb
      have hconj_zero : ∀ j : Fin n, ¬ j.val < k → conjugate r j = 0 := by
        intro j hj
        unfold conjugate
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have := hrb i
        omega
      have hr : prefixSum (conjugate (n := n) r) k = ∑ j : Fin n, conjugate r j := by
        unfold prefixSum
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro j _ hj
        exact hconj_zero j (by simpa using hj)
      calc
        prefixSum c k ≤ ∑ j : Fin n, c j :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ j : Fin n, conjugate r j := hsum
        _ = prefixSum (conjugate (n := n) r) k := hr.symm

