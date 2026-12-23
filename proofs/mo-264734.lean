import OMAStatements.S_mo_264734

-- Problem: mo-264734 (statement written in this run, statements/mo-264734.lean)
-- Credit: @julianibarz

open OMA.S_mo_264734

theorem OMA.solution : type_of% @OMA.S_mo_264734.main := by
  intro n d X
  have rowCount : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro a
    unfold constantRows distance
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    calc
      n = ∑ _ : Fin n, (1 : ℕ) := rowCount.symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : ∀ j k, X i j = X i k
        · rw [if_pos h]
          exact Nat.le_add_right 1 _
        · have hw : ∃ j, X i a ≠ X i j := by
            by_contra! he
            exact h fun j k => (he j).symm.trans (he k)
          obtain ⟨j, hj⟩ := hw
          simpa only [if_neg h, zero_add, if_neg hj] using
            (Finset.single_le_sum
              (f := fun k : Fin d => if X i a = X i k then 0 else (1 : ℕ))
              (fun k _ => Nat.zero_le _) (Finset.mem_univ j))
  · intro a b c
    calc
      _ ≤ 2 * (∑ _ : Fin n, (1 : ℕ)) := by
        unfold constantRows distance
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        by_cases h : ∀ j k, X i j = X i k
        · rw [if_pos h]
          simp [h b a, h c a]
        · rw [if_neg h]
          cases X i a <;> cases X i b <;> cases X i c <;> decide
      _ = 2 * n := by rw [rowCount]
  · intro a b u v
    calc
      _ ≤ 2 * (∑ _ : Fin n, (1 : ℕ)) + columnSum X a + columnSum X b := by
        unfold constantRows distance columnSum
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        by_cases h : ∀ j k, X i j = X i k
        · rw [if_pos h]
          simp [h b a, h u a, h v a]
        · rw [if_neg h]
          cases X i a <;> cases X i b <;> cases X i u <;> cases X i v <;> decide
      _ = _ := by rw [rowCount]
