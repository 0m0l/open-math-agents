import OMAStatements.S_mo_339867

/-!
Source: https://mathoverflow.net/questions/339867
Credit: @Kay0k1

Finite jump clock estimate in a weighted sample model: pairwise orthogonal centered clock errors with second moments bounded by C times jump fourth moments give the same mean-square bound for the total clock error. No embedding existence claim.
-/

open OMA.S_mo_339867

theorem OMA.solution : type_of% @OMA.S_mo_339867.main := by
  intro Ω J _ _ p e Δ C ho hd
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · simpa only [pow_two, Finset.mul_sum] using hd i
  · intro j _ hj
    exact ho j i hj
  · simp
