import OMAStatements.S_arxiv_2603_13105

open OMA.S_arxiv_2603_13105
open scoped BigOperators Nat

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13105.main := by
  classical
  intro V _ r free hr remaining
  subst r
  have degree (f : V →₀ ℕ) : f.sum (fun _ n => n) = ∑ v, f v :=
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)
  by_cases hz : remaining = 0
  · subst remaining
    simp only [removalCoeff, zero_le, if_true, tsub_zero,
      MvPolynomial.coeff_sum_X_pow_of_fintype, degree, Nat.cast_id]
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    rfl
  rw [if_neg hz]
  unfold removalCoeff
  split_ifs with h
  · have pos : ∃ v, remaining v ≠ 0 := by
      by_contra! he
      exact hz (by ext v; exact he v)
    obtain ⟨v,hv⟩ := pos
    have small : (∑ i, (free-remaining) i) < ∑ i, free i := by
      apply Finset.sum_lt_sum
      · intro i _
        simp [Finsupp.tsub_apply]
      · refine ⟨v, Finset.mem_univ _, ?_⟩
        rw [Finsupp.tsub_apply]
        have hh := h v
        omega
    rw [MvPolynomial.coeff_sum_X_pow_of_fintype, degree, if_neg small.ne]
    rfl
  · rfl
