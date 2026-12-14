import OMAStatements.S_arxiv_2604_00124

open OMA.S_arxiv_2604_00124

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  constructor
  · intro L R K _ _ _ P weight f g z
    unfold multiplyBySum shuffle
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsum_perm : ∑ x : L ⊕ R, z x =
        (∑ i : L, z (σ (Sum.inl i))) + (∑ j : R, z (σ (Sum.inr j))) := by
      rw [← Equiv.sum_comp σ z, Fintype.sum_sum_type]
    rw [hsum_perm]
    ring
  · intro ι R _ _ _ pairing d f _ hfilt k p hk hsurj hne
    have hmul : OMA.S_arxiv_2604_00124.translate p (f * ∑ i : ι, MvPolynomial.X i) =
        OMA.S_arxiv_2604_00124.translate p f * OMA.S_arxiv_2604_00124.translate p (∑ i : ι, MvPolynomial.X i) := map_mul _ _ _
    have hf_ne : OMA.S_arxiv_2604_00124.translate p f ≠ 0 := by
      intro h0
      apply hne
      rw [hmul, h0, zero_mul]
    have hdegS : (OMA.S_arxiv_2604_00124.translate p (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι R))).totalDegree ≤ 1 := by
      rw [map_sum]
      refine (MvPolynomial.totalDegree_finset_sum _ _).trans ?_
      refine Finset.sup_le fun i _ => ?_
      unfold OMA.S_arxiv_2604_00124.translate
      simp only [MvPolynomial.eval₂Hom_X']
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      rw [MvPolynomial.totalDegree_C (MvPolynomial.X i : MvPolynomial ι R), max_le_iff]
      exact ⟨Nat.zero_le 1, (MvPolynomial.totalDegree_X (R := MvPolynomial ι R) (p i)).le⟩
    have hdeg_mul : (OMA.S_arxiv_2604_00124.translate p (f * ∑ i : ι, MvPolynomial.X i)).totalDegree ≤
        (OMA.S_arxiv_2604_00124.translate p f).totalDegree + 1 := by
      rw [hmul]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left hdegS _)
    have hf_bd := hfilt k p hk hsurj hf_ne
    have hdeg_Z : ((OMA.S_arxiv_2604_00124.translate p (f * ∑ i : ι, MvPolynomial.X i)).totalDegree : ℤ) ≤
        ((OMA.S_arxiv_2604_00124.translate p f).totalDegree : ℤ) + 1 := by
      exact_mod_cast hdeg_mul
    linarith
