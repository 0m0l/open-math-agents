import OMAStatements.S_arxiv_2604_00124

open OMA.S_arxiv_2604_00124 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  refine ⟨?_, ?_⟩
  · intro L R K _ _ _ P weight f g z
    unfold multiplyBySum shuffle
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hσ : ∑ i, z i = ∑ l, z (σ (Sum.inl l)) + ∑ r, z (σ (Sum.inr r)) := by
      rw [← Fintype.sum_sum_type (fun x => z (σ x)), Equiv.sum_comp σ z]
    rw [hσ]
    ring
  · intro ι R _ _ _ pairing d f hd hf k p hk hp hne
    have hmul : translate (R := R) p (f * ∑ i, MvPolynomial.X i) =
        translate p f * translate p (∑ i, MvPolynomial.X i) := map_mul _ _ _
    have hfne : translate (R := R) p f ≠ 0 := by
      intro h; apply hne; rw [hmul, h, zero_mul]
    have h1 := hf k p hk hp hfne
    have hdeg : (translate (R := R) p (f * ∑ i, MvPolynomial.X i)).totalDegree ≤
        (translate p f).totalDegree + 1 := by
      rw [hmul]
      refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _)
      rw [map_sum]
      refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ?_)
      simp only [OMA.S_arxiv_2604_00124.translate, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp
      · simp
    have : (2 : ℤ) * ((translate (R := R) p (f * ∑ i, MvPolynomial.X i)).totalDegree : ℤ) ≤
        2 * ((translate (R := R) p f).totalDegree + 1 : ℕ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 hdeg
    push_cast at this
    linarith
