import OMAStatements.S_mo_268524

open OMA.S_mo_268524

namespace OMA.P_mo_268524

lemma key (d : Bidegree) (h : hasSection d) : 0 ≤ d.1 ∧ 0 ≤ d.2 := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hp
  have hd := hw hs
  have h0 : (0 : ℤ × ℤ) ≤ Finsupp.weight weight s := by
    rw [Finsupp.weight_apply]
    unfold Finsupp.sum
    apply Finset.sum_nonneg
    intro i _
    apply nsmul_nonneg
    rcases i with i | i <;> exact ⟨by simp [weight], by simp [weight]⟩
  rw [hd] at h0
  exact ⟨h0.1, h0.2⟩

end OMA.P_mo_268524

theorem OMA.solution : type_of% @OMA.S_mo_268524.main := by
  refine ⟨(1, -1), (-1, 1), ?_, ?_⟩
  · intro D hD n hn hs
    obtain ⟨h1, h2⟩ := OMA.P_mo_268524.key _ hs
    rw [Prod.smul_fst] at h1
    rw [Prod.smul_snd] at h2
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, nsmul_eq_mul] at h1 h2
    norm_num at h1 h2
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    rcases hD with h | h
    · obtain ⟨_, k2⟩ := OMA.P_mo_268524.key _ h
      simp only [Prod.fst_sub, Prod.snd_sub] at k2
      have : (0 : ℤ) ≤ 2 * D.2 := by
        by_contra hc
        push_neg at hc
        nlinarith
      omega
    · obtain ⟨k1, _⟩ := OMA.P_mo_268524.key _ h
      simp only [Prod.fst_sub, Prod.snd_sub] at k1
      have : (0 : ℤ) ≤ 2 * D.1 := by
        by_contra hc
        push_neg at hc
        nlinarith
      omega
  · intro h
    have := h (1, -1) (Or.inl ⟨1, one_ne_zero, by
      rw [sub_self]; exact MvPolynomial.isWeightedHomogeneous_one ℂ weight⟩)
    simp [degree] at this
