import OMAStatements.S_arxiv_2103_14106

open OMA.S_arxiv_2103_14106 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main := by
  intro K _ n d hn hd
  have key : ∀ d, hilbert K n d = (n + d - 1).choose d := by
    intro d
    unfold hilbert
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
    change Module.finrank K (MvPolynomial.restrictSupport K {f : Fin n →₀ ℕ | f.degree = d}) = _
    rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)]
    have hs : {f : Fin n →₀ ℕ | f.degree = d} =
        ((Finset.univ : Finset (Fin n)).finsuppAntidiag d : Set (Fin n →₀ ℕ)) := by
      ext f
      simp [Finsupp.degree_eq_sum]
    rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose,
      Finset.card_univ, Fintype.card_fin]
  refine ⟨key d, ?_⟩
  rw [key (d + 1)]
  congr 1
  omega
