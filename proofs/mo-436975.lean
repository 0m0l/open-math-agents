import OMAStatements.S_mo_436975

-- Problem: mo-436975
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  classical
  have hmonic : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hz : Polynomial.rootMultiplicity (0 : ℂ) A.charpoly =
      Fintype.card {i // hA.eigenvalues i = 0} := by
    rw [← Polynomial.count_roots, hA.roots_charpoly_eq_eigenvalues, Multiset.count_map]
    refine (Fintype.card_of_subtype (Finset.univ.filter _) (fun i => ?_)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · intro h
      exact RCLike.ofReal_eq_zero.1 h.symm
    · intro h
      rw [h]
      exact RCLike.ofReal_zero.symm
  have hzle : Fintype.card {i // hA.eigenvalues i = 0} ≤ n := by
    have h := Fintype.card_subtype_le (fun i : Fin n => hA.eigenvalues i = 0)
    simpa using h
  have hrank : A.rank = n - Fintype.card {i // hA.eigenvalues i = 0} := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype_compl, Fintype.card_fin]
  rw [hrank, ← Polynomial.X_pow_dvd_iff]
  have hX : (Polynomial.X : Polynomial ℂ) = Polynomial.X - Polynomial.C 0 := by simp
  rw [hX, ← Polynomial.le_rootMultiplicity_iff hmonic, hz]
  omega
