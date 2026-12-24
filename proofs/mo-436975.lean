import OMAStatements.S_mo_436975

open Polynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  classical
  have hp0 : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  rw [← Polynomial.X_pow_dvd_iff]
  have hX : (X : ℂ[X]) = X - C 0 := by simp
  rw [hX, ← le_rootMultiplicity_iff hp0, ← count_roots, hA.roots_charpoly_eq_eigenvalues,
    hA.rank_eq_card_non_zero_eigs]
  have hcount : Multiset.count (0 : ℂ)
      (Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) Finset.univ.val) =
      (Finset.univ.filter fun i => hA.eigenvalues i = 0).card := by
    rw [Multiset.count_map, Finset.card]
    congr 1
    refine Multiset.filter_congr fun i _ => ?_
    simp only [Function.comp_apply]
    constructor
    · intro h; exact RCLike.ofReal_eq_zero.mp h.symm
    · intro h; rw [h]; simp
  rw [hcount]
  have hsplit : (Finset.univ.filter fun i => hA.eigenvalues i = 0).card +
      Fintype.card {i // hA.eigenvalues i ≠ 0} = n := by
    rw [Fintype.card_subtype]
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => hA.eigenvalues i = 0)
    simpa using this
  omega
