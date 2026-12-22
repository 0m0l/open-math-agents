import OMAStatements.S_mo_395553

open OMA.S_mo_395553 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_395553.main := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · intro R A _ _ _ I J eI eJ
    constructor
    · intro h
      have hIJ : I ≤ J := fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (h x hx)
      let q := Ideal.Quotient.factorₐ R hIJ
      let f := eJ.toLinearMap.comp (q.toLinearMap.comp eI.symm.toLinearMap)
      have hq : Function.Surjective q := Ideal.Quotient.factor_surjective hIJ
      have hf : Function.Surjective f :=
        eJ.surjective.comp (hq.comp eI.symm.surjective)
      have hi := OrzechProperty.injective_of_surjective_endomorphism f hf
      have hqi : Function.Injective q := by
        intro x y hxy
        apply eI.injective
        apply hi
        change eJ (q (eI.symm (eI x))) = eJ (q (eI.symm (eI y)))
        simpa using congrArg eJ hxy
      apply le_antisymm hIJ
      intro x hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply hqi
      simpa [q] using (Ideal.Quotient.eq_zero_iff_mem.mpr hx :
        Ideal.Quotient.mk J x = 0)
    · rintro rfl
      exact fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · intro A _ g f hg
    constructor
    · intro x y
      rw [← mul_sub]
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨z, hg _ _ (by simpa only [mul_assoc] using hz)⟩
      · rintro ⟨z, hz⟩
        exact ⟨z, by rw [hz, mul_assoc]⟩
    · intro z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, by simp⟩
      · rintro ⟨x, y, hy⟩
        refine ⟨f * y + x, ?_⟩
        rw [mul_add, ← mul_assoc, ← hy, sub_add_cancel]
  · intro B _ r hr
    have hp (roots : Fin d → B) : pushClass r roots =
        ∑ t ∈ Finset.univ.powersetCard (d - r), ∏ i ∈ t, roots i := by
      classical
      unfold pushClass
      simp_rw [add_comm X]
      rw [Finset.prod_add, finsetSum_coeff, Finset.powersetCard_eq_filter,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t ht
      have hc : (Finset.univ \ t).card = d - t.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ t)]
        simp
      have ht' : t.card ≤ d := by simpa using Finset.card_le_univ t
      have he : (r = d - t.card) ↔ t.card = d - r := by omega
      rw [Finset.prod_const, hc, ← map_prod, coeff_C_mul_X_pow]
      simp only [he]
    exact ⟨hp, fun l diag => hp (graphRoot l diag)⟩
