import OMAStatements.S_mo_279790

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_279790.main := by
  intro k L _ _ _ _ K
  have key : ∀ t : K, Transcendental k t → (Algebra.trdeg k K = 1 ↔
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) K) := by
    intro t ht
    have hx : AlgebraicIndependent k (fun _ : Unit => t) :=
      algebraicIndependent_unique_type_iff.mpr ht
    rw [IntermediateField.isAlgebraic_adjoin_iff_top]
    constructor
    · intro h
      have hb := hx.isTranscendenceBasis_of_trdeg_le (by rw [h]; exact one_lt_aleph0)
        (by rw [h, Cardinal.mk_fintype, Fintype.card_unit]; simp)
      exact (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mp hb).2
    · intro h
      have hb := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hx, h⟩
      rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_unit]; simp
  refine ⟨⟨fun h => ?_, fun ⟨t, ht, h⟩ => (key t ht).mpr h⟩,
    fun h t ht => (key t ht).mp h⟩
  have hna : ¬ Algebra.IsAlgebraic k K := by
    rw [← trdeg_eq_zero_iff, h]; exact one_ne_zero
  obtain ⟨t, ht⟩ : ∃ t : K, Transcendental k t := by
    by_contra hc
    push_neg at hc
    exact hna ⟨fun x => by simpa [Transcendental] using hc x⟩
  exact ⟨t, ht, (key t ht).mp h⟩
