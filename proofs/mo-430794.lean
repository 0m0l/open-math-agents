import OMAStatements.S_mo_430794

open scoped Pointwise
open PrimeSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_430794.main := by
  intro A B G _ _ _ _ _ _ _ _ _ _ _ p _ P _ _ I
  have integral : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  have eq : I.minimalPrimes = MulAction.orbit G P := by
    rw [Algebra.IsInvariant.orbit_eq_primesOver A B G p P]
    ext Q
    constructor
    · intro h
      have prime : Q.IsPrime := h.1.1
      have hle : p ≤ Q.under A := Ideal.map_le_iff_le_comap.mp h.1.2
      obtain ⟨R, hrq, hr, hover⟩ := Ideal.exists_ideal_le_liesOver_of_le Q hle
      have hi : I ≤ R := Ideal.map_le_iff_le_comap.mpr hover.over.le
      have hqr : Q ≤ R := h.2 ⟨hr, hi⟩ hrq
      exact ⟨prime, (le_antisymm hrq hqr) ▸ hover⟩
    · intro h
      have prime : Q.IsPrime := h.1
      have hover : p = Q.under A := h.2.over
      refine ⟨⟨prime, Ideal.map_le_iff_le_comap.mpr hover.le⟩, ?_⟩
      intro R hR hrq
      have hprime : R.IsPrime := hR.1
      have hle : p ≤ R.under A := Ideal.map_le_iff_le_comap.mp hR.2
      have he : R.under A = Q.under A :=
        le_antisymm (Ideal.comap_mono hrq) (hover.symm.le.trans hle)
      obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G R Q he
      have hs : R ≤ g • R := hrq.trans hg.le
      exact hg.le.trans (smul_eq_of_le_smul hs).le
  refine ⟨eq, ?_, ?_⟩
  · rw [MulAction.index_stabilizer, ← eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Ideal.minimalPrimes.equivIrreducibleComponents I).toEquiv).symm
  · intro Q _ R _
    rw [← zeroLocus_sup]
    exact ⟨rfl, zeroLocus_empty_iff_eq_top⟩
