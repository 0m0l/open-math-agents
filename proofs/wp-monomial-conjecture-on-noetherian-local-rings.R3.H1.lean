import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R3

theorem OMA.solution : OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R3.H1 := by
  intro R _ _ d hd
  obtain ⟨l, hl⟩ := (Order.le_krullDim_iff (α := PrimeSpectrum R) (n := d)).mp
    (le_of_eq hd.symm)
  refine ⟨l.head.asIdeal, l.head.isPrime, le_antisymm ?_ ?_⟩
  · exact hd ▸ ringKrullDim_quotient_le _
  · rw [ringKrullDim_quotient]
    have mem : ∀ i, l i ∈ PrimeSpectrum.zeroLocus (R := R) (l.head.asIdeal : Set R) := by
      intro i
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      exact (l.monotone (Fin.zero_le i) : l.head ≤ l i)
    let m : LTSeries (PrimeSpectrum.zeroLocus (R := R) (l.head.asIdeal : Set R)) :=
      ⟨l.length, fun i => ⟨l i, mem i⟩, fun i => l.step i⟩
    have := Order.LTSeries.length_le_krullDim m
    rw [← hl]; exact_mod_cast this
