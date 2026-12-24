import OMAStatements.S_mo_349702

open OMA.S_mo_349702

theorem OMA.solution : type_of% @OMA.S_mo_349702.main := by
  intro R _
  rw [connectedSpace_iff_clopen, PrimeSpectrum.nonempty_iff_nontrivial]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun e he => ?_⟩
    have hc : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) :=
      PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
    rcases h _ hc with h₀ | h₁
    · left
      apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero
      rw [PrimeSpectrum.basicOpen_zero]
      exact TopologicalSpace.Opens.ext h₀
    · right
      apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one
      rw [PrimeSpectrum.basicOpen_one]
      exact TopologicalSpace.Opens.ext h₁
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun s hs => ?_⟩
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
    rcases h e he.eq with rfl | rfl
    · left
      rw [PrimeSpectrum.basicOpen_zero, TopologicalSpace.Opens.coe_bot]
    · right
      rw [PrimeSpectrum.basicOpen_one, TopologicalSpace.Opens.coe_top]
