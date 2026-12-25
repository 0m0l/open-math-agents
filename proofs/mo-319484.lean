import OMAStatements.S_mo_319484

theorem OMA.solution : type_of% @OMA.S_mo_319484.main := by
  constructor
  · intro R S _ _ _ _ h
    apply le_antisymm
    · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
      intro P Q hPQ
      refine lt_of_le_of_ne (Ideal.comap_mono (show P.asIdeal ≤ Q.asIdeal from hPQ.le)) ?_
      intro he
      exact hPQ.ne (PrimeSpectrum.ext (Algebra.QuasiFinite.eq_of_le_of_under_eq
        (R := R) P.asIdeal Q.asIdeal hPQ.le (congrArg PrimeSpectrum.asIdeal he)))
    · refine iSup_le fun l : LTSeries (PrimeSpectrum R) ↦ ?_
      obtain ⟨P, hP⟩ := h l.last
      have : P.asIdeal.LiesOver l.last.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hP.symm⟩
      obtain ⟨L, hL, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P.asIdeal
      exact le_sSup ⟨L, by simp only [hL]⟩
  · intro K _
    simp [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
