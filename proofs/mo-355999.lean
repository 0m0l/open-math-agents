import OMAStatements.S_mo_355999

open OMA.S_mo_355999

-- n = 2 and A empty: simp turns both Fourier dimensions into 0, leaving 2 - 1 <= 0.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355999.main) := fun h => by
  simpa [fdim, MeasureTheory.isProbabilityMeasure_iff] using (h 2 one_le_two ∅ (by simp)).ge
