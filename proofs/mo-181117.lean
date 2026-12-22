import OMAStatements.S_mo_181117

open OMA.S_mo_181117

-- Unfold everything with one simp; then field_simp at the identity element, or collapse G when card G = 1.
theorem OMA.solution : type_of% @OMA.S_mo_181117.main := by
  intro G _ _ _
  simp [inverseFourier, dualMul, OMA.S_mo_181117.fourier, matrixUnit, comul, delta]
  constructor <;> intro h
  · specialize h 1 1 1
    simp at h
    field_simp at h
    exact_mod_cast h.symm
  · obtain ⟨e, he⟩ := Fintype.card_eq_one_iff.1 h
    simp [h, he]
