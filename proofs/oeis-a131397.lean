import OMAStatements.S_oeis_a131397

open OMA.S_oeis_a131397

theorem OMA.solution : type_of% @OMA.S_oeis_a131397.main := by
  intro d hzero h
  ext n
  change d n < 0 ↔ 0 < n ∧ ¬ 0 < d n
  constructor
  · intro hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      omega
    exact ⟨by omega, by omega⟩
  · rintro ⟨hn, hsign⟩
    have hne : d n ≠ 0 := by
      intro he
      have := h.injective (he.trans hzero.symm)
      omega
    omega
