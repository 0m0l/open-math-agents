import OMAStatements.S_mo_296294

/-!
Source: https://mathoverflow.net/questions/296294
Credit: @Kay0k1

Degree zero cellular coefficient calculation for a reflected interval with two fixed endpoints and one free edge. With rank preserving complexification the differential is the difference of ranks; its kernel is diagonal and cokernel vanishes. No construction of a KR spectral sequence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_296294.main := by
  intro A _ d
  constructor
  · intro a
    exact ⟨(a,0), show a - 0 = a from sub_zero a⟩
  · rintro ⟨a,b⟩
    change a - b = 0 ↔ ∃ c, (a,b) = (c,c)
    simp [sub_eq_zero, eq_comm]
