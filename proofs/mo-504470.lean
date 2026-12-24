import OMAStatements.S_mo_504470

/-!
Source: https://mathoverflow.net/questions/504470
Credit: @Kay0k1

Split universal cover criterion in the cochain model. In every positive degree a contracting homotopy on cover cochains makes every cocycle a boundary, the acyclicity input to classifying-space descent. No arithmetic cover or descent theorem supplied.
-/

open OMA.S_mo_504470

theorem OMA.solution : type_of% @OMA.S_mo_504470.main := by
  intro C _ d s hd hs n
  ext x
  change d (n+1) x = 0 ↔ ∃ y, d n y = x
  constructor
  · intro hx
    exact ⟨s n x, by simpa [hx] using hs n x⟩
  · rintro ⟨y,rfl⟩
    exact hd n y
