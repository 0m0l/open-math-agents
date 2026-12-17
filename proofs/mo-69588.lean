import OMAStatements.S_mo_69588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have : Real.arctan x < 0 := Real.arctan_lt_zero.2 hx
      nlinarith
    · exact hx
    · have : 0 < Real.arctan x := Real.arctan_pos.2 hx
      nlinarith
  · rintro rfl
    simp
