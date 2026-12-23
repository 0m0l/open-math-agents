import OMAStatements.S_mo_153544
/-- Mathlib's characterization of Noetherian rings via finitely generated ideals. -/
theorem OMA.solution : type_of% @OMA.S_mo_153544.main := by
  intro R _
  exact isNoetherianRing_iff_ideal_fg R
