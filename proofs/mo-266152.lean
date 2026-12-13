import OMAStatements.S_mo_266152

theorem OMA.solution : type_of% @OMA.S_mo_266152.main := by
  intro a b ha hb
  have h1 : a < Real.sqrt (a^2+b^2) := (Real.lt_sqrt ha.le).mpr (by nlinarith)
  have h2 : b < Real.sqrt (a^2+b^2) := (Real.lt_sqrt hb.le).mpr (by nlinarith)
  constructor <;> linarith
