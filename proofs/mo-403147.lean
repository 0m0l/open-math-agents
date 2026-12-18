import OMAStatements.S_mo_403147

open OMA.S_mo_403147

theorem OMA.solution : type_of% @OMA.S_mo_403147.main := by
  intro p hp a ha
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  exact ZMod.euler_criterion p ha
