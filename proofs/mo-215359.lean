import OMAStatements.S_mo_215359

open OMA.S_mo_215359

theorem OMA.solution : type_of% @OMA.S_mo_215359.main := by
  intro p hp
  exact Nat.totient_prime hp
