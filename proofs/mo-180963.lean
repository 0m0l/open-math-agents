import OMAStatements.S_mo_180963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  have hs := Nat.pow_mod n 2 4
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by decide)
  constructor <;> intro h <;> interval_cases r : n % 4 <;> omega
