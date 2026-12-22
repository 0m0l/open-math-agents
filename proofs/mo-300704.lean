import OMAStatements.S_mo_300704
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  constructor
  · simp [eq_comm]
    simp_all
  constructor
  · simp
  · intro a b h
    grind
