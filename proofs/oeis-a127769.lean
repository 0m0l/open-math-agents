import OMAStatements.S_oeis_a127769
import Mathlib.Tactic
open OMA.S_oeis_a127769
theorem OMA.solution : type_of% @OMA.S_oeis_a127769.main := by
  intro t
  dsimp only [term]
  simp [Nat.mul_add, Nat.add_assoc, Nat.factorial_succ]
  field_simp
  ring
