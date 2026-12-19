import OMAStatements.S_mo_184377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184377.main := by
  intro n A Z H P h0 hs k
  induction k with
  | zero => exact h0
  | succ k ih => rw [hs, ih]; simp
