import OMAStatements.S_mo_50804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50804.main := by
  intro p hp
  generalize hq : 1 + 2 * p = q at hp ⊢
  have hp' : p = (q - 1) / 2 := by linarith
  subst hp'
  dsimp only
  field_simp
  ring
