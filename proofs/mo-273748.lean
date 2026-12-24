import OMAStatements.S_mo_273748
import Mathlib

/-!
This is the structure theorem for finite abelian groups, available in Mathlib as
`AddCommGroup.equiv_directSum_zmod_of_finite`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_273748.main := by
  intro G _ _
  exact AddCommGroup.equiv_directSum_zmod_of_finite G
