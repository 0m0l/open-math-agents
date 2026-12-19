import OMAStatements.S_mo_437070
import Mathlib

/-!
This is the structure theorem for finitely generated abelian groups, available in Mathlib as
`AddCommGroup.equiv_free_prod_directSum_zmod`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_437070.main := by
  intro G _ _
  exact AddCommGroup.equiv_free_prod_directSum_zmod (G := G)
