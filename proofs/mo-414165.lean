import OMAStatements.S_mo_414165
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414165.main) := by
  intro h
  have h1 : OMA.S_mo_414165.IsPartition [1] := by
    unfold OMA.S_mo_414165.IsPartition
    simp
  have h2 := h [1] h1 3
  revert h2
  decide +kernel
