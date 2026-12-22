import OMAStatements.S_mo_344092
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344092.main) := by
  intro h
  have := h 1 1
  simp [OMA.S_mo_344092.mixedDiscriminant, OMA.S_mo_344092.hyperdeterminant,
    OMA.S_mo_344092.mixedCoefficient] at this
  norm_num at this
