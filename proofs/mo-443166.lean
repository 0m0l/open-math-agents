import OMAStatements.S_mo_443166
import Mathlib

open OMA.S_mo_443166

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443166.main) := by
  rintro ⟨F, liftDual, h, sep⟩
  have bad := sep (proj 0) (proj 1) (by
    intro f
    have hp := h f 1
    have hm := h f (-1)
    have hz := h f 0
    simp [proj, averaged] at hp hm hz ⊢
    linarith)
  have := congrArg Subtype.val bad
  norm_num [proj] at this
