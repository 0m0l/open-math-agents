import OMAStatements.S_mo_434817
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434817.main := fun a c ha hc hne ⟨b, hb⟩ => hne <| by
  have h := hb Real.cos Real.contDiff_cos 0
  simp at h
  field_simp at h
  linarith
