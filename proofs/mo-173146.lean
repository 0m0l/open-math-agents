import OMAStatements.S_mo_173146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173146.main := by
  intro X Y _ _ _ _ f hf hb
  exact isHomeomorph_iff_continuous_bijective.2 ⟨hf, hb⟩
