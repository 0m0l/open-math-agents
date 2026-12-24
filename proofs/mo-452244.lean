import OMAStatements.S_mo_452244
import Mathlib

open Representation in
theorem OMA.solution : type_of% @OMA.S_mo_452244.main := by
  intro G _ _ H V _ _ _ ρ r t
  refine ⟨⟨ρ.comp r, fun g => rfl, fun hr h => ?_⟩, ⟨Representation.tprod (ρ.comp r) (Representation.dual (ρ.comp t)), fun g => ?_⟩⟩
  · show ρ.character (r h) = ρ.character h
    rw [hr]
  · rw [char_tensor, Pi.mul_apply, char_dual]
    simp [Representation.character, map_inv]
