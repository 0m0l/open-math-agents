import OMAStatements.S_mo_293498
import Mathlib

open Matrix.SpecialLinearGroup in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293498.main) := by
  intro H
  obtain ⟨h, hh⟩ := H ⟨!![1, 1; 0, 1], by simp⟩ 2 (by omega)
  have e := congrArg (map (Int.castRingHom (ZMod 2))) hh
  rw [map_pow] at e
  revert e
  generalize map (Int.castRingHom (ZMod 2)) h = k
  revert k
  decide
