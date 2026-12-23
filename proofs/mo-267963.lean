import OMAStatements.S_mo_267963
import Mathlib

/-!
At level four choose a constant canonical assignment with empty spectrum.
The proposed model for roots of unity has a point, so equality fails.
-/

open AlgebraicGeometry in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267963.main) := by
  intro h
  let X : Scheme.{0} := Spec (CommRingCat.of PUnit.{1})
  let Y : Scheme.{0} := Spec (CommRingCat.of ℤ)
  have he : X = Y := (h 4 le_rfl ⟨X, Y, fun _ => X⟩).1
  have hn : Nonempty Y := inferInstance
  rw [← he] at hn
  exact not_isEmpty_of_nonempty X inferInstance
