import OMAStatements.S_mo_468445
import Mathlib

/-!
The scheme imposes no conditions on the categories. The forward functor
from a singleton category to an empty category cannot map its only object.
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468445.main) := by
  intro h
  obtain ⟨e⟩ := @h (AlgebraicGeometry.Spec (CommRingCat.of ℤ)) Unit Empty
    { Hom := fun _ _ => PUnit
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit
      id_comp := by intros; rfl
      comp_id := by intros; rfl
      assoc := by intros; rfl }
    { Hom := fun _ _ => PUnit
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit
      id_comp := by intros; rfl
      comp_id := by intros; rfl
      assoc := by intros; rfl }
  obtain ⟨⟨obj, _, _, _⟩, _, _, _, _⟩ := e
  exact (obj ()).elim
