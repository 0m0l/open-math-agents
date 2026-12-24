import OMAStatements.S_mo_512733
import Mathlib

/-!
Use the constant functor from the empty category to a one-object category.
An inverse would supply an object of the empty category.
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512733.main) := by
  intro h
  have bad : ∀ [Category Empty] [Category Unit], False := by
    intro c d
    obtain ⟨G, _⟩ := @h ℚ _ Empty Unit c d ⟨(CategoryTheory.Functor.const Empty).obj ()⟩
    exact (G.obj ()).elim
  exact @bad
    { Hom := fun _ _ => PUnit
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit }
    { Hom := fun _ _ => PUnit
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit }
