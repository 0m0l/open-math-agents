import OMAStatements.S_mo_109820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_109820.main := by
  intro s
  let C : CategoryTheory.Category.{0} OMA.S_mo_109820.GroupSubset :=
    { Hom := fun A B => {f : A.carrier → B.carrier // OMA.S_mo_109820.Preserves s f}
      id := fun A => ⟨id, fun sign x y h => h⟩
      comp := fun f g => ⟨g.val ∘ f.val, fun sign x y h => g.2 sign _ _ (f.2 sign x y h)⟩
      id_comp := fun f => rfl
      comp_id := fun f => rfl
      assoc := fun f g h => rfl }
  exact ⟨C, fun A B => Equiv.refl _, fun A => rfl, fun A B D f g => rfl⟩
