import OMAStatements.S_mo_271198

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

theorem OMA.solution : type_of% @OMA.S_mo_271198.main := by
  let F := Functor.fromPUnit.{0} (0 : AddCommGrpCat.{0})
  exact ⟨_, inferInstance, Discrete PUnit, inferInstance, AddCommGrpCat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, F, 𝟭 _, ⟨fun _ => ⟨eqToHom (Discrete.ext (Subsingleton.elim _ _)), (isZero_zero AddCommGrpCat).eq_of_src _ _⟩⟩, ⟨fun _ => Subsingleton.elim _ _⟩, inferInstance, inferInstance, F, F, F.leftUnitor.inv, F.leftUnitor.hom, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩
