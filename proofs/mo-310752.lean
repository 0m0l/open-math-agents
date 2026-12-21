import OMAStatements.S_mo_310752
import Mathlib

namespace OMA.MO310752

open OMA.S_mo_310752

open OMA.S_mo_310752

open CategoryTheory CategoryTheory.Limits

theorem main' : 
    ∀ (C : Type) [Category.{0} C] (J : Type) [Category.{0} J]
      [HasColimitsOfShape J C] (T : Monad C) [PreservesColimitsOfShape J (T : C ⥤ C)],
      HasColimitsOfShape J (Monad.Algebra T) ∧
        PreservesColimitsOfShape J (Monad.forget T)
    := by
  intro C _ J _ _ T _
  have h : HasColimitsOfShape J (Monad.Algebra T) :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Monad.forget T)
  exact ⟨h, inferInstance⟩

end OMA.MO310752

theorem OMA.solution : type_of% @OMA.S_mo_310752.main := by
  exact OMA.MO310752.main'
