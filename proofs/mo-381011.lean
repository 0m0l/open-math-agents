import OMAStatements.S_mo_381011
import Mathlib

namespace OMA.MO381011

open OMA.S_mo_381011

open OMA.S_mo_381011

theorem main' : 
    ∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)), Continuous (g ∘ f)
    := by
  intro X Y Z _ _ _ f g
  exact g.continuous.comp f.continuous

end OMA.MO381011

theorem OMA.solution : type_of% @OMA.S_mo_381011.main := by
  exact OMA.MO381011.main'
