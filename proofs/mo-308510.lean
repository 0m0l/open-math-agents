import OMAStatements.S_mo_308510
import Mathlib

namespace OMA.MO308510

open OMA.S_mo_308510

open OMA.S_mo_308510

open CategoryTheory CategoryTheory.Limits

theorem main' : 
    ∀ (C : Type) [SmallCategory C] [HasLimitsOfSize.{0, 0} C],
      ∀ (X Y : C), Subsingleton (X ⟶ Y)
    := by
  intro C _ _ X Y
  exact (inferInstance : Quiver.IsThin C) X Y

end OMA.MO308510

theorem OMA.solution : type_of% @OMA.S_mo_308510.main := by
  exact OMA.MO308510.main'
