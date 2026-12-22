import OMAStatements.S_mo_101611
import Mathlib

namespace OMA.MO101611

open OMA.S_mo_101611

open OMA.S_mo_101611

theorem main' : 
    ∀ (X : Type) [TopologicalSpace X] [ContractibleSpace X], PathConnectedSpace X
    := by
  intro X _ _
  exact inferInstance

end OMA.MO101611

theorem OMA.solution : type_of% @OMA.S_mo_101611.main := by
  exact OMA.MO101611.main'
