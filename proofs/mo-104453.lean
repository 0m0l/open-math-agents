import OMAStatements.S_mo_104453
import Mathlib

namespace OMA.MO104453

open OMA.S_mo_104453

open OMA.S_mo_104453

theorem main' : 
    ∀ (K : Type) [Field K] [NumberField K],
    IsDedekindDomain (NumberField.RingOfIntegers K)
    := by
  intro K _ _
  exact inferInstance

end OMA.MO104453

theorem OMA.solution : type_of% @OMA.S_mo_104453.main := by
  exact OMA.MO104453.main'
