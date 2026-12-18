import OMAStatements.S_mo_144130
import Mathlib

namespace OMA.MO144130

open OMA.S_mo_144130

open OMA.S_mo_144130

theorem main' : 
    ∀ (k : Type) [Field k], IsFractionRing (PowerSeries k) (LaurentSeries k)
    := by
  intro k _
  infer_instance

end OMA.MO144130

theorem OMA.solution : type_of% @OMA.S_mo_144130.main := by
  exact OMA.MO144130.main'
