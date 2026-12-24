import OMAStatements.S_mo_449300
import Mathlib

namespace OMA.MO449300

open OMA.S_mo_449300

open OMA.S_mo_449300

theorem main' : 
    Cardinal.aleph0 < Cardinal.continuum ∧ ¬ (Set.univ : Set ℝ).Countable
    := by
  exact ⟨Cardinal.aleph0_lt_continuum, Cardinal.not_countable_real⟩

end OMA.MO449300

theorem OMA.solution : type_of% @OMA.S_mo_449300.main := by
  exact OMA.MO449300.main'
