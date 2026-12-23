import OMAStatements.S_mo_184241
import Mathlib

namespace OMA.MO184241

open OMA.S_mo_184241

open OMA.S_mo_184241

theorem main' : 
    ∀ (E X : Type) [TopologicalSpace E] [TopologicalSpace X] (f : E → X),
    IsCoveringMap f → Continuous f ∧ IsOpenMap f
    := by
  intro E X _ _ f h
  exact ⟨h.continuous, h.isLocalHomeomorph.isOpenMap⟩

end OMA.MO184241

theorem OMA.solution : type_of% @OMA.S_mo_184241.main := by
  exact OMA.MO184241.main'
