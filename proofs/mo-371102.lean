import OMAStatements.S_mo_371102
import Mathlib

namespace OMA.MO371102

open OMA.S_mo_371102

open OMA.S_mo_371102

theorem main' : 
    CompactSpace (ℕ → Bool) ∧ TotallyDisconnectedSpace (ℕ → Bool)
    := by
  exact ⟨inferInstance, inferInstance⟩

end OMA.MO371102

theorem OMA.solution : type_of% @OMA.S_mo_371102.main := by
  exact OMA.MO371102.main'
