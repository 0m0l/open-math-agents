import OMAStatements.S_mo_123478
import Mathlib

namespace OMA.MO123478

open OMA.S_mo_123478

open OMA.S_mo_123478

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset E),
    IsCompact (convexHull ℝ (s : Set E)) ∧ IsClosed (convexHull ℝ (s : Set E))
    := by
  intro E _ _ s
  exact ⟨s.finite_toSet.isCompact_convexHull ℝ, s.finite_toSet.isClosed_convexHull ℝ⟩

end OMA.MO123478

theorem OMA.solution : type_of% @OMA.S_mo_123478.main := by
  exact OMA.MO123478.main'
