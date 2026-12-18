import OMAStatements.S_mo_412755
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_412755.main := by
  intro G X _ _
  refine ⟨fun x => MulAction.mem_orbit_self x, ?_, ?_⟩
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x, MulAction.mem_orbit_self x⟩
  · intro x y
    by_cases h : ∃ z, z ∈ MulAction.orbit G x ∧ z ∈ MulAction.orbit G y
    · obtain ⟨z, hx, hy⟩ := h
      left
      rw [← MulAction.orbit_eq_iff.2 hx, ← MulAction.orbit_eq_iff.2 hy]
    · right
      rw [Set.disjoint_left]
      intro z hx hy
      exact h ⟨z, hx, hy⟩
