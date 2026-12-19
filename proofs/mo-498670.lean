import OMAStatements.S_mo_498670
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_498670.main := by
  intro k A _ _ _ eps hnil
  have hunit : ∀ a : A, IsUnit a ↔ eps a ≠ 0 := by
    intro a
    constructor
    · intro ha
      exact (ha.map eps).ne_zero
    · intro hc
      have hn : IsNilpotent (a - algebraMap k A (eps a)) := by
        apply hnil
        simp
      have hu : IsUnit (algebraMap k A (eps a)) := (IsUnit.mk0 _ hc).map (algebraMap k A)
      have := hn.isUnit_add_left_of_commute hu (Algebra.commutes _ _).symm
      simpa using this
  have hnt : Nontrivial A := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg eps h
    simp at this
  refine ⟨IsLocalRing.of_nonunits_add ?_, hunit⟩
  intro a b ha hb
  simp only [mem_nonunits_iff, hunit, ne_eq, not_not] at ha hb ⊢
  rw [map_add, ha, hb, add_zero]
