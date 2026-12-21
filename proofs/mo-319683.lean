import OMAStatements.S_mo_319683
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.GroupTheory.GroupAction.Basic

theorem OMA.solution : type_of% @OMA.S_mo_319683.main := by
  intro H _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    simpa using hg 0
  · intro g
    exact Isometry.of_dist_eq fun x y => by simp [dist_eq_norm]
  · intro x
    have huniv : AddAction.orbit H x = Set.univ := by
      ext y
      simp only [AddAction.mem_orbit_iff, vadd_eq_add, Set.mem_univ, iff_true]
      exact ⟨y - x, sub_add_cancel y x⟩
    rw [huniv]
    exact isClosed_univ
  · refine ⟨fun a b => ?_⟩
    refine Quotient.inductionOn₂ a b fun x y => ?_
    apply Quotient.sound
    exact ⟨x - y, sub_add_cancel x y⟩
