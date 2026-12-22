import OMAStatements.S_mo_244271
import Mathlib.Topology.Algebra.Module.Basic

theorem OMA.solution : type_of% @OMA.S_mo_244271.main := by
  intro B _ _ E hE
  have h : interior (E : Set B) = ∅ := by
    by_contra hn
    exact hE (E.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr hn))
  refine ⟨h, fun hc => ?_⟩
  rw [IsNowhereDense, hc.closure_eq, h]
