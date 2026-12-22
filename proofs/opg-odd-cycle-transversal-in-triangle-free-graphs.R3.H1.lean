import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3
import Mathlib

/-! A `2`-colourable graph has only closed walks of even length, and every subgraph of it
inherits this, so the empty edge set is an odd-cycle transversal. -/

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3.H1 := by
  intro V _ G _ hcol
  refine ⟨∅, by simp; positivity, ?_⟩
  intro v c _
  have h := SimpleGraph.two_colorable_iff_forall_loop_even.mp hcol v
    (c.mapLe (G.deleteEdges_le _))
  simpa using h
