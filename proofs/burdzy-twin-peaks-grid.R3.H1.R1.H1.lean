import OMAReductions.R_burdzy_twin_peaks_grid_R3_H1_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_burdzy_twin_peaks_grid
open Filter Topology
open scoped Classical

theorem OMA.solution : OMA.R_burdzy_twin_peaks_grid_R3_H1_R1.H1 := by
  intro n p q
  unfold grid SimpleGraph.dist
  rw [SimpleGraph.edist_boxProd]
  exact ENat.toNat_add
    (SimpleGraph.edist_ne_top_iff_reachable.mpr (SimpleGraph.pathGraph_preconnected n p.1 q.1))
    (SimpleGraph.edist_ne_top_iff_reachable.mpr (SimpleGraph.pathGraph_preconnected n p.2 q.2))
