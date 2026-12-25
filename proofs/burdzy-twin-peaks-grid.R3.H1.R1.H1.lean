import OMAReductions.R_burdzy_twin_peaks_grid_R3_H1_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.

open SimpleGraph OMA.S_burdzy_twin_peaks_grid

theorem OMA.solution : OMA.R_burdzy_twin_peaks_grid_R3_H1_R1.H1 := by
  intro n p q
  unfold grid SimpleGraph.dist
  rw [edist_boxProd, ENat.toNat_add]
  all_goals
    rw [edist_ne_top_iff_reachable]
    exact pathGraph_preconnected n _ _
