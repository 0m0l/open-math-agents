import OMAStatements.S_mo_384084

theorem OMA.solution : type_of% @OMA.S_mo_384084.main := by
  intro d ι F s hs hc hi
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  exact Convex.helly_theorem (by simpa only [hd] using hs) hc
    (fun I hI hcard ↦ hi I hI (hd ▸ hcard))
