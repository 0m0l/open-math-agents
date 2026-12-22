import OMAReductions.R_mo_252932_R1

-- Credit: @bigdegenenergy
open scoped Manifold ContDiff
open OMA.S_mo_252932 (E)

theorem OMA.solution : OMA.R_mo_252932_R1.H1 := by
  intro n _ p
  letI : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have he : chartAt (E n) (-p) = stereographic' n p := by
    change stereographic' n (-(-p)) = stereographic' n p
    rw [neg_neg]
  refine ⟨chartAt (E n) (-p), ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact stereographic'_source p
  · rw [he]
    exact stereographic'_target p
  · exact contMDiffOn_chart
  · exact contMDiffOn_chart_symm
