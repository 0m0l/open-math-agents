import OMAStatements.S_mo_176735
/-- Symmetry and positive semidefiniteness of the Laplacian are Mathlib's `isSymm_lapMatrix` and `posSemidef_lapMatrix`. -/
theorem OMA.solution : type_of% @OMA.S_mo_176735.main := by
  intro V _ _ G _
  exact ⟨G.isSymm_lapMatrix ℝ, G.posSemidef_lapMatrix ℝ⟩
