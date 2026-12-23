import OMAStatements.S_mo_439858

theorem OMA.solution : type_of% @OMA.S_mo_439858.main := by
  intro n D e f P hP hrel
  refine ⟨MvPolynomial.rename e P, ?_, ?_⟩
  · intro h
    apply hP
    exact (MvPolynomial.rename_injective e e.injective) (by simpa only [map_zero] using h)
  · intro z
    rw [MvPolynomial.eval_rename]
    exact hrel z
