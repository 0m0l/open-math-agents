import OMAStatements.S_mo_347449

theorem OMA.solution : type_of% @OMA.S_mo_347449.main := by
  open NormedSpace in
  intro E _ _ _ A P hAP
  dsimp only
  set DA : E →L[ℂ] E := fderiv ℂ A P
  have h1 : ∀ V : E → E, fderiv ℂ V P (A P) - DA (V P) = -(DA (V P)) := by
    intro V
    rw [hAP, map_zero, zero_sub]
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · intro V₁ V₂ hV
    rw [h1 V₁, h1 V₂, hV]
  · simp [NormedSpace.exp_zero]
  · intro s t
    letI : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute (Commute.smul_right (Commute.smul_left rfl s) t)
  · intro t
    exact hasDerivAt_exp_smul_const' DA t
  · simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const' DA (0 : ℂ)
