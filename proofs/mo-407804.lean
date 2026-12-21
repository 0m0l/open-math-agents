import OMAStatements.S_mo_407804

open MeasureTheory SchwartzMap

theorem OMA.solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hae
  let ev : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      H →L[ℂ] ℂ := fun φ =>
    (PointwiseConvergenceCLM.evalCLM (σ := RingHom.id ℂ) (F := ℂ) φ).comp j
  have key : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      (j (∫ ω, f ω ∂μ)) φ = ∫ ω, Φ ω φ ∂μ := by
    intro φ
    have h1 : (j (∫ ω, f ω ∂μ)) φ = ∫ ω, (j (f ω)) φ ∂μ := by
      have := (ev φ).integral_comp_comm hf
      exact this.symm
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [hω]
  refine ⟨j (∫ ω, f ω ∂μ), key, ?_⟩
  intro T hT
  ext φ
  rw [hT φ, key φ]
