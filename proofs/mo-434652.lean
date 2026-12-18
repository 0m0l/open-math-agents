import OMAStatements.S_mo_434652

open MeasureTheory ProbabilityTheory unitInterval

/-- Proof via Kallenberg's randomization lemma applied to the marginal probability measure
`μ = (K ∘ₘ volume)` on the standard Borel space `Y`. -/
theorem OMA.solution : type_of% @OMA.S_mo_434652.main := by
  intro Y _ _ _ K _
  let κ₀ : Kernel Unit I := Kernel.const Unit (volume : Measure I)
  let μ : Measure Y := (K.comp κ₀) ()
  obtain ⟨g, hg_meas, hg_map⟩ := Measure.exists_measurable_map_eq μ
  refine ⟨g, hg_meas, fun e he_meas ⟨C, he_bound⟩ => ?_⟩
  have he_int : Integrable e μ :=
    Integrable.of_bound he_meas.aestronglyMeasurable C (ae_of_all _ he_bound)
  rw [← integral_map hg_meas.aemeasurable he_meas.aestronglyMeasurable, hg_map]
  simpa [μ, κ₀] using ProbabilityTheory.Kernel.integral_comp he_int
