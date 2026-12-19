import OMAStatements.S_mo_292846
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_292846.main := by
  intro Ω E F _ _ _ _ _ _ _ _ _ _ _ _ μ _ X Y ν p b hY hX hp hcd hcont hb hbi
  refine ⟨fun y => ∫ x, (p y x : ℝ) • x ∂ν, ?_, ?_⟩
  · apply continuous_of_dominated (bound := b)
    · intro y
      exact ((NNReal.continuous_coe.measurable.comp (hp y)).smul
        measurable_id).aestronglyMeasurable
    · intro y
      filter_upwards [hb y] with x hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact hx
    · exact hbi
    · filter_upwards [hcont] with x hx
      exact hx.smul continuous_const
  · have h1 := condExp_ae_eq_integral_condDistrib' (μ := μ) hY hX
    have h2 : ∀ᵐ ω ∂μ, condDistrib X Y μ (Y ω) = ν.withDensity (fun x => p (Y ω) x) :=
      ae_of_ae_map hY.aemeasurable hcd
    filter_upwards [h1, h2] with ω h1 h2
    rw [h1, h2, integral_withDensity_eq_integral_smul (hp _)]
    simp [Function.comp, NNReal.smul_def]
