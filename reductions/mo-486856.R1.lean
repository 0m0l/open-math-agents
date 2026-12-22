import OMAStatements.S_mo_486856

-- Credit: @bigdegenenergy

open Filter MeasureTheory
open scoped Topology

namespace OMA.R_mo_486856_R1

open OMA.S_mo_486856 (Paths IsWienerLaw)

/-- The special case of integrable functions that have a continuous representative. -/
def H1 : Prop :=
  letI : MeasurableSpace C(unitInterval, ℝ) := borel _
  ∀ (μ : Measure Paths), IsWienerLaw μ →
    ∀ (f : Paths → ℝ), Integrable f μ →
      (∃ g : Paths → ℝ, Continuous g ∧ f =ᵐ[μ] g) →
      ∀ᵐ x ∂μ,
        Tendsto
          (fun r : ℝ =>
            (∫ y in Metric.ball x r, |f y - f x| ∂μ) / μ.real (Metric.ball x r))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))

/-- The remaining case: integrable functions without a continuous representative. -/
def H2 : Prop :=
  letI : MeasurableSpace C(unitInterval, ℝ) := borel _
  ∀ (μ : Measure Paths), IsWienerLaw μ →
    ∀ (f : Paths → ℝ), Integrable f μ →
      (¬ ∃ g : Paths → ℝ, Continuous g ∧ f =ᵐ[μ] g) →
      ∀ᵐ x ∂μ,
        Tendsto
          (fun r : ℝ =>
            (∫ y in Metric.ball x r, |f y - f x| ∂μ) / μ.real (Metric.ball x r))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))

/-- Continuity at the center suffices. The formal quotient is zero for a null ball. -/
lemma continuousAt_ball_limit {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → ℝ} {x : X} (hg : ContinuousAt g x) :
    Tendsto
      (fun r : ℝ =>
        (∫ y in Metric.ball x r, |g y - g x| ∂μ) / μ.real (Metric.ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hosc⟩ := Metric.continuousAt_iff.1 hg (ε / 2) (by linarith)
  have he : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  filter_upwards [he] with r hr
  have hmass : 0 ≤ μ.real (Metric.ball x r) := measureReal_nonneg
  change dist ((∫ y in Metric.ball x r, |g y - g x| ∂μ) /
    μ.real (Metric.ball x r)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hmass]
  by_cases hz : μ.real (Metric.ball x r) = 0
  · simpa [hz] using hε
  have hbound : |∫ y in Metric.ball x r, |g y - g x| ∂μ| ≤
      ε / 2 * μ.real (Metric.ball x r) := by
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ _)
    filter_upwards [ae_restrict_mem (μ := μ) Metric.isOpen_ball.measurableSet] with y hy
    have hy' : dist y x < δ := (Metric.mem_ball.mp hy).trans hr
    have h := (hosc hy').le
    simpa only [Real.norm_eq_abs, abs_abs, Real.dist_eq] using h
  exact ((div_le_iff₀ (lt_of_le_of_ne hmass (Ne.symm hz))).2 hbound).trans_lt (by linarith)

/-- Outside the exceptional null set, replacing the function changes neither the
center value nor the integral on any ball centered there. -/
lemma ball_limit_of_ae_eq {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hfg : f =ᵐ[μ] g) {x : X} (hx : f x = g x)
    (hg : Tendsto
      (fun r : ℝ =>
        (∫ y in Metric.ball x r, |g y - g x| ∂μ) / μ.real (Metric.ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) :
    Tendsto
      (fun r : ℝ =>
        (∫ y in Metric.ball x r, |f y - f x| ∂μ) / μ.real (Metric.ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  refine hg.congr fun r => ?_
  have hi : (∫ y in Metric.ball x r, |f y - f x| ∂μ) =
      ∫ y in Metric.ball x r, |g y - g x| ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := Metric.ball x r) hfg] with y hy
    simp only [hx, hy]
  rw [hi]

/-- The oscillation estimate proves the continuous-representative branch. In
particular, for constant drift `a` the continuous density `exp (a * w(1) - a^2/2)`
has the limit at the zero path itself, not merely almost everywhere. -/
lemma continuous_representative_case : H1 := by
  unfold H1
  letI : MeasurableSpace C(unitInterval, ℝ) := borel _
  letI : BorelSpace C(unitInterval, ℝ) := ⟨rfl⟩
  intro μ hμ f _ ⟨g, hg, hfg⟩
  letI : IsProbabilityMeasure μ := hμ.1
  filter_upwards [hfg] with x hx
  exact ball_limit_of_ae_eq hfg hx (continuousAt_ball_limit μ hg.continuousAt)

theorem main : H1 → H2 → type_of% @OMA.S_mo_486856.main := by
  intro h1 h2 μ hμ f hf
  by_cases h : ∃ g : Paths → ℝ, Continuous g ∧ f =ᵐ[μ] g
  · exact h1 μ hμ f hf h
  · exact h2 μ hμ f hf h

end OMA.R_mo_486856_R1
