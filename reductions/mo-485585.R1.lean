import OMAStatements.S_mo_485585

-- Credit: @bigdegenenergy

namespace OMA.R_mo_485585_R1

open Bundle MeasureTheory ProbabilityTheory Set
open scoped Bundle ContDiff Manifold
open OMA.S_mo_485585 (Space boundedGeometry isHeatKernel volumeMeasure)

/-- The Gaussian heat kernel on the real line loses mass from every centered ball,
not just sufficiently large ones. The variance for the heat equation is `2 * t`. -/
def H1 : Prop :=
  ∀ (y r : ℝ), 0 < r → AntitoneOn
    (fun t => ∫ x in Metric.ball y r, gaussianPDFReal y (Real.toNNReal (2 * t)) x) (Ioi 0)

/-- The remaining instances: at the chosen pole there is no volume-preserving
isometry to the line that identifies the positive-time kernel with the Gaussian. -/
def H2 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (M : Type) [MetricSpace M] [CompleteSpace M]
    [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace (Space d) M]
    [IsManifold (𝓘(ℝ, Space d)) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Space d)) ∞ (Space d)
      (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
    [IsRiemannianManifold (𝓘(ℝ, Space d)) M] [MeasurableSpace M] [BorelSpace M],
    ¬ IsCompact (univ : Set M) → boundedGeometry (d := d) (M := M) →
    ∀ (p : ℝ → M → M → ℝ), isHeatKernel (d := d) p → ∀ y : M,
    ¬ (∃ e : M ≃ᵢ ℝ, MeasurePreserving e (volumeMeasure (d := d)) volume ∧
      ∀ t > 0, ∀ x : M, p t y x = gaussianPDFReal (e y) (Real.toNNReal (2 * t)) (e x)) →
    ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, AntitoneOn
      (fun t => ∫ x in Metric.ball y r, p t y x ∂(volumeMeasure (d := d))) (Ioi 0)

/-- The substitution `x = y + sqrt (2*t) * u` sends the standard Gaussian law
on a smaller centered ball to the time-`t` Gaussian law on the original ball. -/
lemma line_mass (y r t : ℝ) (ht : 0 < t) :
    (∫ x in Metric.ball y r, gaussianPDFReal y (Real.toNNReal (2 * t)) x) =
      (gaussianReal 0 1 (Metric.ball 0 (r / Real.sqrt (2 * t)))).toReal := by
  let v := Real.toNNReal (2 * t)
  let c := Real.sqrt (2 * t)
  have ht' : 0 < 2 * t := by positivity
  have hc : 0 < c := Real.sqrt_pos.2 ht'
  have hv : v ≠ 0 := (Real.toNNReal_pos.2 ht').ne'
  have hscale : (gaussianReal 0 1).map (fun x => c * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply Subtype.ext
    exact (Real.sq_sqrt ht'.le).trans (Real.coe_toNNReal _ ht'.le).symm
  have htranslate : (gaussianReal 0 v).map (fun x => x + y) = gaussianReal y v := by
    rw [gaussianReal_map_add_const, zero_add]
  have hpre₁ : (fun x : ℝ => x + y) ⁻¹' Metric.ball y r = Metric.ball 0 r := by
    ext x
    simp [Metric.mem_ball]
  have hpre₂ : (fun x : ℝ => c * x) ⁻¹' Metric.ball 0 r = Metric.ball 0 (r / c) := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
      abs_of_pos hc, lt_div_iff₀ hc, mul_comm c]
  change _ = (gaussianReal 0 1 (Metric.ball 0 (r / c))).toReal
  calc
    _ = (gaussianReal y v (Metric.ball y r)).toReal := by
      rw [gaussianReal_apply_eq_integral y hv]
      exact (ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg y v))).symm
    _ = _ := by
      have hadd : Measurable (fun x : ℝ => x + y) := measurable_id.add_const y
      have hmul : Measurable (fun x : ℝ => c * x) := measurable_id.const_mul c
      rw [← htranslate, Measure.map_apply hadd Metric.isOpen_ball.measurableSet, hpre₁,
        ← hscale, Measure.map_apply hmul Metric.isOpen_ball.measurableSet, hpre₂]

lemma gaussian_line : H1 := by
  intro y r hr s hs t ht hst
  change 0 < s at hs
  change 0 < t at ht
  dsimp only
  rw [line_mass y r t ht, line_mass y r s hs]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono (Metric.ball_subset_ball _)
  exact div_le_div_of_nonneg_left hr.le (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hst (by norm_num)))

/-- The volume-transport assumption is automatic for the one-dimensional
Hausdorff measure under any isometry onto the real line. -/
lemma line_preserves_volume {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (e : M ≃ᵢ ℝ) : MeasurePreserving e (volumeMeasure (d := 1)) volume := by
  simpa [volumeMeasure, hausdorffMeasure_real] using e.measurePreserving_hausdorffMeasure 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_485585.main := by
  intro hLine hOther d hd M _ _ _ _ _ _ _ _ _ _ _ hnc hbg p hp y
  classical
  by_cases h : ∃ e : M ≃ᵢ ℝ, MeasurePreserving e (volumeMeasure (d := d)) volume ∧
      ∀ t > 0, ∀ x : M, p t y x = gaussianPDFReal (e y) (Real.toNNReal (2 * t)) (e x)
  · obtain ⟨e, he, hkernel⟩ := h
    refine ⟨1, zero_lt_one, ?_⟩
    intro r hr
    have hmass (t : ℝ) (ht : 0 < t) :
        (∫ x in Metric.ball y r, p t y x ∂(volumeMeasure (d := d))) =
          (∫ x in Metric.ball (e y) r, gaussianPDFReal (e y) (Real.toNNReal (2 * t)) x) := by
      simp only [hkernel t ht]
      rw [← e.isometry.preimage_ball y r]
      exact he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding _ _
    intro s hs t ht hst
    dsimp only
    rw [hmass t ht, hmass s hs]
    exact hLine (e y) r (lt_of_lt_of_le zero_lt_one hr) hs ht hst
  · exact hOther d hd M hnc hbg p hp y h

end OMA.R_mo_485585_R1
