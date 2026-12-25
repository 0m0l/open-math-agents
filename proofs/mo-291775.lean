import OMAStatements.S_mo_291775
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

private lemma recover {Ω E : Type} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [MetricSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℕ → Ω → Ω)
    (hθ : ∀ n, Measurable (θ n)) (h : ∀ᵐ ω ∂P, Tendsto (fun n => θ n ω) atTop (𝓝 ω))
    {e : Ω → E} (he : Continuous e) (g : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, g (e (θ n ω)) ∂P) atTop (𝓝 (∫ ω, g (e ω) ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
  · exact fun n => ((g.continuous.comp he).measurable.comp (hθ n)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun ω => g.norm_coe_le_norm _
  · filter_upwards [h] with ω hw
    exact ((g.continuous.comp he).tendsto ω).comp hw

theorem OMA.solution : type_of% @OMA.S_mo_291775.main := by
  intro Ω E _ _ _ _ _ _ Q R _ _ θ e x he hm hq hr hmap hk
  constructor
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    apply tendsto_nhds_unique (recover Q θ hm hq continuous_id g)
    have h := recover R θ hm hr continuous_id g
    apply h.congr
    intro n
    change (∫ ω, g (θ n ω) ∂R) = ∫ ω, g (θ n ω) ∂Q
    rw [← integral_map (hm n).aemeasurable g.continuous.aestronglyMeasurable,
      ← integral_map (hm n).aemeasurable g.continuous.aestronglyMeasurable, hmap]
  · have hd : Q.map e = Measure.dirac x := by
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro g
      rw [integral_dirac, integral_map he.measurable.aemeasurable g.continuous.aestronglyMeasurable]
      exact tendsto_nhds_unique (recover Q θ hm hq he g) (hk g)
    change Q (e ⁻¹' {x}) = 1
    rw [← Measure.map_apply he.measurable (measurableSet_singleton x), hd]
    simp
