import OMAStatements.S_mo_392480
import Mathlib

open MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_392480.main := by
  intro Ω _ μ _ F X ρ c hρ hρ1 _hc hnonneg hmeas hint hcond
  have hX (k : ℕ) : Measurable (X k) :=
    (hmeas k).mono (F.le k) le_rfl
  have htr_meas (k : ℕ) (M : ℝ) :
      Measurable (fun ω => X k ω * if M ≤ X k ω then (1 : ℝ) else 0) := by
    exact (hX k).mul <|
      Measurable.ite (measurableSet_le measurable_const (hX k))
        measurable_const measurable_const
  have htr_norm (k : ℕ) (M : ℝ) (ω : Ω) :
      ‖X k ω * if M ≤ X k ω then (1 : ℝ) else 0‖ ≤ X k ω := by
    by_cases h : M ≤ X k ω
    · simp [h, abs_of_nonneg (hnonneg k ω)]
    · simp [h, hnonneg k ω]
  have htr_int (k : ℕ) (M : ℝ) :
      Integrable (fun ω => X k ω * if M ≤ X k ω then (1 : ℝ) else 0) μ := by
    exact (hint k).mono' (htr_meas k M).aestronglyMeasurable
      (Filter.Eventually.of_forall (htr_norm k M))
  have hrec (k : ℕ) :
      (∫ ω, X (k + 1) ω ∂μ) ≤ ρ * (∫ ω, X k ω ∂μ) + c := by
    calc
      (∫ ω, X (k + 1) ω ∂μ) =
          ∫ ω, (μ[X (k + 1) | F k]) ω ∂μ :=
        (integral_condExp (F.le k)).symm
      _ ≤ ∫ ω, (ρ * X k ω + c) ∂μ :=
        integral_mono_ae integrable_condExp
          (((hint k).const_mul ρ).add (integrable_const c)) (hcond k)
      _ = ρ * (∫ ω, X k ω ∂μ) + c := by
        rw [integral_add ((hint k).const_mul ρ) (integrable_const c),
          integral_const_mul]
        simp
  have hexpect (k : ℕ) :
      (∫ ω, X k ω ∂μ) ≤
        ρ ^ k * (∫ ω, X 0 ω ∂μ) + c * (1 - ρ ^ k) / (1 - ρ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (∫ ω, X (k + 1) ω ∂μ) ≤ ρ * (∫ ω, X k ω ∂μ) + c := hrec k
        _ ≤ ρ * (ρ ^ k * (∫ ω, X 0 ω ∂μ) +
              c * (1 - ρ ^ k) / (1 - ρ)) + c :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ.le) le_rfl
        _ = ρ ^ (k + 1) * (∫ ω, X 0 ω ∂μ) +
              c * (1 - ρ ^ (k + 1)) / (1 - ρ) := by
          have hden : 1 - ρ ≠ 0 := ne_of_gt (sub_pos.mpr hρ1)
          field_simp [hden, pow_succ]
          ring
  constructor
  · intro k M _hM
    constructor
    · exact integral_mono (htr_int k M) (hint k) fun ω => by
        by_cases h : M ≤ X k ω <;> simp [h, hnonneg k ω]
    · exact hexpect k
  · intro k
    have hdom :
        Filter.Tendsto
          (fun M : ℝ => ∫ ω, X k ω * (if M ≤ X k ω then (1 : ℝ) else 0) ∂μ)
          Filter.atTop (𝓝 (∫ ω, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (X k) ?_ ?_ (hint k) ?_
      · exact Filter.Eventually.of_forall fun M =>
          (htr_meas k M).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun M =>
          Filter.Eventually.of_forall fun ω => htr_norm k M ω
      · refine Filter.Eventually.of_forall fun ω => ?_
        apply tendsto_const_nhds.congr'
        filter_upwards [Filter.eventually_gt_atTop (X k ω)] with M hM
        simp [not_le.mpr hM]
    simpa using hdom
