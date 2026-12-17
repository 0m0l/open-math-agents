import OMAStatements.S_mo_487684
import Mathlib.Tactic.Linarith

private lemma cutoff_tendsto {M E : Type} [MeasurableSpace M] (μ : MeasureTheory.Measure M)
    [MeasureTheory.IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (M → E) →ₗ[ℝ] ℝ) (hmass : ∀ ω : M → E, |T ω| ≤ ∫ x, ‖ω x‖ ∂μ)
    (ω : M → E) (C : ℝ) (hC : 0 ≤ C)
    (hω_meas : MeasureTheory.AEStronglyMeasurable (fun x => ‖ω x‖) μ)
    (hω_bdd : ∀ x, ‖ω x‖ ≤ C)
    (χ : ℕ → M → ℝ) (hχ_meas : ∀ n, Measurable (χ n))
    (hχ_range : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχ_lim : ∀ x, Filter.Tendsto (fun n => χ n x) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => T (fun x => χ n x • ω x)) Filter.atTop (nhds (T ω)) := by
  have hint_zero : Filter.Tendsto (fun n => ∫ x, ‖(χ n x - 1) • ω x‖ ∂μ) Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ : M, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : M => C) ?_
      (MeasureTheory.integrable_const C) ?_ ?_
    · intro n
      have h1 : (fun x : M => ‖(χ n x - 1) • ω x‖) = fun x => |χ n x - 1| * ‖ω x‖ := by
        ext x; rw [norm_smul, Real.norm_eq_abs]
      rw [h1]
      exact (continuous_abs.measurable.comp ((hχ_meas n).sub measurable_const)).aestronglyMeasurable.mul hω_meas
    · intro n
      refine Filter.Eventually.of_forall (fun x => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs]
      have hle1 : |χ n x - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(hχ_range n x).1, (hχ_range n x).2]
      calc |χ n x - 1| * ‖ω x‖ ≤ 1 * C :=
            mul_le_mul hle1 (hω_bdd x) (norm_nonneg _) zero_le_one
        _ = C := one_mul C
    · refine Filter.Eventually.of_forall (fun x => ?_)
      have h1 : (fun n => ‖(χ n x - 1) • ω x‖) = fun n => |χ n x - 1| * ‖ω x‖ := by
        ext n; rw [norm_smul, Real.norm_eq_abs]
      rw [h1]
      have hsub : Filter.Tendsto (fun n => χ n x - 1) Filter.atTop (nhds 0) := by
        simpa using (hχ_lim x).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using hsub.abs.mul tendsto_const_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hint_zero
  rw [Real.norm_eq_abs, ← map_sub]
  have hsub : (fun x => χ n x • ω x) - ω = fun x => (χ n x - 1) • ω x := by
    ext x; simp [sub_smul]
  rw [hsub]
  exact hmass _

theorem OMA.solution : type_of% @OMA.S_mo_487684.main := by
  intro M E F G _ μ _ _ _ T hmass
  constructor
  · intro ω C hC hω_meas hω_bdd χ₁ χ₂ h1m h1r h1l h2m h2r h2l
    have ht1 := cutoff_tendsto μ T hmass ω C hC hω_meas hω_bdd χ₁ h1m h1r h1l
    have ht2 := cutoff_tendsto μ T hmass ω C hC hω_meas hω_bdd χ₂ h2m h2r h2l
    refine ⟨ht1, ?_⟩
    simpa using ht1.sub ht2
  · intro S_int d d_prev hcyc hd2
    refine ⟨hcyc, fun η => ?_⟩
    rw [hd2 η, map_zero]
