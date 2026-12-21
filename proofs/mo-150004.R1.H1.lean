import OMAReductions.R_mo_150004_R1

/- Credit: @bigdegenenergy. -/

open MeasureTheory
open scoped NNReal
open OMA.S_mo_150004 (generator)

theorem OMA.solution : OMA.R_mo_150004_R1.H1 := by
  intro Ω m μ hp F b σ φ x₀ X τ hb hσ hφ hcompact hpaths hX hM hsign
  let Y := stoppedProcess (fun t ω => φ (X t ω)) τ
  let M := stoppedProcess (fun t ω => φ (X t ω) - φ x₀ -
    ∫ s in (0 : ℝ)..(t : ℝ), generator b σ φ (X s.toNNReal ω)) τ
  change Martingale M F μ at hM
  change Supermartingale Y F μ
  let D := fun t ω => Y t ω - M t ω
  have hYa : StronglyAdapted F Y := by
    intro t
    have h : Measurable[F t] (fun ω => φ (stoppedProcess X τ t ω)) :=
      hφ.continuous.measurable.comp (hX t)
    exact h.stronglyMeasurable
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous hφ.continuous
  have hYi (t : ℝ≥0) : Integrable (Y t) μ := by
    refine Integrable.of_bound ((hYa t).mono (F.le t)).aestronglyMeasurable C ?_
    exact ae_of_all _ fun ω => hC (stoppedProcess X τ t ω)
  have hDa : StronglyAdapted F D := fun t => (hYa t).sub (hM.stronglyMeasurable t)
  have hDi (t : ℝ≥0) : Integrable (D t) μ := (hYi t).sub (hM.integrable t)
  have hg : Continuous (generator b σ φ) := by
    have hφ' : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' (n := 1) (by
      rw [one_add_one_eq_two]
      exact hφ)
    exact (hb.mul hφ'.continuous).add
      (((hσ.pow 2).div_const 2).mul hφ'.continuous_deriv_one)
  let T := fun (t : ℝ≥0) ω => (min (t : WithTop ℝ≥0) (τ ω)).untopA
  have hT (t : ℝ≥0) (ω : Ω) : (T t ω : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ ω) := by
    have hn : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
      ne_of_lt ((min_le_left _ _).trans_lt (WithTop.coe_lt_top t))
    change ((min (t : WithTop ℝ≥0) (τ ω)).untopA : WithTop ℝ≥0) = _
    rw [WithTop.untopA_eq_untop hn, WithTop.coe_untop]
  have hD (t : ℝ≥0) (ω : Ω) : D t ω = φ x₀ +
      ∫ s in (0 : ℝ)..(T t ω : ℝ), generator b σ φ (X s.toNNReal ω) := by
    dsimp [D, Y, M, stoppedProcess, T]
    ring
  have hDle {i j : ℝ≥0} (hij : i ≤ j) : D j ≤ᵐ[μ] D i := by
    filter_upwards [hpaths, hsign] with ω hc hs
    have hij' : (T i ω : ℝ) ≤ (T j ω : ℝ) := by
      have h : T i ω ≤ T j ω := by
        rw [← WithTop.coe_le_coe, hT, hT]
        exact min_le_min (WithTop.coe_le_coe.mpr hij) le_rfl
      exact_mod_cast h
    let g := fun s : ℝ => generator b σ φ (X s.toNNReal ω)
    have hgc : Continuous g := hg.comp (hc.comp continuous_real_toNNReal)
    have hn : (∫ s in (T i ω : ℝ)..(T j ω : ℝ), g s) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hij']
      apply integral_nonpos_of_ae
      change ∀ᵐ s ∂volume.restrict (Set.Ioc (T i ω : ℝ) (T j ω : ℝ)), g s ≤ 0
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun s hs' => by
        have hsj : s.toNNReal ≤ T j ω := Real.toNNReal_le_iff_le_coe.mpr hs'.2
        apply hs
        exact (WithTop.coe_le_coe.mpr hsj).trans ((hT j ω).trans_le (min_le_right _ _))
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hgc.intervalIntegrable 0 (T i ω : ℝ)) (hgc.intervalIntegrable (T i ω : ℝ) (T j ω : ℝ))
    rw [hD, hD]
    change (φ x₀ + ∫ s in (0 : ℝ)..(T j ω : ℝ), g s) ≤
      φ x₀ + ∫ s in (0 : ℝ)..(T i ω : ℝ), g s
    linarith
  refine ⟨hYa, ?_, hYi⟩
  intro i j hij
  have hY_eq (t : ℝ≥0) : Y t = M t + D t := by
    funext ω
    change Y t ω = M t ω + (Y t ω - M t ω)
    ring
  have h₁ : μ[Y j | F i] =ᵐ[μ] μ[M j | F i] + μ[D j | F i] := by
    rw [hY_eq j]
    exact condExp_add (hM.integrable j) (hDi j) _
  have h₂ := hM.condExp_ae_eq hij
  have h₃ := condExp_mono (m := F i) (hDi j) (hDi i) (hDle hij)
  have h₄ : μ[D i | F i] = D i :=
    condExp_of_stronglyMeasurable (F.le i) (hDa i) (hDi i)
  filter_upwards [h₁, h₂, h₃] with ω heq hm hle
  rw [h₄] at hle
  change μ[Y j | F i] ω ≤ Y i ω
  rw [heq, hY_eq i]
  exact add_le_add (le_of_eq hm) hle
