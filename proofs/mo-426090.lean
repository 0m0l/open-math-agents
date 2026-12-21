import OMAStatements.S_mo_426090

open OMA.S_mo_426090

open MeasureTheory Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_426090.main := by
  intro Ω E _ _ _ P _ X x hX hP c hc hCex
  classical
  obtain ⟨C, hC⟩ := hCex
  have hXs : ∀ s, Measurable (X s) := fun s => hX.of_uncurry_left
  set f : ℝ → ℝ := fun s => ∫ ω, c (X s ω) ∂P with hf_def
  have hfb : ∀ s, ‖f s - c x‖ ≤ 2 * C * P.real {ω | X s ω ≠ x} := by
    intro s
    have hS : MeasurableSet {ω | X s ω ≠ x} := ((hXs s) (measurableSet_singleton x)).compl
    have hint : Integrable (fun ω => c (X s ω)) P :=
      Integrable.of_bound (hc.comp (hXs s)).aestronglyMeasurable C
        (Eventually.of_forall fun ω => hC _)
    have h1 : f s - c x = ∫ ω, (c (X s ω) - c x) ∂P := by
      rw [integral_sub hint (integrable_const _)]
      simp [hf_def]
    rw [h1]
    calc ‖∫ ω, (c (X s ω) - c x) ∂P‖
        ≤ ∫ ω, Set.indicator {ω | X s ω ≠ x} (fun _ => 2 * C) ω ∂P := by
          apply norm_integral_le_of_norm_le ((integrable_const (2 * C)).indicator hS)
          refine Eventually.of_forall fun ω => ?_
          rw [Set.indicator_apply]
          by_cases h : X s ω = x
          · have hm : ω ∉ {ω | X s ω ≠ x} := fun hh => hh h
            rw [if_neg hm, h]
            simp
          · have hm : ω ∈ {ω | X s ω ≠ x} := h
            rw [if_pos hm]
            calc ‖c (X s ω) - c x‖ ≤ ‖c (X s ω)‖ + ‖c x‖ := norm_sub_le _ _
              _ ≤ 2 * C := by linarith [hC (X s ω), hC x]
      _ = 2 * C * P.real {ω | X s ω ≠ x} := by
          rw [integral_indicator_const _ hS, smul_eq_mul]
          ring
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (c x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun s => 2 * C * P.real {ω | X s ω ≠ x}) (𝓝[>] 0) (𝓝 0) := by
      simpa using hP.const_mul (2 * C)
    exact squeeze_zero (fun s => norm_nonneg _) hfb h2
  have hfm : StronglyMeasurable f :=
    (show StronglyMeasurable (Function.uncurry fun s ω => c (X s ω)) from
      (hc.comp hX).stronglyMeasurable).integral_prod_right
  have hswap : ∀ t, ∫ ω, (∫ s in Ioc 0 t, c (X s ω)) ∂P = ∫ s in Ioc 0 t, f s := by
    intro t
    apply integral_integral_swap
    apply Integrable.of_bound _ C (Eventually.of_forall fun p => hC _)
    exact (show Measurable (Function.uncurry fun ω s => c (X s ω)) from
      hc.comp (hX.comp measurable_swap)).aestronglyMeasurable
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  have ht0 : 0 < t := ht
  rw [hswap t]
  have hvol : volume.real (Ioc (0 : ℝ) t) = t := by
    rw [Real.volume_real_Ioc_of_le ht0.le]
    ring
  have hfint : IntegrableOn f (Ioc 0 t) :=
    Integrable.of_bound hfm.aestronglyMeasurable C (Eventually.of_forall fun s => by
      calc ‖f s‖ ≤ ∫ ω, C ∂P := norm_integral_le_of_norm_le (integrable_const C)
              (Eventually.of_forall fun ω => hC _)
        _ = C := by simp)
  have key : (∫ s in Ioc 0 t, f s) / t - c x = (∫ s in Ioc 0 t, (f s - c x)) / t := by
    rw [integral_sub hfint (integrable_const _), setIntegral_const, hvol, smul_eq_mul]
    field_simp
  have hbound : ‖∫ s in Ioc 0 t, (f s - c x)‖ ≤ ε / 2 * volume.real (Ioc (0 : ℝ) t) := by
    apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    intro s hs
    have hs0 : s ∈ Ioi (0 : ℝ) := hs.1
    have hsd : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htd
      linarith [hs.2]
    have := h hs0 hsd
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs]
    exact this.le
  rw [hvol] at hbound
  rw [Real.dist_eq, key, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
  rw [Real.norm_eq_abs] at hbound
  nlinarith
