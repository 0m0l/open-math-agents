import OMAStatements.S_mo_454050

open MeasureTheory Filter Topology

private lemma continuousOn_semigroup_eval
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : ℝ → (H →L[ℝ] H))
    (hS_norm : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1)
    (hS_cont : ∀ x : H, Continuous (fun t : ℝ => S t x)) :
    ContinuousOn (fun p : ℝ × H => S p.1 p.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨r₀, x₀⟩ ⟨hr₀, _⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ r in 𝓝 r₀, ‖S r x₀ - S r₀ x₀‖ < ε / 2 := by
    have ht := ((hS_cont x₀).continuousAt (x := r₀)).tendsto
    rw [Metric.tendsto_nhds] at ht
    filter_upwards [ht (ε / 2) (half_pos hε)] with r hr
    simpa [dist_eq_norm] using hr
  have h2 : ∀ᶠ p : ℝ × H in 𝓝 (r₀, x₀), ‖S p.1 x₀ - S r₀ x₀‖ < ε / 2 ∧ ‖p.2 - x₀‖ < ε / 2 := by
    rw [nhds_prod_eq]
    have hx : ∀ᶠ x in 𝓝 x₀, ‖x - x₀‖ < ε / 2 := by
      have ht : Tendsto (fun x : H => x) (𝓝 x₀) (𝓝 x₀) := tendsto_id
      rw [Metric.tendsto_nhds] at ht
      filter_upwards [ht (ε / 2) (half_pos hε)] with x hx
      simpa [dist_eq_norm] using hx
    exact h1.prod_mk hx
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with ⟨r, x⟩ ⟨hrx, hx⟩ ⟨hr0, _⟩
  rw [dist_eq_norm]
  calc ‖S r x - S r₀ x₀‖
      = ‖S r (x - x₀) + (S r x₀ - S r₀ x₀)‖ := by rw [map_sub]; abel_nf
    _ ≤ ‖S r (x - x₀)‖ + ‖S r x₀ - S r₀ x₀‖ := norm_add_le _ _
    _ ≤ ‖S r‖ * ‖x - x₀‖ + ‖S r x₀ - S r₀ x₀‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm (S r) (x - x₀)
    _ ≤ 1 * ‖x - x₀‖ + ‖S r x₀ - S r₀ x₀‖ := by
        gcongr
        exact hS_norm r hr0
    _ < ε / 2 + ε / 2 := by
        rw [one_mul]
        linarith
    _ = ε := add_halves ε

theorem OMA.solution : type_of% @OMA.S_mo_454050.main := by
  intro Ω H mΩ _ _ _ _ f S hS_norm hS_cont F hF_meas u hu_prog hu_int
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have hS_joint := continuousOn_semigroup_eval S hS_norm hS_cont
  have h_adapted : StronglyAdapted f (fun (t : NNReal) (ω : Ω) =>
      ∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (F s.toNNReal (u s.toNNReal ω))) := by
    intro t
    have h_eq : (fun ω : Ω => ∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (F s.toNNReal (u s.toNNReal ω))) =
        (fun ω : Ω => ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          S (max 0 ((t : ℝ) - s)) (F s.toNNReal (u (min s.toNNReal t) ω))) := by
      ext ω
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro s hs
      have hmin : min s.toNNReal t = s.toNNReal :=
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      have hmax : max 0 ((t : ℝ) - s) = (t : ℝ) - s :=
        max_eq_right (sub_nonneg.mpr hs.2)
      dsimp only
      rw [hmin, hmax]
    dsimp only
    rw [h_eq]
    let : MeasurableSpace Ω := f t
    have h_sm : StronglyMeasurable
        (fun p : ℝ × Ω =>
          S (max 0 ((t : ℝ) - p.1)) (F p.1.toNNReal (u (min p.1.toNNReal t) p.2))) := by
      let g1 : ℝ × Ω → Set.Iic t × Ω :=
        fun p => (⟨min p.1.toNNReal t, Set.mem_Iic.mpr (min_le_right _ _)⟩, p.2)
      have hg1 : Measurable g1 := by
        refine Measurable.prodMk ?_ measurable_snd
        exact ((measurable_fst.real_toNNReal).min measurable_const).subtype_mk
      have hu_t : StronglyMeasurable
          (fun p : ℝ × Ω => u (min p.1.toNNReal t) p.2) :=
        (hu_prog t).comp_measurable hg1
      have hFu_t : StronglyMeasurable
          (fun p : ℝ × Ω => F p.1.toNNReal (u (min p.1.toNNReal t) p.2)) := by
        have hpair : Measurable
            (fun p : ℝ × Ω => (p.1.toNNReal, u (min p.1.toNNReal t) p.2)) :=
          (measurable_fst.real_toNNReal).prodMk hu_t.measurable
        exact (hF_meas.measurable.comp hpair).stronglyMeasurable
      have h_sub_nonneg : ∀ p : ℝ × Ω,
          (max 0 ((t : ℝ) - p.1), F p.1.toNNReal (u (min p.1.toNNReal t) p.2)) ∈
            Set.Ici (0 : ℝ) ×ˢ Set.univ := by
        intro p
        exact ⟨Set.mem_Ici.mpr (le_max_left _ _), trivial⟩
      let ψ : ℝ × Ω → (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set H)) :=
        fun p => ⟨(max 0 ((t : ℝ) - p.1), F p.1.toNNReal (u (min p.1.toNNReal t) p.2)), h_sub_nonneg p⟩
      have hψ : Measurable ψ := by
        refine Measurable.subtype_mk ?_
        exact (measurable_const.max (measurable_const.sub measurable_fst)).prodMk hFu_t.measurable
      have hS_m : Measurable (fun q : (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set H)) => S q.1.1 q.1.2) :=
        hS_joint.domRestrict.measurable
      exact (hS_m.comp hψ).stronglyMeasurable
    exact h_sm.integral_prod_left
  refine h_adapted.isStronglyProgressive_of_continuous ?_
  intro ω
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt]
  let h : ℝ → H := fun s => F s.toNNReal (u s.toNNReal ω)
  have h_eq : ∀ t : NNReal,
      (∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (h s)) =
        ∫ s : ℝ, Set.indicator (Set.Ioc 0 (t : ℝ)) (fun s => S ((t : ℝ) - s) (h s)) s := by
    intro t
    rw [intervalIntegral.integral_of_le t.coe_nonneg, MeasureTheory.integral_indicator measurableSet_Ioc]
  change Tendsto (fun t : NNReal => ∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (h s))
    (𝓝 t₀) (𝓝 (∫ s in (0 : ℝ)..(t₀ : ℝ), S ((t₀ : ℝ) - s) (h s)))
  simp_rw [h_eq]
  have h_ev : ∀ᶠ t : NNReal in 𝓝 t₀, (t : ℝ) ≤ (t₀ : ℝ) + 1 := by
    have ht : Tendsto (fun t : NNReal => (t : ℝ)) (𝓝 t₀) (𝓝 (t₀ : ℝ)) :=
      NNReal.continuous_coe.continuousAt.tendsto
    exact (ht.eventually (Iio_mem_nhds (show (t₀ : ℝ) < (t₀ : ℝ) + 1 by linarith))).mono
      fun _ h => le_of_lt h
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s => Set.indicator (Set.Ioc 0 ((t₀ : ℝ) + 1)) (fun s => ‖h s‖) s) ?_ ?_ ?_ ?_
  · filter_upwards with t
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
    let : MeasurableSpace Ω := f t
    have h_sm_t : StronglyMeasurable (fun p : Set.Iic t × Ω => u p.1 p.2) := hu_prog t
    have hu_meas : Measurable (fun s : ℝ => u (min s.toNNReal t) ω) := by
      have h1 : Measurable (fun s : ℝ => (⟨min s.toNNReal t, Set.mem_Iic.mpr (min_le_right _ _)⟩ : Set.Iic t)) :=
        (measurable_real_toNNReal.min measurable_const).subtype_mk
      exact h_sm_t.measurable.comp (h1.prodMk measurable_const)
    have hF_m : Measurable (fun s : ℝ => F s.toNNReal (u (min s.toNNReal t) ω)) :=
      hF_meas.measurable.comp (measurable_real_toNNReal.prodMk hu_meas)
    have hS_m : Measurable (fun s : ℝ => S (max 0 ((t : ℝ) - s)) (F s.toNNReal (u (min s.toNNReal t) ω))) := by
      have h_in : ∀ s : ℝ, (max 0 ((t : ℝ) - s), F s.toNNReal (u (min s.toNNReal t) ω)) ∈
          Set.Ici (0 : ℝ) ×ˢ Set.univ := fun s => ⟨Set.mem_Ici.mpr (le_max_left _ _), trivial⟩
      let ψ : ℝ → (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set H)) :=
        fun s => ⟨(max 0 ((t : ℝ) - s), F s.toNNReal (u (min s.toNNReal t) ω)), h_in s⟩
      have hψ : Measurable ψ := by
        refine Measurable.subtype_mk ?_
        exact (measurable_const.max (measurable_const.sub measurable_id)).prodMk hF_m
      exact hS_joint.domRestrict.measurable.comp hψ
    refine hS_m.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hmin : min s.toNNReal t = s.toNNReal :=
      min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    have hmax : max 0 ((t : ℝ) - s) = (t : ℝ) - s :=
      max_eq_right (sub_nonneg.mpr hs.2)
    simp only [hmin, hmax, h]
  · filter_upwards [h_ev] with t ht
    filter_upwards with s
    by_cases hs : s ∈ Set.Ioc 0 (t : ℝ)
    · have hs' : s ∈ Set.Ioc 0 ((t₀ : ℝ) + 1) := ⟨hs.1, le_trans hs.2 ht⟩
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
      calc ‖S ((t : ℝ) - s) (h s)‖
          ≤ ‖S ((t : ℝ) - s)‖ * ‖h s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖h s‖ := by
            gcongr
            exact hS_norm ((t : ℝ) - s) (sub_nonneg.mpr hs.2)
        _ = ‖h s‖ := one_mul _
    · rw [Set.indicator_of_notMem hs, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) s
  · exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (hu_int ω ((t₀ : ℝ) + 1) (by positivity))
  · have h_ae : ∀ᵐ s : ℝ ∂volume, s ≠ (t₀ : ℝ) := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [h_ae] with s hs
    by_cases hlt : s < (t₀ : ℝ)
    · by_cases h0 : 0 < s
      · have hs0 : s ∈ Set.Ioc 0 (t₀ : ℝ) := ⟨h0, le_of_lt hlt⟩
        rw [Set.indicator_of_mem hs0]
        have h_ev_s : ∀ᶠ t : NNReal in 𝓝 t₀, s ∈ Set.Ioc 0 (t : ℝ) := by
          have ht : Tendsto (fun t : NNReal => (t : ℝ)) (𝓝 t₀) (𝓝 (t₀ : ℝ)) :=
            NNReal.continuous_coe.continuousAt.tendsto
          filter_upwards [ht.eventually (Ioi_mem_nhds hlt)] with t ht'
          exact ⟨h0, le_of_lt ht'⟩
        refine Tendsto.congr' (h_ev_s.mono fun t ht => (Set.indicator_of_mem ht _).symm) ?_
        exact (hS_cont (h s)).continuousAt.tendsto.comp
          (NNReal.continuous_coe.continuousAt.tendsto.sub tendsto_const_nhds)
      · have hs0 : s ∉ Set.Ioc 0 (t₀ : ℝ) := fun h => h0 h.1
        rw [Set.indicator_of_notMem hs0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards with t
        exact (Set.indicator_of_notMem (fun h => h0 h.1) _).symm
    · have hgt : (t₀ : ℝ) < s := lt_of_le_of_ne (le_of_not_gt hlt) hs.symm
      have hs0 : s ∉ Set.Ioc 0 (t₀ : ℝ) := fun h => not_lt_of_ge h.2 hgt
      rw [Set.indicator_of_notMem hs0]
      have h_ev_s : ∀ᶠ t : NNReal in 𝓝 t₀, s ∉ Set.Ioc 0 (t : ℝ) := by
        have ht : Tendsto (fun t : NNReal => (t : ℝ)) (𝓝 t₀) (𝓝 (t₀ : ℝ)) :=
          NNReal.continuous_coe.continuousAt.tendsto
        filter_upwards [ht.eventually (Iio_mem_nhds hgt)] with t ht'
        exact fun h => not_lt_of_ge h.2 ht'
      exact tendsto_const_nhds.congr' (h_ev_s.mono fun t ht => (Set.indicator_of_notMem ht _).symm)
