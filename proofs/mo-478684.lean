import OMAStatements.S_mo_478684

open Filter MeasureTheory Set OMA.S_mo_478684
open scoped ENNReal Topology

/-- Right-continuity at an interior starting point makes the exit time positive. -/
private theorem exitTime_pos {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {path : ℝ → X} (hstart : path 0 ∈ U)
    (hpath : ContinuousWithinAt path (Ici 0) 0) : 0 < exitTime U path := by
  have hstay : path ⁻¹' U ∈ 𝓝[Ici 0] 0 := hpath (hU.mem_nhds hstart)
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hstay
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine (ENNReal.ofReal_pos.mpr hδ).trans_le (le_sInf ?_)
  rintro _ ⟨t, ⟨ht, hout⟩, rfl⟩
  refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt => hout (hsub ⟨?_, ht⟩))
  apply hball
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht] using hlt

/-- Survival converges to one whenever the first exit time is almost surely positive. -/
private theorem survival_tendsto_one {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Set X) (paths : Ω → ℝ → X)
    (hpos : ∀ᵐ ω ∂μ, 0 < exitTime U (paths ω)) :
    Tendsto (survival μ U paths) (𝓝[>] 0) (𝓝 1) := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < t n := by
    dsimp [t]
    positivity
  let A : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal (t n) < exitTime U (paths ω)}
  have hA : Monotone A := by
    intro m n hmn ω hω
    have hden : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    exact (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) hden)).trans_lt hω
  have hUnion : (⋃ n, A n) = {ω | 0 < exitTime U (paths ω)} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      exact (ENNReal.ofReal_pos.mpr (ht n)).trans hn
    · intro hω
      obtain ⟨r, _, hr, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.ofReal_pos.mp hr)
      exact ⟨n, (ENNReal.ofReal_le_ofReal hn.le).trans_lt hlt⟩
  have hfull : μ (⋃ n, A n) = 1 := by
    have hae : (⋃ n, A n) =ᵐ[μ] (univ : Set Ω) := by
      filter_upwards [hpos] with ω hω
      apply propext
      change ω ∈ (⋃ n, A n) ↔ ω ∈ (univ : Set Ω)
      rw [hUnion]
      exact ⟨fun _ => mem_univ ω, fun _ => hω⟩
    rw [measure_congr hae, measure_univ]
  have hseq : Tendsto (fun n => μ (A n)) atTop (𝓝 1) := by
    rw [← hfull]
    exact tendsto_measure_iUnion_atTop hA
  have hsurvive : Tendsto (fun t : ℝ => μ {ω | ENNReal.ofReal t < exitTime U (paths ω)})
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hseq).1 b hb).exists
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (ht n))] with s hs
      exact hn.trans_le (measure_mono fun ω hω =>
        (ENNReal.ofReal_le_ofReal (le_of_lt hs)).trans_lt hω)
    · intro b hb
      exact Eventually.of_forall fun s => (prob_le_one (s := {ω |
        ENNReal.ofReal s < exitTime U (paths ω)})).trans_lt hb
  unfold survival
  simpa only [Function.comp_def, ENNReal.toReal_one] using
    (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hsurvive

theorem OMA.solution : type_of% @OMA.S_mo_478684.main := by
  intro Ω X _ _ μ _ U paths x β hU hx hβ hpaths
  have hpos : ∀ᵐ ω ∂μ, 0 < exitTime U (paths ω) := by
    filter_upwards [hpaths] with ω hω
    exact exitTime_pos hU (hω.1 ▸ hx) hω.2
  have hsurvive := survival_tendsto_one μ U paths hpos
  have hpow : Tendsto (fun ε : ℝ => ε ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hβ.ne'] using
      (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hpowRight : Tendsto (fun ε : ℝ => ε ^ β) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hpow, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε using Real.rpow_pos_of_pos hε β
  have hlog : Tendsto (fun ε => Real.log (survival μ U paths (ε ^ β)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
        (hsurvive.comp hpowRight)
  have hlimit : Tendsto (scaledLogSurvival μ U paths β) (𝓝[>] 0) (𝓝 0) := by
    unfold scaledLogSurvival
    simpa only [zero_mul] using hpow.mul hlog
  refine ⟨hsurvive, hlimit, ?_⟩
  rintro ⟨C, hC, hneg⟩
  exact (neg_ne_zero.mpr hC.ne') (tendsto_nhds_unique hneg hlimit)
