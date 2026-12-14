import OMAStatements.S_mo_251612

open OMA.S_mo_251612 Filter Topology

lemma mo251612_tendsto (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hinj : Function.Injective f)
    (hopen : IsOpenMap f) : Tendsto f (cocompact ℂ) (cocompact ℂ) := by
  by_contra hnot
  set w0 := f 0 with hw0
  have hU : IsOpen (f '' Metric.ball 0 1) := hopen _ Metric.isOpen_ball
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU w0 ⟨0, by simp, rfl⟩
  have hfar : ∀ z, 1 ≤ ‖z‖ → r ≤ ‖f z - w0‖ := by
    intro z hz
    by_contra h
    push Not at h
    have : f z ∈ Metric.ball w0 r := by
      rw [Metric.mem_ball, dist_eq_norm]; exact h
    obtain ⟨y, hy, hyz⟩ := hball this
    have := hinj hyz
    rw [← this] at hz
    simp at hy
    linarith
  set φ : ℂ → ℂ := fun z => (f z - w0)⁻¹ with hφ
  set ψ : ℂ → ℂ := fun w => φ w⁻¹ with hψ
  have hψd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ ψ w := by
    have : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 := self_mem_nhdsWithin
    filter_upwards [this] with w hw
    have h1 : DifferentiableAt ℂ f w⁻¹ := hf _
    have h2 : f w⁻¹ - w0 ≠ 0 := by
      intro h
      have : f w⁻¹ = f 0 := by rw [← hw0]; exact sub_eq_zero.1 h
      exact inv_ne_zero hw (hinj this)
    have h3 : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) w := differentiableAt_inv hw
    have h4 : DifferentiableAt ℂ (fun w : ℂ => f w⁻¹ - w0) w :=
      (h1.comp w h3).sub_const w0
    exact (h4.inv (by simpa using h2))
  have hψb : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) fun z => ‖ψ z - ψ 0‖ := by
    refine ⟨1 / r, ?_⟩
    have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖w‖ < 1 ∧ w ≠ 0 := by
      apply eventually_nhdsWithin_iff.2
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw hne
      exact ⟨by simpa using hw, hne⟩
    rw [eventually_map]
    filter_upwards [h1] with w hw
    have h0 : ψ 0 = 0 := by simp [hψ, hφ, hw0]
    rw [h0, sub_zero]
    simp only [hψ, hφ]
    have hw1 : (1 : ℝ) ≤ ‖w⁻¹‖ := by
      rw [norm_inv]
      have : ‖w‖ < 1 := hw.1
      have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw.2
      exact one_le_inv_iff₀.2 ⟨hpos, this.le⟩
    have := hfar _ hw1
    rw [norm_inv, one_div]
    exact inv_anti₀ hr this
  have hlim := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hψd hψb
  set L := limUnder (𝓝[≠] (0 : ℂ)) ψ with hL
  have hφL : Tendsto φ (cocompact ℂ) (𝓝 L) := by
    have h1 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded'
    refine (hlim.comp h1).congr fun z => ?_
    simp [hψ]
  have hfeq : ∀ z, f z = w0 + (φ z)⁻¹ := fun z => by simp [hφ]
  by_cases hL0 : L = 0
  · apply hnot
    have hφ0 : ∀ᶠ z in cocompact ℂ, φ z ≠ 0 := by
      have : ∀ᶠ z in cocompact ℂ, z ≠ 0 := by
        have := (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
        exact this
      filter_upwards [this] with z hz h
      have : f z - w0 = 0 := by simpa [hφ] using h
      exact hz (hinj (by rw [← hw0]; exact sub_eq_zero.1 this))
    have h1 : Tendsto φ (cocompact ℂ) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa [hL0] using hφL, hφ0⟩
    have h2 : Tendsto (fun z => (φ z)⁻¹) (cocompact ℂ) (Bornology.cobounded ℂ) :=
      tendsto_inv₀_nhdsNE_zero.comp h1
    have h3 : Tendsto (fun z => ‖f z‖) (cocompact ℂ) atTop := by
      have h2' : Tendsto (fun z => ‖(φ z)⁻¹‖) (cocompact ℂ) atTop :=
        tendsto_norm_atTop_iff_cobounded.2 h2
      refine tendsto_atTop_mono (fun z => ?_) (tendsto_atTop_add_const_right _ (-‖w0‖) h2')
      rw [hfeq z]
      have := norm_sub_le (w0 + (φ z)⁻¹) w0
      simp only [add_sub_cancel_left] at this
      linarith
    have h4 := tendsto_norm_atTop_iff_cobounded.1 h3
    rwa [Metric.cobounded_eq_cocompact] at h4
  · exfalso
    have hc : Tendsto f (cocompact ℂ) (𝓝 (w0 + L⁻¹)) := by
      have := (hφL.inv₀ hL0).const_add w0
      exact this.congr fun z => (hfeq z).symm
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (hc.eventually (Metric.ball_mem_nhds (w0 + L⁻¹) one_pos))
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
    have hb : Bornology.IsBounded (Set.range f) := by
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max C (‖w0 + L⁻¹‖ + 1), ?_⟩
      rintro _ ⟨z, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hz : z ∈ K
      · exact (hC z hz).trans (le_max_left _ _)
      · have := hKs hz
        simp only [Set.mem_ofPred_eq, dist_eq_norm] at this
        have h2 := norm_le_insert' (f z) (w0 + L⁻¹)
        exact (by linarith : ‖f z‖ ≤ ‖w0 + L⁻¹‖ + 1).trans (le_max_right _ _)
    have := hf.apply_eq_apply_of_bounded hb 0 1
    exact absurd (hinj this) (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_251612.main := by
  intro f hf hinj
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  rcases han.is_constant_or_isOpenMap with ⟨w, hw⟩ | hopen
  · exact absurd (hinj ((hw 0).trans (hw 1).symm)) (by norm_num)
  · have hp : IsProperMap f := isProperMap_iff_tendsto_cocompact.2 ⟨hf.continuous, mo251612_tendsto f hf hinj hopen⟩
    have hcl : IsClosed (Set.range f) := hp.isClosedMap.isClosed_range
    have hop : IsOpen (Set.range f) := hopen.isOpen_range
    have := (show IsClopen (Set.range f) from ⟨hcl, hop⟩).eq_univ ⟨f 0, 0, rfl⟩
    intro w
    have : w ∈ Set.range f := by rw [this]; trivial
    exact this
