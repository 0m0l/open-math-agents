import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1.H2 := by
  intro g C T _ h
  exfalso
  obtain ⟨c, hc, hne⟩ := (h 1 one_pos).2
  apply hne
  set E := T.theory.energyMomentum with hE
  have htime : Measurable time := by
    unfold time
    exact (EuclideanSpace.proj (𝕜 := ℝ) timeAxis).continuous.measurable
  set A : Set Spacetime := {p | 0 < time p ∧ time p < c} with hA
  set B : Set Spacetime := {p | 0 < time p} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_const htime
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const htime).inter (measurableSet_lt htime measurable_const)
  have hAB : A ⊆ B := fun p hp => hp.1
  have hzero : ∀ ψ, (E.diagonal ψ).real A = 0 := by
    intro ψ
    set μ := E.diagonal ψ with hμ
    set M := μ.real Set.univ with hM
    have hfm : AEStronglyMeasurable (fun p => Real.exp (-1 * time p)) μ :=
      (Real.measurable_exp.comp (measurable_const.mul htime)).aestronglyMeasurable
    have hint : IntegrableOn (fun p => Real.exp (-1 * time p)) B μ := by
      refine (integrable_const (1 : ℝ)).mono' hfm.restrict ?_
      refine (ae_restrict_iff' hBm).2 (Eventually.of_forall fun p hp => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.2
      have : 0 < time p := hp
      linarith
    have hlow : μ.real A * Real.exp (-c) ≤
        ∫ p in B, Real.exp (-1 * time p) ∂μ := by
      calc μ.real A * Real.exp (-c) = ∫ p in A, Real.exp (-c) ∂μ := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ p in A, Real.exp (-1 * time p) ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hAB) hAm ?_
            intro p hp
            apply Real.exp_le_exp.2
            have : time p < c := hp.2
            linarith
        _ ≤ ∫ p in B, Real.exp (-1 * time p) ∂μ := by
            refine setIntegral_mono_set hint ?_ (Eventually.of_forall hAB)
            exact Eventually.of_forall fun p => (Real.exp_pos _).le
    have hup : ∀ Δ : ℝ, 0 < Δ → μ.real A ≤ M * Real.exp (c - Δ) := by
      intro Δ hΔ
      have h1 := (h Δ hΔ).1 ψ 1 zero_le_one
      have h2 : μ.real A * Real.exp (-c) ≤ M * Real.exp (-Δ * 1) := hlow.trans h1
      have h3 : μ.real A = μ.real A * Real.exp (-c) * Real.exp c := by
        rw [mul_assoc, ← Real.exp_add]; simp
      rw [h3]
      calc μ.real A * Real.exp (-c) * Real.exp c ≤ M * Real.exp (-Δ * 1) * Real.exp c :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = M * Real.exp (c - Δ) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hlim : Tendsto (fun Δ : ℝ => M * Real.exp (c - Δ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun Δ : ℝ => Real.exp (-(Δ - c))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ (-c) tendsto_id)
      have := h0.const_mul M
      simp only [mul_zero] at this
      refine this.congr fun Δ => ?_
      congr 2
      ring
    have hle : μ.real A ≤ 0 :=
      ge_of_tendsto hlim
        ((eventually_gt_atTop 0).mono fun Δ hΔ => hup Δ hΔ)
    exact le_antisymm hle measureReal_nonneg
  have hinner : ∀ ψ, inner ℂ ψ (E.projection A ψ) = 0 := by
    intro ψ
    rw [← E.diagonalIdentity hAm ψ, hzero ψ]
    simp
  have hidem : (E.projection A).comp (E.projection A) = E.projection A := by
    rw [E.intersection hAm hAm, Set.inter_self]
  ext ψ
  have hadj := E.selfAdjoint hAm
  have hn : inner ℂ (E.projection A ψ) (E.projection A ψ) = 0 := by
    have : E.projection A (E.projection A ψ) = E.projection A ψ := by
      conv_rhs => rw [← hidem]
      rfl
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, this]
    exact hinner ψ
  simpa using inner_self_eq_zero.1 hn
