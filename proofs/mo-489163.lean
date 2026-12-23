import OMAStatements.S_mo_489163

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnn hid hab
  set M : Ω → ℝ := fun ω => max (X ω) (Y ω) with hM
  set S : Ω → ℝ := fun ω => a * X ω + b * Y ω with hS
  have hSM : ∀ᵐ ω ∂μ, S ω ≤ M ω := by
    filter_upwards [hnn] with ω ⟨hx, hy⟩
    simp only [hS, hM]
    have h1 : X ω ≤ max (X ω) (Y ω) := le_max_left _ _
    have h2 : Y ω ≤ max (X ω) (Y ω) := le_max_right _ _
    have h3 : 0 ≤ max (X ω) (Y ω) := hx.trans h1
    nlinarith
  have hMm : AEMeasurable M μ := hid.aemeasurable_fst
  have hSm : AEMeasurable S μ := hid.aemeasurable_snd
  have hq : ∀ t : ℚ, ∀ᵐ ω ∂μ, ((t : ℝ) < S ω) = ((t : ℝ) < M ω) := by
    intro t
    have hmeas := hid.measure_mem_eq (measurableSet_Ioi (a := (t : ℝ)))
    have hsub : {ω | (t : ℝ) < S ω} ≤ᵐ[μ] {ω | (t : ℝ) < M ω} := by
      filter_upwards [hSM] with ω hω h
      exact lt_of_lt_of_le h hω
    have := ae_eq_of_ae_subset_of_measure_ge hsub (by
        simp only [Set.preimage] at hmeas
        exact hmeas.le)
      (hSm.nullMeasurableSet_preimage measurableSet_Ioi) (measure_ne_top _ _)
    filter_upwards [this] with ω hω
    exact hω
  have hall : ∀ᵐ ω ∂μ, ∀ t : ℚ, ((t : ℝ) < S ω) = ((t : ℝ) < M ω) := ae_all_iff.2 hq
  have heq : ∀ᵐ ω ∂μ, S ω = M ω := by
    filter_upwards [hall, hSM] with ω h1 h2
    by_contra hne
    have hlt : S ω < M ω := lt_of_le_of_ne h2 hne
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hlt
    have := h1 t
    rw [eq_iff_iff] at this
    exact absurd (this.2 ht2) (not_lt.2 ht1.le)
  have hXY : X =ᵐ[μ] Y := by
    filter_upwards [heq, hnn] with ω h ⟨hx, hy⟩
    simp only [hS, hM] at h
    rcases le_total (X ω) (Y ω) with hle | hle
    · rw [max_eq_right hle] at h
      nlinarith
    · rw [max_eq_left hle] at h
      nlinarith
  refine ⟨hXY, fun hlt => ?_⟩
  filter_upwards [heq, hnn, hXY] with ω h ⟨hx, hy⟩ hxy
  simp only [hS, hM] at h
  rw [← hxy, max_self] at h
  simp only [Pi.zero_apply]
  nlinarith
