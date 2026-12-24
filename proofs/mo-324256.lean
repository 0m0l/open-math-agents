import OMAStatements.S_mo_324256
open MeasureTheory Filter Real OMA.S_mo_324256

theorem OMA.solution : type_of% @OMA.S_mo_324256.main := by
  constructor
  · intro M D _ _ μ ν _ _ T out inside clear inv flow meas cone good
    have recurs : ∀ᵐ x ∂μ.prod ν, ∀ k, x ∈ Past out k →
        ∃ᶠ n in atTop, T^[n] x ∈ Past out k :=
      ae_all_iff.mpr fun k =>
        inv.conservative.ae_mem_imp_frequently_image_mem (meas k).nullMeasurableSet
    filter_upwards [Measure.ae_ae_of_ae_prod (good.and recurs)] with p hp
    intro hi
    have ex : ∃ v, (∃ k, (p,v) ∈ Past out k) ∧ clear (p,v) ∧
        ∀ k, (p,v) ∈ Past out k → ∃ᶠ n in atTop, T^[n] (p,v) ∈ Past out k := by
      by_contra h
      apply cone p hi
      have hnull : ∀ᵐ v ∂ν, ¬ ∃ k, (p,v) ∈ Past out k :=
        hp.mono fun v hv hv' => h ⟨v,hv',hv⟩
      simpa only [ae_iff, not_not] using hnull
    obtain ⟨v, ⟨k, hk⟩, hc, hrec⟩ := ex
    obtain ⟨n, ⟨s, hs, _, ho⟩, hn⟩ :=
      ((hrec k hk).and_eventually (eventually_gt_atTop k)).exists
    obtain ⟨t, _, ht, h⟩ := hk
    have hkn : (k : ℝ) < n := by exact_mod_cast hn
    exact ⟨v, hc, ⟨t, ht, h⟩, ⟨n + s, by linarith, flow _ n s ho⟩⟩
  · intro a b c l r ha hl hr left right
    have bound (t : ℝ) : a * cos t < c :=
      lt_of_le_of_lt (le_trans (le_abs_self _) (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one t))) ha
    rcases le_total 0 b with hb | hb
    · left
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos hb (sin_nonpos_of_nonpos_of_neg_pi_le hl.le h)
      linarith [bound l]
    · right
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg hb (sin_nonneg_of_nonneg_of_le_pi hr.le h)
      linarith [bound r]
