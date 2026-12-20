import OMAStatements.S_mo_322192

/- The two-point measure is from @faddat’s merged disproof. Along positive radii tending to
zero, its uncovered mass stays 1/2 while the proposed polynomial bound tends to zero. -/
open MeasureTheory OMA.S_mo_322192 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322192.main) := by
  classical
  intro h
  set μ : Measure ℝ := (2⁻¹ : ENNReal) • Measure.dirac (0 : ℝ) + (2⁻¹ : ENNReal) • Measure.dirac (1 : ℝ) with hμdef
  have hμ : ∀ s : Set ℝ, μ.real s = (if (0 : ℝ) ∈ s then 1 / 2 else 0) + (if (1 : ℝ) ∈ s then 1 / 2 else 0) := by
    intro s
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;>
      simp [Measure.real, hμdef, Measure.dirac_apply, Set.indicator, h0, h1, ENNReal.toReal_add]
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp [hμdef, ENNReal.inv_two_add_inv_two]
  have hB : μ.real ({0} : Set ℝ) = 1 / 2 := by
    rw [hμ]; simp
  obtain ⟨δ, hδ, -, p, hp⟩ := h ℝ μ {0} (measurableSet_singleton 0) (by rw [hB]; norm_num)
    (by rw [hB]; norm_num)
  have limit : Filter.Tendsto (fun ε : ℝ => ε * p.eval ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : ContinuousWithinAt (fun ε : ℝ => ε * p.eval ε) (Set.Ioi 0) 0 :=
      (continuous_id.mul p.continuous).continuousAt.continuousWithinAt
    simpa only [zero_mul] using hc.tendsto
  have absurdBound : (1 / 2 : ℝ) ≤ 0 := by
    apply ge_of_tendsto limit
    filter_upwards [Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
      with ε hsmall hunit
    have hh := hp ε hsmall.1 hsmall.2.le
    have inside : (0 : ℝ) ∈ blowup ({0} : Set ℝ) ε := by simpa [blowup] using hunit.1.le
    have outside : (1 : ℝ) ∉ blowup ({0} : Set ℝ) ε := by simpa [blowup] using hunit.2
    rw [hμ] at hh
    norm_num [inside, outside] at hh
    exact hh
  norm_num at absurdBound
