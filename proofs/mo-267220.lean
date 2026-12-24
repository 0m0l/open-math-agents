import OMAStatements.S_mo_267220

open MeasureTheory ENNReal Filter

-- Same counterexample as the merged disproof by @CydeWeys, after @xor2k (X = {0, 1} ⊆ ℝ, T = id,
-- μ = (δ₀ + δ₁)/2). Instead of identifying the ergodic measures, use the closed set of
-- probability measures giving the clopen set {1} mass 0 or 1: it contains every ergodic
-- measure (zero-one law for invariant sets) but not μ.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267220.main) := by
  intro h
  let X := ↥({(0 : ℝ), 1} : Set ℝ)
  let p : X := ⟨1, by simp⟩
  let q : X := ⟨0, by simp⟩
  have hqp : q ≠ p := fun e => by simpa [p, q] using congrArg Subtype.val e
  let μ : ProbabilityMeasure X := ⟨(1 / 2 : ℝ≥0∞) • .dirac p + (1 / 2 : ℝ≥0∞) • .dirac q,
    ⟨by simp [inv_two_add_inv_two]⟩⟩
  have := closure_minimal
    (fun (ν : ProbabilityMeasure X) (hν : Ergodic (Homeomorph.refl X) (ν : Measure X)) =>
      hν.prob_eq_zero_or_one (.singleton p) rfl)
    (((Set.finite_singleton 1).insert 0).isClosed.preimage
      ((continuous_coe.comp (continuous_iff_continuousAt.2 fun ν =>
        ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id
          (isClopen_discrete {p}))).congr
        fun ν => ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure ν _))
    (h X (.refl X) (.id (μ : Measure X)))
  rcases this with h | h <;> simp [μ, hqp] at h
