import OMAStatements.S_mo_182703

private lemma exists_antideriv_contDiff (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ G : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ deriv G = g := by
  refine ⟨fun x => ∫ t in (0 : ℝ)..x, g t, ?_, ?_⟩
  · have hderiv : ∀ x : ℝ, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, g t) (g x) x := by
      intro x
      exact intervalIntegral.integral_hasDerivAt_right
        (hg.continuous.intervalIntegrable 0 x)
        (hg.continuous.stronglyMeasurableAtFilter _ _)
        hg.continuous.continuousAt
    have hfun : deriv (fun x => ∫ t in (0 : ℝ)..x, g t) = g := funext fun x => (hderiv x).deriv
    have hdiff : Differentiable ℝ (fun x => ∫ t in (0 : ℝ)..x, g t) :=
      fun x => (hderiv x).differentiableAt
    rw [contDiff_infty]
    intro n
    cases n with
    | zero => exact contDiff_zero.2 hdiff.continuous
    | succ n =>
      push_cast
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => absurd h (by simp), ?_⟩
      rw [hfun]
      exact hg.of_le (WithTop.coe_le_coe.2 le_top)
  · ext x
    exact (intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable 0 x)
      (hg.continuous.stronglyMeasurableAtFilter _ _)
      hg.continuous.continuousAt).deriv

theorem OMA.solution : type_of% @OMA.S_mo_182703.main := by
  intro g hg
  obtain ⟨G, hG, hG'⟩ := exists_antideriv_contDiff g hg
  obtain ⟨f, hf, hf'⟩ := exists_antideriv_contDiff G hG
  refine ⟨f, hf, ?_⟩
  rw [hf', hG']
