import OMAStatements.S_mo_64693

open OMA.S_mo_64693

theorem OMA.solution : type_of% @OMA.S_mo_64693.main := by
  intro R₁ f hR₁ hf hsupp
  have hzero : ∀ y, f y = 0 := by
    have hA : AnalyticOnNhd ℝ f Set.univ := hf.analyticOnNhd
    set z₀ : Plane := EuclideanSpace.single (0 : Fin 2) (R₁ + 1) with hz₀
    have hnot : z₀ ∉ tsupport f := by
      intro h
      have h2 := hsupp h
      rw [Metric.mem_closedBall, dist_zero_right, hz₀, EuclideanSpace.norm_single,
        Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
      linarith
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    intro y
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z₀) hnot (Set.mem_univ y)
  have hI : ∀ φ x t, oscillatoryIntegral φ f x t = 0 := by
    intro φ x t
    simp [oscillatoryIntegral, hzero]
  refine ⟨1, one_pos, fun R₂ _ => ⟨1, one_pos, 1, one_pos, fun ε _ x t _ => ?_⟩⟩
  rw [hI, hI]
  simp only [norm_zero]
  norm_num
  positivity
