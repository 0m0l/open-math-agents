import OMAStatements.S_mo_448862
/- References:
Lorenzo Andreaus, Metric on line bundle defined fiberwise, 2023, https://mathoverflow.net/questions/448862/metric-on-line-bundle-defined-fiberwise
-/

-- Problem: mo-448862 (statement written in this run, statements/mo-448862.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_mo_448862.main := by
  intro A M _ _ _ _ _ ev _ e N hN hpos
  let F : ℂ → ℝ := fun z => ‖z‖ * N (e 1)
  have hcoord (m : M) : e.symm m • e 1 = m := by
    rw [← e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  have hcompat (m : M) : F (ev (e.symm m)) = N m := by
    simpa only [F, hcoord] using (hN (e.symm m) (e 1)).symm
  have hzero (z : ℂ) : F z = 0 ↔ z = 0 := by
    simp [F, hpos.ne']
  refine ⟨⟨F, ⟨?_, hcompat⟩, ?_⟩, ?_⟩
  · refine ⟨continuous_norm.mul continuous_const, ?_, hzero, ?_, ?_⟩
    · intro z
      exact mul_nonneg (norm_nonneg z) hpos.le
    · intro c z
      simp only [F, norm_mul, mul_assoc]
    · intro z w
      simpa only [F, add_mul] using
        mul_le_mul_of_nonneg_right (norm_add_le z w) hpos.le
  · intro G hG
    funext z
    let m := e (algebraMap ℂ A z)
    have hz : ev (e.symm m) = z := by
      simp [m]
    rw [← hz, hG.2 m, hcompat m]
  · intro m
    exact (hcompat m) ▸ hzero (ev (e.symm m))
