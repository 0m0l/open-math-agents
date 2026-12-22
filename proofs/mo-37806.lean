import OMAStatements.S_mo_37806

/-!
The answer by Pietro Majer at https://mathoverflow.net/questions/37806
observes that continuous functions affine on cubes have to separate by
coordinates. For the registered mean-gradient prescription, a smooth bump
crossing one vertical edge gives different tangential slopes on the two
sides of a horizontal edge.
-/

open OMA.S_mo_37806
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37806.main) := by
  intro h
  let center : ℝ × ℝ := (1, 1 / 2)
  let bump : ContDiffBump center := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have leftZero (y : ℝ) : bump (0, y) = 0 := by
    apply bump.zero_of_le_dist
    change (1 : ℝ) / 4 ≤ dist ((0 : ℝ), y) ((1 : ℝ), (1 : ℝ) / 2)
    rw [Prod.dist_eq]
    exact le_trans (by norm_num [Real.dist_eq]) (le_max_left _ _)
  have upperZero {y : ℝ} (hy : 1 ≤ y) : bump (1, y) = 0 := by
    apply bump.zero_of_le_dist
    change (1 : ℝ) / 4 ≤ dist ((1 : ℝ), y) ((1 : ℝ), (1 : ℝ) / 2)
    rw [dist_prod_same_left, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have integralSlice (y : ℝ) :
      (∫ x in (0 : ℝ)..1, deriv (fun t => bump (t,y)) x) = bump (1,y) := by
    have smooth : ContDiff ℝ ∞ fun t : ℝ => bump (t,y) :=
      bump.contDiff.comp (contDiff_prodMk_left y)
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (smooth.differentiable (by simp)) x)
      ((smooth.continuous_deriv (by simp)).intervalIntegrable 0 1), leftZero, sub_zero]
  have lowerPositive : 0 < gx bump 0 0 := by
    simp only [gx, Int.cast_zero, zero_add]
    simp_rw [integralSlice]
    apply intervalIntegral.integral_pos (by norm_num)
    · exact (bump.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    · exact fun y _ => bump.nonneg
    · refine ⟨1 / 2, by norm_num [Set.mem_Icc], ?_⟩
      apply bump.pos_of_mem_ball
      change dist center center < (1 : ℝ) / 4
      norm_num
  have upperGradientZero : gx bump 0 1 = 0 := by
    simp only [gx, Int.cast_zero, Int.cast_one, zero_add]
    simp_rw [integralSlice]
    calc
      _ = ∫ y in (1 : ℝ)..(1 + 1), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 1 + 1)] at hy
        exact upperZero hy.1
      _ = 0 := intervalIntegral.integral_zero
  obtain ⟨v, _, c, hv⟩ := h bump bump.contDiff bump.hasCompactSupport
  have bottomLeft := hv 0 0 0 1 (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have bottomRight := hv 0 0 1 1 (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have topLeft := hv 0 1 0 1 (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have topRight := hv 0 1 1 1 (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  linarith
