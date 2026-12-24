import OMAStatements.S_mo_337264

open OMA.S_mo_337264
open Filter Topology MeasureTheory Set Asymptotics

private theorem powerMass (s : ℝ) (hs : s < 1) :
    (∫ y in Ioo (0 : ℝ) 1, y ^ (1 - 2*s)) = 1 / (2*(1-s)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith))]
  rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
  congr 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_337264.main := by
  intro u hu
  have h1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have t1 : (fun y : ℝ => u y - (u 0 + y * deriv u 0)) =o[𝓝 0] fun y => y := by
    simpa [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_one,
      smul_eq_mul] using (taylor_isLittleO_univ (x₀ := 0) (n := 1) h1)
  constructor
  · intro hd s hs hs' hi
    let c := |deriv u 0| / 2
    have hc : 0 < c := div_pos (abs_pos.mpr hd) (by norm_num)
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp (t1.bound hc)
    have hdom : ∀ y ∈ Ioo 0 (min δ 1), c * y ^ (-2*s) ≤
        ‖(u 0 - u y) / |0-y| ^ (1+2*s)‖ := by
      intro y hy
      have hp := hy.1
      have hyδ : y < δ := lt_of_lt_of_le hy.2 (min_le_left _ _)
      have hh := H (y := y) (by simpa [Real.dist_eq, abs_of_pos hp] using hyδ)
      simp only [Real.norm_eq_abs, abs_of_pos hp] at hh
      have ht := abs_sub (y * deriv u 0) (u y - u 0)
      rw [abs_mul, abs_of_pos hp] at ht
      have he : y * deriv u 0 - (u y - u 0) = -(u y - (u 0 + y * deriv u 0)) := by ring
      have hl : c * y ≤ |u 0 - u y| := by
        have ht' := abs_sub (u y - (u 0 + y * deriv u 0)) (u y - u 0)
        have he' : u y - (u 0 + y * deriv u 0) - (u y - u 0) = -(y * deriv u 0) := by ring
        rw [he', abs_neg, abs_mul, abs_of_pos hp, abs_sub_comm (u y) (u 0)] at ht'
        dsimp [c] at *
        nlinarith
      simp only [Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos hp, abs_div,
        abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hp _), mul_assoc, ← Real.rpow_add hp]
      rw [show -2*s+(1+2*s) = 1 by ring, Real.rpow_one]
      exact hl
    have hi' := hi.mono (Ioo_subset_Ioo le_rfl (min_le_right δ 1)) le_rfl
    have hj : IntegrableOn (fun y : ℝ => c * y ^ (-2*s)) (Ioo 0 (min δ 1)) := by
      apply hi'.norm.mono'
      · exact (by fun_prop : Measurable (fun y : ℝ => c * y ^ (-2*s))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hy.1.le _))]
        exact hdom y hy
    have hj' := hj.const_mul c⁻¹
    have hk : IntegrableOn (fun y : ℝ => y ^ (-2*s)) (Ioo 0 (min δ 1)) := by
      simpa [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ hc.ne'] using hj'
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff (lt_min hδ zero_lt_one)).mp hk
    linarith
  · intro hd
    let a := -(deriv (deriv u) 0) / 2
    let r := fun y : ℝ => u 0 - u y - a*y^2
    have t2 : r =o[𝓝 0] fun y => y^2 := by
      have h := taylor_isLittleO_univ (x₀ := 0) (n := 2) hu
      have he : ∀ y : ℝ, taylorWithinEval u 2 univ 0 y = u 0 - a*y^2 := by
        intro y
        norm_num [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_succ,
          iteratedDeriv_one, hd, a, smul_eq_mul]
        <;> ring
      simp only [he, sub_zero] at h
      have heq : r = fun y => -(u y - (u 0 - a*y^2)) := by
        funext y
        dsimp [r]
        ring
      rw [heq]
      exact h.neg_left
    have hr : Continuous r := by dsimp [r]; fun_prop
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp (t2.bound hε)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) hr.continuousOn
    let C := max B 0 / δ^3
    have hC : 0 ≤ C := div_nonneg (le_max_right _ _) (pow_nonneg hδ.le _)
    have hb : ∀ s : ℝ, s < 1 → ∀ y ∈ Ioo (0 : ℝ) 1,
        ‖r y / y ^ (1+2*s)‖ ≤ ε * y ^ (1-2*s) + C := by
      intro s hs y hy
      have hp := hy.1
      have hn := Real.rpow_pos_of_pos hp (1+2*s)
      rw [norm_div, Real.norm_eq_abs (y ^ _), abs_of_pos hn]
      by_cases h : y < δ
      · have hh := H (y := y) (by simpa [Real.dist_eq, abs_of_pos hp] using h)
        simp only [norm_pow, Real.norm_eq_abs y, abs_of_pos hp] at hh
        apply le_trans _ (le_add_of_nonneg_right hC)
        rw [div_le_iff₀ hn, mul_assoc, ← Real.rpow_add hp,
          show 1-2*s+(1+2*s)=2 by ring, Real.rpow_two]
        exact hh
      · have hh := hB y ⟨hp.le, hy.2.le⟩
        have hd' : δ^3 ≤ y ^ (1+2*s) := by
          calc
            δ^3 ≤ y^3 := pow_le_pow_left₀ hδ.le (le_of_not_gt h) _
            _ = y ^ (3:ℝ) := by norm_num [Real.rpow_natCast]
            _ ≤ _ := (Real.rpow_le_rpow_left_iff_of_base_lt_one hp hy.2).2 (by linarith)
        apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hε.le (Real.rpow_nonneg hp.le _)))
        rw [div_le_iff₀ hn]
        apply le_trans (hh.trans (le_max_left _ _))
        dsimp [C]
        calc
          max B 0 = max B 0 / δ^3 * δ^3 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hd' hC
    have hsmall : ∀ᶠ s : ℝ in 𝓝[<] 1, (1-s)*C < ε/2 := by
      have ht : Tendsto (fun s : ℝ => (1-s)*C) (𝓝[<] 1) (𝓝 0) := by
        have ht' : Continuous (fun s : ℝ => (1-s)*C) := by fun_prop
        simpa [ContinuousWithinAt] using (ht'.continuousAt (x := 1)).continuousWithinAt (s := Iio 1)
      exact ht.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hsmall, self_mem_nhdsWithin] with s hs hs'
    have hs1 : s < 1 := hs'
    have hp : IntegrableOn (fun y : ℝ => y ^ (1-2*s)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
    have ha := hp.const_mul a
    have hg := (hp.const_mul ε).add (integrable_const C : IntegrableOn (fun _ : ℝ => C) (Ioo 0 1))
    have hbound : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1),
        ‖r y / y^(1+2*s)‖ ≤ ε*y^(1-2*s)+C := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hb s hs1 y hy
    have hi : IntegrableOn (fun y : ℝ => r y / y^(1+2*s)) (Ioo 0 1) := by
      exact hg.mono' ((by fun_prop : Measurable (fun y : ℝ => r y / y^(1+2*s))).aestronglyMeasurable) hbound
    have hI : (∫ y in Ioo (0:ℝ) 1, (u 0-u y)/|0-y|^(1+2*s)) =
        (∫ y in Ioo (0:ℝ) 1, r y/y^(1+2*s)) + a*(∫ y in Ioo (0:ℝ) 1, y^(1-2*s)) := by
      rw [← integral_const_mul, ← integral_add hi ha]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      simp only [zero_sub, abs_neg, abs_of_pos hy.1]
      rw [show (1-2*s) = 2-(1+2*s) by ring, Real.rpow_sub hy.1, Real.rpow_two]
      dsimp [r]
      ring
    have hn := norm_integral_le_of_norm_le hg hbound
    rw [integral_add' (hp.const_mul ε) (integrable_const C), integral_const_mul, powerMass s hs1] at hn
    simp [integral_const, Measure.restrict_apply, measurableSet_Ioo, Real.volume_Ioo] at hn
    rw [Real.dist_eq, hI, powerMass s hs1]
    have he : (1-s)*(a*(1/(2*(1-s)))) = -(deriv (deriv u) 0)/4 := by
      dsimp [a]
      field_simp [show 1-s ≠ 0 by linarith]
      <;> ring
    rw [mul_add, he, add_sub_cancel_right, abs_mul, abs_of_pos (by linarith : 0 < 1-s)]
    rw [← mul_inv_rev, ← one_div] at hn
    have hmul := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ 1-s)
    have he' : (1-s)*(ε*(1/(2*(1-s)))+C) = ε/2+(1-s)*C := by
      field_simp [show 1-s ≠ 0 by linarith]
      <;> ring
    rw [he'] at hmul
    linarith
