import OMAStatements.S_mo_260689
import Mathlib

open OMA.S_mo_260689

theorem OMA.solution : type_of% @OMA.S_mo_260689.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Wolpert Beltrami path coefficient β(t) = (t - 1) / (t + 1)
    refine ⟨by unfold wolpertPath; norm_num, ?_, ?_, ?_, ?_⟩
    · intro t ht
      unfold wolpertPath
      exact ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · intro t₁ ht₁ t₂ ht₂ hlt
      unfold wolpertPath
      have hd1 : 0 < t₁ + 1 := by linarith [Set.mem_Ici.mp ht₁]
      have hd2 : 0 < t₂ + 1 := by linarith [Set.mem_Ici.mp ht₂]
      rw [div_lt_div_iff₀ hd1 hd2]; linarith
    · intro t ht
      unfold wolpertPath
      have hd : t + 1 ≠ 0 := by linarith
      have h := ((hasDerivAt_id' t).sub_const 1).fun_div ((hasDerivAt_id' t).add_const 1) hd
      have hv : (1 * (t + 1) - (t - 1) * 1) / (t + 1) ^ 2 = 2 / (t + 1) ^ 2 := by ring
      rwa [hv] at h
    · have heq : wolpertPath =ᶠ[Filter.atTop] fun t : ℝ => 1 - 2 / (t + 1) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
        unfold wolpertPath; field_simp [show t + 1 ≠ 0 by linarith]; ring
      refine Filter.Tendsto.congr' heq.symm ?_
      have htend : Filter.Tendsto (fun t : ℝ => 2 / (t + 1)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℝ => (t + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)
        simpa [div_eq_mul_inv] using h1.const_mul (2 : ℝ)
      simpa using htend.const_sub (1 : ℝ)
  · -- (2) Comparison of ∫ 1/(2t) vs ∫ t^{-3/2} on [1, R]
    intro R hR
    have hi1 : ∫ t in (1 : ℝ)..R, 1 / (2 * t) = Real.log R / 2 := by
      have hF : ∀ t ∈ Set.uIcc (1 : ℝ) R, HasDerivAt (fun x : ℝ => Real.log x / 2) (1 / (2 * t)) t :=
        fun t ht => by
          rw [Set.uIcc_of_le hR] at ht
          have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
          have h := (Real.hasDerivAt_log htpos.ne').div_const 2
          have hv : t⁻¹ / 2 = 1 / (2 * t) := by field_simp [htpos.ne']
          rwa [hv] at h
      have hc : ContinuousOn (fun t : ℝ => 1 / (2 * t)) (Set.uIcc (1 : ℝ) R) := by
        rw [Set.uIcc_of_le hR]
        exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun t ht => by linarith [ht.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
      simp
    have hi2 : ∫ t in (1 : ℝ)..R, t ^ (-(3 / 2 : ℝ)) = 2 * (1 - R ^ (-(1 / 2 : ℝ))) := by
      have hF : ∀ t ∈ Set.uIcc (1 : ℝ) R,
          HasDerivAt (fun x : ℝ => -2 * x ^ (-(1 / 2 : ℝ))) (t ^ (-(3 / 2 : ℝ))) t :=
        fun t ht => by
          rw [Set.uIcc_of_le hR] at ht
          have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
          have h := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl htpos.ne')).const_mul (-2)
          have hv : -2 * (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) = t ^ (-(3 / 2 : ℝ)) := by
            rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
          rwa [hv] at h
      have hc : ContinuousOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Set.uIcc (1 : ℝ) R) := by
        rw [Set.uIcc_of_le hR]
        exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
      rw [Real.one_rpow]; ring
    have hlt : 2 * (1 - R ^ (-(1 / 2 : ℝ))) < 2 := by
      have hp : 0 < R ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
      linarith
    exact ⟨hi1, hi2, by rw [hi2]; exact hlt⟩
  · -- (3) Collar metric integral ∫_a^b y^{-1} (log y)^{-2} dy
    intro a b ha hab
    have hF : ∀ y ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => -(Real.log x)⁻¹) ((y * (Real.log y) ^ 2)⁻¹) y :=
      fun y hy => by
        rw [Set.uIcc_of_le hab] at hy
        have hy1 : 1 < y := lt_of_lt_of_le ha hy.1
        have hpos : 0 < y := by linarith
        have hlpos : 0 < Real.log y := Real.log_pos hy1
        have h := ((Real.hasDerivAt_log hpos.ne').inv hlpos.ne').fun_neg
        have hv : -(-y⁻¹ / (Real.log y) ^ 2) = (y * (Real.log y) ^ 2)⁻¹ := by
          field_simp [hpos.ne', hlpos.ne']
        rwa [hv] at h
    have hc : ContinuousOn (fun y : ℝ => (y * (Real.log y) ^ 2)⁻¹) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact ContinuousOn.inv₀
        (continuousOn_id.mul ((Real.continuousOn_log.mono fun y hy => show y ≠ 0 by linarith [hy.1, ha]).pow 2))
        fun y hy => mul_ne_zero (by linarith [hy.1]) (pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le ha hy.1)).ne')
    have hi : ∫ y in a..b, (y * (Real.log y) ^ 2)⁻¹ = (Real.log a)⁻¹ - (Real.log b)⁻¹ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]; ring
    have hlt : (Real.log a)⁻¹ - (Real.log b)⁻¹ < (Real.log a)⁻¹ := by
      have hp : 0 < (Real.log b)⁻¹ := inv_pos.mpr (Real.log_pos (lt_of_lt_of_le ha hab))
      linarith
    exact ⟨hi, by rw [hi]; exact hlt⟩
  · -- (4) Discrete Weil-Petersson duality / Cauchy-Schwarz
    intro m w μ φ hw
    have hcs : ‖∑ i : Fin m, (w i : ℂ) * μ i * star (φ i)‖ ^ 2 ≤
        (∑ i : Fin m, w i * ‖μ i‖ ^ 2) * (∑ i : Fin m, w i * ‖φ i‖ ^ 2) := by
      have htri : ‖∑ i : Fin m, (w i : ℂ) * μ i * star (φ i)‖ ≤
          ∑ i : Fin m, w i * ‖μ i‖ * ‖φ i‖ := by
        calc ‖∑ i : Fin m, (w i : ℂ) * μ i * star (φ i)‖
            ≤ ∑ i : Fin m, ‖(w i : ℂ) * μ i * star (φ i)‖ := norm_sum_le _ _
          _ = ∑ i : Fin m, w i * ‖μ i‖ * ‖φ i‖ :=
              Finset.sum_congr rfl fun i _ => by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i).le, norm_star]
      have hreal_cs : (∑ i : Fin m, w i * ‖μ i‖ * ‖φ i‖) ^ 2 ≤
          (∑ i : Fin m, w i * ‖μ i‖ ^ 2) * (∑ i : Fin m, w i * ‖φ i‖ ^ 2) := by
        have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
            w i * w j * (‖μ i‖ * ‖φ j‖ - ‖μ j‖ * ‖φ i‖) ^ 2 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (hw i).le (hw j).le) (sq_nonneg _)
        have hexp : ∑ i : Fin m, ∑ j : Fin m,
            w i * w j * (‖μ i‖ * ‖φ j‖ - ‖μ j‖ * ‖φ i‖) ^ 2 =
            2 * ((∑ i : Fin m, w i * ‖μ i‖ ^ 2) * (∑ i : Fin m, w i * ‖φ i‖ ^ 2) -
              (∑ i : Fin m, w i * ‖μ i‖ * ‖φ i‖) ^ 2) := by
          have hsub : ∀ i j : Fin m, w i * w j * (‖μ i‖ * ‖φ j‖ - ‖μ j‖ * ‖φ i‖) ^ 2 =
              (w i * ‖μ i‖ ^ 2) * (w j * ‖φ j‖ ^ 2) -
              2 * ((w i * ‖μ i‖ * ‖φ i‖) * (w j * ‖μ j‖ * ‖φ j‖)) +
              (w i * ‖φ i‖ ^ 2) * (w j * ‖μ j‖ ^ 2) := fun i j => by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        linarith
      have hsq : ‖∑ i : Fin m, (w i : ℂ) * μ i * star (φ i)‖ ^ 2 ≤
          (∑ i : Fin m, w i * ‖μ i‖ * ‖φ i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact hsq.trans hreal_cs
    refine ⟨hcs, fun hne => ?_⟩
    have hφ_pos : 0 < ∑ i : Fin m, w i * ‖φ i‖ ^ 2 := by
      have hex : ∃ i : Fin m, φ i ≠ 0 := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀) (pow_pos (norm_pos_iff.mpr hi₀) 2)⟩
    have hμ_nn : 0 ≤ ∑ i : Fin m, w i * ‖μ i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hφ_pos)]
    have hrw : Real.sqrt (∑ i : Fin m, w i * ‖μ i‖ ^ 2) * Real.sqrt (∑ i : Fin m, w i * ‖φ i‖ ^ 2) =
        Real.sqrt ((∑ i : Fin m, w i * ‖μ i‖ ^ 2) * (∑ i : Fin m, w i * ‖φ i‖ ^ 2)) :=
      (Real.sqrt_mul hμ_nn _).symm
    rw [hrw]
    calc ‖∑ i : Fin m, (w i : ℂ) * μ i * star (φ i)‖
        = Real.sqrt (‖∑ i : Fin m, (w i : ℂ) * μ i * star (φ i)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((∑ i : Fin m, w i * ‖μ i‖ ^ 2) * (∑ i : Fin m, w i * ‖φ i‖ ^ 2)) :=
          Real.sqrt_le_sqrt hcs
