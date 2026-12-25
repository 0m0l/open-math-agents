import OMAStatements.S_mo_345674
import Mathlib

open OMA.S_mo_345674

theorem OMA.solution : type_of% @OMA.S_mo_345674.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Hyperbolic radial Laplacian on y^s
    intro n s y hy
    have hd1 : ∀ r : ℝ, 0 < r → HasDerivAt (fun x : ℝ => x ^ s) (s * r ^ (s - 1)) r := fun r hr =>
      Real.hasDerivAt_rpow_const (p := s) (Or.inl hr.ne')
    have hev : deriv (fun x : ℝ => x ^ s) =ᶠ[nhds y] fun r : ℝ => s * r ^ (s - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with r hr
      exact (hd1 r hr).deriv
    have hd2 : HasDerivAt (deriv (fun x : ℝ => x ^ s)) (s * ((s - 1) * y ^ (s - 1 - 1))) y := by
      have h := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hy.ne')).const_mul s
      exact h.congr_of_eventuallyEq hev
    unfold hypLap
    rw [hd2.deriv, (hd1 y hy).deriv]
    have hp1 : y * y ^ (s - 1) = y ^ s := by
      calc y * y ^ (s - 1) = y ^ (1 : ℝ) * y ^ (s - 1) := by rw [Real.rpow_one]
        _ = y ^ (1 + (s - 1)) := (Real.rpow_add hy 1 (s - 1)).symm
        _ = y ^ s := by ring_nf
    have hp2 : y ^ 2 * y ^ (s - 1 - 1) = y ^ s := by
      calc y ^ 2 * y ^ (s - 1 - 1) = y ^ (2 : ℝ) * y ^ (s - 1 - 1) := by
            rw [← Real.rpow_natCast y 2]; norm_num
        _ = y ^ (2 + (s - 1 - 1)) := (Real.rpow_add hy 2 (s - 1 - 1)).symm
        _ = y ^ s := by ring_nf
    linear_combination -s * (s - 1) * hp2 + ((n : ℝ) - 2) * s * hp1
  · -- (2) Critical-line complex eigenvalue equals ((n-1)/2)^2 + t^2
    intro n t
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re,
        Complex.add_im, Complex.sub_im]; ring
    · simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re,
        Complex.add_im, Complex.sub_im]; ring
    · simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re,
        Complex.add_im, Complex.sub_im]; nlinarith [sq_nonneg t]
  · -- (3) Surjectivity onto [((n-1)/2)^2, ∞)
    intro n μ hμ
    refine ⟨Real.sqrt (μ - (((n : ℝ) - 1) / 2) ^ 2), ?_⟩
    rw [Real.sq_sqrt (by linarith)]; ring
  · -- (4) Hardy-McKean integral lower bound via square completion + FTC
    intro n a b u ha hab hu hua hub
    set c : ℝ := ((n : ℝ) - 1) / 2 with hc_def
    have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
    have hdu_cont : Continuous (deriv u) := ((contDiff_succ_iff_deriv (n := 0)).mp hu).2.2.continuous
    let sqTerm : ℝ → ℝ := fun y => y ^ (2 - (n : ℝ)) * (deriv u y - (c / y) * u y) ^ 2
    have hsq_nn : 0 ≤ ∫ y in a..b, sqTerm y :=
      intervalIntegral.integral_nonneg hab fun y hy =>
        mul_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _) (sq_nonneg _)
    let F : ℝ → ℝ := fun y => c * y ^ (1 - (n : ℝ)) * (u y) ^ 2
    let cross : ℝ → ℝ := fun y => 2 * c * y ^ (1 - (n : ℝ)) * u y * deriv u y
    let lower : ℝ → ℝ := fun y => c ^ 2 * y ^ (-(n : ℝ)) * (u y) ^ 2
    have hF_deriv : ∀ y ∈ Set.uIcc a b,
        HasDerivAt F (cross y - 2 * lower y) y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      have hypos : 0 < y := lt_of_lt_of_le ha hy.1
      have h1 : HasDerivAt (fun r : ℝ => c * r ^ (1 - (n : ℝ)))
          (c * ((1 - (n : ℝ)) * y ^ (1 - (n : ℝ) - 1))) y :=
        (Real.hasDerivAt_rpow_const (p := 1 - (n : ℝ)) (Or.inl hypos.ne')).const_mul c
      have h2 : HasDerivAt (fun r : ℝ => (u r) ^ 2) (2 * u y * deriv u y) y := by
        have h := (hu_diff y).hasDerivAt.fun_pow 2
        have hval : (2 : ℕ) * u y ^ (2 - 1) * deriv u y = 2 * u y * deriv u y := by norm_num
        rwa [hval] at h
      have hm := h1.fun_mul h2
      have hval : c * ((1 - (n : ℝ)) * y ^ (1 - (n : ℝ) - 1)) * (u y) ^ 2 +
          c * y ^ (1 - (n : ℝ)) * (2 * u y * deriv u y) = cross y - 2 * lower y := by
        dsimp only [cross, lower]
        have hsub : 1 - (n : ℝ) - 1 = -(n : ℝ) := by ring
        rw [hsub, hc_def]; ring
      rwa [hval] at hm
    have hcont_pow : ∀ p : ℝ, ContinuousOn (fun y : ℝ => y ^ p) (Set.uIcc a b) := fun p => by
      rw [Set.uIcc_of_le hab]
      exact ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl (lt_of_lt_of_le ha hy.1).ne'
    have hcont_t1 : ContinuousOn (fun y : ℝ => y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2) (Set.uIcc a b) :=
      (hcont_pow _).mul (hdu_cont.pow 2).continuousOn
    have hcont_cross : ContinuousOn cross (Set.uIcc a b) :=
      ((continuousOn_const.mul (hcont_pow _)).mul hu.continuous.continuousOn).mul hdu_cont.continuousOn
    have hcont_lower : ContinuousOn lower (Set.uIcc a b) :=
      (continuousOn_const.mul (hcont_pow _)).mul (hu.continuous.pow 2).continuousOn
    have hftc : (∫ y in a..b, (cross y - 2 * lower y)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        ((hcont_cross.sub (continuousOn_const.mul hcont_lower)).intervalIntegrable)]
      dsimp only [F]; rw [hua, hub]; ring
    have hsplit_eq : ∀ y ∈ Set.uIcc a b,
        sqTerm y = y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2 - (cross y - 2 * lower y) - lower y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      have hypos : 0 < y := lt_of_lt_of_le ha hy.1
      have hp1 : y ^ (2 - (n : ℝ)) * y⁻¹ = y ^ (1 - (n : ℝ)) := by
        calc y ^ (2 - (n : ℝ)) * y⁻¹ = y ^ (2 - (n : ℝ)) * y ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
          _ = y ^ (2 - (n : ℝ) + -1) := (Real.rpow_add hypos _ _).symm
          _ = y ^ (1 - (n : ℝ)) := by ring_nf
      have hp2 : y ^ (2 - (n : ℝ)) * (y⁻¹ ^ 2) = y ^ (-(n : ℝ)) := by
        calc y ^ (2 - (n : ℝ)) * (y⁻¹ ^ 2) = y ^ (2 - (n : ℝ)) * y ^ (-2 : ℝ) := by
              rw [← Real.rpow_natCast y⁻¹ 2, Real.inv_rpow hypos.le, ← Real.rpow_neg hypos.le]; norm_num
          _ = y ^ (2 - (n : ℝ) + -2) := (Real.rpow_add hypos _ _).symm
          _ = y ^ (-(n : ℝ)) := by ring_nf
      dsimp only [sqTerm, cross, lower]
      have hexp : y ^ (2 - (n : ℝ)) * (deriv u y - c / y * u y) ^ 2 =
          y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2 -
          2 * c * (y ^ (2 - (n : ℝ)) * y⁻¹) * u y * deriv u y +
          c ^ 2 * (y ^ (2 - (n : ℝ)) * y⁻¹ ^ 2) * (u y) ^ 2 := by
        rw [div_eq_mul_inv]; ring
      rw [hexp, hp1, hp2]; ring
    have hint_eq : (∫ y in a..b, sqTerm y) =
        (∫ y in a..b, y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2) -
          c ^ 2 * (∫ y in a..b, y ^ (-(n : ℝ)) * (u y) ^ 2) := by
      have hi1 := hcont_t1.intervalIntegrable (μ := MeasureTheory.volume)
      have hi2 : IntervalIntegrable (fun y => cross y - 2 * lower y) MeasureTheory.volume a b :=
        (hcont_cross.sub (continuousOn_const.mul hcont_lower)).intervalIntegrable
      have hi3 := hcont_lower.intervalIntegrable (μ := MeasureTheory.volume)
      rw [intervalIntegral.integral_congr hsplit_eq]
      rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2, hftc, sub_zero]
      have hlo_eq : (∫ y in a..b, lower y) = c ^ 2 * ∫ y in a..b, y ^ (-(n : ℝ)) * (u y) ^ 2 := by
        dsimp only [lower]; simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul]
      rw [hlo_eq]
    linarith
  · -- (5) Positivity for n ≥ 2 and exact values for n = 2, 3
    intro n
    refine ⟨fun hn => ?_, by norm_num, by norm_num⟩
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 0 < ((n : ℝ) - 1) / 2 := by linarith
    positivity
