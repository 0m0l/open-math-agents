import OMAStatements.S_mo_345674

open OMA.S_mo_345674
open MeasureTheory

private theorem powerDeriv (p y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun r : ℝ => r ^ p) (p * y ^ (p - 1)) y :=
  Real.hasDerivAt_rpow_const (Or.inl hy.ne')

private theorem shiftPower (y p : ℝ) (hy : 0 < y) :
    y ^ (p + 1) = y ^ p * y := by
  rw [Real.rpow_add hy, Real.rpow_one]

theorem OMA.solution : type_of% @OMA.S_mo_345674.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n s y hy
    have h₁ := (powerDeriv s y hy).deriv
    have he : deriv (fun r : ℝ => r ^ s) =ᶠ[nhds y]
        (fun r => s * r ^ (s - 1)) := by
      filter_upwards [Ioi_mem_nhds hy] with r hr
      exact (powerDeriv s r hr).deriv
    have h₂ := ((powerDeriv (s - 1) y hy).const_mul s).deriv
    rw [hypLap, h₁, he.deriv_eq, h₂]
    have hs₁ : y ^ s = y ^ (s - 1) * y := by
      convert shiftPower y (s - 1) hy using 2 <;> ring
    have hs₂ : y ^ (s - 1) = y ^ (s - 1 - 1) * y := by
      convert shiftPower y (s - 1 - 1) hy using 2 <;> ring
    rw [hs₁, hs₂]
    ring
  · intro n t
    let c : ℝ := ((n : ℝ) - 1) / 2
    have hc : (n : ℝ) - 1 = 2 * c := by dsimp [c]; ring
    change
      (((c : ℂ) + Complex.I * (t : ℂ)) *
        ((((n : ℝ) - 1 : ℝ) : ℂ) - ((c : ℂ) + Complex.I * (t : ℂ)))).re =
          c ^ 2 + t ^ 2 ∧
      (((c : ℂ) + Complex.I * (t : ℂ)) *
        ((((n : ℝ) - 1 : ℝ) : ℂ) - ((c : ℂ) + Complex.I * (t : ℂ)))).im = 0 ∧
      c ^ 2 ≤ (((c : ℂ) + Complex.I * (t : ℂ)) *
        ((((n : ℝ) - 1 : ℝ) : ℂ) - ((c : ℂ) + Complex.I * (t : ℂ)))).re
    rw [hc]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    exact ⟨by ring, by ring, by nlinarith [sq_nonneg t]⟩
  · intro n μ hμ
    refine ⟨Real.sqrt (μ - (((n : ℝ) - 1) / 2) ^ 2), ?_⟩
    rw [Real.sq_sqrt (by linarith only [hμ] <;> nlinarith only [hμ])]
    ring
  · intro n a b u ha hab hu hua hub
    let c : ℝ := ((n : ℝ) - 1) / 2
    let p : ℝ := -(n : ℝ)
    let M := fun y : ℝ => y ^ p * (u y) ^ 2
    let E := fun y : ℝ => y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2
    let F := fun y : ℝ => c * y ^ (p + 1) * (u y) ^ 2
    let D := fun y : ℝ => 2 * c * y ^ (p + 1) * u y * deriv u y - 2 * c ^ 2 * M y
    have hpos : ∀ y ∈ Set.uIcc a b, 0 < y := by
      rw [Set.uIcc_of_le hab]
      exact fun y hy => ha.trans_le hy.1
    have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
    have huc : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
    have hp (s : ℝ) : ContinuousOn (fun y : ℝ => y ^ s) (Set.uIcc a b) :=
      fun y hy => (powerDeriv s y (hpos y hy)).continuousAt.continuousWithinAt
    have hM : IntervalIntegrable M volume a b :=
      ((hp p).mul (hu.continuous.continuousOn.pow 2)).intervalIntegrable
    have hE : IntervalIntegrable E volume a b :=
      ((hp _).mul (huc.continuousOn.pow 2)).intervalIntegrable
    have hD : IntervalIntegrable D volume a b := by
      apply ContinuousOn.intervalIntegrable
      exact (((continuousOn_const.mul (hp (p + 1))).mul
        hu.continuous.continuousOn).mul huc.continuousOn).sub
        (continuousOn_const.mul ((hp p).mul (hu.continuous.continuousOn.pow 2)))
    have hF : ∀ y ∈ Set.uIcc a b, HasDerivAt F (D y) y := by
      intro y hy
      have hh := ((powerDeriv (p + 1) y (hpos y hy)).const_mul c).mul
        ((hud y).hasDerivAt.pow 2)
      have hval : c * ((p + 1) * y ^ (p + 1 - 1)) * u y ^ 2 +
          c * y ^ (p + 1) * (2 * u y ^ 1 * deriv u y) = D y := by
        dsimp [D, M]
        rw [show p + 1 - 1 = p by ring]
        have hc : p + 1 = -2 * c := by dsimp [p, c]; ring
        linear_combination c * y ^ p * u y ^ 2 * hc
      rw [← hval]
      exact hh
    have hzero : (∫ y in a..b, D y) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hD]
      simp [F, hua, hub]
    have hpoint : ∀ y ∈ Set.uIcc a b, c ^ 2 * M y + D y ≤ E y := by
      intro y hy
      have hy' := hpos y hy
      have hpow : y ^ (2 - (n : ℝ)) = y ^ p * y * y := by
        rw [show 2 - (n : ℝ) = p + 1 + 1 by dsimp [p]; ring,
          shiftPower y (p + 1) hy', shiftPower y p hy']
      dsimp [M, D, E]
      rw [hpow, shiftPower y p hy']
      nlinarith only [mul_nonneg (Real.rpow_nonneg hy'.le p)
        (sq_nonneg (y * deriv u y - c * u y))]
    rw [Set.uIcc_of_le hab] at hpoint
    have hint := intervalIntegral.integral_mono_on hab
      ((hM.const_mul (c ^ 2)).add hD) hE hpoint
    rw [intervalIntegral.integral_add (hM.const_mul (c ^ 2)) hD,
      intervalIntegral.integral_const_mul, hzero, add_zero] at hint
    exact hint
  · intro n
    refine ⟨?_, by norm_num, by norm_num⟩
    intro hn
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc : 0 < ((n : ℝ) - 1) / 2 := by linarith
    exact pow_pos hc _
