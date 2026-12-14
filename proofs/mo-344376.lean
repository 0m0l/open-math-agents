import OMAStatements.S_mo_344376

namespace OMA.S_mo_344376_Proof

open Complex MeasureTheory Filter Topology Set
open scoped Real

-- ============================================================================
-- Section 1: Elementary bounds and integrability of 1 / cosh(π t)
-- ============================================================================

private lemma real_cosh_pi_pos (t : ℝ) : 0 < Real.cosh (π * t) :=
  Real.cosh_pos (π * t)

private lemma real_cosh_pi_ge_half_exp (t : ℝ) :
    Real.exp (π * |t|) / 2 ≤ Real.cosh (π * t) := by
  rw [Real.cosh_eq]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    linarith [Real.exp_pos (-(π * t))]
  · rw [abs_of_nonpos ht, mul_neg]
    linarith [Real.exp_pos (π * t)]

private lemma integrable_inv_cosh_pi :
    Integrable (fun t : ℝ => (Real.cosh (π * t))⁻¹) volume := by
  have h1 : Integrable (fun t : ℝ => 2 * Real.exp (-(π * |t|))) volume := by
    have hpos : IntegrableOn (fun t : ℝ => 2 * Real.exp (-π * t)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -π < 0) 0).const_mul 2
    have hneg : IntegrableOn (fun t : ℝ => 2 * Real.exp (π * t)) (Iic 0) volume :=
      (integrableOn_exp_mul_Iic Real.pi_pos 0).const_mul 2
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine hneg.congr_fun (fun t ht => ?_) measurableSet_Iic
      simp only [mem_Iic] at ht
      rw [abs_of_nonpos ht]; ring_nf
    · refine hpos.congr_fun (fun t ht => ?_) measurableSet_Ioi
      simp only [mem_Ioi] at ht
      rw [abs_of_pos ht]; ring_nf
  refine h1.mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
      (fun t => ne_of_gt (real_cosh_pi_pos t))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (real_cosh_pi_pos t))]
    have hge := real_cosh_pi_ge_half_exp t
    have hpos : 0 < Real.exp (π * |t|) / 2 := by positivity
    calc (Real.cosh (π * t))⁻¹
        ≤ (Real.exp (π * |t|) / 2)⁻¹ := inv_anti₀ hpos hge
      _ = 2 * Real.exp (-(π * |t|)) := by rw [inv_div, Real.exp_neg]; ring

-- ============================================================================
-- Section 2: Fourier transform of sech(π t) via Cauchy rectangle integral
-- ============================================================================

private lemma complex_cosh_pi_ne_zero_of_im_mem {z : ℂ} (hz : z ≠ (1 / 2 : ℂ) * I)
    (hy0 : 0 ≤ z.im) (hy1 : z.im ≤ 1) : Complex.cosh (↑π * z) ≠ 0 := by
  intro h0
  rw [Complex.cosh, div_eq_zero_iff] at h0
  rcases h0 with hsum | h2
  · have hexp : Complex.exp (↑π * z) = -Complex.exp (-(↑π * z)) := eq_neg_of_add_eq_zero_left hsum
    have hnorm := congr_arg norm hexp
    rw [norm_neg, Complex.norm_exp, Complex.norm_exp] at hnorm
    have hre1 : (↑π * z).re = π * z.re := by simp
    have hre2 : (-(↑π * z)).re = -(π * z.re) := by simp
    rw [hre1, hre2] at hnorm
    have hre0 : z.re = 0 := by
      have := Real.exp_injective hnorm
      nlinarith [Real.pi_pos]
    have hz_eq : z = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hre0]
    rw [hz_eq] at hsum
    have hcos : Real.cos (π * z.im) = 0 := by
      have h1 : Complex.cosh (↑π * ((z.im : ℂ) * I)) = (Real.cos (π * z.im) : ℂ) := by
        rw [show (↑π : ℂ) * ((z.im : ℂ) * I) = ((π * z.im : ℝ) : ℂ) * I by push_cast; ring]
        rw [Complex.cosh_mul_I, Complex.ofReal_cos]
      have h2 : Complex.cosh (↑π * ((z.im : ℂ) * I)) = 0 := by
        rw [Complex.cosh, hsum, zero_div]
      exact Complex.ofReal_eq_zero.mp (h1.symm.trans h2)
    rw [Real.cos_eq_zero_iff] at hcos
    obtain ⟨k, hk⟩ := hcos
    have hk0 : k = 0 := by
      have hpi : 0 < π := Real.pi_pos
      have h1 : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * π / 2 := by linarith [mul_nonneg (le_of_lt hpi) hy0]
      have h2 : (2 * (k : ℝ) + 1) * π / 2 ≤ π := by nlinarith
      have h3 : -1 < (k : ℝ) := by nlinarith
      have h4 : (k : ℝ) < 1 := by nlinarith
      have h3i : (-1 : ℤ) < k := by exact_mod_cast h3
      have h4i : k < (1 : ℤ) := by exact_mod_cast h4
      omega
    subst hk0
    have hy_half : z.im = 1 / 2 := by
      push_cast at hk
      nlinarith [Real.pi_pos]
    apply hz
    rw [hz_eq, hy_half]
    push_cast; ring
  · norm_num at h2

private lemma complex_cosh_pi_add_half_I (w : ℂ) :
    Complex.cosh (↑π * (w + (1 / 2 : ℂ) * I)) = Complex.sinh (↑π * w) * I := by
  have h1 : (↑π : ℂ) * (w + (1 / 2 : ℂ) * I) = ↑π * w + ((π / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma complex_cosh_pi_add_I (z : ℂ) :
    Complex.cosh (↑π * (z + I)) = -Complex.cosh (↑π * z) := by
  have h1 : (↑π : ℂ) * (z + I) = ↑π * z + (↑π : ℂ) * I := by ring
  rw [h1, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
  simp

private lemma tendsto_sinh_sub_id_div_sq :
    Tendsto (fun u : ℂ => (Complex.sinh u - u) / u ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun u hu hdist => ?_⟩
  simp only [mem_compl_iff, mem_singleton_iff] at hu
  simp only [dist_zero_right] at hdist ⊢
  have hu1 : ‖u‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  have hu_eps : ‖u‖ < ε := lt_of_lt_of_le hdist (min_le_right _ _)
  have hb1 := Complex.exp_bound (x := u) hu1 (n := 3) (by omega)
  have hb2 := Complex.exp_bound (x := -u) (by rwa [norm_neg]) (n := 3) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at hb1 hb2
  have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac3] at hb1 hb2
  have hdiff : Complex.sinh u - u =
      ((Complex.exp u - (1 + u + u ^ 2 / 2)) - (Complex.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2))) / 2 := by
    rw [Complex.sinh]; ring
  rw [hdiff, norm_div, norm_div, norm_pow]
  have hnum : ‖(Complex.exp u - (1 + u + u ^ 2 / 2)) - (Complex.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2))‖ ≤
      ‖u‖ ^ 3 * (4 / 9) := by
    rw [neg_sq]
    have htri := norm_sub_le (Complex.exp u - (1 + u + u ^ 2 / 2)) (Complex.exp (-u) - (1 + (-u) + u ^ 2 / 2))
    rw [norm_neg] at hb2
    norm_num at hb1 hb2
    linarith
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h2 : (‖(2 : ℂ)‖ : ℝ) = 2 := by norm_num
  rw [h2]
  have hle : ‖(Complex.exp u - (1 + u + u ^ 2 / 2)) - (Complex.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2))‖ / 2 / ‖u‖ ^ 2 ≤
      ‖u‖ ^ 3 * (4 / 9) / 2 / ‖u‖ ^ 2 := by
    gcongr
  have hsimp : ‖u‖ ^ 3 * (4 / 9) / 2 / ‖u‖ ^ 2 = (2 / 9) * ‖u‖ := by
    field_simp [ne_of_gt hu_pos]
    ring
  linarith

private lemma norm_cosh_pi_ge_sinh (x y : ℝ) :
    Real.sinh (π * |x|) ≤ ‖Complex.cosh (↑π * ((x : ℂ) + (y : ℂ) * I))‖ := by
  rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Real.sinh_eq]
  have h1 : ‖Complex.exp (↑π * ((x : ℂ) + (y : ℂ) * I))‖ = Real.exp (π * x) := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-(↑π * ((x : ℂ) + (y : ℂ) * I)))‖ = Real.exp (-(π * x)) := by
    rw [Complex.norm_exp]; simp
  have htri : |Real.exp (π * x) - Real.exp (-(π * x))| ≤
      ‖Complex.exp (↑π * ((x : ℂ) + (y : ℂ) * I)) + Complex.exp (-(↑π * ((x : ℂ) + (y : ℂ) * I)))‖ := by
    have := abs_norm_sub_norm_le (Complex.exp (↑π * ((x : ℂ) + (y : ℂ) * I)))
      (-Complex.exp (-(↑π * ((x : ℂ) + (y : ℂ) * I))))
    rw [sub_neg_eq_add, norm_neg, h1, h2] at this
    exact this
  have habs : Real.exp (π * |x|) - Real.exp (-(π * |x|)) = |Real.exp (π * x) - Real.exp (-(π * x))| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg]
      have : -(π * x) ≤ π * x := by nlinarith [Real.pi_pos]
      linarith [Real.exp_le_exp.mpr this]
    · rw [abs_of_nonpos hx, mul_neg, neg_neg, abs_of_nonpos]
      · ring
      · have : π * x ≤ -(π * x) := by nlinarith [Real.pi_pos]
        linarith [Real.exp_le_exp.mpr this]
  linarith

private lemma integral_fourier_sech (α : ℝ) :
    (∫ t : ℝ, Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t)) =
      ((2 / (Real.exp (α / 2) + Real.exp (-(α / 2))) : ℝ) : ℂ) := by
  let z₀ : ℂ := (1 / 2 : ℂ) * I
  let c : ℂ := Complex.exp (-(↑α / 2)) / (↑π * I)
  let f : ℂ → ℂ := fun z =>
    if z = z₀ then (↑α * Complex.exp (-(↑α / 2))) / ↑π
    else Complex.exp (I * ↑α * z) / Complex.cosh (↑π * z) - c / (z - z₀)
  -- Step 1: f is continuous at z₀
  have hcont_z₀ : ContinuousAt f z₀ := by
    rw [← continuousWithinAt_compl_self]
    have hlim : Tendsto (fun z : ℂ => Complex.exp (I * ↑α * z) / Complex.cosh (↑π * z) - c / (z - z₀))
        (𝓝[≠] z₀) (𝓝 ((↑α * Complex.exp (-(↑α / 2))) / ↑π)) := by
      have hderiv_num : Tendsto (fun z : ℂ => (Complex.exp (I * ↑α * z) - Complex.exp (-(↑α / 2))) / (z - z₀))
          (𝓝[≠] z₀) (𝓝 (I * ↑α * Complex.exp (-(↑α / 2)))) := by
        have hd : HasDerivAt (fun z : ℂ => Complex.exp (I * ↑α * z)) (I * ↑α * Complex.exp (I * ↑α * z₀)) z₀ := by
          have h1 : HasDerivAt (fun z : ℂ => I * ↑α * z) (I * ↑α) z₀ := by
            simpa using (hasDerivAt_id z₀).const_mul (I * ↑α)
          simpa [mul_comm] using h1.cexp
        have hval : I * ↑α * z₀ = -(↑α / 2) := by
          dsimp only [z₀]; ring_nf; rw [I_sq]; ring
        rw [hval] at hd
        refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z _
        simp [slope_def_field, hval]
      have hsinh_div : Tendsto (fun z : ℂ => Complex.sinh (↑π * (z - z₀)) / (z - z₀))
          (𝓝[≠] z₀) (𝓝 ↑π) := by
        have hd : HasDerivAt (fun z : ℂ => Complex.sinh (↑π * (z - z₀))) ↑π z₀ := by
          have h1 : HasDerivAt (fun z : ℂ => ↑π * (z - z₀)) ↑π z₀ := by
            simpa using ((hasDerivAt_id z₀).sub_const z₀).const_mul (↑π : ℂ)
          simpa using h1.csinh
        refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z _
        simp [slope_def_field]
      have hsinh_rem : Tendsto (fun z : ℂ => (Complex.sinh (↑π * (z - z₀)) - ↑π * (z - z₀)) / (z - z₀) ^ 2)
          (𝓝[≠] z₀) (𝓝 0) := by
        have hmap : Tendsto (fun z : ℂ => ↑π * (z - z₀)) (𝓝[≠] z₀) (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hcont : ContinuousAt (fun z : ℂ => ↑π * (z - z₀)) z₀ :=
              (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
            simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
            exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (sub_ne_zero.mpr hz)
        have hcomp := tendsto_sinh_sub_id_div_sq.comp hmap
        have hmul := hcomp.const_mul ((↑π : ℂ) ^ 2)
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [mem_compl_iff, mem_singleton_iff] at hz
        have hpi : (↑π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
        dsimp only [Function.comp_def]
        field_simp [hpi, hsub]
      have hcomb : Tendsto (fun z : ℂ =>
          ((Complex.exp (I * ↑α * z) - Complex.exp (-(↑α / 2))) / (z - z₀) -
            (Complex.exp (-(↑α / 2)) / ↑π) * ((Complex.sinh (↑π * (z - z₀)) - ↑π * (z - z₀)) / (z - z₀) ^ 2)) /
          (I * (Complex.sinh (↑π * (z - z₀)) / (z - z₀))))
          (𝓝[≠] z₀) (𝓝 ((I * ↑α * Complex.exp (-(↑α / 2)) - (Complex.exp (-(↑α / 2)) / ↑π) * 0) / (I * ↑π))) := by
        refine ((hderiv_num.sub (hsinh_rem.const_mul _)).div (hsinh_div.const_mul I) ?_)
        exact mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hlim_val : (I * ↑α * Complex.exp (-(↑α / 2)) - (Complex.exp (-(↑α / 2)) / ↑π) * 0) / (I * ↑π) =
          (↑α * Complex.exp (-(↑α / 2))) / ↑π := by
        have hpi : (↑π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [I_ne_zero, hpi]; ring
      rw [hlim_val] at hcomb
      refine hcomb.congr' ?_
      have hnear : ∀ᶠ z in 𝓝[≠] z₀, Complex.sinh (↑π * (z - z₀)) ≠ 0 := by
        have hopen : IsOpen {z : ℂ | 0 < z.im ∧ z.im < 1} :=
          (isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)
        have hmem : z₀ ∈ {z : ℂ | 0 < z.im ∧ z.im < 1} := by simp [z₀]; norm_num
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with z hz_strip hz_ne
        simp only [mem_compl_iff, mem_singleton_iff] at hz_ne
        have hcosh := complex_cosh_pi_ne_zero_of_im_mem hz_ne (le_of_lt hz_strip.1) (le_of_lt hz_strip.2)
        have heq : Complex.cosh (↑π * z) = Complex.sinh (↑π * (z - z₀)) * I := by
          have := complex_cosh_pi_add_half_I (z - z₀)
          rwa [sub_add_cancel] at this
        rw [heq] at hcosh
        exact left_ne_zero_of_mul hcosh
      filter_upwards [hnear, self_mem_nhdsWithin] with z hsinh_ne hz_ne
      simp only [mem_compl_iff, mem_singleton_iff] at hz_ne
      have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz_ne
      have hpi : (↑π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hcosh : Complex.cosh (↑π * z) = Complex.sinh (↑π * (z - z₀)) * I := by
        have := complex_cosh_pi_add_half_I (z - z₀)
        rwa [sub_add_cancel] at this
      rw [hcosh]
      dsimp only [c]
      set S : ℂ := Complex.sinh (↑π * (z - z₀))
      field_simp [hsinh_ne, hsub, hpi, I_ne_zero]
      ring
    have hf_z₀ : f z₀ = (↑α * Complex.exp (-(↑α / 2))) / ↑π := if_pos rfl
    rw [ContinuousWithinAt, hf_z₀]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [mem_compl_iff, mem_singleton_iff] at hz
    exact (if_neg hz).symm
  -- Step 2: For any R ≥ 1, apply Cauchy rectangle theorem on [-R, R] × [0, 1]
  have hrect : ∀ R : ℝ, 1 ≤ R →
      (∫ t : ℝ in (-R)..R, f (↑t + (0 : ℝ) * I)) - (∫ t : ℝ in (-R)..R, f (↑t + (1 : ℝ) * I)) +
        I • (∫ y : ℝ in (0 : ℝ)..1, f (↑R + ↑y * I)) -
        I • (∫ y : ℝ in (0 : ℝ)..1, f (↑(-R) + ↑y * I)) = 0 := by
    intro R hR
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      f (-R : ℂ) ((R : ℂ) + I) {z₀} (Set.countable_singleton z₀) ?_ ?_
    · simpa using h
    · intro z hz
      by_cases hzz : z = z₀
      · subst hzz; exact hcont_z₀.continuousWithinAt
      · have hy0 : 0 ≤ z.im := by
          have := hz.2
          simp only [mem_preimage, Complex.neg_im, Complex.ofReal_im, Complex.add_im, Complex.I_im,
            neg_zero, zero_add, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at this
          exact this.1
        have hy1 : z.im ≤ 1 := by
          have := hz.2
          simp only [mem_preimage, Complex.neg_im, Complex.ofReal_im, Complex.add_im, Complex.I_im,
            neg_zero, zero_add, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at this
          exact this.2
        have hcosh_ne : Complex.cosh (↑π * z) ≠ 0 := complex_cosh_pi_ne_zero_of_im_mem hzz hy0 hy1
        have hg_cont : ContinuousAt (fun w : ℂ => Complex.exp (I * ↑α * w) / Complex.cosh (↑π * w) - c / (w - z₀)) z := by
          refine ContinuousAt.sub ?_ ?_
          · exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.div
              (Complex.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt hcosh_ne
          · exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hzz)
        have hev : f =ᶠ[𝓝 z] (fun w : ℂ => Complex.exp (I * ↑α * w) / Complex.cosh (↑π * w) - c / (w - z₀)) := by
          filter_upwards [isOpen_ne.mem_nhds hzz] with w hw
          exact if_neg hw
        exact (hg_cont.congr hev.symm).continuousWithinAt
    · intro z hz
      have hzz : z ≠ z₀ := hz.2
      have hy0 : 0 ≤ z.im := by
        have := hz.1.2
        simp only [mem_preimage, Complex.neg_im, Complex.ofReal_im, Complex.add_im, Complex.I_im,
          neg_zero, zero_add, min_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at this
        exact le_of_lt this.1
      have hy1 : z.im ≤ 1 := by
        have := hz.1.2
        simp only [mem_preimage, Complex.neg_im, Complex.ofReal_im, Complex.add_im, Complex.I_im,
          neg_zero, zero_add, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at this
        exact le_of_lt this.2
      have hcosh_ne : Complex.cosh (↑π * z) ≠ 0 := complex_cosh_pi_ne_zero_of_im_mem hzz hy0 hy1
      have hg_diff : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (I * ↑α * w) / Complex.cosh (↑π * w) - c / (w - z₀)) z := by
        refine DifferentiableAt.sub ?_ ?_
        · exact ((differentiableAt_id.const_mul (I * ↑α)).cexp).div
            ((differentiableAt_id.const_mul (↑π : ℂ)).ccosh) hcosh_ne
        · exact (differentiableAt_const c).div (differentiableAt_id.sub_const z₀) (sub_ne_zero.mpr hzz)
      have hev : f =ᶠ[𝓝 z] (fun w : ℂ => Complex.exp (I * ↑α * w) / Complex.cosh (↑π * w) - c / (w - z₀)) := by
        filter_upwards [isOpen_ne.mem_nhds hzz] with w hw
        exact if_neg hw
      exact hg_diff.congr_of_eventuallyEq hev
  -- Step 3: Simplify horizontal integrals and bound vertical integrals, then let R → ∞
  have hbot_top : ∀ R : ℝ,
      (∫ t : ℝ in (-R)..R, f (↑t + (0 : ℝ) * I)) - (∫ t : ℝ in (-R)..R, f (↑t + (1 : ℝ) * I)) =
      (1 + Complex.exp (-↑α)) * (∫ t : ℝ in (-R)..R, Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t)) -
        c * I * (4 * (Real.arctan (2 * R) : ℂ)) := by
    intro R
    have hbot : (∫ t : ℝ in (-R)..R, f (↑t + (0 : ℝ) * I)) =
        ∫ t : ℝ in (-R)..R, (Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t) - c / (↑t - z₀)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hne : (↑t : ℂ) ≠ z₀ := by
        intro h; have := congr_arg Complex.im h; simp [z₀] at this
      simp only [Complex.ofReal_zero, zero_mul, add_zero, f, if_neg hne]
    have htop : (∫ t : ℝ in (-R)..R, f (↑t + (1 : ℝ) * I)) =
        ∫ t : ℝ in (-R)..R, (-Complex.exp (-↑α) * (Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t)) - c / (↑t + z₀)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hne : (↑t : ℂ) + I ≠ z₀ := by
        intro h; have := congr_arg Complex.im h; simp [z₀] at this
      simp only [Complex.ofReal_one, one_mul, f, if_neg hne]
      rw [complex_cosh_pi_add_I]
      have hexp : Complex.exp (I * ↑α * (↑t + I)) = Complex.exp (-↑α) * Complex.exp (I * ↑α * ↑t) := by
        rw [← Complex.exp_add]; congr 1; ring_nf; rw [I_sq]; ring
      have hsub : (↑t : ℂ) + I - z₀ = ↑t + z₀ := by dsimp only [z₀]; ring
      rw [hexp, hsub]; ring
    rw [hbot, htop]
    have hint1 : IntervalIntegrable (fun t : ℝ => Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t)) volume (-R) R := by
      refine Continuous.intervalIntegrable ?_ (-R) R
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div
        (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal))
        (fun t => by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
          exact Complex.ofReal_ne_zero.mpr (ne_of_gt (real_cosh_pi_pos t)))
    have hint2 : IntervalIntegrable (fun t : ℝ => c / ((t : ℂ) - z₀)) volume (-R) R := by
      refine Continuous.intervalIntegrable ?_ (-R) R
      exact continuous_const.div (Complex.continuous_ofReal.sub continuous_const)
        (fun t => by intro h; have := congr_arg Complex.im (sub_eq_zero.mp h); simp [z₀] at this)
    have hint3 : IntervalIntegrable (fun t : ℝ => c / ((t : ℂ) + z₀)) volume (-R) R := by
      refine Continuous.intervalIntegrable ?_ (-R) R
      exact continuous_const.div (Complex.continuous_ofReal.add continuous_const)
        (fun t => by intro h; have := congr_arg Complex.im h; simp [z₀] at this)
    rw [← intervalIntegral.integral_sub (hint1.sub hint2) ((hint1.const_mul (-Complex.exp (-↑α))).sub hint3)]
    have hsplit : (∫ t : ℝ in (-R)..R,
        (Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t) - c / (↑t - z₀)) -
        (-Complex.exp (-↑α) * (Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t)) - c / (↑t + z₀))) =
      (∫ t : ℝ in (-R)..R, (1 + Complex.exp (-↑α)) * (Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t))) -
      (∫ t : ℝ in (-R)..R, c * I * (((t ^ 2 + (1 / 4 : ℝ))⁻¹ : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_sub (hint1.const_mul _)]
      · refine intervalIntegral.integral_congr fun t _ => ?_
        have h1 : (t : ℂ) - z₀ ≠ 0 := by intro h; have := congr_arg Complex.im (sub_eq_zero.mp h); simp [z₀] at this
        have h2 : (t : ℂ) + z₀ ≠ 0 := by intro h; have := congr_arg Complex.im h; simp [z₀] at this
        have h3 : (t : ℂ) ^ 2 + (1 / 4 : ℂ) ≠ 0 := by
          have : (t : ℂ) ^ 2 + (1 / 4 : ℂ) = ((t ^ 2 + 1 / 4 : ℝ) : ℂ) := by push_cast; ring
          rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
        have hprod : ((t : ℂ) - z₀) * ((t : ℂ) + z₀) = (t : ℂ) ^ 2 + (1 / 4 : ℂ) := by
          dsimp only [z₀]; ring_nf; rw [I_sq]; ring
        have hdiff : c / ((t : ℂ) - z₀) - c / ((t : ℂ) + z₀) = c * I * (((t ^ 2 + (1 / 4 : ℝ))⁻¹ : ℝ) : ℂ) := by
          rw [div_sub_div _ _ h1 h2, hprod, Complex.ofReal_inv, ← div_eq_mul_inv]
          push_cast
          congr 1
          dsimp only [z₀]; ring
        linear_combination -hdiff
      · refine Continuous.intervalIntegrable ?_ (-R) R
        exact continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_pow 2 |>.add continuous_const).inv₀ (fun t => by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg t])))
    rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
    congr 2
    have harctan : (∫ t : ℝ in (-R)..R, (t ^ 2 + (1 / 4 : ℝ))⁻¹) = 4 * Real.arctan (2 * R) := by
      have hderiv : ∀ t ∈ uIcc (-R) R, HasDerivAt (fun x : ℝ => 2 * Real.arctan (2 * x)) ((t ^ 2 + (1 / 4 : ℝ))⁻¹) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
        have h2 := (Real.hasDerivAt_arctan (2 * t)).comp t h1 |>.const_mul 2
        refine h2.congr_deriv ?_
        have hne : (1 : ℝ) + (2 * t) ^ 2 ≠ 0 := by nlinarith [sq_nonneg t]
        have hne2 : t ^ 2 + 1 / 4 ≠ 0 := by nlinarith [sq_nonneg t]
        rw [← one_div]
        field_simp [hne, hne2]; ring
      have hint : IntervalIntegrable (fun t : ℝ => (t ^ 2 + (1 / 4 : ℝ))⁻¹) volume (-R) R :=
        Continuous.intervalIntegrable ((continuous_pow 2 |>.add continuous_const).inv₀ (fun t => by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg t])) _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      rw [show 2 * (-R) = -(2 * R) by ring, Real.arctan_neg]
      ring
    rw [harctan]
    push_cast; ring
  -- Step 4: Vertical sides tend to 0 as R → ∞
  have hvert_tendsto : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ y : ℝ in (0 : ℝ)..1, f (↑(sgn * R) + ↑y * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun R : ℝ => Real.exp |α| / Real.sinh (π * R) + ‖c‖ / R) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hbound : ∀ y ∈ uIcc (0 : ℝ) 1, ‖f (↑(sgn * R) + ↑y * I)‖ ≤ Real.exp |α| / Real.sinh (π * R) + ‖c‖ / R := by
        intro y hy
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        have hne : (↑(sgn * R) : ℂ) + ↑y * I ≠ z₀ := by
          intro h
          have hre : sgn * R = 0 := by
            have := congr_arg Complex.re h
            simpa [z₀] using this
          have : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
          rw [hre, abs_zero] at this; linarith
        rw [show f (↑(sgn * R) + ↑y * I) =
          Complex.exp (I * ↑α * (↑(sgn * R) + ↑y * I)) / Complex.cosh (↑π * (↑(sgn * R) + ↑y * I)) -
          c / ((↑(sgn * R) + ↑y * I) - z₀) from if_neg hne]
        refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
        · rw [norm_div, Complex.norm_exp]
          have hre : (I * ↑α * (↑(sgn * R) + ↑y * I)).re = -(α * y) := by simp
          rw [hre]
          have hnum : Real.exp (-(α * y)) ≤ Real.exp |α| := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : -(α * y) ≤ |α * y| := neg_le_abs _
            rw [abs_mul, abs_of_nonneg hy.1] at h1
            nlinarith [abs_nonneg α, hy.2]
          have hden : Real.sinh (π * R) ≤ ‖Complex.cosh (↑π * (↑(sgn * R) + ↑y * I))‖ := by
            have := norm_cosh_pi_ge_sinh (sgn * R) y
            rwa [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)] at this
          have hsinh_pos : 0 < Real.sinh (π * R) := Real.sinh_pos_iff.mpr (by positivity)
          exact div_le_div₀ (Real.exp_nonneg _) hnum hsinh_pos hden
        · rw [norm_div]
          have hden : R ≤ ‖(↑(sgn * R) : ℂ) + ↑y * I - z₀‖ := by
            have hre := Complex.abs_re_le_norm ((↑(sgn * R) : ℂ) + ↑y * I - z₀)
            have hre_eq : ((↑(sgn * R) : ℂ) + ↑y * I - z₀).re = sgn * R := by simp [z₀]
            rw [hre_eq, abs_mul, hsgn, one_mul, abs_of_pos (by linarith)] at hre
            exact hre
          exact div_le_div_of_nonneg_left (norm_nonneg c) (by linarith) hden
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y : ℝ => f (↑(sgn * R) + ↑y * I))
        (a := 0) (b := 1) (C := Real.exp |α| / Real.sinh (π * R) + ‖c‖ / R) (fun y hy => hbound y (Set.uIoc_subset_uIcc hy))
      simpa using hle
    · have h1 : Tendsto (fun R : ℝ => Real.exp |α| / Real.sinh (π * R)) atTop (𝓝 0) := by
        have hsinh : Tendsto (fun R : ℝ => Real.sinh (π * R)) atTop atTop := by
          have hexp : Tendsto (fun R : ℝ => Real.exp (π * R)) atTop atTop :=
            Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
          have hneg : Tendsto (fun R : ℝ => Real.exp (-(π * R))) atTop (𝓝 0) :=
            Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)
          have hdiff : Tendsto (fun R : ℝ => (Real.exp (π * R) - Real.exp (-(π * R))) / 2) atTop atTop :=
            (hexp.atTop_add hneg.neg).atTop_div_const two_pos
          exact hdiff.congr (fun R => (Real.sinh_eq (π * R)).symm)
        exact tendsto_const_nhds.div_atTop hsinh
      have h2 : Tendsto (fun R : ℝ => ‖c‖ / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using h1.add h2
  -- Step 5: Combine limits as R → ∞
  have hint_full : Integrable (fun t : ℝ => Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t)) volume := by
    refine integrable_inv_cosh_pi.mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div
        (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal))
        (fun t => by
          dsimp only [Function.comp_def, Pi.mul_apply]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
          exact Complex.ofReal_ne_zero.mpr (ne_of_gt (real_cosh_pi_pos t)))).aestronglyMeasurable
    · rw [norm_div, Complex.norm_exp, show (I * ↑α * ↑t).re = 0 by simp, Real.exp_zero,
        ← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (real_cosh_pi_pos t), one_div]
  have hlim_int : Tendsto (fun R : ℝ => ∫ t : ℝ in (-R)..R, Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t))
      atTop (𝓝 (∫ t : ℝ, Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint_full tendsto_neg_atTop_atBot tendsto_id
  have hlim_arctan : Tendsto (fun R : ℝ => (Real.arctan (2 * R) : ℂ)) atTop (𝓝 ((π / 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
        (tendsto_id.const_mul_atTop two_pos))
  have hlim_lhs : Tendsto (fun R : ℝ =>
      (1 + Complex.exp (-↑α)) * (∫ t : ℝ in (-R)..R, Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t)) -
        c * I * (4 * (Real.arctan (2 * R) : ℂ)) +
      I • (∫ y : ℝ in (0 : ℝ)..1, f (↑R + ↑y * I)) -
      I • (∫ y : ℝ in (0 : ℝ)..1, f (↑(-R) + ↑y * I)))
      atTop
      (𝓝 ((1 + Complex.exp (-↑α)) * (∫ t : ℝ, Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t)) -
        c * I * (4 * ((π / 2 : ℝ) : ℂ)) + I • (0 : ℂ) - I • (0 : ℂ))) := by
    refine (((hlim_int.const_mul _).sub ((hlim_arctan.const_mul 4).const_mul (c * I))).add ?_).sub ?_
    · have := (hvert_tendsto 1 (by norm_num)).const_smul I
      simpa using this
    · have := (hvert_tendsto (-1) (by norm_num)).const_smul I
      simpa using this
  have hzero : Tendsto (fun R : ℝ =>
      (1 + Complex.exp (-↑α)) * (∫ t : ℝ in (-R)..R, Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t)) -
        c * I * (4 * (Real.arctan (2 * R) : ℂ)) +
      I • (∫ y : ℝ in (0 : ℝ)..1, f (↑R + ↑y * I)) -
      I • (∫ y : ℝ in (0 : ℝ)..1, f (↑(-R) + ↑y * I)))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hr := hrect R hR
    rw [hbot_top R] at hr
    exact hr.symm
  have heq0 := tendsto_nhds_unique hlim_lhs hzero
  simp only [smul_zero, add_zero, sub_zero] at heq0
  have hc_val : c * I * (4 * ((π / 2 : ℝ) : ℂ)) = 2 * Complex.exp (-(↑α / 2)) := by
    dsimp only [c]
    have hpi : (↑π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi, I_ne_zero]
    ring
  rw [hc_val, sub_eq_zero] at heq0
  have hden_ne : (1 : ℂ) + Complex.exp (-↑α) ≠ 0 := by
    have : (1 : ℂ) + Complex.exp (-↑α) = ((1 + Real.exp (-α) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by linarith [Real.exp_pos (-α)])
  have hsol : (∫ t : ℝ, Complex.exp (I * ↑α * ↑t) / Complex.cosh (↑π * ↑t)) =
      2 * Complex.exp (-(↑α / 2)) / (1 + Complex.exp (-↑α)) :=
    eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact heq0)
  rw [hsol]
  push_cast
  have hden2 : Complex.exp (↑α / 2) + Complex.exp (-(↑α / 2)) ≠ 0 := by
    have : Complex.exp (↑α / 2) + Complex.exp (-(↑α / 2)) =
        ((Real.exp (α / 2) + Real.exp (-(α / 2)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [div_eq_div_iff hden_ne hden2]
  have h1 : Complex.exp (-(↑α / 2)) * Complex.exp (↑α / 2) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : Complex.exp (-(↑α / 2)) * Complex.exp (-(↑α / 2)) = Complex.exp (-↑α) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc 2 * Complex.exp (-(↑α / 2)) * (Complex.exp (↑α / 2) + Complex.exp (-(↑α / 2)))
      = 2 * (Complex.exp (-(↑α / 2)) * Complex.exp (↑α / 2) +
          Complex.exp (-(↑α / 2)) * Complex.exp (-(↑α / 2))) := by ring
    _ = 2 * (1 + Complex.exp (-↑α)) := by rw [h1, h2]

-- ============================================================================
-- Section 3: Differentiate F(y) under the integral sign & identify F(y) = log(y/(y+1))
-- ============================================================================

private noncomputable def kernelF (y : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (((-1 / 2 : ℂ) + (t : ℂ) * I) * (Real.log y : ℂ)) /
    (2 * (Real.cosh (π * t) : ℂ) * ((-1 / 2 : ℂ) + (t : ℂ) * I))

private noncomputable def F (y : ℝ) : ℂ :=
  ∫ t : ℝ, kernelF y t

private lemma norm_neg_half_add_tI (t : ℝ) : (1 / 2 : ℝ) ≤ ‖(-1 / 2 : ℂ) + (t : ℂ) * I‖ := by
  have h := Complex.abs_re_le_norm ((-1 / 2 : ℂ) + (t : ℂ) * I)
  have hre : |((-1 / 2 : ℂ) + (t : ℂ) * I).re| = 1 / 2 := by simp; norm_num
  linarith

private lemma neg_half_add_tI_ne_zero (t : ℝ) : (-1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (norm_neg_half_add_tI t))

private lemma norm_kernelF_le {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖kernelF y t‖ ≤ y ^ (-1 / 2 : ℝ) * (Real.cosh (π * t))⁻¹ := by
  unfold kernelF
  rw [norm_div, Complex.norm_exp, norm_mul, norm_mul]
  have hre : (((-1 / 2 : ℂ) + (t : ℂ) * I) * (Real.log y : ℂ)).re = (-1 / 2 : ℝ) * Real.log y := by
    simp
  rw [hre, show Real.exp ((-1 / 2 : ℝ) * Real.log y) = y ^ (-1 / 2 : ℝ) by
    rw [Real.rpow_def_of_pos hy, mul_comm]]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hcosh : ‖(Real.cosh (π * t) : ℂ)‖ = Real.cosh (π * t) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (real_cosh_pi_pos t)]
  rw [h2, hcosh]
  have hden : Real.cosh (π * t) ≤ 2 * Real.cosh (π * t) * ‖(-1 / 2 : ℂ) + (t : ℂ) * I‖ := by
    have := norm_neg_half_add_tI t
    have hc := real_cosh_pi_pos t
    nlinarith
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hy) _) (real_cosh_pi_pos t) hden

private lemma integrable_kernelF {y : ℝ} (hy : 0 < y) : Integrable (kernelF y) volume := by
  refine (integrable_inv_cosh_pi.const_mul (y ^ (-1 / 2 : ℝ))).mono' ?_ (Eventually.of_forall (norm_kernelF_le hy))
  unfold kernelF
  refine ((Complex.continuous_exp.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)).div
    ((continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).mul
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
    (fun t => mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (real_cosh_pi_pos t))))
      (neg_half_add_tI_ne_zero t))).aestronglyMeasurable

private lemma hasDerivAt_F {y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt F (((y₀ * (y₀ + 1))⁻¹ : ℝ) : ℂ) y₀ := by
  let s : Set ℝ := Metric.ball y₀ (y₀ / 2)
  have hs : s ∈ 𝓝 y₀ := Metric.ball_mem_nhds y₀ (half_pos hy₀)
  let F' : ℝ → ℝ → ℂ := fun y t =>
    Complex.exp (((-1 / 2 : ℂ) + (t : ℂ) * I) * (Real.log y : ℂ)) /
      (2 * (Real.cosh (π * t) : ℂ) * (y : ℂ))
  let bound : ℝ → ℝ := fun t => ((y₀ / 2) ^ (-3 / 2 : ℝ) / 2) * (Real.cosh (π * t))⁻¹
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := kernelF) (F' := F') (x₀ := y₀) (s := s) (bound := bound) hs
    (Eventually.of_forall fun y => by
      by_cases hy : 0 < y
      · exact (integrable_kernelF hy).aestronglyMeasurable
      · unfold kernelF
        exact ((Complex.continuous_exp.comp
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)).div
          ((continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).mul
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
          (fun t => mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (real_cosh_pi_pos t))))
            (neg_half_add_tI_ne_zero t))).aestronglyMeasurable)
    (integrable_kernelF hy₀)
    (by
      dsimp only [F']
      exact ((Complex.continuous_exp.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)).div
        ((continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).mul
          continuous_const)
        (fun t => mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (real_cosh_pi_pos t))))
          (Complex.ofReal_ne_zero.mpr (ne_of_gt hy₀)))).aestronglyMeasurable)
    (Eventually.of_forall fun t y hy => by
      have hy_ge : y₀ / 2 < y := by
        have := Metric.mem_ball.mp hy
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).1]
      have hy_pos : 0 < y := by linarith
      dsimp only [F', bound]
      rw [norm_div, Complex.norm_exp, norm_mul, norm_mul,
        show ‖(2 : ℂ)‖ = 2 by norm_num,
        show ‖(Real.cosh (π * t) : ℂ)‖ = Real.cosh (π * t) by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (real_cosh_pi_pos t)],
        show ‖(y : ℂ)‖ = y by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos]]
      have hre : (((-1 / 2 : ℂ) + (t : ℂ) * I) * (Real.log y : ℂ)).re = (-1 / 2 : ℝ) * Real.log y := by
        simp
      rw [hre, show Real.exp ((-1 / 2 : ℝ) * Real.log y) = y ^ (-1 / 2 : ℝ) by
        rw [Real.rpow_def_of_pos hy_pos, mul_comm]]
      have hpow : y ^ (-1 / 2 : ℝ) / y = y ^ (-3 / 2 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one y, ← Real.rpow_add hy_pos]; norm_num
      have hle : y ^ (-3 / 2 : ℝ) ≤ (y₀ / 2) ^ (-3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hy₀) (le_of_lt hy_ge) (by norm_num)
      have hcalc : y ^ (-1 / 2 : ℝ) / (2 * Real.cosh (π * t) * y) =
          (y ^ (-3 / 2 : ℝ) / 2) * (Real.cosh (π * t))⁻¹ := by
        rw [← hpow]; field_simp [ne_of_gt (real_cosh_pi_pos t), ne_of_gt hy_pos]
      rw [hcalc]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (le_of_lt (real_cosh_pi_pos t))))
    (integrable_inv_cosh_pi.const_mul _)
    (Eventually.of_forall fun t y hy => by
      have hy_ge : y₀ / 2 < y := by
        have := Metric.mem_ball.mp hy
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).1]
      have hy_pos : 0 < y := by linarith
      unfold kernelF
      dsimp only [F']
      have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((y⁻¹ : ℝ) : ℂ) y :=
        (Real.hasDerivAt_log (ne_of_gt hy_pos)).ofReal_comp
      have hmul := hlog.const_mul ((-1 / 2 : ℂ) + (t : ℂ) * I)
      have hexp := hmul.cexp
      have hdiv := hexp.div_const (2 * (Real.cosh (π * t) : ℂ) * ((-1 / 2 : ℂ) + (t : ℂ) * I))
      refine hdiv.congr_deriv ?_
      have hne1 : (-1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := neg_half_add_tI_ne_zero t
      have hne2 : (Real.cosh (π * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (real_cosh_pi_pos t))
      have hne3 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy_pos)
      rw [Complex.ofReal_inv]
      field_simp [hne1, hne2, hne3]
      exact div_self (by intro h; apply hne1; linear_combination h / 2))
  have hval : (∫ t : ℝ, F' y₀ t) = (((y₀ * (y₀ + 1))⁻¹ : ℝ) : ℂ) := by
    have hfactor : ∀ t : ℝ, F' y₀ t =
        ((y₀ ^ (-1 / 2 : ℝ) / (2 * y₀) : ℝ) : ℂ) *
          (Complex.exp (I * ↑(Real.log y₀) * ↑t) / Complex.cosh (↑π * ↑t)) := by
      intro t
      dsimp only [F']
      have hexp : Complex.exp (((-1 / 2 : ℂ) + (t : ℂ) * I) * (Real.log y₀ : ℂ)) =
          ((y₀ ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (I * ↑(Real.log y₀) * ↑t) := by
        rw [Real.rpow_def_of_pos hy₀, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp, ← Complex.ofReal_mul, ← Complex.ofReal_cosh]
      push_cast
      ring
    simp_rw [hfactor]
    rw [integral_const_mul, integral_fourier_sech (Real.log y₀)]
    rw [← Complex.ofReal_mul]
    congr 1
    have h1 : Real.exp (Real.log y₀ / 2) = y₀ ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hy₀]; congr 1; ring
    have h2 : Real.exp (-(Real.log y₀ / 2)) = y₀ ^ (-1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hy₀]; congr 1; ring
    rw [h1, h2]
    have hprod1 : y₀ ^ (-1 / 2 : ℝ) * y₀ ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hy₀]; norm_num
    have hprod2 : y₀ ^ (-1 / 2 : ℝ) * y₀ ^ (-1 / 2 : ℝ) = y₀⁻¹ := by
      rw [← Real.rpow_add hy₀]; norm_num; exact Real.rpow_neg_one y₀
    have hpos1 : 0 < y₀ ^ (1 / 2 : ℝ) + y₀ ^ (-1 / 2 : ℝ) := by positivity
    have hy0_ne : y₀ ≠ 0 := ne_of_gt hy₀
    have hy1_ne : y₀ + 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hpos1, hy0_ne, hy1_ne]
    have hpow_mul : y₀ ^ (-(1 / 2 : ℝ)) * y₀ = y₀ ^ (1 / 2 : ℝ) := by
      conv_lhs => enter [2]; rw [← Real.rpow_one y₀]
      rw [← Real.rpow_add hy₀]; norm_num
    rw [mul_add, mul_one, hpow_mul]
  rw [hval] at hmain
  exact hmain.2

private lemma F_eq_log (y : ℝ) (hy : 0 < y) :
    F y = (Real.log (y / (y + 1)) : ℂ) := by
  let H : ℝ → ℂ := fun u => F u - (Real.log (u / (u + 1)) : ℂ)
  have hderiv0 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt H 0 u := by
    intro u hu
    simp only [mem_Ioi] at hu
    have hF := hasDerivAt_F hu
    have hG : HasDerivAt (fun x : ℝ => (Real.log (x / (x + 1)) : ℂ)) (((u * (u + 1))⁻¹ : ℝ) : ℂ) u := by
      have h1 : HasDerivAt (fun x : ℝ => x / (x + 1)) ((1 * (u + 1) - u * 1) / (u + 1) ^ 2) u :=
        (hasDerivAt_id u).div ((hasDerivAt_id u).add_const 1) (by linarith)
      have h2 := h1.log (ne_of_gt (div_pos hu (by linarith)))
      have h3 : ((1 * (u + 1) - u * 1) / (u + 1) ^ 2) / (u / (u + 1)) = (u * (u + 1))⁻¹ := by
        have hu1 : u ≠ 0 := ne_of_gt hu
        have hu2 : u + 1 ≠ 0 := by linarith
        field_simp [hu1, hu2]; ring
      exact (h2.congr_deriv h3).ofReal_comp
    have hH : HasDerivAt H ((((u * (u + 1))⁻¹ : ℝ) : ℂ) - (((u * (u + 1))⁻¹ : ℝ) : ℂ)) u := hF.sub hG
    rwa [sub_self] at hH
  have hconst : ∀ u ∈ Ioi (0 : ℝ), H u = H y := by
    intro u hu
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hderiv0 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv0 x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          ((isOpen_Ioi.uniqueDiffWithinAt hx))]
        simp)
      hu hy
  have hlim_H : Tendsto H atTop (𝓝 0) := by
    have hlim_F : Tendsto F atTop (𝓝 0) := by
      let C : ℝ := ∫ t : ℝ, (Real.cosh (π * t))⁻¹
      refine squeeze_zero_norm' (f := F) (a := fun u : ℝ => u ^ (-1 / 2 : ℝ) * C) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        have hle := norm_integral_le_integral_norm (μ := volume) (kernelF u)
        refine le_trans hle ?_
        have hle2 : (∫ t : ℝ, ‖kernelF u t‖) ≤ ∫ t : ℝ, u ^ (-1 / 2 : ℝ) * (Real.cosh (π * t))⁻¹ :=
          integral_mono (integrable_kernelF hu).norm (integrable_inv_cosh_pi.const_mul _) (norm_kernelF_le hu)
        rwa [integral_const_mul] at hle2
      · have h1 : Tendsto (fun u : ℝ => u ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
          have h0 := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
          exact h0.congr (fun u => by rw [neg_div])
        have h2 := h1.mul_const C
        rwa [zero_mul] at h2
    have hlim_G : Tendsto (fun u : ℝ => (Real.log (u / (u + 1)) : ℂ)) atTop (𝓝 0) := by
      have hratio : Tendsto (fun u : ℝ => u / (u + 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun u : ℝ => (1 + u⁻¹)⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
          (tendsto_const_nhds.add tendsto_inv_atTop_zero).inv₀ (by norm_num)
        simp only [add_zero, inv_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        have hu1 : u ≠ 0 := ne_of_gt hu
        have hu2 : u + 1 ≠ 0 := by linarith
        field_simp [hu1, hu2]
      have hlog : Tendsto (fun u : ℝ => Real.log (u / (u + 1))) atTop (𝓝 0) := by
        have := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
        rwa [Real.log_one] at this
      have := (Complex.continuous_ofReal.tendsto 0).comp hlog
      rwa [Complex.ofReal_zero] at this
    have hsub : Tendsto H atTop (𝓝 ((0 : ℂ) - 0)) := hlim_F.sub hlim_G
    rwa [sub_zero] at hsub
  have hlim_const : Tendsto H atTop (𝓝 (H y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact (hconst u hu).symm
  have hHy0 : H y = 0 := tendsto_nhds_unique hlim_const hlim_H
  exact sub_eq_zero.mp hHy0

-- ============================================================================
-- Section 4: Connect truncated x T to F ((x - 1) / 2)
-- ============================================================================

private lemma truncated_eq_integral_kernelF {x : ℝ} (hx : 1 < x) (T : ℝ) :
    OMA.S_mo_344376.truncated x T = ∫ t : ℝ in (-T)..T, kernelF ((x - 1) / 2) t := by
  unfold OMA.S_mo_344376.truncated OMA.S_mo_344376.integrand kernelF
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  set s : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I
  have hx1 : (0 : ℝ) < x - 1 := by linarith
  have hy : (0 : ℝ) < (x - 1) / 2 := by linarith
  have hcpow1 : ((x : ℂ) - 1) ^ s = Complex.exp (s * (Real.log (x - 1) : ℂ)) := by
    have h1 : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hx1)),
      ← Complex.ofReal_log (le_of_lt hx1), mul_comm]
  have hcpow2 : (2 : ℂ) ^ (s + 1) = 2 * Complex.exp (s * (Real.log 2 : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero]
    have hlog2 : Complex.log 2 = (Real.log 2 : ℂ) := by
      have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [this, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hlog2, mul_add, mul_one, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log two_pos]
    push_cast; ring
  have hdiv_exp : Complex.exp (s * (Real.log (x - 1) : ℂ)) / Complex.exp (s * (Real.log 2 : ℂ)) =
      Complex.exp (s * (Real.log ((x - 1) / 2) : ℂ)) := by
    rw [← Complex.exp_sub, Real.log_div (ne_of_gt hx1) two_ne_zero]
    congr 1; push_cast; ring
  have hsin : Complex.sin (↑π * s) = -(Real.cosh (π * t) : ℂ) := by
    have h1 : (↑π : ℂ) * s = -((π / 2 : ℝ) : ℂ) + ((π * t : ℝ) : ℂ) * I := by
      dsimp only [s]; push_cast; ring
    rw [h1, Complex.sin_add, Complex.sin_neg, Complex.cos_neg,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Complex.cos_mul_I, ← Complex.ofReal_cosh]
    simp
  rw [hcpow1, hcpow2, hsin]
  have hcosh_ne : (Real.cosh (π * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (real_cosh_pi_pos t))
  have hs_ne : s ≠ 0 := neg_half_add_tI_ne_zero t
  have hexp2_ne : Complex.exp (s * (Real.log 2 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  calc I * (Complex.exp (s * ↑(Real.log (x - 1))) / (2 * Complex.exp (s * ↑(Real.log 2))) /
        -(Real.cosh (π * t) : ℂ) / s * I)
      = (I * I) * (Complex.exp (s * ↑(Real.log (x - 1))) / Complex.exp (s * ↑(Real.log 2))) /
          (-(2 * (Real.cosh (π * t) : ℂ) * s)) := by
        field_simp [hcosh_ne, hs_ne, hexp2_ne]
    _ = (-1) * Complex.exp (s * ↑(Real.log ((x - 1) / 2))) /
          (-(2 * (Real.cosh (π * t) : ℂ) * s)) := by
        rw [I_mul_I, hdiv_exp]
    _ = Complex.exp (s * ↑(Real.log ((x - 1) / 2))) / (2 * (Real.cosh (π * t) : ℂ) * s) := by
        ring

private theorem main_proof :
    ∀ x : ℝ, 1 < x →
      Tendsto (fun T : ℝ => OMA.S_mo_344376.truncated x T) atTop
        (𝓝 ((Real.log ((x - 1) / (x + 1)) : ℝ) : ℂ)) := by
  intro x hx
  have hy : 0 < (x - 1) / 2 := by linarith
  have hlim : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, kernelF ((x - 1) / 2) t)
      atTop (𝓝 (F ((x - 1) / 2))) :=
    MeasureTheory.intervalIntegral_tendsto_integral (integrable_kernelF hy)
      tendsto_neg_atTop_atBot tendsto_id
  have hratio : ((x - 1) / 2) / ((x - 1) / 2 + 1) = (x - 1) / (x + 1) := by
    have hx1 : x + 1 ≠ 0 := by linarith
    have hx2 : (x - 1) / 2 + 1 ≠ 0 := by linarith
    rw [div_eq_div_iff hx2 hx1]; ring
  rw [F_eq_log ((x - 1) / 2) hy, hratio] at hlim
  exact hlim.congr (fun T => (truncated_eq_integral_kernelF hx T).symm)

end OMA.S_mo_344376_Proof

theorem OMA.solution : type_of% @OMA.S_mo_344376.main :=
  OMA.S_mo_344376_Proof.main_proof
