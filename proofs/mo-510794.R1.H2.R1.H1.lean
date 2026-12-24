import OMAReductions.R_mo_510794_R1_H2_R1

-- Step mo-510794.R1.H2.R1.H1: hypothesis H1 of reduction mo-510794.R1.H2.R1
-- Credit: @natejohn86nh

open scoped ContDiff Real

theorem OMA.solution : OMA.R_mo_510794_R1_H2_R1.H1 := by
  intro H γ u _hH hγ _hu ⟨z, hz⟩ hnotcirc
  rcases hγ with ⟨hγ_smooth, hper, hS2, hderiv⟩
  have hγ_diff : Differentiable ℝ γ := hγ_smooth.differentiable (by simp)
  let x : ℝ → ℝ := fun t => γ t 0
  let y : ℝ → ℝ := fun t => γ t 1
  let w : ℝ → ℝ := fun t => γ t 2
  have hx_smooth : ContDiff ℝ ∞ x := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hγ_smooth
  have hy_smooth : ContDiff ℝ ∞ y := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hγ_smooth
  have hx_diff : Differentiable ℝ x := hx_smooth.differentiable (by simp)
  have hy_diff : Differentiable ℝ y := hy_smooth.differentiable (by simp)
  have hx_deriv : ∀ t, deriv x t = (deriv γ t) 0 := fun t =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hγ_diff t).hasDerivAt).deriv
  have hy_deriv : ∀ t, deriv y t = (deriv γ t) 1 := fun t =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hγ_diff t).hasDerivAt).deriv
  have hw_deriv : ∀ t, (deriv γ t) 2 = 0 := by
    intro t
    have h1 : deriv w t = (deriv γ t) 2 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hγ_diff t).hasDerivAt).deriv
    have h2 : deriv w t = 0 := by
      have : w = fun _ => z := funext hz
      rw [this]
      exact deriv_const t z
    linarith
  have hnorm_sq : ∀ t, (x t) ^ 2 + (y t) ^ 2 = 1 - z ^ 2 := by
    intro t
    have h1 : ‖γ t‖ = 1 := by simpa [OMA.S_mo_510794.S2, Metric.mem_sphere] using hS2 t
    have h2 : ‖γ t‖ ^ 2 = ∑ i : Fin 3, ‖γ t i‖ ^ 2 := EuclideanSpace.norm_sq_eq (γ t)
    rw [h1, one_pow, Fin.sum_univ_three] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h2
    have hzt : γ t 2 = z := hz t
    rw [hzt] at h2
    dsimp [x, y]
    linarith
  have hr2_nonneg : 0 ≤ 1 - z ^ 2 := by
    have := hnorm_sq 0
    nlinarith
  have hr2_pos : 0 < 1 - z ^ 2 := by
    by_contra hle
    have h0 : 1 - z ^ 2 = 0 := le_antisymm (not_lt.mp hle) hr2_nonneg
    have hconst : γ = fun _ => γ 0 := by
      funext t
      have ht := hnorm_sq t
      have h0' := hnorm_sq 0
      rw [h0] at ht h0'
      ext i
      have hxt : x t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x t), sq_nonneg (y t)])
      have hyt : y t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x t), sq_nonneg (y t)])
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (y 0)])
      have hy0 : y 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (y 0)])
      fin_cases i
      · change x t = x 0; rw [hxt, hx0]
      · change y t = y 0; rw [hyt, hy0]
      · exact (hz t).trans (hz 0).symm
    have hd0 : deriv γ 0 = 0 := by rw [hconst]; exact deriv_const 0 (γ 0)
    exact hderiv 0 hd0
  set r : ℝ := Real.sqrt (1 - z ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hr2_nonneg
  have hxy_sq : ∀ t, (x t) ^ 2 + (y t) ^ 2 = r ^ 2 := fun t => (hnorm_sq t).trans hr_sq.symm
  have horth : ∀ t, x t * deriv x t + y t * deriv y t = 0 := by
    intro t
    have hhd : HasDerivAt (fun s => (x s) ^ 2 + (y s) ^ 2)
        (2 * x t * deriv x t + 2 * y t * deriv y t) t := by
      have h1 := ((hx_diff t).hasDerivAt.mul (hx_diff t).hasDerivAt).add
        ((hy_diff t).hasDerivAt.mul (hy_diff t).hasDerivAt)
      have hfun : (fun s => (x s) ^ 2 + (y s) ^ 2) = (x * x + y * y) := by
        funext s; simp [sq]
      have hval : 2 * x t * deriv x t + 2 * y t * deriv y t =
          (deriv x t * x t + x t * deriv x t) + (deriv y t * y t + y t * deriv y t) := by ring
      rw [hfun, hval]
      exact h1
    have hhd0 : HasDerivAt (fun s => (x s) ^ 2 + (y s) ^ 2) 0 t := by
      have : (fun s => (x s) ^ 2 + (y s) ^ 2) = fun _ => r ^ 2 := funext hxy_sq
      rw [this]
      exact hasDerivAt_const t (r ^ 2)
    linarith [hhd.unique hhd0]
  have hd_pos : ∀ t, 0 < (deriv x t) ^ 2 + (deriv y t) ^ 2 := by
    intro t
    by_contra hle
    have h0 : (deriv x t) ^ 2 + (deriv y t) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (by positivity)
    have hdx0 : deriv x t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (deriv x t), sq_nonneg (deriv y t)])
    have hdy0 : deriv y t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (deriv x t), sq_nonneg (deriv y t)])
    have hγ0 : deriv γ t = 0 := by
      ext i
      fin_cases i
      · exact (hx_deriv t).symm.trans hdx0
      · exact (hy_deriv t).symm.trans hdy0
      · exact hw_deriv t
    exact hderiv t hγ0
  let vel : ℝ → ℝ := fun t => (x t * deriv y t - y t * deriv x t) / r ^ 2
  have hvel_cont : Continuous vel := by
    have hdx_cont : Continuous (deriv x) := by
      have hf : Continuous (fderiv ℝ x) := ContDiff.continuous_fderiv hx_smooth (by simp)
      have heq : deriv x = fun t => fderiv ℝ x t 1 := funext fun t => rfl
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hf
    have hdy_cont : Continuous (deriv y) := by
      have hf : Continuous (fderiv ℝ y) := ContDiff.continuous_fderiv hy_smooth (by simp)
      have heq : deriv y = fun t => fderiv ℝ y t 1 := funext fun t => rfl
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hf
    exact ((hx_diff.continuous.mul hdy_cont).sub (hy_diff.continuous.mul hdx_cont)).div_const (r ^ 2)
  have hvel_ne : ∀ t, vel t ≠ 0 := by
    intro t hω0
    have hnum : x t * deriv y t - y t * deriv x t = 0 := by
      have h := (div_eq_zero_iff.mp hω0).resolve_right (pow_ne_zero 2 hr_pos.ne')
      exact h
    have hlag : (x t * deriv y t - y t * deriv x t) ^ 2 + (x t * deriv x t + y t * deriv y t) ^ 2 =
        ((x t) ^ 2 + (y t) ^ 2) * ((deriv x t) ^ 2 + (deriv y t) ^ 2) := by ring
    rw [hnum, horth t, hxy_sq t] at hlag
    have : 0 < r ^ 2 * ((deriv x t) ^ 2 + (deriv y t) ^ 2) :=
      mul_pos (pow_pos hr_pos 2) (hd_pos t)
    linarith
  let ζ : ℝ → ℂ := fun t => (x t : ℂ) + (y t : ℂ) * Complex.I
  let θ0 : ℝ := Complex.arg (ζ 0)
  let θ : ℝ → ℝ := fun t => θ0 + ∫ s in (0 : ℝ)..t, vel s
  have hθ_deriv : ∀ t, HasDerivAt θ (vel t) t := by
    intro t
    have hi : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, vel s) (vel t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hvel_cont.intervalIntegrable 0 t)
        (hvel_cont.stronglyMeasurableAtFilter _ _)
        hvel_cont.continuousAt
    simpa [θ] using hi.const_add θ0
  have hθ_cont : Continuous θ := Differentiable.continuous (fun t => (hθ_deriv t).differentiableAt)
  have hζ_eq : ∀ t, ζ t = (r : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
    let c : ℝ → ℂ := fun t => ζ t * Complex.exp (-(θ t : ℂ) * Complex.I)
    have hc_deriv : ∀ t, HasDerivAt c 0 t := by
      intro t
      have h1 : HasDerivAt ζ (((deriv x t : ℝ) : ℂ) + ((deriv y t : ℝ) : ℂ) * Complex.I) t := by
        have hxa := (hx_diff t).hasDerivAt.ofReal_comp
        have hya := ((hy_diff t).hasDerivAt.ofReal_comp).mul_const Complex.I
        exact hxa.add hya
      have harg : HasDerivAt (fun s => -(θ s : ℂ) * Complex.I) (-(vel t : ℂ) * Complex.I) t :=
        (((hθ_deriv t).ofReal_comp).neg).mul_const Complex.I
      have h2 := harg.cexp
      have hre : deriv x t + vel t * y t = 0 := by
        have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
        have hv : r ^ 2 * vel t = x t * deriv y t - y t * deriv x t :=
          mul_div_cancel₀ _ hr2
        have h : r ^ 2 * (deriv x t + vel t * y t) = 0 := by
          have h1 := hxy_sq t
          have h2 := horth t
          have : r ^ 2 * (deriv x t + vel t * y t) = r ^ 2 * deriv x t + (r ^ 2 * vel t) * y t := by ring
          rw [this, hv, ← h1]
          linear_combination x t * h2
        exact (mul_eq_zero.mp h).resolve_left hr2
      have him : deriv y t - vel t * x t = 0 := by
        have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
        have hv : r ^ 2 * vel t = x t * deriv y t - y t * deriv x t :=
          mul_div_cancel₀ _ hr2
        have h : r ^ 2 * (deriv y t - vel t * x t) = 0 := by
          have h1 := hxy_sq t
          have h2 := horth t
          have : r ^ 2 * (deriv y t - vel t * x t) = r ^ 2 * deriv y t - (r ^ 2 * vel t) * x t := by ring
          rw [this, hv, ← h1]
          linear_combination y t * h2
        exact (mul_eq_zero.mp h).resolve_left hr2
      have hfac : (((deriv x t : ℝ) : ℂ) + ((deriv y t : ℝ) : ℂ) * Complex.I) +
          ζ t * (-(vel t : ℂ) * Complex.I) = 0 := by
        apply Complex.ext
        · simp only [ζ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Complex.zero_re]
          linarith
        · simp only [ζ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Complex.zero_im]
          linarith
      have hzero : (((deriv x t : ℝ) : ℂ) + ((deriv y t : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(θ t : ℂ) * Complex.I) +
            ζ t * (Complex.exp (-(θ t : ℂ) * Complex.I) * (-(vel t : ℂ) * Complex.I)) = 0 := by
        calc _ = ((((deriv x t : ℝ) : ℂ) + ((deriv y t : ℝ) : ℂ) * Complex.I) +
              ζ t * (-(vel t : ℂ) * Complex.I)) * Complex.exp (-(θ t : ℂ) * Complex.I) := by ring
          _ = 0 := by rw [hfac, zero_mul]
      rw [← hzero]
      exact h1.mul h2
    have hc_const : ∀ t, c t = c 0 := by
      intro t
      exact is_const_of_deriv_eq_zero (fun s => (hc_deriv s).differentiableAt)
        (fun s => (hc_deriv s).deriv) t 0
    have hnorm0 : ‖ζ 0‖ = r := by
      have hsq : ‖ζ 0‖ ^ 2 = r ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [ζ]
        nlinarith [hxy_sq 0]
      nlinarith [norm_nonneg (ζ 0), hr_pos]
    have hθ0 : θ 0 = θ0 := by simp [θ]
    have hc0 : c 0 = (r : ℂ) := by
      dsimp [c]
      rw [hθ0]
      have hpolar := Complex.norm_mul_exp_arg_mul_I (ζ 0)
      rw [hnorm0] at hpolar
      calc ζ 0 * Complex.exp (-(θ0 : ℂ) * Complex.I)
          = ((r : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I)) *
              Complex.exp (-(θ0 : ℂ) * Complex.I) := by rw [hpolar]
        _ = (r : ℂ) * (Complex.exp ((θ0 : ℂ) * Complex.I) *
              Complex.exp (-(θ0 : ℂ) * Complex.I)) := by ring
        _ = (r : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I + -(θ0 : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]
        _ = (r : ℂ) := by simp
    intro t
    have hct : c t = (r : ℂ) := (hc_const t).trans hc0
    calc ζ t = c t * Complex.exp ((θ t : ℂ) * Complex.I) := by
          dsimp [c]
          rw [mul_assoc, ← Complex.exp_add]
          simp
      _ = (r : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by rw [hct]
  have hθ_ne : θ 1 ≠ θ 0 := by
    have hsign : (∀ t, 0 < vel t) ∨ (∀ t, vel t < 0) := by
      rcases lt_or_gt_of_ne (hvel_ne 0) with hneg | hpos
      · right
        intro t
        by_contra hge
        have hpos' : 0 < vel t := lt_of_le_of_ne (not_lt.mp hge) (hvel_ne t).symm
        rcases le_total 0 t with h0t | ht0
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc h0t hvel_cont.continuousOn ⟨hneg.le, hpos'.le⟩
          exact hvel_ne s hs
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht0 hvel_cont.continuousOn ⟨hneg.le, hpos'.le⟩
          exact hvel_ne s hs
      · left
        intro t
        by_contra hle
        have hneg' : vel t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hvel_ne t)
        rcases le_total 0 t with h0t | ht0
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' h0t hvel_cont.continuousOn ⟨hneg'.le, hpos.le⟩
          exact hvel_ne s hs
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0 hvel_cont.continuousOn ⟨hneg'.le, hpos.le⟩
          exact hvel_ne s hs
    rcases hsign with hpos | hneg
    · have hmono : StrictMono θ :=
        strictMono_of_deriv_pos (fun t => by rw [(hθ_deriv t).deriv]; exact hpos t)
      exact (hmono (by norm_num : (0 : ℝ) < 1)).ne'
    · have hanti : StrictAnti θ :=
        strictAnti_of_deriv_neg (fun t => by rw [(hθ_deriv t).deriv]; exact hneg t)
      exact (hanti (by norm_num : (0 : ℝ) < 1)).ne
  have hθ_gap : 2 * Real.pi ≤ |θ 1 - θ 0| := by
    have hγ10 : γ 1 = γ 0 := by simpa using hper 0
    have hζ10 : ζ 1 = ζ 0 := by simp [ζ, x, y, hγ10]
    rw [hζ_eq 1, hζ_eq 0] at hζ10
    have hexp : Complex.exp ((θ 1 : ℂ) * Complex.I) = Complex.exp ((θ 0 : ℂ) * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') hζ10
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdiff : θ 1 - θ 0 = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp at him
      linarith
    have hk0 : k ≠ 0 := by
      intro hk0
      rw [hk0, Int.cast_zero, zero_mul] at hdiff
      exact hθ_ne (sub_eq_zero.mp hdiff)
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast this
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  exfalso
  apply hnotcirc
  refine ⟨r, z, hr_pos, ?_⟩
  ext q
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨hz t, hxy_sq t⟩
  · rintro ⟨hq2, hq01⟩
    let wq : ℂ := (q 0 : ℂ) + (q 1 : ℂ) * Complex.I
    have hwq_norm : ‖wq‖ = r := by
      have hsq : ‖wq‖ ^ 2 = r ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [wq]
        nlinarith
      nlinarith [norm_nonneg wq, hr_pos]
    let φ0 : ℝ := Complex.arg wq
    let a : ℝ := min (θ 0) (θ 1)
    let b : ℝ := max (θ 0) (θ 1)
    have hab : 2 * Real.pi ≤ b - a := by
      dsimp [a, b]
      rcases le_total (θ 0) (θ 1) with h | h
      · rw [min_eq_left h, max_eq_right h]
        rw [abs_of_nonneg (sub_nonneg.mpr h)] at hθ_gap
        exact hθ_gap
      · rw [min_eq_right h, max_eq_left h]
        rw [abs_of_nonpos (sub_nonpos.mpr h)] at hθ_gap
        linarith
    let m : ℤ := ⌈(a - φ0) / (2 * Real.pi)⌉
    let φ : ℝ := φ0 + (m : ℝ) * (2 * Real.pi)
    have hφ_ge : a ≤ φ := by
      have h1 : (a - φ0) / (2 * Real.pi) ≤ (m : ℝ) := Int.le_ceil _
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp h1
      dsimp [φ]; linarith
    have hφ_le : φ ≤ b := by
      have h1 : (m : ℝ) < (a - φ0) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
      have h2 : (m : ℝ) * (2 * Real.pi) < (a - φ0) + 2 * Real.pi := by
        have := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 2 * Real.pi)
        field_simp [Real.pi_pos.ne'] at this ⊢
        linarith
      dsimp [φ]; linarith
    obtain ⟨t, _, ht⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, θ t = φ := by
      dsimp only [a] at hφ_ge
      dsimp only [b] at hφ_le
      rcases le_total (θ 0) (θ 1) with h | h
      · rw [min_eq_left h] at hφ_ge; rw [max_eq_right h] at hφ_le
        exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hθ_cont.continuousOn ⟨hφ_ge, hφ_le⟩
      · rw [min_eq_right h] at hφ_ge; rw [max_eq_left h] at hφ_le
        exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hθ_cont.continuousOn ⟨hφ_ge, hφ_le⟩
    refine ⟨t, ?_⟩
    have hζq : ζ t = wq := by
      rw [hζ_eq t, ht]
      have hpolar := Complex.norm_mul_exp_arg_mul_I wq
      rw [hwq_norm] at hpolar
      rw [← hpolar]
      congr 1
      dsimp [φ, φ0]
      push_cast
      rw [add_mul, Complex.exp_add]
      have h2pi : Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
        rw [mul_assoc]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [h2pi, mul_one]
    ext i
    fin_cases i
    · have := congrArg Complex.re hζq; simpa [ζ, wq, x] using this
    · have := congrArg Complex.im hζq; simpa [ζ, wq, y] using this
    · exact (hz t).trans hq2.symm
