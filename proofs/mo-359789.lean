import OMAStatements.S_mo_359789

open OMA.S_mo_359789

theorem OMA.solution : type_of% @OMA.S_mo_359789.main := by
  have integral_value :
      (∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, -Real.sin θ) =
        -(4 * Real.pi) := by
    simp only [intervalIntegral.integral_neg, integral_sin, Real.cos_zero, Real.cos_pi,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    <;> ring
  refine ⟨⟨integral_value, ?_⟩, ?_, ?_⟩
  · rw [integral_value]
    exact ne_of_lt (by linarith [Real.pi_pos])
  · intro z hz
    have hd : 0 < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
      by_cases h₁ : z.1 = 0
      · have h₂ : z.2 ≠ 0 := fun h₂ => hz (Prod.ext h₁ h₂)
        have hp := norm_pos_iff.mpr h₂
        positivity
      · have hp := norm_pos_iff.mpr h₁
        positivity
    constructor
    · simp only [hopfMap, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_conj,
        Complex.norm_of_nonneg hd.le]
      field_simp [hd.ne'] <;> ring
    · intro lam hlam
      have hscale : ‖lam‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hlam)
      have hd_scale : ‖lam * z.1‖ ^ 2 + ‖lam * z.2‖ ^ 2 =
          ‖lam‖ ^ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
        simp only [norm_mul]
        ring
      have hn_scale : ‖lam * z.1‖ ^ 2 - ‖lam * z.2‖ ^ 2 =
          ‖lam‖ ^ 2 * (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) := by
        simp only [norm_mul]
        ring
      apply Prod.ext
      · simp only [hopfMap, hd_scale, Complex.ofReal_mul]
        have hnum : (2 : ℂ) * (lam * z.1) * starRingEnd ℂ (lam * z.2) =
            (↑(‖lam‖ ^ 2) : ℂ) * (2 * z.1 * starRingEnd ℂ z.2) := by
          rw [map_mul, Complex.sq_norm, ← Complex.mul_conj]
          ring
        rw [hnum, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hscale)]
      · simp only [hopfMap, hd_scale, hn_scale, mul_div_mul_left _ _ hscale]
  · rintro ⟨H, hH, hagree⟩
    have hdense : Dense ({(0 : ℂ)}ᶜ : Set ℂ) := dense_compl_singleton 0
    have he₁ : (fun t : ℂ => H (t, 0)) = fun _ => (0, 1) := by
      apply Continuous.ext_on hdense (hH.comp (continuous_id.prodMk continuous_const))
        continuous_const
      intro t ht
      have ht₀ : t ≠ 0 := ht
      change H (t, 0) = (0, 1)
      rw [hagree (t, 0) (fun hz => ht₀ (congrArg Prod.fst hz))]
      simp [hopfMap, ht₀]
    have he₂ : (fun t : ℂ => H (0, t)) = fun _ => (0, -1) := by
      apply Continuous.ext_on hdense (hH.comp (continuous_const.prodMk continuous_id))
        continuous_const
      intro t ht
      have ht₀ : t ≠ 0 := ht
      change H (0, t) = (0, -1)
      rw [hagree (0, t) (fun hz => ht₀ (congrArg Prod.snd hz))]
      simp [hopfMap, ht₀, neg_div]
    have h₁ : (H (0, 0)).2 = 1 := congrArg Prod.snd (congrFun he₁ 0)
    have h₂ : (H (0, 0)).2 = -1 := congrArg Prod.snd (congrFun he₂ 0)
    linarith
