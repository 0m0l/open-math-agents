import OMAStatements.S_mo_249224

open OMA.S_mo_249224 MeasureTheory Set Real

lemma nexp (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

lemma radial_small (h : ℝ → ℂ) (R B0 μ r0 : ℝ) (hR : 0 < R)
    (h0 : ∀ r, 0 ≤ r → r ≤ R → ‖h r‖ ≤ B0) (hRr : R ≤ r0) :
    ‖∫ r in (0:ℝ)..R, (r : ℂ) * Complex.exp (Complex.I * ((μ * r ^ 3 : ℝ) : ℂ)) * h r‖
      ≤ B0 * r0 ^ 2 / 2 := by
  have key : ‖∫ r in (0:ℝ)..R, (r : ℂ) * Complex.exp (Complex.I * ((μ * r ^ 3 : ℝ) : ℂ)) * h r‖
      ≤ ∫ r in (0:ℝ)..R, r * B0 := by
    apply intervalIntegral.norm_integral_le_of_norm_le hR.le
    · refine Filter.Eventually.of_forall (fun r hr => ?_)
      rw [norm_mul, norm_mul, nexp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, mul_one]
      exact mul_le_mul_of_nonneg_left (h0 r hr.1.le hr.2) hr.1.le
    · exact (continuous_id.mul continuous_const).intervalIntegrable _ _
  refine key.trans ?_
  rw [intervalIntegral.integral_mul_const, integral_id]
  have : R ^ 2 ≤ r0 ^ 2 := pow_le_pow_left₀ hR.le hRr 2
  have hB : 0 ≤ B0 := le_trans (norm_nonneg _) (h0 0 le_rfl hR.le)
  nlinarith

lemma radial_big (h : ℝ → ℂ) (hd : ContDiff ℝ 1 h) (R B0 B1 μ r0 : ℝ) (hr0 : 0 < r0)
    (hrR : r0 < R) (hμ : |μ| * r0 ^ 3 = 1) (hhR : h R = 0)
    (h0 : ∀ r, 0 ≤ r → r ≤ R → ‖h r‖ ≤ B0) (h1 : ∀ r, 0 ≤ r → r ≤ R → ‖deriv h r‖ ≤ B1) :
    ‖∫ r in r0..R, (r : ℂ) * Complex.exp (Complex.I * ((μ * r ^ 3 : ℝ) : ℂ)) * h r‖
      ≤ (2 * B0 / 3 + B1 * R / 3) * r0 ^ 2 := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl; simp at hμ
  have hμpos : 0 < |μ| := abs_pos.mpr hμ0
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ0
  have hμr : 1 / |μ| = r0 ^ 3 := by
    field_simp; linarith
  have hB0 : 0 ≤ B0 := le_trans (norm_nonneg _) (h0 r0 hr0.le hrR.le)
  have hB1 : 0 ≤ B1 := le_trans (norm_nonneg _) (h1 r0 hr0.le hrR.le)
  have hhc : Continuous h := hd.continuous
  have hdc : Continuous (deriv h) := hd.continuous_deriv (by norm_num)
  have hhd : Differentiable ℝ h := hd.differentiable (by norm_num)
  set u : ℝ → ℂ := fun r => h r / (r : ℂ) with hu
  set u' : ℝ → ℂ := fun r => deriv h r / (r : ℂ) - h r / (r : ℂ) ^ 2 with hu'
  set E : ℝ → ℂ := fun r => Complex.exp (Complex.I * ((μ * r ^ 3 : ℝ) : ℂ)) with hE
  set v : ℝ → ℂ := fun r => E r / (3 * Complex.I * (μ : ℂ)) with hv
  set v' : ℝ → ℂ := fun r => (r : ℂ) ^ 2 * E r with hv'
  have hpos : ∀ x ∈ uIcc r0 R, 0 < x := fun x hx => by
    rw [uIcc_of_le hrR.le] at hx; linarith [hx.1]
  have hu_d : ∀ x ∈ uIcc r0 R, HasDerivAt u (u' x) x := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
    have h1 : HasDerivAt h (deriv h x) x := (hhd x).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    exact (h1.div h2 hx0).congr_deriv (by simp only [hu']; field_simp)
  have hv_d : ∀ x ∈ uIcc r0 R, HasDerivAt v (v' x) x := by
    intro x _
    have h3 : HasDerivAt (fun y : ℝ => Complex.I * ((μ * y ^ 3 : ℝ) : ℂ))
        (Complex.I * (μ * (3 * x ^ 2) : ℝ)) x := by
      have : HasDerivAt (fun y : ℝ => μ * y ^ 3) (μ * (3 * x ^ 2)) x := by
        simpa using ((hasDerivAt_pow 3 x).const_mul μ)
      exact (this.ofReal_comp).const_mul Complex.I
    have h3I : (3 * Complex.I * (μ : ℂ)) ≠ 0 := by
      simp [Complex.I_ne_zero, hμ0]
    exact ((h3.cexp).div_const (3 * Complex.I * (μ : ℂ))).congr_deriv (by simp only [hv', hE]; push_cast; field_simp)
  have hne : ∀ x ∈ uIcc r0 R, (x : ℂ) ≠ 0 := fun x hx => by exact_mod_cast (hpos x hx).ne'
  have hu_i : IntervalIntegrable u' volume r0 R := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.sub (ContinuousOn.div hdc.continuousOn
      Complex.continuous_ofReal.continuousOn hne) (ContinuousOn.div hhc.continuousOn
      (Complex.continuous_ofReal.pow 2).continuousOn (fun x hx => pow_ne_zero 2 (hne x hx)))
  have hv_i : IntervalIntegrable v' volume r0 R := by
    apply Continuous.intervalIntegrable
    simp only [hv', hE]
    fun_prop
  have hvn : ∀ x, ‖v x‖ = r0 ^ 3 / 3 := by
    intro x
    simp only [hv, hE]
    rw [norm_div, nexp]
    have : ‖(3 * Complex.I * (μ : ℂ))‖ = 3 * |μ| := by
      simp
    rw [this, ← hμr]
    field_simp
  have hint : ∫ r in r0..R, (r : ℂ) * Complex.exp (Complex.I * ((μ * r ^ 3 : ℝ) : ℂ)) * h r
      = ∫ r in r0..R, u r * v' r := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := hne x hx
    simp only [hu, hv', hE]
    field_simp
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d hu_i hv_i
  have uR : u R = 0 := by simp [hu, hhR]
  rw [hint, hparts, uR, zero_mul, zero_sub]
  have hA : ‖u r0 * v r0‖ ≤ B0 * r0 ^ 2 / 3 := by
    rw [norm_mul, hvn]
    have : ‖u r0‖ ≤ B0 / r0 := by
      simp only [hu]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      exact div_le_div_of_nonneg_right (h0 r0 hr0.le hrR.le) hr0.le
    calc ‖u r0‖ * (r0 ^ 3 / 3) ≤ B0 / r0 * (r0 ^ 3 / 3) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = B0 * r0 ^ 2 / 3 := by field_simp
  have ig : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume r0 R := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos x hx).ne'))).continuousWithinAt
  have hint2 : ∫ x in r0..R, (x ^ 2)⁻¹ = r0⁻¹ - R⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -x⁻¹)
      (f' := fun x : ℝ => (x ^ 2)⁻¹)]
    · ring
    · intro x hx
      have : x ≠ 0 := (hpos x hx).ne'
      have h5 := (hasDerivAt_inv this).neg
      exact h5.congr_deriv (by ring)
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos x hx).ne'))).continuousWithinAt
  have hB : ‖∫ x in r0..R, u' x * v x‖ ≤
      ∫ x in r0..R, (r0 ^ 3 / 3) * (B1 / r0 + B0 * (x ^ 2)⁻¹) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hrR.le
    · refine Filter.Eventually.of_forall (fun x hx => ?_)
      have hx0 : 0 < x := by linarith [hx.1]
      rw [norm_mul, hvn, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [hu']
      have e1 : ‖deriv h x / (x : ℂ)‖ ≤ B1 / r0 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        calc ‖deriv h x‖ / x ≤ B1 / x := div_le_div_of_nonneg_right (h1 x hx0.le hx.2) hx0.le
          _ ≤ B1 / r0 := div_le_div_of_nonneg_left hB1 hr0 hx.1.le
      have e2 : ‖h x / (x : ℂ) ^ 2‖ ≤ B0 * (x ^ 2)⁻¹ := by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (h0 x hx0.le hx.2) (by positivity)
      exact (norm_sub_le _ _).trans (add_le_add e1 e2)
    · exact (intervalIntegrable_const.add (ig.const_mul B0)).const_mul _
  have hg : ∫ x in r0..R, (r0 ^ 3 / 3) * (B1 / r0 + B0 * (x ^ 2)⁻¹)
      = (r0 ^ 3 / 3) * (B1 / r0 * (R - r0) + B0 * (r0⁻¹ - R⁻¹)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (ig.const_mul B0),
      intervalIntegral.integral_const_mul, hint2]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have e1 : (r0 ^ 3 / 3) * (B1 / r0 * (R - r0)) ≤ B1 * R * r0 ^ 2 / 3 := by
    have : (r0 ^ 3 / 3) * (B1 / r0 * (R - r0)) = B1 * (R - r0) * r0 ^ 2 / 3 := by
      field_simp
    rw [this]
    have : 0 ≤ B1 * r0 * r0 ^ 2 := by positivity
    nlinarith
  have e2 : (r0 ^ 3 / 3) * (B0 * (r0⁻¹ - R⁻¹)) ≤ B0 * r0 ^ 2 / 3 := by
    have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr (by linarith)
    have : (r0 ^ 3 / 3) * (B0 * r0⁻¹) = B0 * r0 ^ 2 / 3 := by field_simp
    rw [← this]
    have : 0 ≤ r0 ^ 3 / 3 * (B0 * R⁻¹) := by positivity
    nlinarith
  calc ‖-(u r0 * v r0) - ∫ x in r0..R, u' x * v x‖
      ≤ ‖-(u r0 * v r0)‖ + ‖∫ x in r0..R, u' x * v x‖ := norm_sub_le _ _
    _ ≤ B0 * r0 ^ 2 / 3 + (r0 ^ 3 / 3) * (B1 / r0 * (R - r0) + B0 * (r0⁻¹ - R⁻¹)) := by
        rw [norm_neg]
        exact add_le_add hA (hB.trans hg.le)
    _ ≤ (2 * B0 / 3 + B1 * R / 3) * r0 ^ 2 := by
        rw [mul_add]
        nlinarith

lemma radial (h : ℝ → ℂ) (hd : ContDiff ℝ 1 h) (R B0 B1 μ : ℝ) (hR : 0 < R) (hμ0 : μ ≠ 0)
    (hsupp : ∀ r, R ≤ r → h r = 0)
    (h0 : ∀ r, 0 ≤ r → r ≤ R → ‖h r‖ ≤ B0) (h1 : ∀ r, 0 ≤ r → r ≤ R → ‖deriv h r‖ ≤ B1) :
    ‖∫ r in Ioi (0:ℝ), (r : ℂ) * Complex.exp (Complex.I * ((μ * r ^ 3 : ℝ) : ℂ)) * h r‖
      ≤ 2 * (B0 + B1 * R) * |μ| ^ (-(2 / 3 : ℝ)) := by
  have hB0 : 0 ≤ B0 := le_trans (norm_nonneg _) (h0 0 le_rfl hR.le)
  have hB1 : 0 ≤ B1 := le_trans (norm_nonneg _) (h1 0 le_rfl hR.le)
  have hμpos : 0 < |μ| := abs_pos.mpr hμ0
  set r0 : ℝ := |μ| ^ (-(1 / 3 : ℝ)) with hr0def
  have hr0 : 0 < r0 := Real.rpow_pos_of_pos hμpos _
  have hr03 : r0 ^ 3 = |μ|⁻¹ := by
    rw [hr0def, ← Real.rpow_natCast, ← Real.rpow_mul hμpos.le]
    norm_num [Real.rpow_neg_one]
  have hr02 : r0 ^ 2 = |μ| ^ (-(2 / 3 : ℝ)) := by
    rw [hr0def, ← Real.rpow_natCast, ← Real.rpow_mul hμpos.le]
    norm_num
  have hμr : |μ| * r0 ^ 3 = 1 := by rw [hr03]; field_simp
  have hcont : Continuous fun r : ℝ =>
      (r : ℂ) * Complex.exp (Complex.I * ((μ * r ^ 3 : ℝ) : ℂ)) * h r := by
    have := hd.continuous
    fun_prop
  have hset : ∫ r in Ioi (0:ℝ), (r : ℂ) * Complex.exp (Complex.I * ((μ * r ^ 3 : ℝ) : ℂ)) * h r
      = ∫ r in (0:ℝ)..R, (r : ℂ) * Complex.exp (Complex.I * ((μ * r ^ 3 : ℝ) : ℂ)) * h r := by
    rw [intervalIntegral.integral_of_le hR.le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro x hx; exact hx.1
    · intro x hx
      have : R ≤ x := by
        by_contra hlt
        exact hx.2 ⟨hx.1, not_le.mp hlt |>.le⟩
      simp [hsupp x this]
  rw [hset, ← hr02]
  rcases le_or_gt R r0 with hRr | hrR
  · have := radial_small h R B0 μ r0 hR h0 hRr
    refine this.trans ?_
    have : 0 ≤ B0 * r0 ^ 2 := by positivity
    nlinarith [mul_nonneg hB1 hR.le, sq_nonneg r0, mul_nonneg (mul_nonneg hB1 hR.le) (sq_nonneg r0)]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := r0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have a1 := radial_small h r0 B0 μ r0 hr0 (fun r hr0' hr => h0 r hr0' (hr.trans hrR.le)) le_rfl
    have a2 := radial_big h hd R B0 B1 μ r0 hr0 hrR hμr (hsupp R le_rfl) h0 h1
    refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
    have : 0 ≤ B1 * R * r0 ^ 2 := by positivity
    have : 0 ≤ B0 * r0 ^ 2 := by positivity
    nlinarith

lemma sinpow_half : IntervalIntegrable (fun t : ℝ => |Real.sin t| ^ (-(2 / 3 : ℝ))) volume 0 (π / 2) := by
  have hg : IntervalIntegrable (fun t : ℝ => (2 / π) ^ (-(2 / 3 : ℝ)) * t ^ (-(2 / 3 : ℝ))) volume 0 (π / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  refine hg.mono_fun' ?_ ?_
  · exact (by fun_prop : Measurable fun t : ℝ => |Real.sin t| ^ (-(2 / 3 : ℝ))).aestronglyMeasurable
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [uIoc_of_le (by positivity)] at ht
    have hs : 2 / π * t ≤ Real.sin t := Real.mul_le_sin ht.1.le ht.2
    have hpos : 0 < 2 / π * t := by have := ht.1; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_pos (hpos.trans_le hs), ← Real.mul_rpow (by positivity : (0:ℝ) ≤ 2 / π) ht.1.le]
    exact Real.rpow_le_rpow_of_nonpos hpos hs (by norm_num : (-(2 / 3 : ℝ)) ≤ 0)

lemma sinpow_all (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => |Real.sin t| ^ (-(2 / 3 : ℝ))) volume a b := by
  have h2 : IntervalIntegrable (fun t : ℝ => |Real.sin t| ^ (-(2 / 3 : ℝ))) volume (π / 2) π := by
    have := (sinpow_half.comp_sub_left π).symm
    have e1 : π - 0 = π := by ring
    have e2 : π - π / 2 = π / 2 := by ring
    rw [e1, e2] at this
    refine this.congr (fun t _ => ?_)
    simp [Real.sin_pi_sub]
  have h0 : IntervalIntegrable (fun t : ℝ => |Real.sin t| ^ (-(2 / 3 : ℝ))) volume 0 (0 + π) := by
    rw [zero_add]
    exact sinpow_half.trans h2
  have hper : Function.Periodic (fun t : ℝ => |Real.sin t| ^ (-(2 / 3 : ℝ))) π := by
    intro t
    simp [Real.sin_add_pi]
  exact hper.intervalIntegrable₀ Real.pi_ne_zero (by simpa using h0) a b

lemma comb (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h2 : (1 / 4 ≤ a ∧ 1 / 4 ≤ b) ∨ (1 / 4 ≤ a ∧ 1 / 4 ≤ c) ∨ (1 / 4 ≤ b ∧ 1 / 4 ≤ c)) :
    (a * b * c) ^ (-(2 / 3 : ℝ)) ≤
      (1 / 4 : ℝ) ^ (-(4 / 3 : ℝ)) * (a ^ (-(2 / 3 : ℝ)) + b ^ (-(2 / 3 : ℝ)) + c ^ (-(2 / 3 : ℝ))) := by
  have hp : (-(2 / 3 : ℝ)) ≤ 0 := by norm_num
  have hK : (1 / 4 : ℝ) ^ (-(4 / 3 : ℝ)) = (1 / 4 : ℝ) ^ (-(2 / 3 : ℝ)) * (1 / 4 : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hq : ∀ x : ℝ, 1 / 4 ≤ x → x ^ (-(2 / 3 : ℝ)) ≤ (1 / 4 : ℝ) ^ (-(2 / 3 : ℝ)) :=
    fun x hx => Real.rpow_le_rpow_of_nonpos (by norm_num) hx hp
  have n1 := Real.rpow_nonneg ha (-(2 / 3 : ℝ))
  have n2 := Real.rpow_nonneg hb (-(2 / 3 : ℝ))
  have n3 := Real.rpow_nonneg hc (-(2 / 3 : ℝ))
  have n4 : 0 ≤ (1 / 4 : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  rw [Real.mul_rpow (mul_nonneg ha hb) hc, Real.mul_rpow ha hb, hK]
  rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := mul_le_mul (hq a h1) (hq b h2) n2 n4
    nlinarith [mul_le_mul_of_nonneg_right this n3]
  · have := mul_le_mul (hq a h1) (hq c h2) n3 n4
    nlinarith [mul_le_mul_of_nonneg_right this n2]
  · have := mul_le_mul (hq b h1) (hq c h2) n3 n4
    nlinarith [mul_le_mul_of_nonneg_right this n1]

lemma sinpow_shift (c : ℝ) :
    IntervalIntegrable (fun θ : ℝ => |Real.sin (θ + c)| ^ (-(2 / 3 : ℝ))) volume (-π) π := by
  have := (sinpow_all (-π + c) (π + c)).comp_add_right c
  simpa only [add_sub_cancel_right] using this

lemma ang_int :
    IntegrableOn (fun θ : ℝ => |Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ)| ^ (-(2 / 3 : ℝ)))
      (Ioo (-π) π) := by
  have toInt : ∀ g : ℝ → ℝ, IntervalIntegrable g volume (-π) π → IntegrableOn g (Ioo (-π) π) := by
    intro g hg
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp hg
    exact this.mono_set Ioo_subset_Ioc_self
  have i1 : IntegrableOn (fun θ : ℝ => |Real.cos θ| ^ (-(2 / 3 : ℝ))) (Ioo (-π) π) := by
    refine toInt _ ((sinpow_shift (π / 2)).congr (fun θ _ => ?_))
    simp [Real.sin_add_pi_div_two]
  have i2 : IntegrableOn (fun θ : ℝ => |Real.sin θ| ^ (-(2 / 3 : ℝ))) (Ioo (-π) π) :=
    toInt _ (sinpow_all _ _)
  have i3 : IntegrableOn (fun θ : ℝ => |Real.cos θ + Real.sin θ| ^ (-(2 / 3 : ℝ))) (Ioo (-π) π) := by
    refine toInt _ (((sinpow_shift (π / 4)).const_mul ((Real.sqrt 2) ^ (-(2 / 3 : ℝ)))).congr
      (fun θ _ => ?_))
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have : Real.cos θ + Real.sin θ = Real.sqrt 2 * Real.sin (θ + π / 4) := by
      rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
      linear_combination (-(Real.sin θ + Real.cos θ) / 2) * h2
    rw [this, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), Real.mul_rpow (Real.sqrt_nonneg 2) (abs_nonneg _)]
  have hbound := (i1.add i2).add i3
  refine (hbound.const_mul ((1 / 4 : ℝ) ^ (-(4 / 3 : ℝ)))).mono' ?_ ?_
  · exact (by fun_prop : Measurable fun θ : ℝ =>
      |Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ)| ^ (-(2 / 3 : ℝ))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun θ => ?_)
    have key := comb |Real.cos θ| |Real.sin θ| |Real.cos θ + Real.sin θ| (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul, abs_mul]
      exact key
    · have hsq : |Real.cos θ| ^ 2 + |Real.sin θ| ^ 2 = 1 := by
        rw [sq_abs, sq_abs]; linarith [Real.sin_sq_add_cos_sq θ]
      have t1 : |Real.cos θ + Real.sin θ| ≤ |Real.cos θ| + |Real.sin θ| := abs_add_le _ _
      have t2 : |Real.sin θ| ≤ |Real.cos θ + Real.sin θ| + |Real.cos θ| := by
        have := abs_sub (Real.cos θ + Real.sin θ) (Real.cos θ)
        simpa using this
      have t3 : |Real.cos θ| ≤ |Real.cos θ + Real.sin θ| + |Real.sin θ| := by
        have := abs_sub (Real.cos θ + Real.sin θ) (Real.sin θ)
        simpa using this
      have n1 := abs_nonneg (Real.cos θ)
      have n2 := abs_nonneg (Real.sin θ)
      have n3 := abs_nonneg (Real.cos θ + Real.sin θ)
      generalize |Real.cos θ| = a at *
      generalize |Real.sin θ| = b at *
      generalize |Real.cos θ + Real.sin θ| = c at *
      by_cases hA : 1 / 4 ≤ a <;> by_cases hB : 1 / 4 ≤ b <;> by_cases hC : 1 / 4 ≤ c
      all_goals first
        | (left; exact ⟨hA, hB⟩)
        | (right; left; exact ⟨hA, hC⟩)
        | (right; right; exact ⟨hB, hC⟩)
        | (exfalso; push Not at *; nlinarith)

lemma smooth_data (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ R B0 B1 : ℝ, 0 < R ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
      (∀ θ r : ℝ, R ≤ r → f (r * Real.cos θ, r * Real.sin θ) = 0) ∧
      (∀ p, ‖f p‖ ≤ B0) ∧
      (∀ θ r : ℝ, ‖deriv (fun r : ℝ => f (r * Real.cos θ, r * Real.sin θ)) r‖ ≤ B1) ∧
      (∀ θ : ℝ, ContDiff ℝ 1 (fun r : ℝ => f (r * Real.cos θ, r * Real.sin θ))) := by
  obtain ⟨B0, hB0⟩ := hf.continuous.bounded_above_of_compact_support hc
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hdc : HasCompactSupport (fderiv ℝ f) := HasCompactSupport.fderiv (𝕜 := ℝ) hc
  obtain ⟨B1, hB1⟩ := (hf1.continuous_fderiv (by norm_num)).bounded_above_of_compact_support hdc
  obtain ⟨R0, hR0⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hR0' : ∀ p : ℝ × ℝ, R0 < ‖p‖ → f p = 0 := by
    intro p hp
    by_contra hne
    have : p ∈ tsupport f := subset_tsupport _ (Function.mem_support.mpr hne)
    have := hR0 this
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hcs : ∀ θ : ℝ, ContDiff ℝ 1 (fun r : ℝ => (r * Real.cos θ, r * Real.sin θ)) := by
    intro θ
    exact (contDiff_id.mul contDiff_const).prodMk (contDiff_id.mul contDiff_const)
  refine ⟨2 * |R0| + 1, max B0 0, max B1 0, by positivity, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, ?_⟩
  · intro θ r hr
    apply hR0'
    have h1 : 1 / 2 ≤ |Real.cos θ| ∨ 1 / 2 ≤ |Real.sin θ| := by
      by_contra hcon
      push Not at hcon
      have a1 := sq_abs (Real.cos θ)
      have a2 := sq_abs (Real.sin θ)
      nlinarith [Real.sin_sq_add_cos_sq θ, abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
    have hr0 : 0 ≤ r := by linarith [abs_nonneg R0]
    rcases h1 with h1 | h1
    · have : ‖(r * Real.cos θ, r * Real.sin θ)‖ ≥ |r * Real.cos θ| := by
        simp [Prod.norm_def]
      rw [abs_mul, abs_of_nonneg hr0] at this
      nlinarith [le_abs_self R0]
    · have : ‖(r * Real.cos θ, r * Real.sin θ)‖ ≥ |r * Real.sin θ| := by
        simp [Prod.norm_def]
      rw [abs_mul, abs_of_nonneg hr0] at this
      nlinarith [le_abs_self R0]
  · intro p; exact (hB0 p).trans (le_max_left _ _)
  · intro θ r
    have hd : HasDerivAt (fun r : ℝ => f (r * Real.cos θ, r * Real.sin θ))
        (fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ)) r := by
      have h1 : HasDerivAt (fun r : ℝ => (r * Real.cos θ, r * Real.sin θ))
          (Real.cos θ, Real.sin θ) r := by
        have a := (hasDerivAt_id r).mul_const (Real.cos θ)
        have b := (hasDerivAt_id r).mul_const (Real.sin θ)
        simpa using a.prodMk b
      have h2 : HasFDerivAt f (fderiv ℝ f (r * Real.cos θ, r * Real.sin θ))
          (r * Real.cos θ, r * Real.sin θ) :=
        ((hf1.differentiable (by norm_num)) _).hasFDerivAt
      exact h2.comp_hasDerivAt r h1
    rw [hd.deriv]
    calc ‖fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ)‖
        ≤ ‖fderiv ℝ f (r * Real.cos θ, r * Real.sin θ)‖ * ‖(Real.cos θ, Real.sin θ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ B1 * 1 := by
          apply mul_le_mul (hB1 _) _ (norm_nonneg _) ((norm_nonneg _).trans (hB1 0))
          rw [Prod.norm_def]
          simp [abs_cos_le_one, abs_sin_le_one]
      _ ≤ max B1 0 := by rw [mul_one]; exact le_max_left _ _
  · intro θ
    exact hf1.comp (hcs θ)

lemma zero_null :
    volume {θ : ℝ | Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ) = 0} = 0 := by
  apply Set.Countable.measure_zero
  have hsub : {θ : ℝ | Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ) = 0} ⊆
      (Set.range (fun k : ℤ => (k : ℝ) * π) ∪ Set.range (fun k : ℤ => (2 * (k : ℝ) + 1) * π / 2))
        ∪ Set.range (fun k : ℤ => (k : ℝ) * π - π / 4) := by
    intro θ hθ
    simp only [mem_ofPred_eq] at hθ
    rcases mul_eq_zero.mp hθ with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; right
        obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
        exact ⟨k, hk.symm⟩
      · left; left
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
        exact ⟨k, hk⟩
    · right
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have : Real.cos θ + Real.sin θ = Real.sqrt 2 * Real.sin (θ + π / 4) := by
        rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
        linear_combination (-(Real.sin θ + Real.cos θ) / 2) * h2
      rw [this] at h
      have hs : Real.sin (θ + π / 4) = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h (by positivity)
        · exact h
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
      exact ⟨k, by linarith⟩
  refine Set.Countable.mono hsub ?_
  exact ((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _)

theorem OMA.solution : type_of% @OMA.S_mo_249224.main := by
  intro f hf hc
  obtain ⟨R, B0, B1, hR, hB0, hB1, hsupp, hbd, hbd1, hsm⟩ := smooth_data f hf hc
  have hfc : Continuous f := hf.continuous
  refine ⟨2 * (B0 + B1 * R) *
    ∫ θ in Ioo (-π) π, |Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ)| ^ (-(2 / 3 : ℝ)),
    fun lam hlam => ?_⟩
  set G : ℝ × ℝ → ℂ := fun q => (q.1 : ℂ) *
    Complex.exp (Complex.I * ((lam * (Real.cos q.2 * Real.sin q.2 * (Real.cos q.2 + Real.sin q.2))
      * q.1 ^ 3 : ℝ) : ℂ)) * f (q.1 * Real.cos q.2, q.1 * Real.sin q.2) with hG
  have hpol := integral_comp_polarCoord_symm
    (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((lam * (p.1 * p.2 * (p.1 + p.2)) : ℝ) : ℂ)) * f p)
  have hGeq : ∀ q : ℝ × ℝ, q.1 • (fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * ((lam * (p.1 * p.2 * (p.1 + p.2)) : ℝ) : ℂ)) * f p)
        (polarCoord.symm q) = G q := by
    intro q
    simp only [hG, polarCoord_symm_apply, Complex.real_smul]
    rw [show lam * (q.1 * Real.cos q.2 * (q.1 * Real.sin q.2) * (q.1 * Real.cos q.2 + q.1 * Real.sin q.2))
      = lam * (Real.cos q.2 * Real.sin q.2 * (Real.cos q.2 + Real.sin q.2)) * q.1 ^ 3 by ring]
    ring
  simp only [hGeq] at hpol
  rw [← hpol]
  have htar : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htar]
  have hGc : Continuous G := by
    simp only [hG]
    fun_prop
  have hGint : IntegrableOn G (Ioi (0:ℝ) ×ˢ Ioo (-π) π) := by
    have h1 : IntegrableOn G (Ioc (0:ℝ) R ×ˢ Ioo (-π) π) := by
      apply Measure.integrableOn_of_bounded (M := R * B0)
      · rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact (ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioo_lt_top).ne
      · exact hGc.aestronglyMeasurable
      · refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioo) (fun q hq => ?_)
        simp only [hG]
        rw [norm_mul, norm_mul, nexp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq.1.1, mul_one]
        exact mul_le_mul hq.1.2 (hbd _) (norm_nonneg _) hR.le
    refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) (fun q hq => ?_)
    have hRq : R ≤ q.1 := by
      by_contra hlt
      exact hq.2 ⟨⟨hq.1.1, (not_le.mp hlt).le⟩, hq.1.2⟩
    simp only [hG]
    rw [hsupp q.2 q.1 hRq, mul_zero]
  have hFub : ∫ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π, G q
      = ∫ θ in Ioo (-π) π, ∫ r in Ioi (0:ℝ), G (r, θ) := by
    have e : (volume : Measure (ℝ × ℝ)).restrict (Ioi (0:ℝ) ×ˢ Ioo (-π) π)
        = (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [e]
    exact integral_prod_symm G (by rw [← e]; exact hGint)
  rw [hFub]
  have hangI := ang_int.const_mul (2 * (B0 + B1 * R) * lam ^ (-(2 / 3 : ℝ)))
  have hae : ∀ᵐ θ ∂(volume : Measure ℝ),
      θ ∈ {θ : ℝ | Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ) = 0}ᶜ :=
    compl_mem_ae_iff.mpr zero_null
  calc ‖∫ θ in Ioo (-π) π, ∫ r in Ioi (0:ℝ), G (r, θ)‖
      ≤ ∫ θ in Ioo (-π) π, 2 * (B0 + B1 * R) * lam ^ (-(2 / 3 : ℝ)) *
          |Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ)| ^ (-(2 / 3 : ℝ)) := by
        apply norm_integral_le_of_norm_le hangI
        filter_upwards [ae_restrict_of_ae hae] with θ hθ
        simp only [mem_compl_iff, mem_ofPred_eq] at hθ
        have hrad := radial (fun r : ℝ => f (r * Real.cos θ, r * Real.sin θ)) (hsm θ) R B0 B1
          (lam * (Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ))) hR
          (mul_ne_zero hlam.ne' hθ) (fun r hr => hsupp θ r hr) (fun r _ _ => hbd _)
          (fun r _ _ => hbd1 θ r)
        refine hrad.trans (le_of_eq ?_)
        rw [abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg _)]
        ring
    _ = (2 * (B0 + B1 * R) *
          ∫ θ in Ioo (-π) π, |Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ)| ^ (-(2 / 3 : ℝ)))
          * lam ^ (-(2 / 3 : ℝ)) := by
        rw [show (fun θ : ℝ => 2 * (B0 + B1 * R) * lam ^ (-(2 / 3 : ℝ)) *
          |Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ)| ^ (-(2 / 3 : ℝ)))
          = fun θ => (2 * (B0 + B1 * R) * lam ^ (-(2 / 3 : ℝ))) *
          |Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ)| ^ (-(2 / 3 : ℝ)) from rfl,
          integral_const_mul]
        ring
