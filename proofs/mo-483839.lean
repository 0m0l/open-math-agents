import OMAStatements.S_mo_483839

open MeasureTheory

namespace Mo483839Proof

private noncomputable def tent (a t : ℝ) : ℝ := max 0 (1 - |t| / a)

private lemma tent_continuous {a : ℝ} : Continuous (tent a) :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const a))

private lemma tent_nonneg (a t : ℝ) : 0 ≤ tent a t := le_max_left _ _

private lemma tent_even (a t : ℝ) : tent a (-t) = tent a t := by
  simp [tent, abs_neg]

private lemma tent_eq_zero_of_le_abs {a t : ℝ} (ha : 0 < a) (ht : a ≤ |t|) : tent a t = 0 := by
  unfold tent
  rw [max_eq_left_iff]
  have : 1 ≤ |t| / a := (one_le_div ha).mpr ht
  linarith

private lemma tent_hasCompactSupport {a : ℝ} (ha : 0 < a) : HasCompactSupport (tent a) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a)) ?_
  intro t ht
  rw [Function.mem_support] at ht
  by_contra hnot
  apply ht
  apply tent_eq_zero_of_le_abs ha
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with h1 | h2
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

private noncomputable def tentHat (a u : ℝ) : ℝ :=
  if u = 0 then a else 4 * (Real.sin (a * u / 2)) ^ 2 / (a * u ^ 2)

private lemma tentHat_nonneg {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 ≤ tentHat a u := by
  unfold tentHat
  split_ifs
  · exact le_of_lt ha
  · positivity

private lemma tentHat_le {a : ℝ} (ha : 0 < a) (u : ℝ) : tentHat a u ≤ a := by
  unfold tentHat
  split_ifs with hu
  · exact le_rfl
  · have hsin : |Real.sin (a * u / 2)| ≤ |a * u / 2| := Real.abs_sin_le_abs
    have hsq : (Real.sin (a * u / 2)) ^ 2 ≤ (a * u / 2) ^ 2 := by
      have := sq_le_sq.mpr hsin
      simpa using this
    have hpos : 0 < a * u ^ 2 := mul_pos ha (sq_pos_of_ne_zero hu)
    rw [div_le_iff₀ hpos]
    nlinarith

private lemma tentHat_measurable {a : ℝ} : Measurable (tentHat a) := by
  unfold tentHat
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

private lemma tent_fourier {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ t : ℝ, Complex.exp ((u * t : ℝ) * Complex.I) * (tent a t : ℂ)) = (tentHat a u : ℂ) := by
  have hint_tent : Integrable (tent a) :=
    tent_continuous.integrable_of_hasCompactSupport (tent_hasCompactSupport ha)
  have hint_cos : Integrable (fun t : ℝ => Real.cos (u * t) * tent a t) := by
    refine hint_tent.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.cos (u * t)| * |tent a t| ≤ 1 * |tent a t| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = ‖tent a t‖ := by simp [Real.norm_eq_abs]
  have hint_sin : Integrable (fun t : ℝ => Real.sin (u * t) * tent a t) := by
    refine hint_tent.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.sin (u * t)| * |tent a t| ≤ 1 * |tent a t| :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = ‖tent a t‖ := by simp [Real.norm_eq_abs]
  have hsplit : (fun t : ℝ => Complex.exp ((u * t : ℝ) * Complex.I) * (tent a t : ℂ)) =
      fun t : ℝ => ((Real.cos (u * t) * tent a t : ℝ) : ℂ) +
        Complex.I * ((Real.sin (u * t) * tent a t : ℝ) : ℂ) := by
    ext t
    rw [Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [hsplit]
  trans ((∫ t : ℝ, ((Real.cos (u * t) * tent a t : ℝ) : ℂ)) +
      ∫ t : ℝ, Complex.I * ((Real.sin (u * t) * tent a t : ℝ) : ℂ))
  · exact integral_add hint_cos.ofReal (hint_sin.ofReal.const_mul Complex.I)
  rw [integral_const_mul]
  have hcos_c : (∫ t : ℝ, ((Real.cos (u * t) * tent a t : ℝ) : ℂ)) =
      Complex.ofReal (∫ t : ℝ, Real.cos (u * t) * tent a t) := integral_ofReal
  have hsin_c : (∫ t : ℝ, ((Real.sin (u * t) * tent a t : ℝ) : ℂ)) =
      Complex.ofReal (∫ t : ℝ, Real.sin (u * t) * tent a t) := integral_ofReal
  rw [hcos_c, hsin_c]
  have hsin_zero : (∫ t : ℝ, Real.sin (u * t) * tent a t) = 0 := by
    have hneg : (∫ t : ℝ, Real.sin (u * (-t)) * tent a (-t)) =
        ∫ t : ℝ, Real.sin (u * t) * tent a t := integral_neg_eq_self (fun t => Real.sin (u * t) * tent a t) volume
    have hneg2 : (∫ t : ℝ, Real.sin (u * (-t)) * tent a (-t)) =
        -(∫ t : ℝ, Real.sin (u * t) * tent a t) := by
      have : (fun t : ℝ => Real.sin (u * (-t)) * tent a (-t)) =
          fun t => -(Real.sin (u * t) * tent a t) := by
        ext t; rw [mul_neg, Real.sin_neg, tent_even, neg_mul]
      rw [this, integral_neg]
    linarith
  rw [hsin_zero, Complex.ofReal_zero, mul_zero, add_zero]
  congr 1
  -- Now evaluate ∫ t : ℝ, Real.cos (u * t) * tent a t = tentHat a u
  have hIcc : (∫ t : ℝ, Real.cos (u * t) * tent a t) =
      ∫ t in Set.Ioc (-a) a, Real.cos (u * t) * tent a t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    have hle : a ≤ |t| := by
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [tent_eq_zero_of_le_abs ha hle, mul_zero]
  rw [hIcc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  have hcont_ct : Continuous (fun t => Real.cos (u * t) * tent a t) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul tent_continuous
  have hsplit_int : (∫ t in (-a)..a, Real.cos (u * t) * tent a t) =
      (∫ t in (-a)..0, Real.cos (u * t) * tent a t) +
      (∫ t in (0 : ℝ)..a, Real.cos (u * t) * tent a t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_ct.intervalIntegrable _ _) (hcont_ct.intervalIntegrable _ _)).symm
  have hleft : (∫ t in (-a)..0, Real.cos (u * t) * tent a t) =
      ∫ t in (0 : ℝ)..a, Real.cos (u * t) * tent a t := by
    have := intervalIntegral.integral_comp_neg (f := fun t => Real.cos (u * t) * tent a t) (a := 0) (b := a)
    simp only [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_neg, Real.cos_neg, tent_even]
  rw [hsplit_int, hleft, ← two_mul]
  have hcongr : (∫ t in (0 : ℝ)..a, Real.cos (u * t) * tent a t) =
      ∫ t in (0 : ℝ)..a, Real.cos (u * t) * (1 - t / a) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le ha.le] at ht
    have h0 : 0 ≤ 1 - t / a := by
      have : t / a ≤ 1 := (div_le_one ha).mpr ht.2
      linarith
    simp [tent, abs_of_nonneg ht.1, max_eq_right h0]
  rw [hcongr]
  unfold tentHat
  split_ifs with hu
  · subst hu
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun x => x - x ^ 2 / (2 * a)) (Real.cos (0 * t) * (1 - t / a)) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * a))
          (1 - (2 * t ^ (2 - 1)) / (2 * a)) t :=
        (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const (2 * a))
      refine h1.congr_deriv ?_
      simp only [zero_mul, Real.cos_zero, one_mul]
      norm_num
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun x => Real.cos (0 * x) * (1 - x / a))).intervalIntegrable _ _)]
    field_simp
    ring
  · let Φ : ℝ → ℝ := fun x => (1 - x / a) * Real.sin (u * x) / u - Real.cos (u * x) / (a * u ^ 2)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt Φ (Real.cos (u * t) * (1 - t / a)) t := fun t _ => by
      have h1 : HasDerivAt (fun x => 1 - x / a) (0 - 1 / a) t :=
        (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const a)
      have h2 : HasDerivAt (fun x => Real.sin (u * x)) (Real.cos (u * t) * (u * 1)) t :=
        (Real.hasDerivAt_sin (u * t)).comp t ((hasDerivAt_id t).const_mul u)
      have h3 : HasDerivAt (fun x => Real.cos (u * x)) (-Real.sin (u * t) * (u * 1)) t :=
        (Real.hasDerivAt_cos (u * t)).comp t ((hasDerivAt_id t).const_mul u)
      have h4 := ((h1.mul h2).div_const u).sub (h3.div_const (a * u ^ 2))
      refine h4.congr_deriv ?_
      field_simp [ha.ne', hu]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun x => Real.cos (u * x) * (1 - x / a))).intervalIntegrable _ _)]
    dsimp only [Φ]
    have hcos : 1 - Real.cos (a * u) = 2 * (Real.sin (a * u / 2)) ^ 2 := by
      have h := Real.cos_two_mul' (a * u / 2)
      have h2 : 2 * (a * u / 2) = a * u := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (a * u / 2)
      linarith
    have hdiv : a / a = 1 := div_self ha.ne'
    rw [hdiv, sub_self, zero_mul, zero_div, zero_sub, zero_div, sub_zero, one_mul,
      mul_zero, Real.sin_zero, zero_div, zero_sub, Real.cos_zero, sub_neg_eq_add,
      mul_comm u a]
    have : 2 * (-(Real.cos (a * u) / (a * u ^ 2)) + 1 / (a * u ^ 2)) =
        2 * (1 - Real.cos (a * u)) / (a * u ^ 2) := by ring
    rw [this, hcos]
    ring

private lemma integral_exp_neg_one_add_I (t : ℝ) :
    (∫ s in Set.Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (1 + Complex.I * (t : ℂ)))) =
      (1 + Complex.I * (t : ℂ))⁻¹ := by
  have hz : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
  let f : ℝ → ℂ := fun s => -Complex.exp (-(s : ℂ) * (1 + Complex.I * (t : ℂ))) / (1 + Complex.I * (t : ℂ))
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (Complex.exp (-(s : ℂ) * (1 + Complex.I * (t : ℂ)))) s := fun s _ => by
    have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * (1 + Complex.I * (t : ℂ)))
        (-(1 + Complex.I * (t : ℂ))) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt.neg).mul_const (1 + Complex.I * (t : ℂ))
    have h2 := (Complex.hasDerivAt_exp _).comp s h1
    have h3 : HasDerivAt f
        (-(Complex.exp (-(s : ℂ) * (1 + Complex.I * (t : ℂ))) * -(1 + Complex.I * (t : ℂ))) /
          (1 + Complex.I * (t : ℂ))) s := (h2.neg).div_const (1 + Complex.I * (t : ℂ))
    exact h3.congr_deriv (by rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hz])
  have hcont : ContinuousAt f 0 := by
    dsimp only [f]
    fun_prop
  have hnorm : ∀ s : ℝ, ‖Complex.exp (-(s : ℂ) * (1 + Complex.I * (t : ℂ)))‖ = Real.exp (-s) := fun s => by
    rw [Complex.norm_exp]
    congr 1
    simp
  have hint : IntegrableOn (fun s : ℝ => Complex.exp (-(s : ℂ) * (1 + Complex.I * (t : ℂ)))) (Set.Ioi 0) := by
    have hexp : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    refine hexp.mono' (by fun_prop) (Filter.Eventually.of_forall fun s => ?_)
    rw [hnorm s]
  have htend : Filter.Tendsto f Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hfn : (fun s : ℝ => ‖f s‖) = fun s => Real.exp (-s) / ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ := by
      ext s
      dsimp only [f]
      rw [norm_div, norm_neg, hnorm s]
    rw [hfn]
    have h0 : Filter.Tendsto (fun s : ℝ => Real.exp (-s)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    simpa using h0.div_const ‖(1 : ℂ) + Complex.I * (t : ℂ)‖
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv hint htend
  rw [hval]
  simp [f, div_eq_mul_inv]

private lemma tent_div_fourier {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ t : ℝ, Complex.exp ((u * t : ℝ) * Complex.I) *
      ((tent a t : ℂ) / (1 + Complex.I * (t : ℂ)))) =
    Complex.ofReal (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * tentHat a (u - s)) := by
  let K : ℝ → ℝ → ℂ := fun s t =>
    Complex.exp ((u * t : ℝ) * Complex.I) * (tent a t : ℂ) *
      Complex.exp (-(s : ℂ) * (1 + Complex.I * (t : ℂ)))
  have hLHS : ∀ t : ℝ, Complex.exp ((u * t : ℝ) * Complex.I) *
      ((tent a t : ℂ) / (1 + Complex.I * (t : ℂ))) = ∫ s in Set.Ioi (0 : ℝ), K s t := fun t => by
    dsimp only [K]
    rw [integral_const_mul, integral_exp_neg_one_add_I, div_eq_mul_inv, mul_assoc]
  simp_rw [hLHS]
  have hint_prod : Integrable (Function.uncurry K) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have h1 : Integrable (fun s : ℝ => Real.exp (-s)) (volume.restrict (Set.Ioi 0)) := by
      simpa [IntegrableOn] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    have h2 : Integrable (fun t : ℝ => tent a t) volume :=
      tent_continuous.integrable_of_hasCompactSupport (tent_hasCompactSupport ha)
    have hprod : Integrable (fun p : ℝ × ℝ => Real.exp (-p.1) * tent a p.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := h1.mul_prod h2
    have hK_cont : Continuous (Function.uncurry K) := by
      dsimp only [Function.uncurry, K]
      refine ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_snd)).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp (tent_continuous.comp continuous_snd))).mul ?_
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul
          (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))
    refine hprod.mono' hK_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    · dsimp only [Function.uncurry, K]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg a p.2),
        Complex.norm_exp]
      have hre : (-(p.1 : ℂ) * (1 + Complex.I * (p.2 : ℂ))).re = -p.1 := by simp
      rw [hre, mul_comm]
  rw [← integral_integral_swap hint_prod]
  have hinner : ∀ s : ℝ, (∫ t : ℝ, K s t) = ((Real.exp (-s) * tentHat a (u - s) : ℝ) : ℂ) := fun s => by
    have hrew : (fun t : ℝ => K s t) = fun t =>
        (Real.exp (-s) : ℂ) * (Complex.exp (((u - s) * t : ℝ) * Complex.I) * (tent a t : ℂ)) := by
      ext t
      dsimp only [K]
      calc Complex.exp ((u * t : ℝ) * Complex.I) * (tent a t : ℂ) *
            Complex.exp (-(s : ℂ) * (1 + Complex.I * (t : ℂ)))
          = Complex.exp (-(s : ℂ) * (1 + Complex.I * (t : ℂ)) + (u * t : ℝ) * Complex.I) *
              (tent a t : ℂ) := by rw [Complex.exp_add]; ring
        _ = Complex.exp (((-s : ℝ) : ℂ) + ((u - s) * t : ℝ) * Complex.I) *
              (tent a t : ℂ) := by congr 2; push_cast; ring
        _ = (Real.exp (-s) : ℂ) * (Complex.exp (((u - s) * t : ℝ) * Complex.I) *
              (tent a t : ℂ)) := by rw [Complex.exp_add, Complex.ofReal_exp, mul_assoc]
    rw [hrew, integral_const_mul, tent_fourier ha (u - s), Complex.ofReal_mul]
  simp_rw [hinner]
  exact integral_ofReal

private lemma H1_lower (u : ℝ) :
    4 * Real.pi * Real.exp (-2 * Real.pi) / (10 * (8 + u ^ 2)) ≤
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * tentHat 1 (u - s) := by
  have hint_full : IntegrableOn (fun s : ℝ => Real.exp (-s) * tentHat 1 (u - s)) (Set.Ioi 0) := by
    have hexp : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    refine hexp.mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · exact ((Real.continuous_exp.comp continuous_neg).measurable.mul
        (tentHat_measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (tentHat_nonneg one_pos _)]
      calc Real.exp (-s) * tentHat 1 (u - s) ≤ Real.exp (-s) * 1 :=
            mul_le_mul_of_nonneg_left (tentHat_le one_pos _) (Real.exp_pos _).le
        _ = Real.exp (-s) := mul_one _
  have hsub : (∫ s in Set.Ioc (0 : ℝ) (2 * Real.pi), Real.exp (-s) * tentHat 1 (u - s)) ≤
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * tentHat 1 (u - s) := by
    refine setIntegral_mono_set hint_full ?_ (Filter.Eventually.of_forall fun s hs => hs.1)
    exact Filter.Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le (tentHat_nonneg one_pos _)
  let C : ℝ := Real.exp (-2 * Real.pi) / (|u| + 2 * Real.pi) ^ 2
  have hC_pos : 0 < (|u| + 2 * Real.pi) ^ 2 := sq_pos_of_pos (by positivity)
  have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      C * (4 * (Real.sin ((u - s) / 2)) ^ 2) ≤ Real.exp (-s) * tentHat 1 (u - s) := fun s hs => by
    have hexp_le : Real.exp (-2 * Real.pi) ≤ Real.exp (-s) :=
      Real.exp_le_exp.mpr (by linarith [hs.2])
    have htent_le : 4 * (Real.sin ((u - s) / 2)) ^ 2 / (|u| + 2 * Real.pi) ^ 2 ≤ tentHat 1 (u - s) := by
      unfold tentHat
      split_ifs with h0
      · rw [h0]; simp
      · rw [one_mul, one_mul]
        have habs : |u - s| ≤ |u| + 2 * Real.pi := by
          calc |u - s| ≤ |u| + |s| := abs_sub u s
            _ = |u| + s := by rw [abs_of_pos hs.1]
            _ ≤ |u| + 2 * Real.pi := by linarith [hs.2]
        have hsq : (u - s) ^ 2 ≤ (|u| + 2 * Real.pi) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at this
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_ne_zero h0) hsq
    calc C * (4 * (Real.sin ((u - s) / 2)) ^ 2)
        = Real.exp (-2 * Real.pi) * (4 * (Real.sin ((u - s) / 2)) ^ 2 / (|u| + 2 * Real.pi) ^ 2) := by
            dsimp only [C]; ring
      _ ≤ Real.exp (-s) * tentHat 1 (u - s) :=
            mul_le_mul hexp_le htent_le (by positivity) (Real.exp_pos _).le
  have hint_lo : IntegrableOn (fun s : ℝ => C * (4 * (Real.sin ((u - s) / 2)) ^ 2))
      (Set.Ioc 0 (2 * Real.pi)) :=
    (by fun_prop : Continuous _).integrableOn_Ioc
  have hint_hi : IntegrableOn (fun s : ℝ => Real.exp (-s) * tentHat 1 (u - s))
      (Set.Ioc 0 (2 * Real.pi)) :=
    hint_full.mono_set (fun s hs => hs.1)
  have hmono : (∫ s in Set.Ioc (0 : ℝ) (2 * Real.pi), C * (4 * (Real.sin ((u - s) / 2)) ^ 2)) ≤
      ∫ s in Set.Ioc (0 : ℝ) (2 * Real.pi), Real.exp (-s) * tentHat 1 (u - s) :=
    setIntegral_mono_on hint_lo hint_hi measurableSet_Ioc hpt
  have heval : (∫ s in Set.Ioc (0 : ℝ) (2 * Real.pi), C * (4 * (Real.sin ((u - s) / 2)) ^ 2)) =
      4 * Real.pi * C := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_const_mul]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x => 2 * x + 2 * Real.sin (u - x)) (4 * (Real.sin ((u - s) / 2)) ^ 2) s := fun s _ => by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      have h2 : HasDerivAt (fun x : ℝ => 2 * Real.sin (u - x)) (-2 * Real.cos (u - s)) s :=
        (((Real.hasDerivAt_sin (u - s)).comp s ((hasDerivAt_const s u).sub (hasDerivAt_id s))).const_mul 2).congr_deriv
          (by ring)
      exact (h1.add h2).congr_deriv (by
        have hcos := Real.cos_two_mul' ((u - s) / 2)
        have h2' : 2 * ((u - s) / 2) = u - s := by ring
        rw [h2'] at hcos
        have hsc := Real.sin_sq_add_cos_sq ((u - s) / 2)
        linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun x => 4 * (Real.sin ((u - x) / 2)) ^ 2)).intervalIntegrable _ _)]
    have hsin : Real.sin (u - 2 * Real.pi) = Real.sin u := Real.sin_sub_two_pi u
    rw [hsin]
    ring
  have hden : (|u| + 2 * Real.pi) ^ 2 ≤ 10 * (8 + u ^ 2) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith [sq_nonneg (|u| - 2 * Real.pi), Real.pi_pos]
  have h1 : 4 * Real.pi * Real.exp (-2 * Real.pi) / (10 * (8 + u ^ 2)) ≤ 4 * Real.pi * C := by
    dsimp only [C]
    rw [mul_div_assoc', mul_comm (4 * Real.pi)]
    have hnum : 0 ≤ Real.exp (-2 * Real.pi) * (4 * Real.pi) := by positivity
    exact div_le_div_of_nonneg_left hnum hC_pos hden
  linarith

private lemma Hhalf_upper (u : ℝ) :
    (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * tentHat (1 / 2) (u - s)) ≤ 72 / (8 + u ^ 2) := by
  have hpt_hat : ∀ v : ℝ, tentHat (1 / 2) v ≤ 16 / (16 + v ^ 2) := fun v => by
    by_cases hv : |v| ≤ 4
    · have h1 : tentHat (1 / 2) v ≤ 1 / 2 := tentHat_le (by norm_num) v
      have hsq : v ^ 2 ≤ 16 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hv 2
        rw [sq_abs] at this
        linarith
      have h2 : (1 : ℝ) / 2 ≤ 16 / (16 + v ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      exact h1.trans h2
    · push Not at hv
      have hv0 : v ≠ 0 := fun h => by subst h; simp at hv; linarith
      unfold tentHat
      rw [if_neg hv0]
      have hsin : (Real.sin (1 / 2 * v / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hsq : 16 ≤ v ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hv.le 2
        rw [sq_abs] at this
        linarith
      have h1 : 4 * (Real.sin (1 / 2 * v / 2)) ^ 2 / (1 / 2 * v ^ 2) ≤ 8 / v ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero hv0)]
        nlinarith
      have h2 : 8 / v ^ 2 ≤ 16 / (16 + v ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_ne_zero hv0) (by positivity)]
        linarith
      exact h1.trans h2
  have hint_full : IntegrableOn (fun s : ℝ => Real.exp (-s) * tentHat (1 / 2) (u - s)) (Set.Ioi 0) := by
    have hexp : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    refine hexp.mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · exact ((Real.continuous_exp.comp continuous_neg).measurable.mul
        (tentHat_measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (tentHat_nonneg (by norm_num) _)]
      calc Real.exp (-s) * tentHat (1 / 2) (u - s) ≤ Real.exp (-s) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (tentHat_le (by norm_num) _) (Real.exp_pos _).le
        _ ≤ Real.exp (-s) := by linarith [Real.exp_pos (-s)]
  let r : ℝ := |u| / 2
  have hr : 0 ≤ r := by positivity
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 r ∪ Set.Ioi r := (Set.Ioc_union_Ioi_eq_Ioi hr).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) r) (Set.Ioi r) := Set.Ioc_disjoint_Ioi_same
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (hint_full.mono_set (fun s hs => hs.1))
    (hint_full.mono_set (fun s hs => lt_of_le_of_lt hr hs))]
  -- Bound part 1: Ioc 0 r
  have hexp_int : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hexp_val : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s)) = 1 := by
    have := integral_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
    simpa using this
  have hpart1 : (∫ s in Set.Ioc (0 : ℝ) r, Real.exp (-s) * tentHat (1 / 2) (u - s)) ≤
      64 / (8 + u ^ 2) := by
    have hpt1 : ∀ s ∈ Set.Ioc (0 : ℝ) r,
        Real.exp (-s) * tentHat (1 / 2) (u - s) ≤ Real.exp (-s) * (64 / (8 + u ^ 2)) := fun s hs => by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have habs : |u| / 2 ≤ |u - s| := by
        have htri : |u| ≤ |u - s| + |s| := by
          have := abs_add_le (u - s) s
          simpa using this
        rw [abs_of_pos hs.1] at htri
        have hs2 : s ≤ |u| / 2 := hs.2
        linarith
      have hsq : u ^ 2 / 4 ≤ (u - s) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ |u| / 2) habs 2
        rw [sq_abs, div_pow, sq_abs] at this
        linarith
      calc tentHat (1 / 2) (u - s) ≤ 16 / (16 + (u - s) ^ 2) := hpt_hat (u - s)
        _ ≤ 64 / (8 + u ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    calc (∫ s in Set.Ioc (0 : ℝ) r, Real.exp (-s) * tentHat (1 / 2) (u - s))
        ≤ ∫ s in Set.Ioc (0 : ℝ) r, Real.exp (-s) * (64 / (8 + u ^ 2)) :=
            setIntegral_mono_on (hint_full.mono_set (fun s hs => hs.1))
              ((hexp_int.mono_set (fun s hs => hs.1)).mul_const _) measurableSet_Ioc hpt1
      _ = (∫ s in Set.Ioc (0 : ℝ) r, Real.exp (-s)) * (64 / (8 + u ^ 2)) := integral_mul_const _ _
      _ ≤ (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s)) * (64 / (8 + u ^ 2)) :=
            mul_le_mul_of_nonneg_right
              (setIntegral_mono_set hexp_int (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le)
                (Filter.Eventually.of_forall fun s hs => hs.1))
              (by positivity)
      _ = 64 / (8 + u ^ 2) := by rw [hexp_val, one_mul]
  -- Bound part 2: Ioi r
  have hpart2 : (∫ s in Set.Ioi r, Real.exp (-s) * tentHat (1 / 2) (u - s)) ≤ 8 / (8 + u ^ 2) := by
    have hexp_r : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi r) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) r
    have hpt2 : ∀ s ∈ Set.Ioi r, Real.exp (-s) * tentHat (1 / 2) (u - s) ≤ Real.exp (-s) := fun s _ => by
      calc Real.exp (-s) * tentHat (1 / 2) (u - s) ≤ Real.exp (-s) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (tentHat_le (by norm_num) _) (Real.exp_pos _).le
        _ ≤ Real.exp (-s) := by linarith [Real.exp_pos (-s)]
    have hexp_r_val : (∫ s in Set.Ioi r, Real.exp (-s)) = Real.exp (-r) := by
      have := integral_exp_mul_Ioi (a := -1) (by norm_num) r
      simpa using this
    have hexp_bound : Real.exp (-r) ≤ 8 / (8 + u ^ 2) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos r) (by positivity)]
      have hsum := Real.sum_le_exp_of_nonneg hr 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hr2 : r ^ 2 = u ^ 2 / 4 := by dsimp only [r]; rw [div_pow, sq_abs]; norm_num
      nlinarith
    calc (∫ s in Set.Ioi r, Real.exp (-s) * tentHat (1 / 2) (u - s))
        ≤ ∫ s in Set.Ioi r, Real.exp (-s) :=
            setIntegral_mono_on (hint_full.mono_set (fun s hs => lt_of_le_of_lt hr hs))
              hexp_r measurableSet_Ioi hpt2
      _ = Real.exp (-r) := hexp_r_val
      _ ≤ 8 / (8 + u ^ 2) := hexp_bound
  have hsum_eq : 64 / (8 + u ^ 2) + 8 / (8 + u ^ 2) = 72 / (8 + u ^ 2) := by ring
  linarith

end Mo483839Proof

open Mo483839Proof in
theorem OMA.solution : type_of% @OMA.S_mo_483839.main := by
  let c : ℝ := 4 * Real.pi * Real.exp (-2 * Real.pi) / 720
  have hc_pos : 0 < c := by positivity
  let g : ℝ → ℝ := fun t => tent 1 t - c * tent (1 / 2) t
  let F : ℝ → ℂ := fun t => (g t : ℂ) / (1 + Complex.I * (t : ℂ))
  have hdenom_ne : ∀ t : ℝ, (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := fun t h => by
    have := congr_arg Complex.re h
    simp at this
  have hg_cont : Continuous g := tent_continuous.sub (continuous_const.mul tent_continuous)
  have hg_cs : HasCompactSupport g :=
    (tent_hasCompactSupport one_pos).sub ((tent_hasCompactSupport (by norm_num)).mul_left)
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · -- Continuous F
    exact (Complex.continuous_ofReal.comp hg_cont).div (by fun_prop) hdenom_ne
  · -- HasCompactSupport F
    refine HasCompactSupport.of_support_subset_isCompact hg_cs ?_
    intro t ht
    rw [Function.mem_support] at ht
    apply subset_tsupport g
    rw [Function.mem_support]
    intro h0
    apply ht
    simp [F, h0]
  · -- Nice F
    intro u
    let H1 : ℝ := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * tentHat 1 (u - s)
    let H2 : ℝ := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * tentHat (1 / 2) (u - s)
    refine ⟨H1 - c * H2, ?_, ?_⟩
    · have h1 := H1_lower u
      have h2 := Hhalf_upper u
      have hpos : 0 < 8 + u ^ 2 := by positivity
      have hmul : c * (72 / (8 + u ^ 2)) =
          4 * Real.pi * Real.exp (-2 * Real.pi) / (10 * (8 + u ^ 2)) := by
        dsimp only [c]; field_simp; ring
      nlinarith
    · have hcont_exp : Continuous (fun t : ℝ => Complex.exp ((u * t : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
      have hint1 : Integrable (fun t : ℝ => Complex.exp ((u * t : ℝ) * Complex.I) *
          ((tent 1 t : ℂ) / (1 + Complex.I * (t : ℂ)))) := by
        have hcont1 : Continuous (fun t : ℝ => (tent 1 t : ℂ) / (1 + Complex.I * (t : ℂ))) :=
          (Complex.continuous_ofReal.comp tent_continuous).div (by fun_prop) hdenom_ne
        refine (hcont1.integrable_of_hasCompactSupport ?_).norm.mono'
          (hcont_exp.mul hcont1).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ?_)
        · refine HasCompactSupport.of_support_subset_isCompact (tent_hasCompactSupport one_pos) ?_
          intro t ht
          apply subset_tsupport (tent 1)
          rw [Function.mem_support] at ht ⊢
          intro h0; exact ht (by rw [h0]; simp)
        · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hint2 : Integrable (fun t : ℝ => Complex.exp ((u * t : ℝ) * Complex.I) *
          ((tent (1 / 2) t : ℂ) / (1 + Complex.I * (t : ℂ)))) := by
        have hcont2 : Continuous (fun t : ℝ => (tent (1 / 2) t : ℂ) / (1 + Complex.I * (t : ℂ))) :=
          (Complex.continuous_ofReal.comp tent_continuous).div (by fun_prop) hdenom_ne
        refine (hcont2.integrable_of_hasCompactSupport ?_).norm.mono'
          (hcont_exp.mul hcont2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ?_)
        · refine HasCompactSupport.of_support_subset_isCompact (tent_hasCompactSupport (a := 1 / 2) (by norm_num)) ?_
          intro t ht
          apply subset_tsupport (tent (1 / 2))
          rw [Function.mem_support] at ht ⊢
          intro h0; exact ht (by rw [h0]; simp)
        · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hsplit : (fun t : ℝ => Complex.exp ((u * t : ℝ) * Complex.I) * F t) =
          fun t => Complex.exp ((u * t : ℝ) * Complex.I) * ((tent 1 t : ℂ) / (1 + Complex.I * (t : ℂ))) -
            (c : ℂ) * (Complex.exp ((u * t : ℝ) * Complex.I) *
              ((tent (1 / 2) t : ℂ) / (1 + Complex.I * (t : ℂ)))) := by
        ext t; dsimp only [F, g]; push_cast; ring
      rw [hsplit, integral_sub hint1 (hint2.const_mul _), integral_const_mul,
        tent_div_fourier one_pos u, tent_div_fourier (a := 1 / 2) (by norm_num) u,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  · -- F t * (1 + I * t) is real
    intro t
    refine ⟨g t, ?_⟩
    dsimp only [F]
    exact div_mul_cancel₀ _ (hdenom_ne t)
  · -- ¬ Nice (fun t => F t * (1 + I * t))
    intro hnice
    obtain ⟨r, hr0, hr_eq⟩ := hnice (2 * Real.pi)
    have hsimp : (fun t : ℝ => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) *
        (F t * (1 + Complex.I * (t : ℂ)))) =
        fun t => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) * (tent 1 t : ℂ) -
          (c : ℂ) * (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) * (tent (1 / 2) t : ℂ)) := by
      ext t
      have hfg : F t * (1 + Complex.I * (t : ℂ)) = (g t : ℂ) := div_mul_cancel₀ _ (hdenom_ne t)
      rw [hfg]
      dsimp only [g]
      push_cast
      ring
    have hcont_exp : Continuous (fun t : ℝ => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    have hint1 : Integrable (fun t : ℝ => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) * (tent 1 t : ℂ)) := by
      refine (tent_continuous.integrable_of_hasCompactSupport (tent_hasCompactSupport one_pos)).norm.mono'
        (hcont_exp.mul (Complex.continuous_ofReal.comp tent_continuous)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have hint2 : Integrable (fun t : ℝ => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) * (tent (1 / 2) t : ℂ)) := by
      refine (tent_continuous.integrable_of_hasCompactSupport
        (tent_hasCompactSupport (a := 1 / 2) (by norm_num))).norm.mono'
        (hcont_exp.mul (Complex.continuous_ofReal.comp tent_continuous)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    rw [hsimp, integral_sub hint1 (hint2.const_mul _), integral_const_mul,
      tent_fourier one_pos (2 * Real.pi), tent_fourier (by norm_num) (2 * Real.pi)] at hr_eq
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hhat1 : tentHat 1 (2 * Real.pi) = 0 := by
      unfold tentHat
      rw [if_neg h2pi_ne]
      have : 1 * (2 * Real.pi) / 2 = Real.pi := by ring
      rw [this, Real.sin_pi]
      simp
    have hhat2 : tentHat (1 / 2) (2 * Real.pi) = 2 / Real.pi ^ 2 := by
      unfold tentHat
      rw [if_neg h2pi_ne]
      have : 1 / 2 * (2 * Real.pi) / 2 = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two]
      field_simp
      ring
    rw [hhat1, hhat2] at hr_eq
    have hre := congr_arg Complex.re hr_eq
    simp only [Complex.ofReal_zero, zero_sub, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hneg : -(c * (2 / Real.pi ^ 2)) < 0 := by
      have : 0 < c * (2 / Real.pi ^ 2) := by positivity
      linarith
    linarith
