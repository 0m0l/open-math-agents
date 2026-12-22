import OMAStatements.S_mo_120742

open Complex Filter Topology MeasureTheory Set

namespace OMA.Aux120742

noncomputable def bb (n : ℕ) : ℝ := 8 / 2 ^ n
def NN (n : ℕ) : ℕ := 4 ^ (n + 1)
noncomputable def term (n : ℕ) (z : ℂ) : ℂ := (bb n : ℂ) * ((1 + z ^ NN n) / (1 - z ^ NN n))
noncomputable def H (z : ℂ) : ℂ := ∑' n, term n z
noncomputable def θ (z : ℂ) : ℂ := z * Complex.exp (- H z)

lemma bb_pos (n : ℕ) : 0 < bb n := by unfold bb; positivity

lemma bb_summable : Summable bb := by
  have := (summable_geometric_two).mul_left 8
  refine this.congr (fun n => ?_)
  simp [bb, div_eq_mul_inv, inv_pow]

lemma NN_pos (n : ℕ) : 1 ≤ NN n := Nat.one_le_pow _ _ (by norm_num)

lemma re_frac (u : ℂ) : ((1 + u) / (1 - u)).re = (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma norm_term_le (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    ‖term n z‖ ≤ bb n * (2 / (1 - ‖z‖)) := by
  have hN := NN_pos n
  have hu : ‖z‖ ^ NN n ≤ ‖z‖ :=
    pow_le_of_le_one (norm_nonneg _) hz.le (by omega)
  have h1 : ‖1 + z ^ NN n‖ ≤ 2 := by
    calc ‖1 + z ^ NN n‖ ≤ ‖(1:ℂ)‖ + ‖z ^ NN n‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one, norm_pow]; linarith
  have h2 : 1 - ‖z‖ ≤ ‖1 - z ^ NN n‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z ^ NN n)
    simp at this; linarith
  have hpos : 0 < 1 - ‖z‖ := by linarith
  rw [term, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (bb_pos n).le]
  apply mul_le_mul_of_nonneg_left _ (bb_pos n).le
  rw [div_le_div_iff₀ (by linarith) hpos]
  nlinarith [norm_nonneg (1 + z ^ NN n)]

lemma term_re_nonneg (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) : 0 ≤ (term n z).re := by
  rw [term, Complex.re_ofReal_mul, re_frac]
  apply mul_nonneg (bb_pos n).le
  apply div_nonneg _ (sq_nonneg _)
  have : ‖z ^ NN n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz.le
  nlinarith [norm_nonneg (z ^ NN n)]

lemma summable_term (z : ℂ) (hz : ‖z‖ < 1) : Summable (fun n => term n z) :=
  Summable.of_norm_bounded ((bb_summable.mul_right (2 / (1 - ‖z‖)))) (fun n => norm_term_le n z hz)

lemma H_re (z : ℂ) (hz : ‖z‖ < 1) : (H z).re = ∑' n, (term n z).re :=
  Complex.re_tsum (summable_term z hz)

lemma summable_term_re (z : ℂ) (hz : ‖z‖ < 1) : Summable (fun n => (term n z).re) :=
  (Complex.reCLM.summable (summable_term z hz))

lemma H_re_lower (z : ℂ) (hz : ‖z‖ < 1) : Real.sqrt (1 - ‖z‖ ^ 2) ≤ (H z).re := by
  set s := 1 - ‖z‖ ^ 2 with hs
  have hs0 : 0 < s := by nlinarith [norm_nonneg z]
  have hs1 : s ≤ 1 := by nlinarith [norm_nonneg z]
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 / s) (y := (4:ℝ))
    (by rw [le_div_iff₀ hs0]; linarith) (by norm_num)
  rw [H_re z hz]
  refine le_trans ?_ ((summable_term_re z hz).le_tsum n (fun j _ => term_re_nonneg j z hz))
  -- lower bound on term n
  have hsq : Real.sqrt s ≤ 1 / 2 ^ n := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [le_div_iff₀ hs0] at hn1
    have h4 : ((2:ℝ) ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, pow_mul']; norm_num
    rw [div_pow, one_pow, h4, le_div_iff₀ (by positivity)]
    linarith
  have hu : ‖z ^ NN n‖ ^ 2 ≤ 1 / 2 := by
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul]
    have h1 : ‖z‖ ^ 2 = 1 - s := by rw [hs]; ring
    rw [h1]
    have h2 : (1 - s) ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have h3 : (1 - s) ^ NN n ≤ Real.exp (-s) ^ NN n :=
      pow_le_pow_left₀ (by linarith) h2 _
    rw [← Real.exp_nat_mul] at h3
    have h4 : (1:ℝ) ≤ (NN n : ℝ) * s := by
      rw [div_lt_iff₀ hs0] at hn2
      simp [NN]; linarith
    have h5 : Real.exp (↑(NN n) * -s) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_neg_one_lt_half]
  rw [term, Complex.re_ofReal_mul, re_frac]
  have hd : ‖1 - z ^ NN n‖ ^ 2 ≤ 4 := by
    have : ‖1 - z ^ NN n‖ ≤ 2 := by
      calc ‖1 - z ^ NN n‖ ≤ ‖(1:ℂ)‖ + ‖z ^ NN n‖ := norm_sub_le _ _
        _ ≤ 2 := by
          have : ‖z ^ NN n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz.le
          rw [norm_one]; linarith
    nlinarith [norm_nonneg (1 - z ^ NN n)]
  have hdpos : 0 < ‖1 - z ^ NN n‖ ^ 2 := by
    have : z ^ NN n ≠ 1 := by
      intro h
      have := congrArg norm h
      rw [norm_pow] at this
      have : ‖z‖ ^ NN n < 1 := pow_lt_one₀ (norm_nonneg _) hz (by have := NN_pos n; omega)
      simp_all
    have : 1 - z ^ NN n ≠ 0 := sub_ne_zero.2 (Ne.symm this)
    positivity
  have : (1 - ‖z ^ NN n‖ ^ 2) / ‖1 - z ^ NN n‖ ^ 2 ≥ (1/2) / 4 := by
    rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hdpos]
    nlinarith
  calc Real.sqrt s ≤ 1 / 2 ^ n := hsq
    _ = bb n * ((1/2)/4) := by unfold bb; field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left this (bb_pos n).le

lemma one_sub_pow_ne (w : ℂ) (hw : ‖w‖ < 1) (n : ℕ) : 1 - w ^ NN n ≠ 0 := by
  intro h
  have h' : w ^ NN n = 1 := by linear_combination -h
  have := congrArg norm h'
  rw [norm_pow, norm_one] at this
  have : ‖w‖ ^ NN n < 1 := pow_lt_one₀ (norm_nonneg _) hw (by have := NN_pos n; omega)
  linarith

lemma H_diffAt (z : ℂ) (hz : ‖z‖ < 1) : DifferentiableAt ℂ H z := by
  set R := (1 + ‖z‖) / 2 with hR
  have hR1 : R < 1 := by rw [hR]; linarith
  have hzR : ‖z‖ < R := by rw [hR]; linarith
  have hd : DifferentiableOn ℂ (fun w => ∑' n, term n w) (Metric.ball 0 R) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (bb_summable.mul_right (2 / (1 - R))) _ Metric.isOpen_ball
    · intro n w hw
      rw [mem_ball_zero_iff] at hw
      refine (norm_term_le n w (by linarith)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (bb_pos n).le
      apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    · intro n w hw
      rw [mem_ball_zero_iff] at hw
      unfold term
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.const_mul
      apply DifferentiableAt.div (by fun_prop) (by fun_prop)
      exact one_sub_pow_ne w (by linarith) n
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact hzR))

lemma key_ineq (ρ : ℝ) (v : ℂ) (h0 : 0 ≤ ρ) (_h1 : ρ ≤ 1) (hv : ‖v‖ = 1) :
    ‖1 - v‖ ≤ 2 * ‖1 - (ρ:ℂ) * v‖ := by
  have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
    have := Complex.sq_norm v
    rw [hv, Complex.normSq_apply] at this; nlinarith
  have e1 : ‖1 - v‖ ^ 2 = (1 - v.re) ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have e2 : ‖1 - (ρ:ℂ) * v‖ ^ 2 = (1 - ρ * v.re) ^ 2 + (ρ * v.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ha1 : v.re ≤ 1 := by nlinarith [sq_nonneg v.im, sq_nonneg (v.re - 1)]
  have ha2 : -1 ≤ v.re := by nlinarith [sq_nonneg v.im, sq_nonneg (v.re + 1)]
  have key : ‖1 - v‖ ^ 2 ≤ (2 * ‖1 - (ρ:ℂ) * v‖) ^ 2 := by
    rw [mul_pow, e1, e2]
    rcases le_or_gt (-1/2) v.re with h | h
    · nlinarith [sq_nonneg (ρ - v.re), mul_nonneg (sub_nonneg.2 ha1) (by linarith : (0:ℝ) ≤ 1 + 2 * v.re)]
    · nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ -v.re)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key

lemma bound_lemma (n : ℕ) (ρ : ℝ) (v : ℂ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hv : ‖v‖ = 1) (hv1 : v ≠ 1) :
    ‖(bb n : ℂ) * ((1 + (ρ:ℂ) * v) / (1 - (ρ:ℂ) * v))‖ ≤ 4 * (bb n / ‖1 - v‖) := by
  have hk := key_ineq ρ v h0 h1 hv
  have hpos : 0 < ‖1 - v‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hv1))
  have hpos2 : 0 < ‖1 - (ρ:ℂ) * v‖ := by linarith
  have hnum : ‖1 + (ρ:ℂ) * v‖ ≤ 2 := by
    calc ‖1 + (ρ:ℂ) * v‖ ≤ ‖(1:ℂ)‖ + ‖(ρ:ℂ) * v‖ := norm_add_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_mul, hv, Complex.norm_real, Real.norm_of_nonneg h0]; linarith
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (bb_pos n).le]
  rw [show 4 * (bb n / ‖1 - v‖) = bb n * (4 / ‖1 - v‖) by ring]
  apply mul_le_mul_of_nonneg_left _ (bb_pos n).le
  rw [div_le_div_iff₀ hpos2 hpos]
  nlinarith [norm_nonneg (1 + (ρ:ℂ) * v)]

lemma norm_exp_tI (t : ℝ) : ‖Complex.exp (t * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t

lemma radial (t : ℝ) (hne : ∀ n, Complex.exp (t * I) ^ NN n ≠ 1)
    (hs : Summable (fun n => bb n / ‖1 - Complex.exp (t * I) ^ NN n‖)) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ Tendsto (fun r : ℝ => θ (r * Complex.exp (t * I)))
      (𝓝[<] 1) (𝓝 l) := by
  set ω := Complex.exp (t * I) with hω
  have hω1 : ‖ω‖ = 1 := norm_exp_tI t
  have hvN : ∀ n, ‖ω ^ NN n‖ = 1 := fun n => by rw [norm_pow, hω1, one_pow]
  have hsum4 : Summable (fun n => 4 * (bb n / ‖1 - ω ^ NN n‖)) := hs.mul_left 4
  have hbd : ∀ n, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      ‖term n ((ρ:ℂ) * ω)‖ ≤ 4 * (bb n / ‖1 - ω ^ NN n‖) := by
    intro n ρ h0 h1
    have := bound_lemma n (ρ ^ NN n) (ω ^ NN n) (by positivity) (pow_le_one₀ h0 h1) (hvN n) (hne n)
    unfold term
    rw [mul_pow, ← Complex.ofReal_pow]
    exact this
  have hsumω : Summable (fun n => term n ω) := by
    refine Summable.of_norm_bounded hsum4 (fun n => ?_)
    have := hbd n 1 zero_le_one le_rfl
    simpa using this
  have hH : Tendsto (fun r : ℝ => H ((r:ℂ) * ω)) (𝓝[<] 1) (𝓝 (H ω)) := by
    unfold H
    apply tendsto_tsum_of_dominated_convergence hsum4
    · intro n
      have hc : ContinuousAt (term n) ω := by
        unfold term
        apply ContinuousAt.mul continuousAt_const
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        exact sub_ne_zero.2 (Ne.symm (hne n))
      have hc2 : ContinuousAt (fun r : ℝ => (r:ℂ) * ω) 1 := by fun_prop
      have := (ContinuousAt.comp (g := term n) (by simpa using hc) hc2).tendsto
      have h3 : (term n ∘ fun r : ℝ => (r:ℂ) * ω) 1 = term n ω := by simp
      rw [h3] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr n
      exact hbd n r hr.1.le hr.2.le
  refine ⟨ω * Complex.exp (- H ω), ?_, ?_⟩
  · rw [norm_mul, hω1, Complex.norm_exp, one_mul, Complex.neg_re, Real.exp_eq_one_iff, neg_eq_zero]
    unfold H
    rw [Complex.re_tsum hsumω]
    convert tsum_zero with n
    rw [term, Complex.re_ofReal_mul, re_frac, hvN n]
    simp
  · unfold θ
    apply Tendsto.mul
    · have hc2 : Continuous (fun r : ℝ => (r:ℂ) * ω) := by fun_prop
      have := (hc2.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using this
    · exact (Complex.continuous_exp.tendsto _).comp hH.neg

lemma theta_bound (z : ℂ) (hz : ‖z‖ < 1) :
    ‖θ z‖ ^ 2 ≤ 1 - Real.sqrt (1 - ‖z‖ ^ 2) := by
  have hF := H_re_lower z hz
  set q := Real.sqrt (1 - ‖z‖ ^ 2) with hq
  have hs0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hq2 : q ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt hs0
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := by nlinarith [norm_nonneg z]
  unfold θ
  rw [norm_mul, Complex.norm_exp, Complex.neg_re, mul_pow]
  have hE : Real.exp (-(H z).re) ^ 2 * (1 + q) ≤ 1 := by
    have h1 : Real.exp (-(H z).re) ≤ Real.exp (-q) := Real.exp_le_exp.2 (by linarith)
    have h2 : 1 + q ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
    have h3 : Real.exp (-q) * Real.exp q = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp (-(H z).re) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    have h5 : 0 ≤ Real.exp (-(H z).re) := (Real.exp_pos _).le
    nlinarith [mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le, mul_le_mul_of_nonneg_left h4 h5]
  have hz2 : ‖z‖ ^ 2 = (1 - q) * (1 + q) := by nlinarith
  rw [hz2]
  nlinarith [mul_le_mul_of_nonneg_left hE (by linarith : (0:ℝ) ≤ 1 - q)]

instance factTwoPi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable def hfun (x : AddCircle (2 * Real.pi)) : ENNReal :=
  ENNReal.ofReal ‖1 - ((AddCircle.toCircle x : Circle) : ℂ)‖ ^ (-(1/2 : ℝ))

lemma hfun_meas : Measurable hfun := by
  unfold hfun
  exact ((continuous_const.sub (continuous_subtype_val.comp
    AddCircle.continuous_toCircle)).norm.measurable.ennreal_ofReal.pow_const _)

lemma hfun_coe (t : ℝ) : hfun (t : AddCircle (2 * Real.pi)) =
    ENNReal.ofReal ‖1 - Complex.exp (t * I)‖ ^ (-(1/2:ℝ)) := by
  unfold hfun
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have : 2 * Real.pi / (2 * Real.pi) * t = t := by field_simp
  rw [this]

lemma hfun_coe_nsmul (N : ℕ) (t : ℝ) : hfun (N • (t : AddCircle (2 * Real.pi))) =
    ENNReal.ofReal ‖1 - Complex.exp (t * I) ^ N‖ ^ (-(1/2:ℝ)) := by
  rw [← AddCircle.coe_nsmul, hfun_coe, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc, Complex.exp_nat_mul]

lemma sin_half_lower (a : ℝ) (ha1 : -Real.pi < a) (ha2 : a ≤ Real.pi) :
    |a| / Real.pi ≤ |Real.sin (a / 2)| := by
  have hpi := Real.pi_pos
  rcases le_or_gt 0 a with h | h
  · have := Real.mul_le_sin (x := a / 2) (by linarith) (by linarith)
    rw [abs_of_nonneg h, abs_of_nonneg (by nlinarith [div_pos two_pos hpi])]
    have e : 2 / Real.pi * (a / 2) = a / Real.pi := by field_simp
    linarith
  · have := Real.sin_le_mul (x := a / 2) (by linarith) (by linarith)
    have hs : Real.sin (a / 2) ≤ 0 := by
      have : 2 / Real.pi * (a / 2) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    rw [abs_of_neg h, abs_of_nonpos hs]
    have e : 2 / Real.pi * (a / 2) = a / Real.pi := by field_simp
    rw [neg_div]
    linarith

lemma D_lower (a : ℝ) (ha1 : -Real.pi < a) (ha2 : a ≤ Real.pi) :
    2 / Real.pi * |a| ≤ ‖1 - Complex.exp (a * I)‖ := by
  rw [norm_sub_rev, mul_comm (a:ℂ) I, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have := sin_half_lower a ha1 ha2
  have e : 2 / Real.pi * |a| = 2 * (|a| / Real.pi) := by ring
  rw [e]; linarith

lemma integrable_g : IntegrableOn (fun a : ℝ => (2 / Real.pi) ^ (-(1/2:ℝ)) * |a| ^ (-(1/2:ℝ)))
    (Ioc (-Real.pi) Real.pi) := by
  have hpi := Real.pi_pos
  have hpos : IntegrableOn (fun a : ℝ => a ^ (-(1/2:ℝ))) (Icc 0 Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpi.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hpos' : IntegrableOn (fun a : ℝ => |a| ^ (-(1/2:ℝ))) (Icc 0 Real.pi) := by
    refine hpos.congr_fun (fun a ha => ?_) measurableSet_Icc
    simp only
    rw [abs_of_nonneg ha.1]
  have hneg : IntegrableOn (fun a : ℝ => |a| ^ (-(1/2:ℝ))) (Icc (-Real.pi) 0) := by
    have := hpos'.comp_neg
    simp only [abs_neg, Set.neg_Icc, neg_zero] at this
    exact this
  have hu := (hneg.union hpos').mono_set (show Ioc (-Real.pi) Real.pi ⊆
      Icc (-Real.pi) 0 ∪ Icc 0 Real.pi by
    intro a ha
    rcases le_or_gt a 0 with h | h
    · exact Or.inl ⟨ha.1.le, h⟩
    · exact Or.inr ⟨h.le, ha.2⟩)
  exact hu.const_mul _

lemma hfun_lint : ∫⁻ x, hfun x ≠ ⊤ := by
  have hpi := Real.pi_pos
  rw [← AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi) hfun]
  have e : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [e]
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ integrable_g.lintegral_lt_top
  apply lintegral_mono_ae
  have h0 : ∀ᵐ a : ℝ ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), a ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h0] with a ha ha0
  rw [hfun_coe]
  have hD := D_lower a ha.1 ha.2
  have hga : 0 < 2 / Real.pi * |a| := by positivity
  rw [ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le hga hD)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.mul_rpow (by positivity) (abs_nonneg a)]
  exact Real.rpow_le_rpow_of_nonpos hga hD (by norm_num)

noncomputable def qq : ℝ := 1 / Real.sqrt 2

lemma qq_nonneg : 0 ≤ qq := by unfold qq; positivity

lemma qq_lt_one : qq < 1 := by
  unfold qq
  have : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [div_lt_one (by linarith)]; exact this

lemma qq_sq : qq ^ 2 = 1 / 2 := by
  unfold qq; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

noncomputable def Gfun (t : ℝ) : ENNReal :=
  ∑' n, ENNReal.ofReal (qq ^ n) * hfun ((NN n) • (t : AddCircle (2 * Real.pi)))

lemma meas_term (n : ℕ) : Measurable (fun t : ℝ => hfun ((NN n) • (t : AddCircle (2 * Real.pi)))) := by
  have : (fun t : ℝ => hfun ((NN n) • (t : AddCircle (2 * Real.pi)))) =
      (fun x => hfun (NN n • x)) ∘ (fun t : ℝ => (t : AddCircle (2 * Real.pi))) := rfl
  rw [this]
  apply Measurable.comp
  · exact hfun_meas.comp (continuous_const_smul _).measurable
  · exact (AddCircle.continuous_mk' (2 * Real.pi)).measurable

lemma Gfun_meas : Measurable Gfun := by
  unfold Gfun
  exact Measurable.tsum (fun n => (meas_term n).const_mul _)

lemma window (m : ℤ) : ∫⁻ t in Ioc (m • (2 * Real.pi)) ((m + 1) • (2 * Real.pi)), Gfun t ≠ ⊤ := by
  rw [add_zsmul, one_zsmul]
  unfold Gfun
  rw [lintegral_tsum (fun n => ((meas_term n).const_mul _).aemeasurable)]
  have hK : ∀ n, ∫⁻ t in Ioc (m • (2 * Real.pi)) (m • (2 * Real.pi) + 2 * Real.pi),
      ENNReal.ofReal (qq ^ n) * hfun ((NN n) • (t : AddCircle (2 * Real.pi))) =
      ENNReal.ofReal (qq ^ n) * ∫⁻ x, hfun x := by
    intro n
    rw [lintegral_const_mul _ (meas_term n)]
    congr 1
    rw [AddCircle.lintegral_preimage (2 * Real.pi) _ (fun x => hfun (NN n • x))]
    have h1 : 1 < NN n := by
      unfold NN
      calc 1 < 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (AddCircle.ergodic_nsmul h1).toMeasurePreserving.lintegral_comp hfun_meas
  simp_rw [hK]
  rw [ENNReal.tsum_mul_right]
  apply ENNReal.mul_ne_top _ hfun_lint
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg qq_nonneg n)
    (summable_geometric_of_lt_one qq_nonneg qq_lt_one)]
  exact ENNReal.ofReal_ne_top

lemma ae_Gfun : ∀ᵐ t : ℝ, Gfun t < ⊤ := by
  have hp : (0:ℝ) < 2 * Real.pi := by positivity
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← iUnion_Ioc_zsmul hp,
    ae_restrict_iUnion_iff]
  intro m
  exact ae_lt_top Gfun_meas (window m)

lemma claimA (t : ℝ) (hG : Gfun t < ⊤) :
    (∀ n, Complex.exp (t * I) ^ NN n ≠ 1) ∧
    Summable (fun n => bb n / ‖1 - Complex.exp (t * I) ^ NN n‖) := by
  set ω := Complex.exp (t * I)
  set D : ℕ → ℝ := fun n => ‖1 - ω ^ NN n‖ with hDdef
  have hterm : ∀ n, ENNReal.ofReal (qq ^ n) * hfun ((NN n) • (t : AddCircle (2 * Real.pi))) =
      ENNReal.ofReal (qq ^ n) * ENNReal.ofReal (D n) ^ (-(1/2:ℝ)) := by
    intro n; rw [hfun_coe_nsmul]
  have hDpos : ∀ n, 0 < D n := by
    intro n
    rcases (norm_nonneg (1 - ω ^ NN n)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hle := ENNReal.le_tsum (f := fun n => ENNReal.ofReal (qq ^ n) *
        hfun ((NN n) • (t : AddCircle (2 * Real.pi)))) n
      rw [hterm n] at hle
      have : D n = 0 := h.symm
      rw [this, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num),
        ENNReal.mul_top (by
          rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
          have : 0 < qq := by unfold qq; positivity
          positivity)] at hle
      unfold Gfun at hG
      exact absurd (lt_of_le_of_lt hle hG) (lt_irrefl _)
  refine ⟨fun n h => ?_, ?_⟩
  · have := hDpos n
    simp [hDdef, h] at this
  set x : ℕ → ℝ := fun n => qq ^ n * D n ^ (-(1/2:ℝ)) with hx
  have hx0 : ∀ n, 0 ≤ x n := fun n => mul_nonneg (pow_nonneg qq_nonneg n)
    (Real.rpow_nonneg (hDpos n).le _)
  have hterm2 : ∀ n, ENNReal.ofReal (qq ^ n) * hfun ((NN n) • (t : AddCircle (2 * Real.pi))) =
      ENNReal.ofReal (x n) := by
    intro n
    rw [hterm, ENNReal.ofReal_rpow_of_pos (hDpos n), ← ENNReal.ofReal_mul (pow_nonneg qq_nonneg n)]
  have hsumx : Summable x := by
    have h1 : ∑' n, ENNReal.ofReal (x n) ≠ ⊤ := by
      unfold Gfun at hG
      simp_rw [hterm2] at hG
      exact hG.ne
    have h2 := (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun n => (x n).toNNReal)).1 h1
    refine h2.congr (fun n => ?_)
    exact Real.coe_toNNReal _ (hx0 n)
  have hsq : ∀ n, bb n / D n = 8 * x n ^ 2 := by
    intro n
    have hD := hDpos n
    rw [hx]
    simp only
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, qq_sq, ← Real.rpow_natCast (D n ^ _),
      ← Real.rpow_mul hD.le]
    norm_num
    rw [Real.rpow_neg_one, bb]
    field_simp
    rw [← mul_pow]; norm_num
  have hle : ∀ n, 8 * x n ^ 2 ≤ 8 * (x n * ∑' k, x k) := by
    intro n
    have := hsumx.le_tsum n (fun j _ => hx0 j)
    nlinarith [hx0 n]
  refine (Summable.of_nonneg_of_le (fun n => by positivity) hle
    ((hsumx.mul_right _).mul_left 8)).congr (fun n => (hsq n).symm)

end OMA.Aux120742

theorem OMA.solution : type_of% @OMA.S_mo_120742.main := by
  open OMA.Aux120742 in
  refine ⟨θ, ?_, ⟨1, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    have := H_diffAt z hz
    unfold θ
    exact (differentiableAt_id.mul this.neg.cexp).differentiableWithinAt
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    have := theta_bound w hw
    have h2 := Real.sqrt_nonneg (1 - ‖w‖ ^ 2)
    nlinarith [norm_nonneg (θ w)]
  · filter_upwards [ae_Gfun] with t ht
    obtain ⟨h1, h2⟩ := claimA t ht
    exact radial t h1 h2
  · simp [θ]
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    exact theta_bound w hw
