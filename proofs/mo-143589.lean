import OMAStatements.S_mo_143589

namespace OMA.S_mo_143589

open Set Polynomial ProbabilityTheory Filter Topology

lemma expSum_hasDerivAt (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x => Real.exp (-x) * ∑ j ∈ Finset.range (k+1), x ^ j / (j.factorial : ℝ))
      (-(Real.exp (-x) * x ^ k / (k.factorial : ℝ))) x := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one]
    simpa using (hasDerivAt_neg x).exp
  | succ k ih =>
    have h1 : HasDerivAt (fun x : ℝ => x ^ (k+1) / ((k+1).factorial : ℝ))
        (((k+1:ℕ):ℝ) * x ^ k / ((k+1).factorial : ℝ)) x := by
      simpa using (hasDerivAt_pow (k+1) x).div_const ((k+1).factorial : ℝ)
    have h2 := ((hasDerivAt_neg x).exp).mul h1
    have h3 := ih.add h2
    have hf : (fun x => Real.exp (-x) * ∑ j ∈ Finset.range (k+1+1), x ^ j / (j.factorial : ℝ)) =
        (fun x => Real.exp (-x) * ∑ j ∈ Finset.range (k+1), x ^ j / (j.factorial : ℝ)) +
        (fun x => Real.exp (-x)) * (fun x : ℝ => x ^ (k+1) / ((k+1).factorial : ℝ)) := by
      ext y; simp only [Finset.sum_range_succ, Pi.add_apply, Pi.mul_apply]; ring
    rw [hf]
    refine h3.congr_deriv ?_
    rw [Nat.factorial_succ]; push_cast; field_simp; ring

lemma gamma_cdf (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∫ x in (0:ℝ)..a, gammaPDFReal ((k+1:ℕ):ℝ) 1 x =
      1 - Real.exp (-a) * ∑ j ∈ Finset.range (k+1), a ^ j / (j.factorial : ℝ) := by
  have hEq : EqOn (gammaPDFReal ((k+1:ℕ):ℝ) 1)
      (fun x => -(-(Real.exp (-x) * x ^ k / (k.factorial : ℝ)))) (uIcc 0 a) := by
    intro x hx
    rw [uIcc_of_le ha] at hx
    simp only [gammaPDFReal, if_pos hx.1]
    have : ((k+1:ℕ):ℝ) - 1 = (k:ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
    have h2 : Real.Gamma ((k+1:ℕ):ℝ) = k.factorial := by
      rw [← Real.Gamma_nat_eq_factorial]; push_cast; rfl
    rw [h2]
    simp
    ring
  rw [intervalIntegral.integral_congr hEq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x =>
      -(Real.exp (-x) * ∑ j ∈ Finset.range (k+1), x ^ j / (j.factorial : ℝ)))]
  · simp [Finset.sum_range_succ']
    ring
  · intro x _
    exact (expSum_hasDerivAt k x).neg
  · apply Continuous.intervalIntegrable
    fun_prop

lemma Gamma_add_nat (w : ℝ) (hw : 0 < w) (n : ℕ) :
    Real.Gamma (w + n) = (∏ i ∈ Finset.range n, (w + i)) * Real.Gamma w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_comm _ (w + (n:ℝ)), mul_assoc, ← ih]
    push_cast
    rw [← add_assoc, Real.Gamma_add_one]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact (by positivity : w + (n:ℝ) ≠ 0)

lemma beta_poly_hasDerivAt (w : ℝ) (k : ℕ) (x : ℝ) (hx : x < 1) :
    HasDerivAt (fun x => (1 - x) ^ w *
        ∑ j ∈ Finset.range (k+1), (∏ i ∈ Finset.range j, (w + i)) / (j.factorial : ℝ) * x ^ j)
      (-((∏ i ∈ Finset.range (k+1), (w + i)) / (k.factorial : ℝ) * x ^ k * (1 - x) ^ (w - 1))) x := by
  have hpos : 0 < 1 - x := by linarith
  have hb : HasDerivAt (fun x : ℝ => (1 - x) ^ w) (-1 * w * (1 - x) ^ (w - 1)) x := by
    have := ((hasDerivAt_id x).const_sub 1).rpow_const (p := w) (Or.inl hpos.ne')
    simpa using this
  have hw : (1 - x) ^ w = (1 - x) ^ (w - 1) * (1 - x) := by
    rw [← Real.rpow_add_one hpos.ne']; ring_nf
  induction k with
  | zero =>
    simp
    convert hb using 1; ring
  | succ k ih =>
    have h1 : HasDerivAt (fun x : ℝ => (∏ i ∈ Finset.range (k+1), (w + i)) / ((k+1).factorial : ℝ)
        * x ^ (k+1)) ((∏ i ∈ Finset.range (k+1), (w + i)) / ((k+1).factorial : ℝ) *
          (((k+1:ℕ):ℝ) * x ^ k)) x := by
      simpa using (hasDerivAt_pow (k+1) x).const_mul
        ((∏ i ∈ Finset.range (k+1), (w + i)) / ((k+1).factorial : ℝ))
    have h2 := ih.add (hb.mul h1)
    have hf : (fun x => (1 - x) ^ w *
        ∑ j ∈ Finset.range (k+1+1), (∏ i ∈ Finset.range j, (w + i)) / (j.factorial : ℝ) * x ^ j) =
        (fun x => (1 - x) ^ w *
        ∑ j ∈ Finset.range (k+1), (∏ i ∈ Finset.range j, (w + i)) / (j.factorial : ℝ) * x ^ j) +
        (fun x : ℝ => (1 - x) ^ w) * (fun x : ℝ => (∏ i ∈ Finset.range (k+1), (w + i)) /
          ((k+1).factorial : ℝ) * x ^ (k+1)) := by
      ext y; simp only [Finset.sum_range_succ, Pi.add_apply, Pi.mul_apply]; ring
    rw [hf]
    refine h2.congr_deriv ?_
    rw [Finset.prod_range_succ _ (k+1), Nat.factorial_succ, hw]
    generalize (∏ i ∈ Finset.range (k+1), (w + (i:ℝ))) = P
    push_cast; field_simp; ring

lemma beta_cdf (k : ℕ) (w p : ℝ) (hw : 0 < w) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ x in (0:ℝ)..p, betaPDFReal ((k+1:ℕ):ℝ) w x =
      1 - (1 - p) ^ w * ∑ j ∈ Finset.range (k+1),
        (∏ i ∈ Finset.range j, (w + i)) / (j.factorial : ℝ) * p ^ j := by
  set c := (∏ i ∈ Finset.range (k+1), (w + i)) / (k.factorial : ℝ) with hc
  have hbeta : 1 / beta ((k+1:ℕ):ℝ) w = c := by
    unfold beta
    have h1 : Real.Gamma ((k+1:ℕ):ℝ) = k.factorial := by
      rw [← Real.Gamma_nat_eq_factorial]; push_cast; rfl
    have h2 : Real.Gamma (((k+1:ℕ):ℝ) + w) = (∏ i ∈ Finset.range (k+1), (w + i)) * Real.Gamma w := by
      rw [add_comm, Gamma_add_nat w hw]
    rw [h1, h2, hc]
    have := Real.Gamma_pos_of_pos hw
    have : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    field_simp
  have hcongr : ∫ x in (0:ℝ)..p, betaPDFReal ((k+1:ℕ):ℝ) w x =
      ∫ x in (0:ℝ)..p, -(-(c * x ^ k * (1 - x) ^ (w - 1))) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [uIoc_of_le hp0.le] at hx
    have hx1 : 0 < x ∧ x < 1 := ⟨hx.1, by linarith [hx.2]⟩
    rw [betaPDFReal, if_pos hx1, hbeta]
    try simp only [neg_neg]
    have : ((k+1:ℕ):ℝ) - 1 = (k:ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [hcongr]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -((1 - x) ^ w *
        ∑ j ∈ Finset.range (k+1), (∏ i ∈ Finset.range j, (w + i)) / (j.factorial : ℝ) * x ^ j))]
  · simp [Finset.sum_range_succ']
    ring
  · intro x hx
    rw [uIcc_of_le hp0.le] at hx
    exact (beta_poly_hasDerivAt w k x (by linarith [hx.2])).neg
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp0.le]
    apply ContinuousOn.neg; apply ContinuousOn.neg
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.rpow_const (by fun_prop)
    intro x hx; left; linarith [hx.2]

lemma tailPoly_eval (r : ℕ) (a b p : ℝ) : (tailPoly r a b).eval p =
    ∑ j ∈ Finset.range r, 1 / (j.factorial:ℝ) * ∏ i ∈ Finset.range j, (a + ((i:ℝ) - b) * p) := by
  simp [tailPoly, eval_finsetSum, eval_prod]

lemma tailPoly_ge_one (r : ℕ) (hr : 0 < r) (a b p : ℝ) (hp : 0 ≤ p) (hbp : b * p ≤ a) :
    1 ≤ (tailPoly r a b).eval p := by
  rw [tailPoly_eval]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Finset.range_zero, Finset.prod_empty, Nat.cast_one, div_one,
    mul_one]
  have : 0 ≤ ∑ j ∈ Finset.range k, 1 / ((j+1).factorial:ℝ) *
      ∏ i ∈ Finset.range (j+1), (a + ((i:ℝ) - b) * p) := by
    apply Finset.sum_nonneg; intro j _
    apply mul_nonneg (by positivity)
    apply Finset.prod_nonneg; intro i _
    have : (0:ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  linarith

lemma tailPoly_eval_ab (r : ℕ) (hr : 0 < r) (a b : ℝ) (hb : b ≠ 0) :
    (tailPoly r a b).eval (a/b) = 1 := by
  rw [tailPoly_eval]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp
  · intro j _
    rw [Finset.prod_eq_zero (i := 0) (by simp)]
    · simp
    · field_simp; ring

lemma tailPoly_eval_zero (r : ℕ) (a b : ℝ) :
    (tailPoly r a b).eval 0 = ∑ j ∈ Finset.range r, a ^ j / (j.factorial : ℝ) := by
  rw [tailPoly_eval]
  apply Finset.sum_congr rfl; intro j _
  simp [Finset.prod_const]; ring

lemma integralDifference_eq (r : ℕ) (hr : 0 < r) (a b p : ℝ) (ha : 0 < a) (hp0 : 0 < p)
    (hp1 : p < 1) (hbp : b * p < a) :
    integralDifference r a b p = Real.exp (-a) * (tailPoly r a b).eval 0 -
      (1 - p) ^ (a / p - b) * (tailPoly r a b).eval p := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hw : 0 < a / p - b := by rw [sub_pos, lt_div_iff₀ hp0]; linarith
  unfold integralDifference
  rw [beta_cdf k _ p hw hp0 hp1, gamma_cdf k a ha.le, tailPoly_eval_zero, tailPoly_eval]
  have : ∀ j ∈ Finset.range (k+1), (∏ i ∈ Finset.range j, (a / p - b + i)) / (j.factorial : ℝ)
      * p ^ j = 1 / (j.factorial:ℝ) * ∏ i ∈ Finset.range j, (a + ((i:ℝ) - b) * p) := by
    intro j _
    have h1 : ∏ i ∈ Finset.range j, (a + ((i:ℝ) - b) * p) =
        ∏ i ∈ Finset.range j, ((a / p - b + i) * p) := by
      apply Finset.prod_congr rfl; intro i _; field_simp; ring
    rw [h1, ← Finset.prod_mul_pow_card, Finset.card_range]; ring
  rw [Finset.sum_congr rfl this]; ring

noncomputable def Dfn (Q : ℝ[X]) (a b p : ℝ) : ℝ :=
  p ^ 2 * Q.derivative.eval p / Q.eval p - a * Real.log (1 - p) + (b * p ^ 2 - a * p) / (1 - p)

noncomputable def Ppoly (Q : ℝ[X]) (a b : ℝ) : ℝ[X] :=
  (1 - X) ^ 2 * (2 * derivative Q * Q + X * (derivative (derivative Q) * Q - derivative Q ^ 2)) +
    (C (2 * b - a) - C b * X) * Q ^ 2

lemma Dfn_hasDerivAt (Q : ℝ[X]) (a b p : ℝ) (hp : p < 1) (hQ : Q.eval p ≠ 0) :
    HasDerivAt (Dfn Q a b) (p * (Ppoly Q a b).eval p / ((1 - p) ^ 2 * (Q.eval p) ^ 2)) p := by
  have h1p : (1 - p) ≠ 0 := by intro h; linarith
  have h1 := ((hasDerivAt_pow 2 p).mul (Polynomial.hasDerivAt Q.derivative p)).div
    (Polynomial.hasDerivAt Q p) hQ
  have h2 := (((hasDerivAt_id p).const_sub 1).log h1p).const_mul a
  have h3 := ((((hasDerivAt_pow 2 p).const_mul b).sub ((hasDerivAt_id p).const_mul a)).div
    ((hasDerivAt_id p).const_sub 1) h1p)
  have := (h1.sub h2).add h3
  refine this.congr_deriv ?_
  simp [Ppoly]
  field_simp
  ring

lemma E_hasDerivAt (Q : ℝ[X]) (a b p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hQ : Q.eval p ≠ 0) :
    HasDerivAt (fun p => (1 - p) ^ (a / p - b) * Q.eval p)
      ((1 - p) ^ (a / p - b) * Q.eval p / p ^ 2 * Dfn Q a b p) p := by
  have hf := (hasDerivAt_id p).const_sub 1
  have hg := ((hasDerivAt_const p a).div (hasDerivAt_id p) hp0.ne').sub_const b
  have h := (hf.rpow hg (by simp; linarith)).mul (Polynomial.hasDerivAt Q p)
  refine h.congr_deriv ?_
  unfold Dfn
  have h1p : (1 - p) ≠ 0 := by intro h; linarith
  simp only [id, Pi.div_apply]
  rw [Real.rpow_sub_one h1p]
  generalize (1 - p) ^ (a / p - b) = R
  field_simp
  ring

lemma E_tendsto_zero (Q : ℝ[X]) (a b : ℝ) :
    Tendsto (fun p => (1 - p) ^ (a / p - b) * Q.eval p) (𝓝[>] 0)
      (𝓝 (Real.exp (-a) * Q.eval 0)) := by
  apply Tendsto.mul _ ((Q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hlog : Tendsto (fun t : ℝ => t⁻¹ * (Real.log (1 - t))) (𝓝[>] 0) (𝓝 (-1)) := by
    have hd : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_sub 1).log (by simp)
      simpa using this
    have := hasDerivAt_iff_tendsto_slope_zero.mp hd
    simp only [zero_add, sub_zero, Real.log_one, smul_eq_mul] at this
    exact this.mono_left (nhdsWithin_mono _ (fun t ht => ne_of_gt ht))
  have h2 : Tendsto (fun t : ℝ => Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => Real.log (1 - t)) 0 :=
      (Real.continuousAt_log (by norm_num : (1 - (0:ℝ)) ≠ 0)).comp
        (continuousAt_const.sub continuousAt_id)
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hexp : Tendsto (fun t => Real.log (1 - t) * (a / t - b)) (𝓝[>] 0) (𝓝 (-a)) := by
    have := (hlog.const_mul a).sub (h2.mul_const b)
    rw [show -a = a * (-1) - 0 * b by ring]
    refine this.congr (fun t => ?_)
    ring
  have := (Real.continuous_exp.tendsto _).comp hexp
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  simp only [Function.comp]
  rw [Real.rpow_def_of_pos (by linarith [ht.2])]

lemma E_tendsto_gt (Q : ℝ[X]) (a b : ℝ) (hab : b < a) :
    Tendsto (fun p => (1 - p) ^ (a / p - b) * Q.eval p) (𝓝[<] 1) (𝓝 0) := by
  have h1 : Tendsto (fun p : ℝ => (1 - p) ^ (a / p - b)) (𝓝 1) (𝓝 ((1 - 1) ^ (a / 1 - b))) :=
    Tendsto.rpow ((continuous_const.sub continuous_id).tendsto 1)
      ((continuousAt_const.div continuousAt_id one_ne_zero).sub continuousAt_const).tendsto
      (Or.inr (by simp; linarith))
  rw [sub_self, Real.zero_rpow (by simp; linarith)] at h1
  have := (h1.mul (Q.continuous.tendsto 1)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  simpa using this

lemma E_tendsto_le (r : ℕ) (hr : 0 < r) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun p => (1 - p) ^ (a / p - b) * (tailPoly r a b).eval p) (𝓝[<] (a / b))
      (𝓝 1) := by
  have hb : 0 < b := by linarith
  have hQ := tailPoly_eval_ab r hr a b hb.ne'
  rcases lt_or_eq_of_le hab with hlt | heq
  · have hab1 : a / b < 1 := by rw [div_lt_one hb]; exact hlt
    have hab0 : 0 < a / b := div_pos ha hb
    have h1 : Tendsto (fun p : ℝ => (1 - p) ^ (a / p - b)) (𝓝 (a / b))
        (𝓝 ((1 - a / b) ^ (a / (a / b) - b))) :=
      Tendsto.rpow ((continuous_const.sub continuous_id).tendsto _)
        ((continuousAt_const.div continuousAt_id hab0.ne').sub continuousAt_const).tendsto
        (Or.inl (by linarith))
    have h2 : a / (a / b) - b = 0 := by field_simp; ring
    rw [h2, Real.rpow_zero] at h1
    have := (h1.mul ((tailPoly r a b).continuous.tendsto (a / b))).mono_left
      (nhdsWithin_le_nhds (s := Iio (a / b)))
    rw [hQ, one_mul] at this
    exact this
  · subst heq
    rw [div_self ha.ne'] at hQ ⊢
    have hml : Tendsto (fun p : ℝ => (1 - p) * Real.log (1 - p)) (𝓝 1) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ => 1 - p) := by fun_prop
      have hs : Tendsto (fun p : ℝ => 1 - p) (𝓝 1) (𝓝 0) := by simpa using hc.tendsto 1
      exact (Real.continuous_mul_log.tendsto 0).comp hs |>.congr (fun p => by simp) |>.trans
        (by simp)
    have hdiv : Tendsto (fun p : ℝ => a / p) (𝓝 1) (𝓝 a) := by
      have h : ContinuousAt (fun p : ℝ => a / p) 1 := continuousAt_const.div continuousAt_id one_ne_zero
      simpa using h.tendsto
    have h3 := (Real.continuous_exp.tendsto _).comp (hdiv.mul hml)
    have h4 := (h3.mul ((tailPoly r a a).continuous.tendsto 1)).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    rw [hQ] at h4
    simp only [mul_zero, Real.exp_zero, mul_one] at h4
    refine h4.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    simp only [Function.comp]
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    rw [Real.rpow_def_of_pos ht1]
    congr 2
    have ht0 : t ≠ 0 := ht.1.ne'
    field_simp

lemma expSum_lt_one (k : ℕ) (a : ℝ) (ha : 0 < a) :
    Real.exp (-a) * ∑ j ∈ Finset.range (k+1), a ^ j / (j.factorial : ℝ) < 1 := by
  have hanti : StrictAntiOn (fun x => Real.exp (-x) * ∑ j ∈ Finset.range (k+1),
      x ^ j / (j.factorial : ℝ)) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · exact fun x _ => (expSum_hasDerivAt k x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(expSum_hasDerivAt k x).deriv]
      have : 0 < x := hx
      have : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      have := Real.exp_pos (-x)
      have : 0 < Real.exp (-x) * x ^ k / (k.factorial : ℝ) := by positivity
      linarith
  have := hanti (Set.mem_Ici.2 le_rfl) (le_of_lt ha : (0:ℝ) ≤ a) ha
  simpa [Finset.sum_range_succ'] using this

lemma sign_char (h : ℝ → ℝ) (m : ℝ) (Crit : Set ℝ)
    (hd : ∀ p ∈ Ioo 0 m, ∃ d, HasDerivAt h d p ∧ (d = 0 → p ∈ Crit))
    (h0 : Tendsto h (𝓝[>] 0) (𝓝 0))
    (hend : ∀ p0 ∈ Ioo 0 m, ∃ q ∈ Ioo p0 m, h q < 0)
    (hcrit : ∀ p ∈ Crit, h p < 0) : ∀ p ∈ Ioo 0 m, h p < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p0, hp0, hp0v⟩ := hcon
  have hcont : ∀ p ∈ Ioo 0 m, ContinuousAt h p := fun p hp => by
    obtain ⟨d, hd1, _⟩ := hd p hp; exact hd1.continuousAt
  have hcritmax : ∀ c ∈ Ioo 0 m, IsLocalMax h c → h c < 0 := by
    intro c hc hmax
    obtain ⟨d, hd1, hd2⟩ := hd c hc
    exact hcrit c (hd2 (hmax.hasDerivAt_eq_zero hd1))
  by_cases hpos : ∃ p1 ∈ Ioo 0 m, 0 < h p1
  · obtain ⟨p1, hp1, hv⟩ := hpos
    obtain ⟨ε, hε1, hε2⟩ : ∃ ε, h ε < h p1 ∧ ε ∈ Ioo 0 p1 :=
      ((h0.eventually (gt_mem_nhds hv)).and (Ioo_mem_nhdsGT hp1.1)).exists
    obtain ⟨q, hq, hqv⟩ := hend p1 hp1
    have hsub : Icc ε q ⊆ Ioo 0 m := fun x hx =>
      ⟨by linarith [hε2.1, hx.1], by linarith [hx.2, hq.2]⟩
    have hεq : ε ≤ q := by linarith [hε2.2, hq.1]
    obtain ⟨c, hc, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hεq)
      (fun x hx => (hcont x (hsub hx)).continuousWithinAt)
    have hp1c : h p1 ≤ h c := hcmax ⟨hε2.2.le, hq.1.le⟩
    have hcε : c ≠ ε := by rintro rfl; linarith
    have hcq : c ≠ q := by rintro rfl; linarith
    have hloc : IsLocalMax h c := hcmax.isLocalMax
      (Icc_mem_nhds (lt_of_le_of_ne hc.1 (Ne.symm hcε)) (lt_of_le_of_ne hc.2 hcq))
    have := hcritmax c (hsub hc) hloc
    linarith
  · push Not at hpos
    have hloc : IsLocalMax h p0 := by
      filter_upwards [Ioo_mem_nhds hp0.1 hp0.2] with x hx
      linarith [hpos x hx]
    have := hcritmax p0 hp0 hloc
    linarith

lemma finite_zeros (F F' : ℝ → ℝ) (m : ℝ) (S R : Set ℝ) (hR : R.Finite) (hS : S ⊆ Ioo 0 m)
    (hz : ∀ p ∈ S, F p = 0) (hd : ∀ p ∈ Ioo 0 m, HasDerivAt F (F' p) p)
    (hroot : ∀ p ∈ Ioo 0 m, F' p = 0 → p ∈ R) : S.Finite := by
  have key : ∀ z1 ∈ S, ∀ z2 ∈ S, z1 < z2 → ∃ c ∈ R, z1 < c ∧ c < z2 := by
    intro z1 h1 z2 h2 hlt
    have hsub : Icc z1 z2 ⊆ Ioo 0 m := fun x hx =>
      ⟨lt_of_lt_of_le (hS h1).1 hx.1, lt_of_le_of_lt hx.2 (hS h2).2⟩
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hlt
      (fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt) (by rw [hz z1 h1, hz z2 h2])
      (fun x hx => hd x (hsub (Ioo_subset_Icc_self hx)))
    exact ⟨c, hroot c (hsub (Ioo_subset_Icc_self hc)) hc0, hc.1, hc.2⟩
  apply Set.Finite.of_finite_image (f := fun z => R ∩ Iio z)
  · apply (hR.finite_subsets).subset
    rintro _ ⟨z, _, rfl⟩
    exact inter_subset_left
  · intro z1 h1 z2 h2 heq
    have heq' : R ∩ Iio z1 = R ∩ Iio z2 := heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨c, hcR, hc1, hc2⟩ := key z1 h1 z2 h2 hlt
      have : c ∈ R ∩ Iio z2 := ⟨hcR, hc2⟩
      rw [← heq'] at this
      exact absurd this.2 (not_lt.2 hc1.le)
    · obtain ⟨c, hcR, hc1, hc2⟩ := key z2 h2 z1 h1 hlt
      have : c ∈ R ∩ Iio z1 := ⟨hcR, hc2⟩
      rw [heq'] at this
      exact absurd this.2 (not_lt.2 hc1.le)

noncomputable def Efn (Q : ℝ[X]) (a b p : ℝ) : ℝ := (1 - p) ^ (a / p - b) * Q.eval p

theorem part1 (r : ℕ) (a b : ℝ) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    (criticalPoints (tailPoly r a b) a b).Finite ∧
      ((∀ p ∈ Ioo 0 (min 1 (a / b)), 0 < integralDifference r a b p) ↔
        b < a ∧ ∀ p ∈ criticalPoints (tailPoly r a b) a b,
          Efn (tailPoly r a b) a b p < Real.exp (-a) * (tailPoly r a b).eval 0) ∧
      ((∀ p ∈ Ioo 0 (min 1 (a / b)), integralDifference r a b p < 0) ↔
        a ≤ b ∧ ∀ p ∈ criticalPoints (tailPoly r a b) a b,
          Real.exp (-a) * (tailPoly r a b).eval 0 < Efn (tailPoly r a b) a b p) := by
  set Q := tailPoly r a b with hQ
  set L := Real.exp (-a) * Q.eval 0 with hL
  set C := criticalPoints Q a b with hC
  have hm0 : 0 < min 1 (a / b) := lt_min one_pos (div_pos ha hb)
  have hm1 : ∀ p, p < min 1 (a / b) → p < 1 := fun p hp => lt_of_lt_of_le hp (min_le_left _ _)
  have hmD : ∀ p ∈ Ioo 0 (min 1 (a / b)), 0 < p ∧ p < 1 ∧ b * p < a := by
    intro p hp
    refine ⟨hp.1, hm1 p hp.2, ?_⟩
    have := lt_of_lt_of_le hp.2 (min_le_right _ _)
    rw [lt_div_iff₀ hb] at this; linarith
  have hQ1 : ∀ p, 0 ≤ p → p < min 1 (a / b) → 1 ≤ Q.eval p := fun p hp0 hpm => by
    have := lt_of_lt_of_le hpm (min_le_right _ _)
    rw [lt_div_iff₀ hb] at this
    exact tailPoly_ge_one r hr a b p hp0 (by linarith)
  have hdiff : ∀ p ∈ Ioo 0 (min 1 (a / b)), integralDifference r a b p = L - Efn Q a b p :=
    fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hmD p hp
      exact integralDifference_eq r hr a b p ha h1 h2 h3
  have hEpos : ∀ p ∈ Ioo 0 (min 1 (a / b)), 0 < Efn Q a b p := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hmD p hp
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith [hQ1 p h1.le hp.2])
  have hEd : ∀ p ∈ Ioo 0 (min 1 (a / b)),
      HasDerivAt (Efn Q a b) (Efn Q a b p / p ^ 2 * Dfn Q a b p) p := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hmD p hp
    exact E_hasDerivAt Q a b p h1 h2 (by linarith [hQ1 p h1.le hp.2])
  have hcritD : ∀ p ∈ Ioo 0 (min 1 (a / b)), Efn Q a b p / p ^ 2 * Dfn Q a b p = 0 → p ∈ C :=
    fun p hp h0 => by
      have hne : Efn Q a b p / p ^ 2 ≠ 0 :=
        div_ne_zero (hEpos p hp).ne' (pow_ne_zero 2 (hmD p hp).1.ne')
      have := (mul_eq_zero.mp h0).resolve_left hne
      exact ⟨hp, this⟩
  have hCD : C ⊆ Ioo 0 (min 1 (a / b)) := fun p hp => hp.1
  have hL0 : 0 < L := mul_pos (Real.exp_pos _) (by linarith [hQ1 0 le_rfl hm0])
  have hL1 : L < 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [hL, hQ, tailPoly_eval_zero]; exact expSum_lt_one k a ha
  have hE0 : Tendsto (Efn Q a b) (𝓝[>] 0) (𝓝 L) := E_tendsto_zero Q a b
  have hgt : b < a → ∀ p0 ∈ Ioo 0 (min 1 (a / b)),
      ∃ q ∈ Ioo p0 (min 1 (a / b)), Efn Q a b q < L := by
    intro hab p0 hp0
    have hm : min 1 (a / b) = 1 := min_eq_left (by rw [le_div_iff₀ hb]; linarith)
    have ht : Tendsto (Efn Q a b) (𝓝[<] 1) (𝓝 0) := E_tendsto_gt Q a b hab
    rw [hm] at hp0 ⊢
    obtain ⟨q, hq1, hq2⟩ := ((ht.eventually (gt_mem_nhds hL0)).and (Ioo_mem_nhdsLT hp0.2)).exists
    exact ⟨q, hq2, hq1⟩
  have hle : a ≤ b → ∀ p0 ∈ Ioo 0 (min 1 (a / b)),
      ∃ q ∈ Ioo p0 (min 1 (a / b)), L < Efn Q a b q := by
    intro hab p0 hp0
    have hm : min 1 (a / b) = a / b := min_eq_right (by rw [div_le_one hb]; linarith)
    have ht : Tendsto (Efn Q a b) (𝓝[<] (a / b)) (𝓝 1) := E_tendsto_le r hr a b ha hab
    rw [hm] at hp0 ⊢
    obtain ⟨q, hq1, hq2⟩ := ((ht.eventually (lt_mem_nhds hL1)).and (Ioo_mem_nhdsLT hp0.2)).exists
    exact ⟨q, hq2, hq1⟩
  have hmid : min 1 (a / b) / 2 ∈ Ioo 0 (min 1 (a / b)) := ⟨by linarith, by linarith⟩
  have hsubD : ∀ p0 ∈ Ioo 0 (min 1 (a / b)), ∀ q ∈ Ioo p0 (min 1 (a / b)),
      q ∈ Ioo 0 (min 1 (a / b)) := fun p0 hp0 q hq => ⟨lt_trans hp0.1 hq.1, hq.2⟩
  -- finiteness
  have hP0 : Ppoly Q a b ≠ 0 := by
    intro hP
    have hDz : ∀ p ∈ Ioo 0 (min 1 (a / b)), Dfn Q a b p = 0 := by
      intro p hp
      have hsub : ∀ x ∈ Icc 0 p, HasDerivAt (Dfn Q a b)
          (x * (Ppoly Q a b).eval x / ((1 - x) ^ 2 * (Q.eval x) ^ 2)) x := fun x hx =>
        Dfn_hasDerivAt Q a b x (hm1 x (lt_of_le_of_lt hx.2 hp.2))
          (by have := hQ1 x hx.1 (lt_of_le_of_lt hx.2 hp.2); linarith)
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (Dfn Q a b) _ hp.1
        (fun x hx => (hsub x hx).continuousAt.continuousWithinAt)
        (fun x hx => hsub x (Ioo_subset_Icc_self hx))
      rw [hP, eval_zero, mul_zero, zero_div] at hceq
      have h00 : Dfn Q a b 0 = 0 := by simp [Dfn]
      rw [h00, sub_zero, sub_zero] at hceq
      have := hceq.symm
      rw [div_eq_zero_iff] at this
      exact this.resolve_right hp.1.ne'
    have hEc : ∀ p ∈ Ioo 0 (min 1 (a / b)), Efn Q a b p = L := by
      intro p hp
      have hev : ∀ᶠ t in 𝓝[>] 0, Efn Q a b t = Efn Q a b p := by
        filter_upwards [Ioo_mem_nhdsGT hp.1] with t ht
        have hsub : Icc t p ⊆ Ioo 0 (min 1 (a / b)) := fun x hx =>
          ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hp.2⟩
        obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (Efn Q a b) _ ht.2
          (fun x hx => (hEd x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hEd x (hsub (Ioo_subset_Icc_self hx)))
        rw [hDz c (hsub (Ioo_subset_Icc_self hc)), mul_zero] at hceq
        have := hceq.symm
        rw [div_eq_zero_iff] at this
        rcases this with h | h
        · linarith
        · linarith [ht.2]
      exact (tendsto_nhds_unique (hE0.congr' hev) tendsto_const_nhds).symm
    rcases lt_or_ge b a with hab | hab
    · obtain ⟨q, hq, hqv⟩ := hgt hab _ hmid
      rw [hEc q (hsubD _ hmid q hq)] at hqv; exact lt_irrefl _ hqv
    · obtain ⟨q, hq, hqv⟩ := hle hab _ hmid
      rw [hEc q (hsubD _ hmid q hq)] at hqv; exact lt_irrefl _ hqv
  have hfin : C.Finite := by
    apply finite_zeros (Dfn Q a b)
      (fun p => p * (Ppoly Q a b).eval p / ((1 - p) ^ 2 * (Q.eval p) ^ 2)) (min 1 (a / b)) C
      ((Ppoly Q a b).roots.toFinset : Set ℝ) (Finset.finite_toSet _) hCD (fun p hp => hp.2)
    · intro p hp
      exact Dfn_hasDerivAt Q a b p (hmD p hp).2.1 (by linarith [hQ1 p hp.1.le hp.2])
    · intro p hp h0
      have h1 : (1 - p) ^ 2 * (Q.eval p) ^ 2 ≠ 0 := by
        have := (hmD p hp).2.1
        have := hQ1 p hp.1.le hp.2
        apply mul_ne_zero <;> apply pow_ne_zero <;> intro h <;> linarith
      rw [div_eq_zero_iff, or_iff_left h1, mul_eq_zero, or_iff_right hp.1.ne'] at h0
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (mem_roots hP0).mpr h0
  refine ⟨hfin, ⟨fun hpos => ?_, fun ⟨hab, hc⟩ => ?_⟩, ⟨fun hneg => ?_, fun ⟨hab, hc⟩ => ?_⟩⟩
  · refine ⟨?_, fun p hp => ?_⟩
    · by_contra hab
      push Not at hab
      obtain ⟨q, hq, hqv⟩ := hle hab _ hmid
      have := hpos q (hsubD _ hmid q hq)
      rw [hdiff q (hsubD _ hmid q hq)] at this
      linarith
    · have := hpos p (hCD hp)
      rw [hdiff p (hCD hp)] at this
      linarith
  · intro p hp
    rw [hdiff p hp]
    have := sign_char (fun p => Efn Q a b p - L) (min 1 (a / b)) C
      (fun p hp => ⟨_, (hEd p hp).sub_const L, hcritD p hp⟩)
      (by have := hE0.sub_const L; rwa [sub_self] at this)
      (fun p0 hp0 => by
        obtain ⟨q, hq, hqv⟩ := hgt hab p0 hp0
        exact ⟨q, hq, by linarith⟩)
      (fun p hp => by have := hc p hp; linarith) p hp
    linarith
  · refine ⟨?_, fun p hp => ?_⟩
    · by_contra hab
      push Not at hab
      obtain ⟨q, hq, hqv⟩ := hgt hab _ hmid
      have := hneg q (hsubD _ hmid q hq)
      rw [hdiff q (hsubD _ hmid q hq)] at this
      linarith
    · have := hneg p (hCD hp)
      rw [hdiff p (hCD hp)] at this
      linarith
  · intro p hp
    rw [hdiff p hp]
    have := sign_char (fun p => L - Efn Q a b p) (min 1 (a / b)) C
      (fun p hp => ⟨_, (hEd p hp).const_sub L, fun h0 => hcritD p hp (neg_eq_zero.mp h0)⟩)
      (by have := hE0.const_sub L; rwa [sub_self] at this)
      (fun p0 hp0 => by
        obtain ⟨q, hq, hqv⟩ := hle hab p0 hp0
        exact ⟨q, hq, by linarith⟩)
      (fun p hp => by have := hc p hp; linarith) p hp
    linarith

lemma binom_r (r : ℕ) (p : ℝ) : binomialCDF r r p = 1 := by
  unfold binomialCDF
  have := (add_pow p (1 - p) r).symm
  rw [add_sub_cancel, one_pow] at this
  exact Eq.trans (Finset.sum_congr rfl fun i _ => by ring) this

lemma binom_one (n r : ℕ) (h : r < n) : binomialCDF n r 1 = 0 := by
  unfold binomialCDF
  apply Finset.sum_eq_zero
  intro i hi
  have : n - i ≠ 0 := by simp at hi; omega
  simp [zero_pow this]

lemma binom_cont (n r : ℕ) : Continuous (fun p => binomialCDF n r p) := by
  unfold binomialCDF; fun_prop

lemma binom_hasDerivAt (r k : ℕ) (p : ℝ) :
    HasDerivAt (fun p => binomialCDF (r + k + 1) r p)
      (-(((r + k + 1 : ℕ) : ℝ) * ((r + k).choose r : ℝ) * p ^ r * (1 - p) ^ k)) p := by
  induction r generalizing k with
  | zero =>
    have hf : (fun p => binomialCDF (0 + k + 1) 0 p) = fun p => (1 - p) ^ (k + 1) := by
      ext q; simp [binomialCDF]
    rw [hf]
    refine (((hasDerivAt_id p).const_sub 1).pow (k+1)).congr_deriv ?_
    simp
  | succ r ih =>
    have h1 := ih (k + 1)
    have hn : r + (k + 1) + 1 = r + 1 + k + 1 := by ring
    rw [hn] at h1
    have hf : (fun p => binomialCDF (r + 1 + k + 1) (r + 1) p) = fun p =>
        binomialCDF (r + 1 + k + 1) r p +
          ((r + 1 + k + 1).choose (r + 1) : ℝ) * p ^ (r + 1) * (1 - p) ^ (k + 1) := by
      ext q
      unfold binomialCDF
      rw [Finset.sum_range_succ _ (r + 1)]
      have : r + 1 + k + 1 - (r + 1) = k + 1 := by omega
      rw [this]
    rw [hf]
    have h2 := ((hasDerivAt_pow (r + 1) p).const_mul
      ((r + 1 + k + 1).choose (r + 1) : ℝ)).mul (((hasDerivAt_id p).const_sub 1).pow (k + 1))
    refine (h1.add h2).congr_deriv ?_
    have c1 := Nat.add_one_mul_choose_eq (r + k + 1) r
    have c2 := Nat.choose_mul_succ_eq (r + k + 1) (r + 1)
    have e3 : r + k + 1 + 1 - (r + 1) = k + 1 := by omega
    rw [e3] at c2
    have e1 : r + (k + 1) = r + k + 1 := by ring
    have e4 : r + 1 + k = r + k + 1 := by ring
    simp only [e1, e4, Nat.add_sub_cancel, id] at *
    simp only [Pi.pow_apply]
    have c1' : ((r + k + 1 + 1 : ℕ) : ℝ) * ((r + k + 1).choose r : ℝ) =
        ((r + k + 1 + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by exact_mod_cast c1
    have c2' : ((r + k + 1).choose (r + 1) : ℝ) * ((r + k + 1 + 1 : ℕ) : ℝ) =
        ((r + k + 1 + 1).choose (r + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast c2
    push_cast at c1' c2' ⊢
    linear_combination (-(p ^ r * (1 - p) ^ (k + 1))) * c1' + (p ^ (r + 1) * (1 - p) ^ k) * c2'

lemma binom_strictAnti (r k : ℕ) :
    StrictAntiOn (fun p => binomialCDF (r + k + 1) r p) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) (binom_cont _ _).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(binom_hasDerivAt r k x).deriv]
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : (0:ℝ) < (r + k).choose r := by exact_mod_cast Nat.choose_pos (by omega)
  have : 0 < (((r + k + 1 : ℕ) : ℝ) * ((r + k).choose r : ℝ) * x ^ r * (1 - x) ^ k) := by
    have := hx.1
    positivity
  linarith

theorem part2 (r : ℕ) (a d : ℝ) (ha : 0 < a) :
    ((∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → binomialCDF n r p < poissonCDF a r) ↔
        ∀ n ≥ r, a < (n : ℝ) + d → binomialCDF n r (a / ((n : ℝ) + d)) < poissonCDF a r) ∧
      ((∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → poissonCDF a r < binomialCDF n r p) ↔
        ∀ n ≥ r, a < (n : ℝ) + d → poissonCDF a r ≤ binomialCDF n r
          (if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1))) := by
  set F := poissonCDF a r with hFdef
  have hF1 : F < 1 := expSum_lt_one r a ha
  have hF0 : 0 < F := by
    rw [hFdef]; unfold poissonCDF
    apply mul_pos (Real.exp_pos _)
    rw [Finset.sum_range_succ']
    have : 0 ≤ ∑ j ∈ Finset.range r, a ^ (j + 1) / ((j + 1).factorial : ℝ) :=
      Finset.sum_nonneg (fun j _ => by positivity)
    simp; linarith
  have hsanti : ∀ n, r < n → ∀ p q, 0 ≤ p → p < q → q ≤ 1 →
      binomialCDF n r q < binomialCDF n r p := by
    intro n hn p q h0 hpq h1
    obtain ⟨k, rfl⟩ : ∃ k, n = r + k + 1 := ⟨n - r - 1, by omega⟩
    exact binom_strictAnti r k ⟨h0, by linarith⟩ ⟨by linarith, h1⟩ hpq
  have hanti : ∀ n, r ≤ n → ∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 →
      binomialCDF n r q ≤ binomialCDF n r p := by
    intro n hn p q h0 hpq h1
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [binom_r, binom_r]
    · rcases eq_or_lt_of_le hpq with rfl | hlt2
      · exact le_rfl
      · exact (hsanti n hlt p q h0 hlt2 h1).le
  have hceil : ∀ (n : ℕ) (p : ℝ), ⌈a / p - d⌉ = (n : ℤ) ↔ (n : ℝ) - 1 < a / p - d ∧ a / p - d ≤ n := by
    intro n p
    rw [Int.ceil_eq_iff]; push_cast; rfl
  -- consequences of membership in a cell
  have hcell : ∀ (n : ℕ) (p : ℝ), p ∈ Ioo (0:ℝ) 1 → ⌈a / p - d⌉ = (n : ℤ) →
      a < (n : ℝ) + d ∧ a / ((n : ℝ) + d) ≤ p ∧ ((n : ℝ) + d - 1) * p < a := by
    intro n p hp hc
    rw [hceil] at hc
    have hap : a < a / p := by rw [lt_div_iff₀ hp.1]; nlinarith [hp.2]
    have hnd : a < (n : ℝ) + d := by linarith [hc.2]
    refine ⟨hnd, ?_, ?_⟩
    · rw [div_le_iff₀ (by linarith)]
      have : a / p ≤ (n : ℝ) + d := by linarith [hc.2]
      rw [div_le_iff₀ hp.1] at this; linarith
    · have : (n : ℝ) + d - 1 < a / p := by linarith [hc.1]
      rwa [lt_div_iff₀ hp.1] at this
  have hleft : ∀ (n : ℕ), a < (n : ℝ) + d → ∀ p, a / ((n : ℝ) + d) ≤ p → 0 < p ∧
      a / p - d ≤ n := by
    intro n hnd p hp
    have hpos : 0 < (n : ℝ) + d := by linarith
    have hl0 : 0 < a / ((n : ℝ) + d) := div_pos ha hpos
    have hp0 : 0 < p := lt_of_lt_of_le hl0 hp
    refine ⟨hp0, ?_⟩
    rw [div_le_iff₀ hpos] at hp
    have : a / p ≤ (n : ℝ) + d := by rw [div_le_iff₀ hp0]; linarith
    linarith
  refine ⟨⟨fun H n hn hnd => ?_, fun H n hn p hp hc => ?_⟩,
    ⟨fun H n hn hnd => ?_, fun H n hn p hp hc => ?_⟩⟩
  · have hpos : 0 < (n : ℝ) + d := by linarith
    apply H n hn _ ⟨div_pos ha hpos, (div_lt_one hpos).2 hnd⟩
    have : a / (a / ((n : ℝ) + d)) = (n : ℝ) + d := by field_simp
    rw [this, add_sub_cancel_right, Int.ceil_natCast]
  · obtain ⟨hnd, hlp, _⟩ := hcell n p hp hc
    have hpos : 0 < (n : ℝ) + d := by linarith
    exact lt_of_le_of_lt (hanti n hn _ _ (div_pos ha hpos).le hlp hp.2.le) (H n hn hnd)
  · rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [binom_r]; exact hF1.le
    · by_contra hcon
      push Not at hcon
      have hpos : 0 < (n : ℝ) + d := by linarith
      have key : ∀ u, a / ((n : ℝ) + d) < u → u ≤ 1 → binomialCDF n r u < F →
          (∀ p, 0 < p → p < u → ((n : ℝ) + d - 1) * p < a) → False := by
        intro u hlu hu1 hBu hcellu
        have ht := ((binom_cont n r).tendsto u).mono_left (nhdsWithin_le_nhds (s := Iio u))
        obtain ⟨p, hp1, hp2⟩ := ((ht.eventually (gt_mem_nhds hBu)).and
          (Ioo_mem_nhdsLT hlu)).exists
        obtain ⟨hp0, hpd⟩ := hleft n hnd p hp2.1.le
        have hp01 : p ∈ Ioo (0:ℝ) 1 := ⟨hp0, lt_of_lt_of_le hp2.2 hu1⟩
        have hc : ⌈a / p - d⌉ = (n : ℤ) := by
          rw [hceil]
          refine ⟨?_, hpd⟩
          have := hcellu p hp0 hp2.2
          have : (n : ℝ) + d - 1 < a / p := by rw [lt_div_iff₀ hp0]; exact this
          linarith
        have := H n hn p hp01 hc
        linarith
      split_ifs at hcon with hcase
      · apply key 1 ((div_lt_one hpos).2 hnd) le_rfl hcon
        intro p hp0 hp
        by_cases h : 0 < (n : ℝ) + d - 1
        · nlinarith
        · nlinarith
      · push Not at hcase
        have hpos' : 0 < (n : ℝ) + d - 1 := by linarith
        apply key (a / ((n : ℝ) + d - 1)) (div_lt_div_of_pos_left ha hpos' (by linarith))
          ((div_le_one hpos').2 hcase.le) hcon
        intro p _ hp
        rwa [lt_div_iff₀ hpos', mul_comm] at hp
  · obtain ⟨hnd, hlp, hcp⟩ := hcell n p hp hc
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [binom_r]; exact hF1
    · have hH := H n hn hnd
      split_ifs at hH with hcase
      · rw [binom_one n r hlt] at hH; linarith
      · push Not at hcase
        have hpos' : 0 < (n : ℝ) + d - 1 := by linarith
        have hu : p < a / ((n : ℝ) + d - 1) := by rw [lt_div_iff₀ hpos']; linarith
        exact lt_of_le_of_lt hH (hsanti n hlt p _ hp.1.le hu ((div_le_one hpos').2 hcase.le))

end OMA.S_mo_143589

theorem OMA.solution : type_of% @OMA.S_mo_143589.main := by
  refine ⟨fun r a b hr ha hb => ?_, fun r a d ha => ?_⟩
  · exact OMA.S_mo_143589.part1 r a b hr ha hb
  · exact OMA.S_mo_143589.part2 r a d ha
