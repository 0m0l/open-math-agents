import OMAStatements.S_mo_432958

-- Adapted from the Apache-2.0 open batch PR #192093 by xor2k.

open MeasureTheory Real Set Filter Topology

namespace OMA.SineCosh

private noncomputable def bell (r t : ℝ) : ℝ := exp (-(r * cosh t))

private noncomputable def weight (n : ℕ) (r t : ℝ) : ℝ := cosh t ^ n * bell r t

private lemma cosh_pos' (t : ℝ) : 0 < cosh t := lt_of_lt_of_le zero_lt_one (one_le_cosh t)

private lemma abs_sinh_le (t : ℝ) : |sinh t| ≤ cosh t := by
  have h := Real.sinh_sq t
  have h' := sq_abs (sinh t)
  nlinarith [abs_nonneg (sinh t), cosh_pos' t]

private lemma half_le_cosh (t : ℝ) : t / 2 ≤ cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]

private lemma bell_pos (r t : ℝ) : 0 < bell r t := exp_pos _

private lemma bell_antitone (t : ℝ) : Antitone (fun r => bell r t) :=
  fun _ _ h => exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (cosh_pos' t).le))

private lemma weight_nonneg (n : ℕ) (r t : ℝ) : 0 ≤ weight n r t :=
  mul_nonneg (pow_nonneg (cosh_pos' t).le _) (bell_pos r t).le

private lemma weight_antitone (n : ℕ) (t : ℝ) : Antitone (fun r => weight n r t) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (bell_antitone t h) (pow_nonneg (cosh_pos' t).le _)

private lemma continuous_bell (r : ℝ) : Continuous (bell r) := by
  unfold bell
  fun_prop

private lemma continuous_weight (n : ℕ) (r : ℝ) : Continuous (weight n r) :=
  (continuous_cosh.pow n).mul (continuous_bell r)

private lemma weight_bound (n : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    weight n r t ≤ ((n.factorial : ℝ) / (r / 2) ^ n) * bell (r / 2) t := by
  have hr2 : 0 < (r / 2) ^ n := pow_pos (by positivity) _
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := pow_div_factorial_le_exp (r / 2 * cosh t) (by positivity [cosh_pos' t]) n
  rw [div_le_iff₀ hn, mul_pow] at h
  have h₁ : cosh t ^ n ≤ ((n.factorial : ℝ) / (r / 2) ^ n) * exp (r / 2 * cosh t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr2]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  unfold weight
  calc
    _ ≤ (((n.factorial : ℝ) / (r / 2) ^ n) * exp (r / 2 * cosh t)) * bell r t :=
      mul_le_mul_of_nonneg_right h₁ (bell_pos r t).le
    _ = _ := by rw [mul_assoc]; congr 1; unfold bell; rw [← exp_add]; congr 1; ring

private lemma bell_le_exp (r : ℝ) (hr : 0 ≤ r) (t : ℝ) :
    bell r t ≤ exp ((-r / 2) * t) := by
  apply exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left (half_le_cosh t) hr
  linarith

private lemma weight_integrable (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (weight n r) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (a := -(r / 2) / 2) (by linarith) 0).const_mul
    ((n.factorial : ℝ) / (r / 2) ^ n)).mono'
      (continuous_weight n r).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg n r t)]
    exact (weight_bound n hr t).trans
      (mul_le_mul_of_nonneg_left (bell_le_exp _ (by positivity) t) (by positivity))

private lemma tendsto_weight (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (weight n r) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => ((n.factorial : ℝ) / (r / 2) ^ n) *
      exp ((-(r / 2) / 2) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (r := -(r / 2) / 2) (by linarith)).2 tendsto_id)).const_mul
        ((n.factorial : ℝ) / (r / 2) ^ n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (weight_nonneg n r) fun t => (weight_bound n hr t).trans
      (mul_le_mul_of_nonneg_left (bell_le_exp _ (by positivity) t) (by positivity))

private lemma integrable_weight_mul (n : ℕ) {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ t, |g t| ≤ 1) :
    IntegrableOn (fun t => weight n r t * g t) (Ioi 0) :=
  (weight_integrable n hr).mono' ((continuous_weight n r).mul hg).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg n r t)]
      exact mul_le_of_le_one_right (weight_nonneg n r t) (hb t))

private noncomputable def moment (g : ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∫ t in Ioi 0, weight n r t * g t

-- adapted from `hasDerivAt_K0` in oeis-a273991.lean
private lemma hasDerivAt_moment {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ t, |g t| ≤ 1) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (moment g n) (-moment g (n + 1) r) r := by
  let F' := fun s t => -(weight (n + 1) s t * g t)
  have hm (s : ℝ) : AEStronglyMeasurable (fun t => weight n s t * g t)
      (volume.restrict (Ioi 0)) := ((continuous_weight n s).mul hg).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (F' r) (volume.restrict (Ioi 0)) :=
    ((continuous_weight (n + 1) r).mul hg).neg.aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => weight n s t * g t) (F' := F')
    (Ioi_mem_nhds (show r / 2 < r by linarith))
    (Eventually.of_forall hm) (integrable_weight_mul n hr hg hb) hm' ?_
    (weight_integrable (n + 1) (show 0 < r / 2 by positivity)) ?_).2
  · rw [show (∫ t in Ioi (0 : ℝ), F' r t) = -moment g (n + 1) r by
        simp only [F', integral_neg, moment]] at h
    exact h
  · refine Eventually.of_forall fun t s hs => ?_
    simp only [F', norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _ _ _)]
    exact (mul_le_of_le_one_right (weight_nonneg _ _ _) (hb t)).trans
      (weight_antitone (n + 1) t hs.le)
  · refine Eventually.of_forall fun t s _ => ?_
    have h := ((((hasDerivAt_id s).mul_const (cosh t)).neg.exp).const_mul
      (cosh t ^ n)).mul_const (g t)
    refine h.congr_deriv ?_
    simp only [F', weight, bell, pow_succ, Pi.neg_apply, id_eq]
    ring

private lemma continuous_tanh' : Continuous tanh := by
  rw [show tanh = fun t => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
  exact continuous_sinh.div continuous_cosh (fun t => (cosh_pos' t).ne')

private lemma cosh_mul_tanh (t : ℝ) : cosh t * tanh t = sinh t := by
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos' t).ne']

private noncomputable def cosine (x : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  moment (fun t => cos (x * t)) n r

private noncomputable def sine (x : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  moment (fun t => tanh t * sin (x * t)) n r

private lemma hasDerivAt_cosine (x : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cosine x n) (-cosine x (n + 1) r) r :=
  hasDerivAt_moment (by fun_prop) (fun t => abs_cos_le_one (x * t)) n hr

private lemma hasDerivAt_sine (x : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (sine x n) (-sine x (n + 1) r) r :=
  hasDerivAt_moment (continuous_tanh'.mul (by fun_prop)) (fun t => by
    change |tanh t * sin (x * t)| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ (abs_tanh_lt_one t).le (abs_nonneg _) (abs_sin_le_one _)) n hr

private lemma hasDerivAt_bell (r t : ℝ) :
    HasDerivAt (bell r) (-(r * sinh t) * bell r t) t := by
  have h := ((hasDerivAt_cosh t).const_mul r).neg.exp
  exact h.congr_deriv (by simp [bell, mul_comm])

private lemma hasDerivAt_sin_mul (x t : ℝ) :
    HasDerivAt (fun t => sin (x * t)) (x * cos (x * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul x).sin

private lemma hasDerivAt_cos_mul (x t : ℝ) :
    HasDerivAt (fun t => cos (x * t)) (-x * sin (x * t)) t := by
  exact (((hasDerivAt_id t).const_mul x).cos).congr_deriv (by simp [mul_comm])

private lemma weight_zero (r : ℝ) : weight 0 r = bell r := by
  funext t
  simp [weight]

private lemma tendsto_mul_bounded {u g : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ t, |g t| ≤ 1) : Tendsto (fun t => u t * g t) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun t => ?_) (by simpa using hu.norm)
  rw [norm_mul, Real.norm_eq_abs (g t)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb t)

private lemma sine_one_eq (x : ℝ) {r : ℝ} (hr : 0 < r) :
    r * sine x 1 r = x * cosine x 0 r := by
  have hd (t : ℝ) : HasDerivAt (fun t => bell r t * sin (x * t))
      (-r * (weight 1 r t * (tanh t * sin (x * t))) +
        x * (weight 0 r t * cos (x * t))) t := by
    refine ((hasDerivAt_bell r t).mul (hasDerivAt_sin_mul x t)).congr_deriv ?_
    simp only [weight, pow_zero, pow_one, one_mul, ← cosh_mul_tanh t]
    ring
  have hi₁ := (integrable_weight_mul 1 hr
    (show Continuous (fun t => tanh t * sin (x * t)) from continuous_tanh'.mul (by fun_prop))
    (fun t => show |tanh t * sin (x * t)| ≤ 1 by
      rw [abs_mul]
      exact mul_le_one₀ (abs_tanh_lt_one t).le (abs_nonneg _) (abs_sin_le_one _))).const_mul (-r)
  have hi₂ := (integrable_weight_mul 0 hr (by fun_prop : Continuous fun t => cos (x * t))
    (fun t => abs_cos_le_one (x * t))).const_mul x
  have hlim : Tendsto (fun t => bell r t * sin (x * t)) atTop (𝓝 0) :=
    tendsto_mul_bounded (by simpa only [weight_zero] using tendsto_weight 0 hr) (fun t => abs_sin_le_one _)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) (hi₁.add hi₂) hlim
  rw [← show (∫ t in Ioi (0 : ℝ), -r * (weight 1 r t * (tanh t * sin (x * t)))) +
      (∫ t in Ioi (0 : ℝ), x * (weight 0 r t * cos (x * t))) = _ from
        (integral_add hi₁ hi₂).symm] at h
  rw [integral_const_mul, integral_const_mul] at h
  simp only [mul_zero, sin_zero, sub_zero] at h
  change -r * sine x 1 r + x * cosine x 0 r = 0 at h
  linarith

-- adapted from `hasDerivAt_K1` in oeis-a273991.lean
private lemma cosine_ode (x : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * cosine x 2 r - r * cosine x 1 r = (r ^ 2 - x ^ 2) * cosine x 0 r := by
  let G := fun t => (-(r * sinh t) * bell r t) * cos (x * t) +
    x * (bell r t * sin (x * t))
  let V := fun n (t : ℝ) => weight n r t * cos (x * t)
  have hd (t : ℝ) : HasDerivAt G
      (r ^ 2 * V 2 t + (-r) * V 1 t + (x ^ 2 - r ^ 2) * V 0 t) t := by
    have h := ((((hasDerivAt_sinh t).const_mul r).neg.mul (hasDerivAt_bell r t)).mul
      (hasDerivAt_cos_mul x t)).add
      (((hasDerivAt_bell r t).mul (hasDerivAt_sin_mul x t)).const_mul x)
    refine h.congr_deriv ?_
    simp only [V, weight, pow_zero, pow_one, one_mul, Pi.mul_apply, Pi.neg_apply]
    linear_combination (r ^ 2 * bell r t * cos (x * t)) * Real.sinh_sq t
  have hi (n : ℕ) : IntegrableOn (V n) (Ioi 0) :=
    integrable_weight_mul n hr (by fun_prop) (fun t => abs_cos_le_one _)
  have hi₂ := (hi 2).const_mul (r ^ 2)
  have hi₁ := (hi 1).const_mul (-r)
  have hi₀ := (hi 0).const_mul (x ^ 2 - r ^ 2)
  have hlim₁ : Tendsto (fun t => -(r * sinh t) * bell r t * cos (x * t)) atTop (𝓝 0) := by
    have h := (tendsto_mul_bounded (tendsto_weight 1 hr)
      (fun t => show |tanh t * cos (x * t)| ≤ 1 by
        rw [abs_mul]
        exact mul_le_one₀ (abs_tanh_lt_one t).le (abs_nonneg _) (abs_cos_le_one _))).const_mul (-r)
    rw [mul_zero] at h
    refine h.congr (fun t => ?_)
    simp only [weight, pow_one]
    rw [← cosh_mul_tanh t]
    ring
  have hlim₂ : Tendsto (fun t => x * (bell r t * sin (x * t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_mul_bounded
      (by simpa only [weight_zero] using tendsto_weight 0 hr) (fun t => abs_sin_le_one (x * t))).const_mul x
  have hlim : Tendsto G atTop (𝓝 0) := by simpa only [add_zero] using hlim₁.add hlim₂
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t)
    ((hi₂.add hi₁).add hi₀) hlim
  have he := integral_add (hi₂.add hi₁) hi₀
  simp only [Pi.add_apply] at he
  rw [he] at h
  have he' := integral_add hi₂ hi₁
  rw [he', integral_const_mul, integral_const_mul, integral_const_mul] at h
  simp [G] at h
  change r ^ 2 * cosine x 2 r + -(r * cosine x 1 r) +
    (x ^ 2 - r ^ 2) * cosine x 0 r = 0 at h
  linear_combination h

private noncomputable def K (x y : ℝ) : ℝ := cosine x 0 (exp y)
private noncomputable def K' (x y : ℝ) : ℝ := -(exp y * cosine x 1 (exp y))
private noncomputable def F (x y : ℝ) : ℝ := sine x 0 (exp y) / x

private lemma hasDerivAt_F {x : ℝ} (hx : 0 < x) (y : ℝ) :
    HasDerivAt (F x) (-K x y) y := by
  have h := ((hasDerivAt_sine x 0 (exp_pos y)).scomp y (hasDerivAt_exp y)).div_const x
  change HasDerivAt (F x) (exp y * -sine x 1 (exp y) / x) y at h
  rw [mul_neg, sine_one_eq x (exp_pos y), neg_div, mul_div_cancel_left₀ _ hx.ne'] at h
  exact h

private lemma hasDerivAt_K (x y : ℝ) : HasDerivAt (K x) (K' x y) y := by
  have h := (hasDerivAt_cosine x 0 (exp_pos y)).scomp y (hasDerivAt_exp y)
  change HasDerivAt (K x) (exp y * -cosine x 1 (exp y)) y at h
  rw [mul_neg] at h
  exact h

private lemma hasDerivAt_K' (x y : ℝ) :
    HasDerivAt (K' x) ((exp y ^ 2 - x ^ 2) * K x y) y := by
  have h := ((hasDerivAt_exp y).mul
    ((hasDerivAt_cosine x 1 (exp_pos y)).scomp y (hasDerivAt_exp y))).neg
  refine h.congr_deriv ?_
  simp only [smul_eq_mul, Function.comp_apply, K]
  linear_combination cosine_ode x (exp_pos y)

private lemma tendsto_moment {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ t, |g t| ≤ 1) :
    Tendsto (moment g 0) atTop (𝓝 0) := by
  unfold moment
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun r t => bell r t * g t)
    (f := fun _ => 0) (bell 1)
    (Eventually.of_forall fun r => ((continuous_bell r).mul hg).aestronglyMeasurable)
    ?_ (by simpa only [IntegrableOn, weight_zero] using weight_integrable 0 (show (0 : ℝ) < 1 by norm_num)) ?_
  · simpa only [integral_zero, weight_zero] using h
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bell_pos r t)]
      exact (mul_le_of_le_one_right (bell_pos r t).le (hb t)).trans (bell_antitone t hr)
  · exact Eventually.of_forall fun t => by
      have ht := (tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (cosh_pos' t)))).mul_const (g t)
      simpa only [Function.comp_def, bell, neg_mul, mul_neg, mul_comm, id_eq, zero_mul, mul_zero] using ht

private lemma tendsto_F (x : ℝ) : Tendsto (F x) atTop (𝓝 0) := by
  have hg : Continuous (fun t => tanh t * sin (x * t)) := continuous_tanh'.mul (by fun_prop)
  have hb (t : ℝ) : |tanh t * sin (x * t)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_tanh_lt_one t).le (abs_nonneg _) (abs_sin_le_one _)
  change Tendsto (fun y => moment (fun t => tanh t * sin (x * t)) 0 (exp y) / x) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, zero_mul, Function.comp_def] using
    ((tendsto_moment hg hb).comp tendsto_exp_atTop).mul_const x⁻¹

private lemma eventually_cosine_pos {x : ℝ} (hx : 0 < x) :
    ∀ᶠ r in atTop, 0 < cosine x 0 r := by
  let d := x⁻¹
  let a := d / 2
  have hd : 0 < d := inv_pos.mpr hx
  have ha : 0 < a := by dsimp [a]; positivity
  have had : a < d := by dsimp [a]; linarith
  have hcos (t : ℝ) (ht : 0 ≤ t) (htd : t ≤ d) : 1 / 2 ≤ cos (x * t) := by
    have hxt : x * t ≤ 1 := by
      calc x * t ≤ x * d := mul_le_mul_of_nonneg_left htd hx.le
        _ = 1 := mul_inv_cancel₀ hx.ne'
    have hxt0 : 0 ≤ x * t := mul_nonneg hx.le ht
    have hsq := mul_le_mul hxt hxt hxt0 (show (0 : ℝ) ≤ 1 by norm_num)
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x * t)]
  let c := cosh d - cosh a
  have hc : 0 < c := sub_pos.mpr (cosh_strictMonoOn ha.le hd.le had)
  let M := ∫ t in Ioi (0 : ℝ), bell 1 t
  have hi : IntegrableOn (bell 1) (Ioi 0) := by
    simpa only [weight_zero] using weight_integrable 0 (show (0 : ℝ) < 1 by norm_num)
  let E := fun r => exp (cosh a) * exp (-(r - 1) * c)
  have hE : Tendsto (fun r => E r * M) atTop (𝓝 0) := by
    have hlin : Tendsto (fun r : ℝ => -(r - 1) * c) atTop atBot := by
      have h := (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
      simpa only [sub_eq_add_neg, neg_mul, mul_comm, mul_neg, id_eq] using
        h.const_mul_atTop_of_neg (neg_neg_of_pos hc)
    simpa only [E, Function.comp_def, mul_zero, zero_mul] using
      ((tendsto_exp_atBot.comp hlin).const_mul (exp (cosh a))).mul_const M
  have hSmall := (tendsto_order.mp hE).2 (a / 2) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hSmall] with r hr hs
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let A := (Ioc (0 : ℝ) a).indicator (fun _ => bell r a / 2)
  have hA : IntegrableOn A (Ioi 0) := by
    apply IntegrableOn.integrable_indicator
    · exact integrableOn_const (by
        rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
          Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top)
    · exact measurableSet_Ioc
  have hLower : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      A t - (bell r a * E r) * bell 1 t ≤ bell r t * cos (x * t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have herr : 0 ≤ (bell r a * E r) * bell 1 t := by unfold E; positivity [bell_pos r a, bell_pos 1 t]
    by_cases hta : t ≤ a
    · have hb : bell r a ≤ bell r t :=
        exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
          (cosh_strictMonoOn.monotoneOn ht0.le ha.le hta) hr0.le))
      rw [show A t = bell r a / 2 from indicator_of_mem (show t ∈ Ioc (0 : ℝ) a from ⟨ht, hta⟩) _]
      have h₁ := mul_le_mul hb (hcos t ht0.le (hta.trans had.le))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (bell_pos r t).le
      linarith
    have hAt : A t = 0 := indicator_of_notMem (show t ∉ Ioc (0 : ℝ) a from fun h => hta h.2) _
    rw [hAt, zero_sub]
    by_cases htd : t ≤ d
    · exact (neg_nonpos.mpr herr).trans
        (mul_nonneg (bell_pos r t).le (by linarith [hcos t ht0.le htd]))
    · have htail : bell r t ≤ (bell r a * E r) * bell 1 t := by
        unfold bell E
        rw [← exp_add, ← exp_add, ← exp_add]
        apply exp_le_exp.mpr
        have hct : cosh d ≤ cosh t :=
          cosh_strictMonoOn.monotoneOn hd.le ht0.le (le_of_not_ge htd)
        have hm := mul_le_mul_of_nonneg_left hct (show 0 ≤ r - 1 by linarith)
        dsimp [c]
        nlinarith
      have hcos' := mul_le_mul_of_nonneg_left (neg_one_le_cos (x * t)) (bell_pos r t).le
      linarith
  have hR : IntegrableOn (fun t => bell r t * cos (x * t)) (Ioi 0) := by
    rw [← weight_zero]
    exact integrable_weight_mul 0 hr0 (by fun_prop) (fun t => abs_cos_le_one _)
  have hL := hi.const_mul (bell r a * E r)
  have h := integral_mono_ae (hA.sub hL) hR hLower
  rw [integral_sub' hA hL, integral_const_mul, show (∫ t in Ioi (0 : ℝ), bell 1 t) = M from rfl] at h
  have hAi : (∫ t in Ioi (0 : ℝ), A t) = (bell r a / 2) * a := by
    unfold A
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self, integral_const]
    simp [measureReal_def, Real.volume_Ioc, ha.le, mul_comm]
  rw [hAi] at h
  have hpos := mul_pos (bell_pos r a) (sub_pos.mpr hs)
  have he : (bell r a / 2) * a - bell r a * E r * M = bell r a * (a / 2 - E r * M) := by ring
  have hgoal : 0 < ∫ t in Ioi (0 : ℝ), bell r t * cos (x * t) := by
    linarith only [h, hpos, he]
  simpa only [cosine, moment, weight_zero] using hgoal

private lemma right_slope {f : ℝ → ℝ} {a m : ℝ} (h : HasDerivAt f m a) :
    Tendsto (slope f a) (𝓝[>] a) (𝓝 m) :=
  h.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ ht => ne_of_gt ht)

private lemma right_increment {f : ℝ → ℝ} {a m : ℝ} (h : HasDerivAt f m a) (hm : 0 < m) :
    ∃ b > a, ∀ t ∈ Ioo a b, f a < f t := by
  have he := (tendsto_order.mp (right_slope h)).1 0 hm
  rw [(nhdsGT_basis a).eventually_iff] at he
  obtain ⟨b, hb, he⟩ := he
  refine ⟨b, hb, fun t ht => ?_⟩
  have hs := he ht
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr ht.1), zero_mul] at hs
  exact sub_pos.mp hs

private lemma deriv_nonneg_of_right {f : ℝ → ℝ} {a b m : ℝ} (h : HasDerivAt f m a)
    (hab : a < b) (hf : ∀ t ∈ Ioo a b, f a ≤ f t) : 0 ≤ m := by
  let : (𝓝[>] a).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine ge_of_tendsto (right_slope h) ?_
  rw [(nhdsGT_basis a).eventually_iff]
  refine ⟨b, hab, fun t ht => ?_⟩
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hf t ht)) (sub_nonneg.mpr ht.1.le)

private lemma first_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (ha : f a < 0) (hb : 0 ≤ f b) :
    ∃ c ∈ Ioc a b, f c = 0 ∧ ∀ t ∈ Icc a c, t < c → f t < 0 := by
  let S := Ici a ∩ {t | f t = 0}
  obtain ⟨z, hz, hzf⟩ := intermediate_value_Icc hab.le hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨ha.le, hb⟩)
  have hzS : z ∈ S := ⟨hz.1, hzf⟩
  have hbd : BddBelow S := ⟨a, fun _ ht => ht.1⟩
  let c := sInf S
  have hcS : c ∈ S := (isClosed_Ici.inter (isClosed_eq hf continuous_const)).csInf_mem ⟨z, hzS⟩ hbd
  have hac : a < c := lt_of_le_of_ne hcS.1 (fun h => ha.ne (h ▸ hcS.2))
  have hcb : c ≤ b := (csInf_le hbd hzS).trans hz.2
  refine ⟨c, ⟨hac, hcb⟩, hcS.2, fun t ht htc => lt_of_not_ge fun hft => ?_⟩
  obtain ⟨w, hw, hwf⟩ := intermediate_value_Icc ht.1 hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f a) (f t) from ⟨ha.le, hft⟩)
  exact not_lt_of_ge ((csInf_le hbd (show w ∈ S from ⟨hw.1, hwf⟩)).trans hw.2) htc

-- adapted from `curve_unique` in arxiv-2211.14630.lean
private lemma ode_zero_unique {u v q : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (q t * u t) t) (hq : Monotone q)
    {a b : ℝ} (hab : a ≤ b) (hua : u a = 0) (hva : v a = 0) : u b = 0 := by
  let L : NNReal := ⟨|q a| + |q b|, by positivity⟩
  let V := fun t (p : ℝ × ℝ) => (p.2, q t * p.1)
  have hu₀ : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hv₀ : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have he : EqOn (fun t => (u t, v t)) (fun _ => (0, 0)) (Icc a b) := by
    apply ODE_solution_unique_of_mem_Icc_right (v := V) (s := fun _ => univ) (K := max 1 L)
    · intro t ht
      have ht' : ‖q t‖₊ ≤ L := by
        change |q t| ≤ |q a| + |q b|
        exact abs_le.mpr ⟨by linarith [hq ht.1, neg_abs_le (q a), abs_nonneg (q b)],
          by linarith [hq ht.2.le, le_abs_self (q b), abs_nonneg (q a)]⟩
      exact ((LipschitzWith.prod_snd.prodMk
        ((lipschitzWith_smul (β := ℝ) (q t)).comp LipschitzWith.prod_fst)).weaken
          (by rw [mul_one]; exact max_le_max le_rfl ht')).lipschitzOnWith
    · exact (hu₀.prodMk hv₀).continuousOn
    · intro t _
      exact ((hu t).prodMk (hv t)).hasDerivWithinAt
    · simp
    · exact continuousOn_const
    · intro t _
      change HasDerivWithinAt (fun _ => ((0, 0) : ℝ × ℝ)) (0, q t * 0) (Ici t) t
      rw [mul_zero]
      exact hasDerivWithinAt_const t (Ici t) ((0, 0) : ℝ × ℝ)
    · simp
    · simp [hua, hva]
  exact congrArg Prod.fst (he ⟨hab, le_rfl⟩)

private lemma eventually_positive_of_deriv {P u : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (-u t) t) (hP_lim : Tendsto P atTop (𝓝 0))
    (hu : ∀ᶠ t in atTop, 0 < u t) : ∀ᶠ t in atTop, 0 < P t := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp hu
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun t => (hP t).continuousAt
  have hanti : StrictAntiOn P (Ici a) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici a) hPc.continuousOn ?_
    intro t ht
    rw [(hP t).deriv]
    exact neg_neg_of_pos (ha t (interior_subset ht))
  refine eventually_atTop.mpr ⟨a, fun b hb => ?_⟩
  have hb' : b + 1 ∈ Ici a := by simp only [mem_Ici]; linarith
  have hn : 0 ≤ P (b + 1) := by
    refine le_of_tendsto hP_lim ((eventually_ge_atTop (b + 1)).mono fun t ht => ?_)
    exact hanti.antitoneOn hb' (hb'.trans ht) ht
  exact hn.trans_lt (hanti hb hb' (by linarith))

/-- The Wronskian orders the ratios of two solutions that leave a common zero. -/
private lemma compare_until {L D R E p q : ℝ → ℝ} {m z : ℝ}
    (hL : ∀ t, HasDerivAt L (D t) t) (hD : ∀ t, HasDerivAt D (p t * L t) t)
    (hR : ∀ t, HasDerivAt R (E t) t) (hE : ∀ t, HasDerivAt E (q t * R t) t)
    (hL0 : L 0 = 0) (hR0 : R 0 = 0) (hDm : D 0 = m) (hEm : E 0 = m) (hm : 0 < m)
    (hz : 0 < z) (hpos : ∀ t ∈ Ioc 0 z, 0 < L t)
    (hnonneg : ∀ t ∈ Ioo 0 z, 0 ≤ R t) (hpq : ∀ t ∈ Ioo 0 z, p t ≤ q t) :
    L z ≤ R z := by
  let W := fun t => E t * L t - R t * D t
  have hW (t : ℝ) : HasDerivAt W ((q t - p t) * R t * L t) t := by
    refine (((hE t).mul (hL t)).sub ((hR t).mul (hD t))).congr_deriv ?_
    ring
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hW t).continuousAt
  have hWmono : MonotoneOn W (Icc 0 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hWc.continuousOn
      (fun t _ => (hW t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hW t).deriv]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hpq t ht)) (hnonneg t ht))
      (hpos t ⟨ht.1, ht.2.le⟩).le
  have hWnn (t : ℝ) (ht : t ∈ Icc 0 z) : 0 ≤ W t := by
    simpa only [W, hL0, hR0, mul_zero, zero_mul, sub_zero] using
      hWmono (show (0 : ℝ) ∈ Icc 0 z from ⟨le_rfl, hz.le⟩) ht ht.1
  have hquot (t : ℝ) (ht : t ∈ Ioc 0 z) :
      HasDerivAt (fun s => R s / L s) (W t / L t ^ 2) t :=
    (hR t).div (hL t) (hpos t ht).ne'
  have hmono : MonotoneOn (fun t => R t / L t) (Ioc 0 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun t ht => (hquot t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      exact (hquot t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hquot t ht').deriv]
      exact div_nonneg (hWnn t ⟨ht'.1.le, ht'.2⟩) (sq_nonneg _)
  have hsl : Tendsto (slope L 0) (𝓝[>] 0) (𝓝 m) := hDm ▸ right_slope (hL 0)
  have hsr : Tendsto (slope R 0) (𝓝[>] 0) (𝓝 m) := hEm ▸ right_slope (hR 0)
  have hlim : Tendsto (fun t => R t / L t) (𝓝[>] 0) (𝓝 1) := by
    have hh := hsr.div hsl hm.ne'
    rw [div_self hm.ne'] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    change slope R 0 t / slope L 0 t = R t / L t
    simp only [slope_def_field, hL0, hR0, sub_zero]
    exact div_div_div_cancel_right₀ (ne_of_gt (show 0 < t from ht)) _ _
  let : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hc : 1 ≤ R z / L z := by
    refine le_of_tendsto hlim ?_
    rw [(nhdsGT_basis (0 : ℝ)).eventually_iff]
    exact ⟨z, hz, fun t ht => hmono ⟨ht.1, ht.2.le⟩ ⟨hz, le_rfl⟩ ht.2.le⟩
  have h := (le_div_iff₀ (hpos z ⟨hz, le_rfl⟩)).mp hc
  simpa only [one_mul] using h

private lemma reflect_compare {u v q : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (q t * u t) t) (hq : Monotone q)
    {a b : ℝ} (hub : u b = 0) (hvb : 0 < v b)
    (hneg : ∀ t ∈ Ioo a b, u t < 0) :
    ∀ s ∈ Ioo 0 (b - a), -u (b - s) ≤ u (b + s) := by
  let L := fun s => -u (b - s)
  let D := fun s => v (b - s)
  let R := fun s => u (b + s)
  let E := fun s => v (b + s)
  have hL (s : ℝ) : HasDerivAt L (D s) s := by
    have h := ((hu (b - s)).comp s ((hasDerivAt_id s).const_sub b)).neg
    exact h.congr_deriv (by simp [D])
  have hD (s : ℝ) : HasDerivAt D (q (b - s) * L s) s := by
    have h := (hv (b - s)).comp s ((hasDerivAt_id s).const_sub b)
    exact h.congr_deriv (by simp [L])
  have hR (s : ℝ) : HasDerivAt R (E s) s := by
    have h := (hu (b + s)).comp s ((hasDerivAt_id s).const_add b)
    exact h.congr_deriv (by simp [E])
  have hE (s : ℝ) : HasDerivAt E (q (b + s) * R s) s := by
    have h := (hv (b + s)).comp s ((hasDerivAt_id s).const_add b)
    exact h.congr_deriv (by simp [R])
  have hR0 : R 0 = 0 := by simp [R, hub]
  have hcompare (z : ℝ) (hz : z ∈ Ioo 0 (b - a))
      (hnn : ∀ t ∈ Ioo 0 z, 0 ≤ R t) : L z ≤ R z := by
    refine compare_until hL hD hR hE (m := v b) (by simp [L, hub]) hR0
      (by simp [D]) (by simp [E]) hvb hz.1 ?_ hnn ?_
    · intro t ht
      exact neg_pos.mpr (hneg (b - t) ⟨by linarith [ht.2, hz.2], by linarith [ht.1]⟩)
    · intro t ht
      exact hq (show b - t ≤ b + t by linarith [ht.1])
  have hcR : Continuous R := continuous_iff_continuousAt.2 fun t => (hR t).continuousAt
  obtain ⟨δ, hδ, hδR⟩ := right_increment (hR 0) (show 0 < E 0 by simpa [E] using hvb)
  have hRpos (z : ℝ) (hz : z ∈ Ioo 0 (b - a)) : 0 < R z := by
    by_contra! hn
    let c := min (δ / 2) (z / 2)
    have hc0 : 0 < c := lt_min (by linarith) (by linarith [hz.1])
    have hcδ : c < δ := (min_le_left _ _).trans_lt (by linarith)
    have hcz : c < z := (min_le_right _ _).trans_lt (by linarith [hz.1])
    have hcR' : R 0 < R c := hδR c ⟨hc0, hcδ⟩
    rw [hR0] at hcR'
    obtain ⟨w, hw, hw0, hwpos⟩ := first_zero hcR.neg hcz (neg_neg_of_pos hcR') (neg_nonneg.mpr hn)
    have hw' : w ∈ Ioo 0 (b - a) := ⟨hc0.trans hw.1, hw.2.trans_lt hz.2⟩
    have hnn (t : ℝ) (ht : t ∈ Ioo 0 w) : 0 ≤ R t := by
      by_cases htc : t ≤ c
      · have h := hδR t ⟨ht.1, htc.trans_lt hcδ⟩
        linarith
      · exact le_of_lt (neg_neg_iff_pos.mp (hwpos t ⟨le_of_not_ge htc, ht.2.le⟩ ht.2))
    have hle := hcompare w hw' hnn
    have hpos : 0 < L w :=
      neg_pos.mpr (hneg (b - w) ⟨by linarith [hw'.2], by linarith [hw'.1]⟩)
    change -R w = 0 at hw0
    linarith
  intro s hs
  exact hcompare s hs fun t ht => (hRpos t ⟨ht.1, ht.2.trans hs.2⟩).le

/-- A primitive vanishing at infinity is positive when each negative lobe is
dominated by its reflection into the following positive lobe. -/
private lemma positive_primitive {P u v q : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (-u t) t) (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (q t * u t) t) (hq : Monotone q)
    (hlim : Tendsto P atTop (𝓝 0)) (hpos : ∀ᶠ t in atTop, 0 < u t) :
    ∀ y, 0 < P y := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp hpos
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun t => (hP t).continuousAt
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hv_ne (t : ℝ) (ht : u t = 0) : v t ≠ 0 := by
    intro hvt
    exact (hB (max t B) (le_max_right _ _)).ne'
      (ode_zero_unique hu hv hq (le_max_left _ _) ht hvt)
  intro y
  by_contra! hy
  let S := {t | P t ≤ 0}
  have hS : IsClosed S := isClosed_le hPc continuous_const
  obtain ⟨A, hA⟩ := eventually_atTop.mp (eventually_positive_of_deriv hP hlim hpos)
  have hbd : BddAbove S := ⟨A, fun t ht => le_of_not_ge fun hAt => (hA t hAt).not_ge ht⟩
  let a := sSup S
  have ha : P a ≤ 0 := hS.csSup_mem ⟨y, hy⟩ hbd
  have haf (t : ℝ) (ht : a < t) : 0 < P t :=
    lt_of_not_ge fun ht' => ht.not_ge (le_csSup hbd (show t ∈ S from ht'))
  have hua : u a ≤ 0 := by
    have hn : 0 ≤ -u a := deriv_nonneg_of_right (hP a) (b := a + 1) (by linarith)
      (fun t ht => ha.trans (haf t ht.1).le)
    linarith
  have hstart : ∃ d > a, ∀ t ∈ Ioo a d, u t < 0 := by
    rcases hua.lt_or_eq with hlt | heq
    · have hh : ∀ᶠ t in 𝓝[>] a, u t < 0 :=
        eventually_nhdsWithin_of_eventually_nhds
          ((huc.continuousAt (x := a)).eventually (Iio_mem_nhds hlt))
      rw [(nhdsGT_basis a).eventually_iff] at hh
      exact hh
    · have hvlt : v a < 0 := by
        by_contra! hnv
        have hvp := lt_of_le_of_ne hnv (Ne.symm (hv_ne a heq))
        obtain ⟨d, hd, hdd⟩ := right_increment (hu a) hvp
        have hanti : StrictAntiOn P (Icc a d) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hPc.continuousOn ?_
          intro t ht
          rw [interior_Icc] at ht
          rw [(hP t).deriv]
          have hp := hdd t ht
          linarith
        exact (haf d hd).not_ge
          ((hanti ⟨le_rfl, hd.le⟩ ⟨hd.le, le_rfl⟩ hd).le.trans ha)
      obtain ⟨d, hd, hdd⟩ := right_increment (hu a).neg (neg_pos.mpr hvlt)
      refine ⟨d, hd, fun t ht => ?_⟩
      have hh := hdd t ht
      change -u a < -u t at hh
      linarith
  obtain ⟨d, hd, hdneg⟩ := hstart
  let c := (a + d) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [c]; linarith
  let b₀ := max (c + 1) B
  have hcb₀ : c < b₀ := (by linarith : c < c + 1).trans_le (le_max_left _ _)
  obtain ⟨b, hb, hub, hbneg⟩ := first_zero huc hcb₀ (hdneg c ⟨hac, hcd⟩)
    (hB b₀ (le_max_right _ _)).le
  have hab : a < b := hac.trans hb.1
  have hneg (t : ℝ) (ht : t ∈ Ioo a b) : u t < 0 := by
    by_cases htc : t ≤ c
    · exact hdneg t ⟨ht.1, htc.trans_lt hcd⟩
    · exact hbneg t ⟨le_of_not_ge htc, ht.2.le⟩ ht.2
  have hvb : 0 < v b := by
    have h : HasDerivAt (fun s => -u (b - s)) (v b) 0 := by
      have hh := ((hu (b - 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub b)).neg
      exact hh.congr_deriv (by simp)
    have hn : 0 ≤ v b := deriv_nonneg_of_right h (sub_pos.mpr hab) (fun t ht => by
      rw [sub_zero, hub, neg_zero]
      exact neg_nonneg.mpr (hneg (b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).le)
    exact lt_of_le_of_ne hn (Ne.symm (hv_ne b hub))
  have href := reflect_compare hu hv hq hub hvb hneg
  let G := fun s => P (b + s) - P (b - s)
  have hG (s : ℝ) : HasDerivAt G (-u (b + s) - u (b - s)) s := by
    have h₁ := (hP (b + s)).comp s ((hasDerivAt_id s).const_add b)
    have h₂ := (hP (b - s)).comp s ((hasDerivAt_id s).const_sub b)
    exact (h₁.sub h₂).congr_deriv (by ring)
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hG t).continuousAt
  have hanti : AntitoneOn G (Icc 0 (b - a)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hGc.continuousOn
      (fun t _ => (hG t).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hG s).deriv]
    linarith [href s hs]
  have hGle := hanti ⟨le_rfl, sub_nonneg.mpr hab.le⟩
    ⟨sub_nonneg.mpr hab.le, le_rfl⟩ (sub_nonneg.mpr hab.le)
  have hh : P (b + (b - a)) - P a ≤ 0 := by
    simpa [G, show b - (b - a) = a by ring] using hGle
  have hfuture := haf (b + (b - a)) (by linarith)
  linarith

private lemma sine_positive {x : ℝ} (hx : 0 < x) :
    0 < ∫ t : ℝ in Ioi 0, tanh t * exp (-cosh t) * sin (x * t) := by
  have hq : Monotone (fun y : ℝ => exp y ^ 2 - x ^ 2) := by
    intro a b hab
    exact sub_le_sub_right (pow_le_pow_left₀ (exp_pos a).le (exp_le_exp.mpr hab) 2) _
  have hpos : ∀ᶠ y in atTop, 0 < K x y :=
    tendsto_exp_atTop.eventually (eventually_cosine_pos hx)
  have h := positive_primitive (hasDerivAt_F hx) (hasDerivAt_K x) (hasDerivAt_K' x)
    hq (tendsto_F x) hpos 0
  have h' := (div_pos_iff_of_pos_right hx).mp (show 0 < sine x 0 (exp 0) / x from h)
  rw [exp_zero] at h'
  unfold sine moment at h'
  rw [weight_zero] at h'
  refine h'.trans_le (le_of_eq (integral_congr_ae ?_))
  exact Eventually.of_forall fun t => by
    change bell 1 t * (tanh t * sin (x * t)) = tanh t * exp (-cosh t) * sin (x * t)
    unfold bell
    rw [one_mul]
    ring

end OMA.SineCosh

theorem OMA.solution : type_of% @OMA.S_mo_432958.main :=
  fun _ hx => OMA.SineCosh.sine_positive hx
