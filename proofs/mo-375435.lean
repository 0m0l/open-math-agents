import OMAStatements.S_mo_375435

/-!
Source: https://mathoverflow.net/questions/375435
Credit: @yuanli19960805

For background see I. Karatzas and S. Shreve, Brownian Motion and
Stochastic Calculus, second edition, §5.5, on one-dimensional diffusions.

Here the starting law is the bounded-exit form of Dynkin's formula. For
a classical nonexplosive Itô solution with continuous drift, apply Itô's
formula up to exit from [a,b] or time n, whichever comes first. The stopped
stochastic integral has mean zero by boundedness of the derivative on the
interval. Exit has finite mean by the same argument applied to exp(λx):
its generator has positive minimum there for sufficiently large λ. Thus
bounded and monotone convergence give the indicated stopping identity.
The formal argument starts at this bounded-interval law.

Write S(x) for the integral of exp V from x to b and T(x) for the proposed
mean. Testing with S and T gives respectively the probability of exiting
at a and the mean exit time T(y) − S(y) T(a)/S(a). As a decreases without
bound, S(a) diverges while the ratio of derivatives tends to zero.
Continuity on compact time intervals forces the visits to a to escape to
infinity. Fatou's lemma and domination by the visit to b identify the
one-sided mean, including its finiteness. The same derivative-ratio lemma
at the opposite end evaluates the OU asymptotic by a Gaussian integral.
-/

namespace OMA.P_mo_375435
open OMA.S_mo_375435 MeasureTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω]

private theorem eventuallyBelow {f g f' g' : ℝ → ℝ} {L c : ℝ}
    (hf : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (hg : ∀ᶠ t in atTop, HasDerivAt g (g' t) t)
    (hp : ∀ᶠ t in atTop, 0 < g' t) (ht : Tendsto g atTop atTop)
    (h : Tendsto (fun t => f' t / g' t) atTop (𝓝 L)) (hc : c < L) :
    ∀ᶠ t in atTop, c < f t / g t := by
  obtain ⟨u, hcu, hu⟩ := exists_between hc
  obtain ⟨r,hr⟩ := eventually_atTop.1
    (hf.and (hg.and (hp.and (h.eventually (lt_mem_nhds hu)))))
  have hd (x : ℝ) (hx : x ∈ Ici r) :
      HasDerivAt (fun t => f t - u * g t) (f' x - u * g' x) x :=
    (hr x hx).1.sub ((hr x hx).2.1.const_mul u)
  have hm : MonotoneOn (fun t => f t - u * g t) (Ici r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici r)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨hp',hh⟩ := (hr x (interior_subset hx)).2.2
    exact sub_nonneg.mpr ((lt_div_iff₀ hp').mp hh).le
  filter_upwards [eventually_ge_atTop r, ht.eventually (eventually_gt_atTop 0),
    (ht.const_div_atTop (u * g r - f r)).eventually (gt_mem_nhds (sub_pos.mpr hcu))]
    with t hrt hgt hsmall
  have hb := hm (mem_Ici.mpr (le_refl r)) (show t ∈ Ici r from hrt) hrt
  apply (lt_div_iff₀ hgt).mpr
  have he := (div_lt_iff₀ hgt).mp hsmall
  dsimp only at hb
  nlinarith

private theorem quotientLimit {f g f' g' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (hg : ∀ᶠ t in atTop, HasDerivAt g (g' t) t)
    (hp : ∀ᶠ t in atTop, 0 < g' t) (ht : Tendsto g atTop atTop)
    (h : Tendsto (fun t => f' t / g' t) atTop (𝓝 L)) :
    Tendsto (fun t => f t / g t) atTop (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun _ hc => eventuallyBelow hf hg hp ht h hc, ?_⟩
  intro c hc
  have hn : Tendsto (fun t => -f' t / g' t) atTop (𝓝 (-L)) := by
    simpa only [neg_div] using h.neg
  have hv := eventuallyBelow (f := fun t => -f t) (hf.mono fun _ hx => hx.neg)
    hg hp ht hn (neg_lt_neg hc)
  simpa only [neg_div, neg_lt_neg_iff] using hv

private def scale (V : ℝ → ℝ) (b x : ℝ) := ∫ t in x..b, exp (V t)

private theorem massDer {V : ℝ → ℝ} (hV : Continuous V)
    (hi : Integrable (fun x => exp (-V x))) (x : ℝ) :
    HasDerivAt (mass V) (exp (-V x)) x := by
  have he : mass V = fun z => (∫ t in (0 : ℝ)..z, exp (-V t)) + mass V 0 := by
    funext z
    unfold mass
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn, sub_add_cancel]
  have hc : Continuous (fun t => exp (-V t)) := hV.neg.rexp
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

private theorem massTop {V : ℝ → ℝ} (hi : Integrable (fun x => exp (-V x))) :
    Tendsto (mass V) atTop (𝓝 (∫ x, exp (-V x))) := by
  have he (z : ℝ) : mass V z = (∫ x, exp (-V x)) - ∫ x in Ioi z, exp (-V x) := by
    rw [eq_sub_iff_add_eq, mass, ← compl_Iic]
    exact integral_add_compl measurableSet_Iic hi
  have ht : Tendsto (fun z => ∫ x in Ioi z, exp (-V x)) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  simpa only [funext he, sub_zero] using ht.const_sub (∫ x, exp (-V x))

private theorem scaleDer {V : ℝ → ℝ} (hV : Continuous V) (b x : ℝ) :
    HasDerivAt (scale V b) (-exp (V x)) x := by
  have hc : Continuous (fun t => exp (V t)) := hV.rexp
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x b)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private theorem contWeight {V : ℝ → ℝ} (hV : Continuous V)
    (hi : Integrable (fun x => exp (-V x))) (s : ℝ) :
    Continuous (fun t => exp (V t) * (2/s * mass V t)) :=
  hV.rexp.mul (continuous_const.mul (continuous_iff_continuousAt.mpr
    fun x => (massDer hV hi x).continuousAt))

private theorem answerDer {V : ℝ → ℝ} (hV : Continuous V)
    (hi : Integrable (fun x => exp (-V x))) (s b x : ℝ) :
    HasDerivAt (fun z => answer s V z b) (-(exp (V x) * (2/s * mass V x))) x := by
  have hc := contWeight hV hi s
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x b)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private theorem scaleBig {V : ℝ → ℝ} (hV : Continuous V)
    {m : ℝ} (hm : ∀ t, m ≤ V t) (b : ℝ) :
    Tendsto (fun t => scale V b (-t)) atTop atTop := by
  have ht : Tendsto (fun t : ℝ => (b+t) * exp m) atTop atTop :=
    (tendsto_atTop_add_const_left atTop b tendsto_id).atTop_mul_const (exp_pos _)
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards [eventually_ge_atTop (-b)] with t h
  calc
    _ = ∫ _ in -t..b, exp m := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]
    _ ≤ _ := intervalIntegral.integral_mono_on (by linarith : -t ≤ b)
      intervalIntegrable_const (hV.rexp.intervalIntegrable _ _)
      (fun x _ => exp_le_exp.mpr (hm x))

private theorem correction {V : ℝ → ℝ} (hV : Continuous V) {m : ℝ}
    (hm : ∀ t, m ≤ V t) (hi : Integrable (fun x => exp (-V x))) (s b : ℝ) :
    Tendsto (fun t => answer s V (-t) b / scale V b (-t)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => mass V (-t)) atTop (𝓝 0) :=
    tendsto_integral_Iic_zero tendsto_neg_atTop_atBot
  refine quotientLimit (f' := fun t => exp (V (-t)) * (2/s * mass V (-t)))
    (g' := fun t => exp (V (-t))) ?_ ?_ (Eventually.of_forall fun _ => exp_pos _)
    (scaleBig hV hm b) ?_
  · exact Eventually.of_forall fun t => by
      simpa [Function.comp_def] using (answerDer hV hi s b (-t)).comp t (hasDerivAt_id' t).neg
  · exact Eventually.of_forall fun t => by
      simpa [Function.comp_def] using (scaleDer hV b (-t)).comp t (hasDerivAt_id' t).neg
  · have hh := h0.const_mul (2/s)
    rw [mul_zero] at hh
    refine hh.congr' (Eventually.of_forall fun t => ?_)
    exact ((mul_div_cancel_left₀ _ (exp_ne_zero _))).symm

private theorem boundedFormula {μ : Measure Ω} {X : Ω → ℝ → ℝ} {s y a b : ℝ} {V : ℝ → ℝ}
    (law : StoppedLaw μ X s V y) (ha : a < y) (hb : y < b)
    (hd : Differentiable ℝ V) (hi : Integrable (fun x => exp (-V x)))
    (hn : scale V b a ≠ 0) :
    twoSided μ X a b = ENNReal.ofReal
      (answer s V y b - scale V b y * (answer s V a b / scale V b a)) := by
  obtain ⟨hfinite, test⟩ := law.2.2.2 a b ha hb
  have hzero : scale V b b = 0 := by simp [scale]
  have ht : answer s V b b = 0 := by simp [answer]
  have h₀ := test (scale V b) (fun x => -exp (V x)) 0 (scaleDer hd.continuous b) (by
    intro x
    convert (hd x).hasDerivAt.exp.neg using 1 <;> try rfl
    ring)
  have h₁ := test (fun x => answer s V x b) (fun x => -(exp (V x) * (2/s * mass V x)))
      (-1) (answerDer hd.continuous hi s b) (by
    intro x
    have he := ((hd x).hasDerivAt.exp.mul
      ((massDer hd.continuous hi x).const_mul (2/s))).neg
    convert he using 1 <;> try rfl
    rw [exp_neg]
    field_simp
    ring)
  dsimp only at h₀ h₁
  rw [hzero, mul_zero, add_zero, zero_mul, add_zero] at h₀
  rw [ht, mul_zero, add_zero, neg_one_mul] at h₁
  rw [← ENNReal.ofReal_toReal hfinite, ← h₀]
  congr 1
  rw [mul_assoc, mul_div_cancel₀ _ hn, h₁]
  ring

private theorem leaveCompact {W : Type} {X : W → ℝ → ℝ} (w : W) (hc : Continuous (X w)) :
    Tendsto (fun t : ℝ => visit X (-t) w) atTop (𝓝 ∞) := by
  apply ENNReal.tendsto_nhds_top_iff_nnreal.mpr
  intro r
  obtain ⟨m, hm⟩ := isCompact_Icc.bddBelow_image
    (hc.continuousOn (s := Icc 0 ((r : ℝ) + 1)))
  filter_upwards [eventually_gt_atTop (-m)] with t ht
  refine lt_of_lt_of_le (b := ENNReal.ofReal ((r : ℝ) + 1)) ?_ (le_sInf ?_)
  · rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  · rintro _ ⟨z, hz, he, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    by_contra! hu
    have hl := hm (mem_image_of_mem (X w)
      (show z ∈ Icc 0 ((r : ℝ) + 1) from ⟨hz, hu.le⟩))
    change m ≤ X w z at hl
    linarith

private theorem exactMean {μ : Measure Ω} {X : Ω → ℝ → ℝ} {s y b : ℝ} {V : ℝ → ℝ}
    (law : StoppedLaw μ X s V y) (hb : y < b) (hd : Differentiable ℝ V)
    {m : ℝ} (hm : ∀ t, m ≤ V t) (hi : Integrable (fun x => exp (-V x))) :
    mean μ X b = ENNReal.ofReal (answer s V y b) := by
  have hlim : Tendsto (fun t : ℝ => twoSided μ X (-t) b)
      atTop (𝓝 (ENNReal.ofReal (answer s V y b))) := by
    have h := ((correction hd.continuous hm hi s b).const_mul (scale V b y)).const_sub
      (answer s V y b)
    rw [mul_zero, sub_zero] at h
    refine (ENNReal.tendsto_ofReal h).congr' ?_
    filter_upwards [eventually_gt_atTop (-y),
      (scaleBig hd.continuous hm b).eventually (eventually_gt_atTop 0)] with t ht ht'
    exact (boundedFormula law (by linarith : -t < y) hb hd hi ht'.ne').symm
  refine le_antisymm ?_ (le_of_tendsto hlim (Eventually.of_forall fun t =>
    lintegral_mono (fun w => min_le_right _ _)))
  let f := fun (t : ℝ) (w : Ω) => min (visit X (-t) w) (visit X b w)
  have hpt (w : Ω) : liminf (fun t => f t w) atTop = visit X b w := by
    have he := (leaveCompact w (law.2.1 w).1).min (tendsto_const_nhds (x := visit X b w))
    rw [min_eq_right le_top] at he
    exact he.liminf_eq
  have hfat := lintegral_liminf_le (μ := μ) (f := f) (u := atTop)
    (fun t => (law.2.2.1 (-t)).min (law.2.2.1 b))
  simp_rw [hpt] at hfat
  exact hfat.trans_eq hlim.liminf_eq

private theorem answerNonneg {s : ℝ} (hs : 0 < s) (V : ℝ → ℝ) {y b : ℝ}
    (hb : y ≤ b) : 0 ≤ answer s V y b := by
  refine intervalIntegral.integral_nonneg_of_ae hb (Eventually.of_forall fun t => ?_)
  exact mul_nonneg (exp_pos _).le (mul_nonneg (by positivity : 0 ≤ 2/s)
    (integral_nonneg fun _ => (exp_pos _).le))

private theorem growthTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun r : ℝ => exp (k*r^2)/r) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_id.const_mul_atTop hk)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  apply (le_div_iff₀ hr).mpr
  simp only [id_eq]
  nlinarith [add_one_le_exp (k*r^2)]

private theorem ratioOU {k s : ℝ} (hk : 0 < k) (y x₀ : ℝ) :
    Tendsto (fun r => answer s (fun x => k*(x-x₀)^2) y (x₀+r) / (exp (k*r^2)/r))
      atTop (𝓝 ((2/s * √(π/k))/(2*k))) := by
  let V := fun x : ℝ => k*(x-x₀)^2
  have hv : Continuous V := by unfold V; fun_prop
  have hi : Integrable (fun x => exp (-V x)) := by
    simpa only [V, neg_mul] using (integrable_exp_neg_mul_sq hk).comp_sub_right x₀
  have hm : Tendsto (fun r : ℝ => mass V (x₀+r)) atTop (𝓝 (√(π/k))) := by
    have eq : (∫ x : ℝ, exp (-V x)) = √(π/k) := by
      simpa only [V, neg_mul] using
        ((integral_sub_right_eq_self (μ := volume) (fun x : ℝ => exp (-k*x^2)) x₀).trans (integral_gaussian k))
    rw [← eq]
    exact (massTop hi).comp (tendsto_atTop_add_const_left atTop x₀ tendsto_id)
  let d := fun r : ℝ => 2*k - 1/r^2
  have hD : Tendsto d atTop (𝓝 (2*k)) := by
    simpa only [d, sub_zero] using
      ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_div_atTop 1).const_sub (2*k)
  have hp := hD.eventually (lt_mem_nhds (by positivity : 0 < 2*k))
  refine quotientLimit (f' := fun r => exp (k*r^2) * (2/s * mass V (x₀+r)))
    (g' := fun r => exp (k*r^2) * d r) ?_ ?_ ?_ (growthTop hk) ?_
  · have hc := contWeight hv hi s
    refine Eventually.of_forall fun r => ?_
    have h := (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable y (x₀+r)) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).comp
      r ((hasDerivAt_id' r).const_add x₀)
    simpa only [Function.comp_def, answer, V, add_sub_cancel_left, mul_one] using h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h := ((hasDerivAt_id' r).pow 2).const_mul k
    convert h.exp.div (hasDerivAt_id' r) hr.ne' using 1 <;> try rfl
    dsimp [d]
    field_simp
  · exact hp.mono fun r hr => mul_pos (exp_pos _) hr
  · refine ((hm.const_mul (2/s)).div hD (by positivity)).congr' ?_
    exact Eventually.of_forall fun r => (mul_div_mul_left _ _ (exp_ne_zero (k*r^2))).symm

private theorem ou {μ : Measure Ω} {X : Ω → ℝ → ℝ} {s θ x₀ y : ℝ}
    (hs : 0 < s) (hθ : 0 < θ) (law : StoppedLaw μ X s (quadratic θ s x₀) y) :
    Tendsto (fun r => (mean μ X (x₀+r)).toReal / (exp ((θ/s)*r^2)/r))
      atTop (𝓝 (√(π/(θ/s))/θ)) := by
  have hk := div_pos hθ hs
  have hd : Differentiable ℝ (quadratic θ s x₀) := by unfold quadratic; fun_prop
  have h0 (x : ℝ) : 0 ≤ quadratic θ s x₀ x := mul_nonneg hk.le (sq_nonneg _)
  have hi : Integrable (fun x => exp (-quadratic θ s x₀ x)) := by
    simpa only [quadratic, neg_mul] using (integrable_exp_neg_mul_sq hk).comp_sub_right x₀
  have hr := ratioOU (s := s) hk y x₀
  rw [show (2/s * √(π/(θ/s))) / (2*(θ/s)) = √(π/(θ/s))/θ by field_simp] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (y-x₀)] with r h
  have hb : y < x₀+r := by linarith
  rw [exactMean law hb hd h0 hi, ENNReal.toReal_ofReal (answerNonneg hs _ hb.le)]
  rfl

private theorem upper {s y b M : ℝ} {V : ℝ → ℝ} (hs : 0 < s) (hb : y ≤ b)
    (hV : Continuous V) (hi : Integrable (fun x => exp (-V x)))
    (hM : ∀ t ∈ Icc y b, V t ≤ M) :
    answer s V y b ≤ (b-y) * (exp M * (2/s * ∫ t, exp (-V t))) := by
  calc
    answer s V y b ≤ ∫ _ in y..b, exp M * (2/s * ∫ t, exp (-V t)) := by
      apply intervalIntegral.integral_mono_on hb ((contWeight hV hi s).intervalIntegrable _ _)
        intervalIntegrable_const
      intro t ht
      have h0 : 0 ≤ 2/s := by positivity
      exact mul_le_mul (exp_le_exp.mpr (hM t ht))
        (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hi (Eventually.of_forall fun _ => (exp_pos _).le)) h0)
        (mul_nonneg h0 (integral_nonneg fun _ => (exp_pos _).le)) (exp_pos _).le
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

end
end OMA.P_mo_375435

open OMA.S_mo_375435 OMA.P_mo_375435

theorem OMA.solution : type_of% @OMA.S_mo_375435.main := by
  intro Ω _ μ X s y hs
  refine ⟨?_, fun _ _ hθ law => ou hs hθ law⟩
  rintro V b law hb hd ⟨m,hm⟩ hi
  rw [exactMean law hb hd hm hi, ENNReal.toReal_ofReal (answerNonneg hs V hb.le)]
  exact ⟨ENNReal.ofReal_ne_top, rfl, fun _ hM => upper hs hb.le hd.continuous hi hM⟩
