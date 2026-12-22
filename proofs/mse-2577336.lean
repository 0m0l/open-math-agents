import OMAStatements.S_mse_2577336
open Real OMA.S_mse_2577336 Filter Topology MeasureTheory Set intervalIntegral
namespace OMA_Helpers
noncomputable section
abbrev D := Ioo (0:ℝ) (π/2)
abbrev M := volume.restrict D

lemma io {a b : ℝ} (h : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Ioo a b, f x := by
  rw [integral_of_le h, integral_Ioc_eq_integral_Ioo]

lemma ic {a b : ℝ} (h : a ≤ b) {f g : ℝ → ℝ} (he : ∀ x ∈ Ioo a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [io h, io h]
  exact setIntegral_congr_fun measurableSet_Ioo he

lemma sp {x : ℝ} (hx : x ∈ D) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])

lemma cp {x : ℝ} (hx : x ∈ D) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩

def f (r x : ℝ) := sin x ^ r

lemma val (r : ℝ) (hr : -1 < r) :
    (∫ x in (0:ℝ)..π/2, f r x) =
    (Gamma ((r+1)/2) * √π / Gamma ((r+1)/2+1/2))/2 := by
  let a := (r+1)/2
  have H := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := π/2)
    (f := fun u => sin u ^ 2) (f' := fun u => 2 * sin u * cos u)
    (g := fun x => x^(a-1) * (1-x)^((1:ℝ)/2-1)) (by fun_prop)
    (fun u _ => by simpa [Pi.pow_def] using (hasDerivAt_sin u).pow 2)
    (fun u hu => by
      have hh : u ∈ D := by simpa [pi_div_two_pos.le] using hu
      have := sp hh
      have := cp hh
      positivity)
  simp only [sin_zero, sin_pi_div_two, zero_pow (by decide : 2 ≠ 0), one_pow,
    Function.comp_apply] at H
  have h : (∫ x in (0:ℝ)..1, x^(a-1) * (1-x)^((1:ℝ)/2-1)) =
      2 * (∫ x in (0:ℝ)..π/2, f r x) := by
    rw [← H, ← intervalIntegral.integral_const_mul]
    apply ic pi_div_two_pos.le
    intro x hx
    have hs := sp hx
    have hc := cp hx
    rw [show 1-sin x^2 = cos x^2 by linarith [sin_sq_add_cos_sq x], ← Real.rpow_natCast_mul hs.le, ← Real.rpow_natCast_mul hc.le,
      show (↑(2:ℕ):ℝ)*(a-1) = r-1 by unfold a; push_cast; ring,
      show (↑(2:ℕ):ℝ)*(1/2-1) = -1 by norm_num, Real.rpow_neg_one,
      Real.rpow_sub_one hs.ne']
    unfold f
    field_simp
  have ha : 0 < a := by unfold a; linarith
  have E := ProbabilityTheory.beta_eq_betaIntegralReal a (1/2) ha (by norm_num)
  unfold ProbabilityTheory.beta Complex.betaIntegral at E
  rw [Gamma_one_half_eq, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at E
  rw [io zero_le_one] at h
  have he : (∫ x in Ioo (0:ℝ) 1, (x:ℂ)^((a:ℂ)-1) * (1-(x:ℂ))^(((1/2:ℝ):ℂ)-1)) =
      ↑(∫ x in Ioo (0:ℝ) 1, x^(a-1) * (1-x)^((1:ℝ)/2-1)) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    simp
  rw [he, Complex.ofReal_re, h] at E
  change _ = (Gamma a * √π / Gamma (a+1/2))/2
  linarith

lemma cut {A : Set ℝ} {a b : ℝ} (h : a ≤ b) (hs : Ioo a b ⊆ A)
    (hm : MeasurableSet A) (g : ℝ → ℝ) (hz : ∀ x ∈ A, x ∉ Ioo a b → g x = 0) :
    (∫ x in A, g x) = ∫ x in a..b, g x := by
  rw [io h, ← inter_eq_self_of_subset_right hs, ← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun hm
  intro x hx
  by_cases e : x ∈ Ioo a b
  · simp [e]
  · simp [e, hz x hx e]

lemma aeD : ∀ᵐ x ∂M, x ∈ D := ae_restrict_mem measurableSet_Ioo

lemma inz {g : ℝ → ℝ} (h : (∫ x, g x ∂M) ≠ 0) : Integrable g M :=
  by_contra fun e => h (integral_undef e)

lemma tri (g : ℝ → ℝ) (hi : Integrable g M) :
    (∫ x, g x * (∫ y in x..π/2, g y) ∂M) = (∫ x, g x ∂M)^2 / 2 := by
  let G := fun x y => if x < y then g x*g y else 0
  have H : Integrable (Function.uncurry G) (M.prod M) :=
    (hi.mul_prod hi).indicator (measurableSet_lt measurable_fst measurable_snd)
  have e : (fun x => ∫ y, G x y ∂M) =ᵐ[M] fun x => g x * ∫ y in x..π/2, g y := by
    filter_upwards [aeD] with x hx
    rw [cut hx.2.le (Ioo_subset_Ioo hx.1.le le_rfl) measurableSet_Ioo _
      (fun y hy h => if_neg (fun l => h ⟨l,hy.2⟩)), ← intervalIntegral.integral_const_mul]
    exact ic hx.2.le fun y hy => if_pos hy.1
  have j : IntervalIntegrable g volume 0 (π/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_div_two_pos.le]
    exact hi
  rw [← integral_congr_ae e, eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_two]
  conv_lhs => rhs; rw [integral_integral_swap H]
  erw [← MeasureTheory.integral_add H.integral_prod_left H.integral_prod_right, sq,
    ← MeasureTheory.integral_mul_const]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [aeD,e] with x hx he
  change (∫ y, G x y ∂M) + (∫ y, G y x ∂M) = _
  rw [he, cut hx.1.le (Ioo_subset_Ioo le_rfl hx.2.le) measurableSet_Ioo (fun y => G y x)
    (fun y hy h => if_neg (fun l => h ⟨hy.1,l⟩))]
  have E : (∫ y in (0:ℝ)..x, G y x) = g x * ∫ y in (0:ℝ)..x, g y := by
    rw [← intervalIntegral.integral_const_mul]
    exact ic hx.1.le fun y hy => (if_pos hy.2).trans (mul_comm _ _)
  rw [E, ← mul_add, add_comm, integral_add_adjacent_intervals
    (j.mono_set (by grind [uIcc]))
    (j.mono_set (by grind [uIcc])), io pi_div_two_pos.le]

def R (r t u : ℝ) := (sin u ^ 2 - sin t ^ 2) ^ r
def L (r t v : ℝ) := if t+v < π/2 then f r v * f r (2*t+v) else 0

lemma shift (r : ℝ) {v : ℝ} (hv : v ∈ D) :
    (∫ t, L r t v ∂M) = f r v * ∫ y in v..π/2, f r y := by
  have hv' := hv.2
  have hv0 := hv.1
  have hc : ContinuousOn (f r) (Icc v (π-v)) := by
    intro x hx
    have h := sin_pos_of_pos_of_lt_pi (hv0.trans_le hx.1) (by linarith [hx.2])
    exact (continuous_sin.continuousAt.rpow_const (Or.inl h.ne')).continuousWithinAt
  have hj : IntervalIntegrable (f r) volume v (π-v) :=
    hc.intervalIntegrable_of_Icc (by linarith)
  have he := integral_add_adjacent_intervals (c := π-v) (b := π/2) (a := v)
    (hj.mono_set (by grind [uIcc])) (hj.mono_set (by grind [uIcc]))
  have he' := integral_comp_sub_left (a := v) (b := π/2) (f r) π
  simp only [f, sin_pi_sub, show π-π/2 = π/2 by ring] at he'
  change (∫ x in v..π/2, f r x) = ∫ x in π/2..π-v, f r x at he'
  rw [← he'] at he
  rw [cut (show 0 ≤ π/2-v by linarith) (Ioo_subset_Ioo le_rfl (by linarith : π/2-v ≤ π/2))
    measurableSet_Ioo (fun t => L r t v) (fun t ht e => if_neg (by grind))]
  trans ∫ t in (0:ℝ)..π/2-v, f r v * f r (2*t+v)
  · exact ic (by linarith) fun t ht => if_pos (by linarith [ht.2])
  rw [intervalIntegral.integral_const_mul, integral_comp_mul_add (f r) (by norm_num : (2:ℝ) ≠ 0),
    mul_zero, zero_add, show 2*(π/2-v)+v = π-v by ring, ← he, smul_eq_mul]
  ring

lemma shiftI (r : ℝ) {v : ℝ} (hv : v ∈ D) : Integrable (fun t => L r t v) M := by
  have h : ContinuousOn (fun t => f r v * f r (2*t+v)) (Icc 0 (π/2-v)) := by
    intro t ht
    have hp := sin_pos_of_pos_of_lt_pi (show 0 < 2*t+v by linarith [ht.1,hv.1])
      (by linarith [ht.2,hv.1])
    unfold f
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inl hp.ne'))
  have H := (h.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  apply (H.integrable_indicator measurableSet_Ioo).restrict.congr
  filter_upwards [aeD] with t ht
  simp only [indicator, L, mem_Ioo]
  split_ifs <;> first | rfl | grind

def P (r t u : ℝ) := if t < u then R r t u else 0

lemma vv (r : ℝ) (hr : -1 < r) : 0 < ∫ x, f r x ∂M := by
  rw [← io pi_div_two_pos.le, val r hr]
  have := Gamma_pos_of_pos (show 0 < (r+1)/2 by linarith)
  have := Gamma_pos_of_pos (show 0 < (r+1)/2+1/2 by linarith)
  positivity

lemma total (r : ℝ) (hr : -1 < r) :
    (∫ t, ∫ u, P r t u ∂M ∂M) = (∫ x, f r x ∂M)^2 / 2 := by
  have E : (fun v => ∫ t, L r t v ∂M) =ᵐ[M] fun v => f r v * ∫ y in v..π/2, f r y :=
    aeD.mono fun v hv => shift r hv
  have h := vv r hr
  have T := tri _ (inz h.ne')
  rw [← integral_congr_ae E] at T
  have H : Integrable (Function.uncurry (L r)) (M.prod M) := by
    apply (integrable_prod_iff' (by exact (Measurable.ite (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const) (show Measurable (fun z : ℝ × ℝ => f r z.2 * f r (2*z.1+z.2)) by unfold f; fun_prop) measurable_const).aestronglyMeasurable)).mpr
    refine ⟨aeD.mono fun _ hv => shiftI r hv, ?_⟩
    apply (inz (T.trans_ne (by positivity))).congr
    filter_upwards [aeD] with v hv
    apply MeasureTheory.integral_congr_ae
    filter_upwards [aeD] with t ht
    dsimp [Function.uncurry, L]
    symm
    apply Real.norm_of_nonneg
    split
    · next e =>
        have := sp hv
        have := sin_pos_of_pos_of_lt_pi (show 0 < 2*t+v by linarith [ht.1,hv.1])
          (by linarith [hv.1])
        unfold f
        positivity
    · exact le_rfl
  rw [← T, ← integral_integral_swap H]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [aeD] with t ht
  have ht0 := ht.1
  have ht1 := ht.2
  rw [cut ht1.le (Ioo_subset_Ioo ht0.le le_rfl) measurableSet_Ioo (P r t)
    (fun u hu e => if_neg (fun l => e ⟨l,hu.2⟩)),
    cut (show 0 ≤ π/2-t by linarith) (Ioo_subset_Ioo le_rfl (by linarith : π/2-t ≤ π/2))
      measurableSet_Ioo (L r t) (fun v hv e => if_neg (by grind))]
  have J := integral_comp_add_left (a := 0) (b := π/2-t) (P r t) t
  rw [add_zero, add_sub_cancel] at J
  rw [← J]
  apply ic (by linarith)
  intro v hv
  have hv0 := hv.1
  have hv1 := hv.2
  dsimp [P,L,R,f]
  rw [if_pos (by linarith : t < t+v), if_pos (by linarith : t+v < π/2),
    show sin (t+v)^2 - sin t^2 = sin v * sin (2*t+v) by
      rw [show 2*t+v = (t+v)+t by ring]
      conv_rhs => lhs; rw [show v = (t+v)-t by ring]
      rw [sin_sub, sin_add (t+v) t]
      nlinarith [congrArg (· * sin t ^ 2) (sin_sq_add_cos_sq (t+v)),
        congrArg (· * sin (t+v)^2) (sin_sq_add_cos_sq t)],
    Real.mul_rpow (sp ⟨hv0, by linarith⟩).le
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le]

lemma scale {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ x in (0:ℝ)..a, g x / √(a^2-x^2)) = ∫ u in (0:ℝ)..π/2, g (a*sin u) := by
  have H := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := π/2)
    (f := fun u => a*sin u) (f' := fun u => a*cos u)
    (g := fun x => g x / √(a^2-x^2)) (by fun_prop)
    (fun u _ => (hasDerivAt_sin u).const_mul a)
    (fun u hu => mul_nonneg ha.le (cp (by simpa [pi_div_two_pos.le] using hu)).le)
  simp only [sin_zero, mul_zero, sin_pi_div_two, mul_one, Function.comp_apply] at H
  rw [← H]
  apply ic pi_div_two_pos.le
  intro u hu
  have hp := mul_pos ha (cp hu)
  rw [show a^2-(a*sin u)^2 = (a*cos u)^2 by
    nlinarith [congrArg (a^2 * ·) (sin_sq_add_cos_sq u)], sqrt_sq hp.le]
  exact div_mul_cancel₀ _ hp.ne'

def ker (t u : ℝ) := 1 / √(sin u ^ 2 - sin t ^ 2)

lemma reprK {t : ℝ} (ht : t ∈ D) :
    K (cos t) = ∫ u in t..π/2, ker t u := by
  let g := fun x => 1 / √(1-x^2)
  have H := integral_comp_mul_deriv_of_deriv_nonpos (a := t) (b := π/2)
    (f := cos) (f' := fun u => -sin u)
    (g := fun x => g x / √(cos t^2-x^2)) (by fun_prop)
    (fun u _ => hasDerivAt_cos u)
    (fun u hu => by
      rw [min_eq_left ht.2.le, max_eq_right ht.2.le] at hu
      exact neg_nonpos.mpr (sp ⟨ht.1.trans hu.1, hu.2⟩).le)
  rw [cos_pi_div_two, integral_symm (b := cos t), scale (cp ht)] at H
  unfold K
  simp only [g, mul_pow] at H
  rw [← neg_inj, ← H, ← intervalIntegral.integral_neg]
  apply ic ht.2.le
  intro u hu
  have hp := sp (x := u) ⟨ht.1.trans hu.1, hu.2⟩
  simp only [Function.comp_apply, ker, ← sin_sq, sqrt_sq hp.le,
    show cos t^2-cos u^2 = sin u^2-sin t^2 by
      linarith [sin_sq_add_cos_sq t, sin_sq_add_cos_sq u]]
  field_simp

lemma kz {t u : ℝ} (ht : t ∈ D) (hu : u ∈ D) (h : u ≤ t) : ker t u = 0 := by
  have H := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1, pi_pos]) ht.2.le h
  unfold ker
  rw [sqrt_eq_zero_of_nonpos (by nlinarith [sp hu]), div_zero]

lemma kd {t : ℝ} (ht : t ∈ D) : (∫ u in D, ker t u) = K (cos t) := by
  rw [reprK ht]
  apply cut ht.2.le (Ioo_subset_Ioo ht.1.le le_rfl) measurableSet_Ioo
  exact fun u hu e => kz ht hu (le_of_not_gt fun h => e ⟨h, hu.2⟩)

lemma kp {t : ℝ} (ht : t ∈ D) : 0 < K (cos t) := by
  have hs := sp ht
  have h (x : ℝ) : 0 < 1 - cos t ^ 2 * sin x ^ 2 := by
    nlinarith [sin_sq_add_cos_sq t, congrArg (cos t ^ 2 * ·) (sin_sq_add_cos_sq x),
      mul_nonneg (sq_nonneg (cos t)) (sq_nonneg (cos x))]
  have hc : Continuous (fun x => 1 / √(1 - cos t ^ 2 * sin x ^ 2)) :=
    continuous_const.div (by fun_prop) fun x => (sqrt_pos.mpr (h x)).ne'
  calc
    0 < ∫ _ in (0:ℝ)..π/2, (1:ℝ) := by simpa using pi_div_two_pos
    _ ≤ K (cos t) := by
      apply intervalIntegral.integral_mono pi_div_two_pos.le intervalIntegrable_const
        (hc.intervalIntegrable _ _)
      intro x
      change 1 ≤ 1 / √(1 - cos t ^ 2 * sin x ^ 2)
      rw [le_div_iff₀ (sqrt_pos.mpr (h x)), one_mul]
      exact sqrt_le_one.mpr (sub_le_self _ (by positivity))

def A (t : ℝ) := K (cos t)

lemma ke {t u : ℝ} (ht : t ∈ D) (hu : u ∈ D) :
    ker t u = P (-(1/2)) t u ∧
    (sin u^2 - sin t^2) * ker t u = P (1/2) t u := by
  unfold P R
  split
  · next h =>
      have H := sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1,pi_pos]) hu.2.le h.le
      have hn : 0 ≤ sin u^2 - sin t^2 := by nlinarith [sp ht]
      unfold ker
      rw [Real.rpow_neg hn, ← Real.sqrt_eq_rpow, one_div]
      refine ⟨rfl, ?_⟩
      generalize sin u^2 - sin t^2 = x at *
      rcases hn.eq_or_lt with e|e
      · simp [← e]
      · rw [← div_eq_mul_inv, div_eq_iff (sqrt_pos.mpr e).ne', mul_self_sqrt hn]
  · next h => simp [kz ht hu (le_of_not_gt h)]

lemma ta : (∫ t, A t ∂M) = (∫ x, f (-(1/2)) x ∂M)^2 / 2 := by
  rw [← total _ (by norm_num : (-1:ℝ) < -(1/2))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [aeD] with t ht
  unfold A
  rw [← kd ht]
  exact MeasureTheory.integral_congr_ae (aeD.mono fun u hu => (ke ht hu).1)

lemma ai : Integrable A M := inz (ta.trans_ne (by have := vv (-(1/2)) (by norm_num); positivity))

lemma ki : Integrable (Function.uncurry ker) (M.prod M) := by
  apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry ker; fun_prop)).mpr
  refine ⟨aeD.mono fun t ht => inz ((kd ht).trans_ne (kp ht).ne'), ai.congr ?_⟩
  filter_upwards [aeD] with t ht
  unfold A
  rw [← kd ht]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun u =>
    (Real.norm_of_nonneg (show 0 ≤ ker t u by unfold ker; positivity)).symm)

lemma reflD (g : ℝ → ℝ) :
    (∫ x, g (π/2-x) ∂M) = ∫ x, g x ∂M := by
  rw [← io pi_div_two_pos.le, ← io pi_div_two_pos.le, integral_comp_sub_left, sub_self, sub_zero]

lemma ku {u : ℝ} (hu : u ∈ D) : (∫ t, ker t u ∂M) = A (π/2-u) := by
  have hm : π/2-u ∈ D := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  unfold A
  rw [← kd hm, ← reflD (ker (π/2-u))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  simp only [ker, sin_pi_div_two_sub, show cos t^2 - cos u^2 = sin u^2 - sin t^2 by
    linarith [sin_sq_add_cos_sq t, sin_sq_add_cos_sq u]]

def B (t : ℝ) := sin t^2 * A t

lemma sb (x : ℝ) : ‖sin x ^ 2‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sin_sq_add_cos_sq x]

lemma bi : Integrable B M := ai.bdd_mul (by fun_prop) (Eventually.of_forall sb)

lemma tb : (∫ t, A t ∂M) - 2*(∫ t, B t ∂M) = (∫ x, f (1/2) x ∂M)^2 / 2 := by
  let U := fun t u => sin u^2 * ker t u
  let T := fun t u => sin t^2 * ker t u
  have hi : Integrable (Function.uncurry U) (M.prod M) :=
    ki.bdd_mul (c := 1) (f := fun z : ℝ × ℝ => sin z.2 ^ 2) (by fun_prop) (Eventually.of_forall fun z => sb z.2)
  have hj : Integrable (Function.uncurry T) (M.prod M) :=
    ki.bdd_mul (c := 1) (f := fun z : ℝ × ℝ => sin z.1 ^ 2) (by fun_prop) (Eventually.of_forall fun z => sb z.1)
  have ht : (∫ t, ∫ u, T t u ∂M ∂M) = ∫ t, B t ∂M := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [aeD] with t ht
    simp only [T, MeasureTheory.integral_const_mul, kd ht, B, A]
  have hu : (∫ t, ∫ u, U t u ∂M ∂M) = (∫ t, A t ∂M) - ∫ t, B t ∂M := by
    rw [integral_integral_swap hi, ← MeasureTheory.integral_sub ai bi,
      ← reflD (fun x => A x - B x)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [aeD] with u hu
    simp only [U, MeasureTheory.integral_const_mul, ku hu, B, sin_pi_div_two_sub]
    nlinarith [congrArg (· * A (π/2-u)) (sin_sq_add_cos_sq u)]
  rw [← total _ (by norm_num : (-1:ℝ) < 1/2), two_mul, ← sub_sub, ← hu, ← ht]
  erw [← MeasureTheory.integral_sub hi.integral_prod_left hj.integral_prod_left]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [aeD, ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1,
    ((integrable_prod_iff hj.aestronglyMeasurable).mp hj).1] with t ht h1 h2
  rw [← MeasureTheory.integral_sub h1 h2]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [aeD] with u hu
  exact (sub_mul _ _ _).symm.trans (ke ht hu).2

lemma volume_eq : V_S = 2*π/3 * (∫ t, A t ∂M) - π * (∫ t, B t ∂M) := by
  have E := tb
  rw [← io pi_div_two_pos.le (f (1/2)), val _ (by norm_num),
    show ((1:ℝ)/2+1)/2 = 3/4 by norm_num,
    show (3:ℝ)/4+1/2 = 1/4+1 by norm_num, Gamma_add_one (by norm_num)] at E
  have H := ta
  rw [← io pi_div_two_pos.le (f (-(1/2))), val _ (by norm_num),
    show ((-(1/2):ℝ)+1)/2 = 1/4 by norm_num,
    show (1:ℝ)/4+1/2 = 3/4 by norm_num] at H
  have G := Gamma_mul_Gamma_one_sub (1/4)
  rw [show (1:ℝ)-1/4 = 3/4 by norm_num, show π*(1/4) = π/4 by ring, sin_pi_div_four] at G
  have hp := Gamma_pos_of_pos (show (0:ℝ) < 3/4 by norm_num)
  have G' := (eq_div_iff hp.ne').mpr G
  trans π/6 * (Gamma (1/4) * √π / Gamma (3/4) / 2)^2/2 +
      π/2 * (Gamma (3/4) * √π / (1/4 * Gamma (1/4)) / 2)^2/2
  · unfold V_S
    rw [G']
    simp only [div_pow, mul_pow, sq_sqrt pi_pos.le, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    ring
  · linear_combination -π/6 * H - π/2 * E

lemma subK (g : ℝ → ℝ) :
    (∫ k in (0:ℝ)..1, g k * arcsin k * K k / √(1-k^2)) =
    ∫ t, (π/2-t) * (g (cos t) * A t) ∂M := by
  have H := scale one_pos (fun k => g k * arcsin k * K k)
  simp only [one_pow, one_mul] at H
  rw [H, io pi_div_two_pos.le, ← reflD (fun x => g (sin x) * arcsin (sin x) * K (sin x))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [aeD] with t ht
  rw [arcsin_sin (by linarith [ht.2,pi_pos]) (by linarith [ht.1]), sin_pi_div_two_sub]
  unfold A
  ring

lemma splitI (g : ℝ → ℝ) (hi : Integrable g M) :
    (∫ t, (π/2-t) * g t ∂M) = π/2 * (∫ t, g t ∂M) - ∫ t, t*g t ∂M := by
  have ht : Integrable (fun t => t*g t) M := hi.bdd_mul (c := π/2) (by fun_prop)
    (aeD.mono fun t ht => by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2.le)
  simp_rw [sub_mul]
  rw [MeasureTheory.integral_sub (hi.const_mul _) ht, MeasureTheory.integral_const_mul]

lemma i2 : I₂ = π/2 * (∫ t, A t ∂M) - ∫ t, t * A t ∂M := by
  simpa only [one_mul, I₂, splitI A ai] using subK (fun _ => 1)

lemma i1 : I₁ = π/2 * (∫ t, B t ∂M) - ∫ t, t * B t ∂M := by
  rw [← splitI B bi]
  trans ∫ k in (0:ℝ)..1, (1-k^2) * arcsin k * K k / √(1-k^2)
  · apply ic zero_le_one
    intro k hk
    have h : 0 < 1-k^2 := by nlinarith [hk.1,hk.2]
    rw [eq_div_iff (sqrt_pos.mpr h).ne']
    linear_combination arcsin k * K k * sq_sqrt h.le
  · rw [subK (fun k => 1-k^2)]
    simp only [← sin_sq, B]

def b (n : ℕ) := (n.factorial : ℝ) / poch (3/2) n

lemma ps (x : ℝ) (n : ℕ) : poch x (n+1) = poch x n * (x+n) := by
  simp only [poch, ascPochhammer_succ_eval]

lemma ppos (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < poch x n := by
  induction n with
  | zero => simp [poch]
  | succ n ih => rw [ps]; positivity

lemma bz : b 0 = 1 := by simp [b, poch]

lemma bp (n : ℕ) : 0 < b n :=
  div_pos (by positivity) (ppos _ (by norm_num) n)

lemma bs (n : ℕ) : b (n+1) = b n * ((2*n+2)/(2*n+3)) := by
  unfold b
  rw [ps, Nat.factorial_succ]
  push_cast
  have := ppos (3/2) (by norm_num) n
  field_simp
  ring

lemma bbound (n : ℕ) : (n+1 : ℝ) * b n ^ 2 ≤ 1 := by
  induction n with
  | zero => simp [bz]
  | succ n ih =>
    rw [bs]
    push_cast
    calc
      _ ≤ (n+1 : ℝ) * b n ^ 2 := by
        rw [mul_pow, mul_left_comm]
        field_simp
        nlinarith [bp n]
      _ ≤ _ := ih

def tail (n : ℕ) := (2*n+1 : ℝ) * b n ^ 3 / 12

lemma tail_zero : Tendsto tail atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => √((↑n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
      |>.inv_tendsto_atTop |>.sqrt)
  apply squeeze_zero (fun n => by unfold tail; have := bp n; positivity) _ h
  intro n
  have hn := bbound n
  have hp := bp n
  apply le_trans (b := b n)
  · unfold tail
    nlinarith [mul_le_mul_of_nonneg_right hn hp.le, pow_pos hp 3]
  · apply Real.le_sqrt_of_sq_le
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hn

def term (n : ℕ) := poch 1 n * poch 1 n * poch 1 n * poch 3 n /
    (poch (3 / 2) n * poch (5 / 2) n * poch (5 / 2) n * (n.factorial : ℝ))

lemma teq (n : ℕ) : term n / 27 =
    b n ^ 3 / 12 - b n * b (n+1)^2 / 8 + (tail n - tail (n+1)) := by
  have h1 : poch 1 n = n.factorial := ascPochhammer_eval_one ℝ n
  have h3 : poch 3 n = (n+1 : ℝ)*(n+2)*n.factorial/2 := by
    clear h1
    induction n with
    | zero => norm_num [poch]
    | succ n ih => rw [ps, ih, Nat.factorial_succ]; push_cast; ring
  have h5 : poch (5/2) n = (2*n+3 : ℝ)*poch (3/2) n/3 := by
    clear h1 h3
    induction n with
    | zero => norm_num [poch]
    | succ n ih => rw [ps, ih, ps]; push_cast; ring
  unfold term tail
  rw [h1, h3, h5, bs]
  unfold b
  push_cast
  have := ppos (3/2) (by norm_num) n
  have hf : 0 < (n.factorial : ℝ) := by positivity
  field_simp
  ring

lemma reduction {x y : ℝ} (hx : HasSum (fun n => b n ^ 3) x)
    (hy : HasSum (fun n => b n * b (n+1)^2) y) :
    F43 / 27 = x/12 - y/8 + 1/12 := by
  have ht : HasSum (fun n => tail n - tail (n+1)) (1/12) := by
    have hz : tail 0 = 1/12 := by norm_num [tail, bz]
    have hpos (n : ℕ) : 0 ≤ tail n - tail (n+1) := by
      unfold tail
      rw [bs]
      push_cast
      have := bp n
      apply sub_nonneg.mpr
      field_simp
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
    rw [hasSum_iff_tendsto_nat_of_nonneg hpos]
    simp_rw [Finset.sum_range_sub', hz]
    simpa using (tendsto_const_nhds (x := (1:ℝ)/12)).sub tail_zero
  have hh : HasSum (fun n => term n / 27) (x/12 - y/8 + 1/12) := by
    simp_rw [teq]
    exact ((hx.div_const 12).sub (hy.div_const 8)).add ht
  rw [← hh.tsum_eq, tsum_div_const]
  rfl

lemma odd (n : ℕ) : (∫ u in (0:ℝ)..π/2, sin u ^ (2*n+1)) = b n := by
  induction n with
  | zero => simp [bz, integral_sin]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega, integral_sin_pow, ih, bs]
    simp
    ring

lemma series {t : ℝ} (ht : t ∈ D) :
    HasSum (fun n => b n * sin t ^ (2*n+1)) (t / cos t) := by
  have hc := cp ht
  have hs := sp ht
  let F := fun (n : ℕ) (u : ℝ) => sin u ^ (2*n+1) * sin t ^ (2*n+1)
  let g := fun u => sin u * sin t / (1 - (sin u * sin t)^2)
  have hlt (u : ℝ) : (sin u * sin t)^2 < 1 := by
    rw [mul_pow]
    nlinarith [sin_sq_add_cos_sq u, sin_sq_add_cos_sq t,
      mul_nonneg (sq_nonneg (cos u)) (sq_nonneg (sin t))]
  have hg (u : ℝ) : HasSum (fun n => F n u) (g u) := by
    have H := (hasSum_geometric_of_lt_one (sq_nonneg _) (hlt u)).mul_right (sin u * sin t)
    convert! H using 1
    · funext n
      simp only [F, pow_add, pow_mul, pow_one, mul_pow]
      ring
    · unfold g; ring
  have gi : IntervalIntegrable g volume 0 (π/2) := by
    apply Continuous.intervalIntegrable
    unfold g
    have hn (u : ℝ) := (sub_pos.mpr (hlt u)).ne'
    fun_prop (disch := exact hn _)
  have hei : (∫ u in (0:ℝ)..π/2, g u) = t / cos t := by
    let j := fun u => -arctan (cos u * tan t) / cos t
    rw [integral_eq_sub_of_hasDerivAt_of_le pi_div_two_pos.le
      (f := j) (by unfold j; fun_prop) _ gi]
    · simp [j, arctan_tan (by linarith [ht.1, pi_pos] : -(π/2) < t) ht.2, neg_div]
    intro u _
    convert! (((hasDerivAt_cos u).mul_const (tan t)).arctan.neg.div_const (cos t)) using 1
    unfold g
    rw [tan_eq_sin_div_cos]
    have hn := sub_pos.mpr (hlt u)
    have e : 1 - (sin u * sin t)^2 = cos t ^ 2 + (cos u * sin t)^2 := by
      nlinarith [sin_sq_add_cos_sq t, congrArg (· * sin t ^ 2) (sin_sq_add_cos_sq u)]
    rw [e]
    field_simp
  rw [← hei]
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := π/2) (F := F) (f := g) F
    (fun n => by unfold F; fun_prop)
    (fun n => Eventually.of_forall fun u hu => by
      rw [uIoc_of_le pi_div_two_pos.le] at hu
      have := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos])
      rw [Real.norm_of_nonneg (by unfold F; positivity)])
    (Eventually.of_forall fun u _ => (hg u).summable)
    (by simpa only [fun u => (hg u).tsum_eq] using gi)
    (Eventually.of_forall fun u _ => hg u)
  simpa only [F, intervalIntegral.integral_mul_const, odd] using H

def w (n : ℕ) (t : ℝ) := sin t ^ (2*n+1) * cos t

lemma innerM (n : ℕ) {u : ℝ} (hu : u ∈ D) :
    (∫ t in D, w n t * ker t u) = sin u ^ (2*n+1) * b n := by
  rw [cut hu.1.le (Ioo_subset_Ioo le_rfl hu.2.le) measurableSet_Ioo _
    (fun t ht e => by rw [kz ht hu (le_of_not_gt fun h => e ⟨ht.1,h⟩), mul_zero])]
  have H := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := u)
    (f := sin) (f' := cos)
    (g := fun x => x^(2*n+1) / √(sin u^2-x^2)) (by fun_prop)
    (fun t _ => hasDerivAt_sin t)
    (fun t ht => by
      rw [min_eq_left hu.1.le, max_eq_right hu.1.le] at ht
      exact (cp ⟨ht.1, ht.2.trans hu.2⟩).le)
  rw [sin_zero, scale (sp hu) (fun x => x^(2*n+1))] at H
  simp only [mul_pow, intervalIntegral.integral_const_mul, odd] at H
  rw [← H]
  apply ic hu.1.le
  intro t _
  simp only [w, ker, Function.comp_apply]
  ring

lemma moment (n : ℕ) : (∫ t, w n t * A t ∂M) = b n ^ 2 := by
  have hb (t : ℝ) : ‖w n t‖ ≤ 1 := by
    rw [w, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))
      (abs_nonneg _) (abs_cos_le_one _)
  have hi : Integrable (Function.uncurry (fun t u => w n t * ker t u)) (M.prod M) :=
    ki.bdd_mul (c := 1) (f := fun z : ℝ × ℝ => w n z.1) (by unfold w; fun_prop)
      (Eventually.of_forall fun z => hb z.1)
  trans ∫ t, ∫ u, w n t * ker t u ∂M ∂M
  · apply MeasureTheory.integral_congr_ae
    filter_upwards [aeD] with t ht
    rw [MeasureTheory.integral_const_mul,kd ht]; rfl
  rw [integral_integral_swap hi]
  trans ∫ u, sin u ^ (2*n+1) * b n ∂M
  · exact MeasureTheory.integral_congr_ae (aeD.mono fun u hu => innerM n hu)
  rw [MeasureTheory.integral_mul_const, ← io pi_div_two_pos.le, odd, sq]

lemma sums (j : ℕ) (g : ℝ → ℝ) (hi : Integrable g M)
    (he : ∀ t, g t = sin t ^ (2*j) * A t) :
    HasSum (fun n => b n * b (n+j)^2) (∫ t, t*g t ∂M) := by
  let F := fun (n : ℕ) t => b n * (w (n+j) t * A t)
  have hs : ∀ᵐ t ∂M, HasSum (fun n => F n t) (t*g t) := by
    filter_upwards [aeD] with t ht
    have hc := cp ht
    convert! (series ht).mul_right (cos t * g t) using 1
    · funext n
      simp only [F, w, he, pow_add]
      ring
    · field_simp
  have ht : Integrable (fun t => t*g t) M := hi.bdd_mul (c := π/2) (by fun_prop)
    (aeD.mono fun t ht => by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2.le)
  have H := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := M) (F := F) (f := fun t => t*g t) F
    (fun n => by
      have ha := ai.aestronglyMeasurable
      unfold F w
      fun_prop)
    (fun n => by
      filter_upwards [aeD] with t ht
      have ha : 0 < A t := kp ht
      have := bp n
      have := sp ht
      have := cp ht
      exact (Real.norm_of_nonneg (by unfold F w; positivity : 0 ≤ F n t)).le)
    (hs.mono fun _ h => h.summable)
    (ht.congr (hs.mono fun _ h => h.tsum_eq.symm)) hs
  simpa only [F, MeasureTheory.integral_const_mul, moment] using H

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mse_2577336.main := by
  have hx := sums 0 A ai (by simp)
  have hy := sums 1 B bi (by simp [B])
  simp only [Nat.add_zero, show ∀ x : ℝ, x * x^2 = x^3 from fun x => by ring] at hx
  rw [reduction hx hy, volume_eq, i1, i2]
  ring
