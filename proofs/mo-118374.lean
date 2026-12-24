import OMAStatements.S_mo_118374

open MeasureTheory Set Filter Complex Asymptotics
open scoped ContDiff Topology

namespace Oma118374

noncomputable def glue {E : Type} [Zero E] (f : ℝ → E) (x : ℝ) : E := if 0 < x then f x else 0

lemma tend_norm {E : Type} [NormedAddCommGroup E] {L : Filter ℝ} {f : ℝ → E}
    {g : ℝ → ℝ} (hg : Tendsto g L (𝓝 0)) (hb : ∀ᶠ x in L, ‖f x‖ ≤ g x) : Tendsto f L (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  filter_upwards [hg ε hε, hb] with x hx hx'
  rw [dist_zero_right] at hx ⊢
  exact hx'.trans_lt ((le_abs_self _).trans_lt hx)

lemma glue_cont_zero {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0)) : ContinuousAt (glue f) 0 := by
  change Tendsto (glue f) (𝓝 0) (𝓝 (glue f 0))
  rw [show glue f 0 = 0 by simp [glue], nhds_eq_nhdsWithin_sup_nhdsWithin (0 : ℝ) Iic_union_Ioi.symm, tendsto_sup]
  constructor
  · have ht : Tendsto (fun _ : ℝ => (0 : E)) (𝓝[≤] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [glue, not_lt_of_ge (show x ≤ 0 from hx)]
  · apply hf.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [glue, show 0 < x from hx]

lemma glue_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (df : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0)) (hf' : Tendsto f' (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ x, HasDerivAt (glue f) (glue f' x) x := by
  apply hasDerivAt_of_hasDerivAt_of_ne' (x := (0 : ℝ)) _ (glue_cont_zero hf) (glue_cont_zero hf')
  intro x hx
  rcases lt_or_gt_of_ne hx with h | h
  · simp only [glue, if_neg h.not_gt]
    apply (hasDerivAt_const x (0 : E)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with y hy
    simp [glue, hy.not_gt]
  · rw [glue, if_pos h]
    apply (df x h).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with y hy
    simp [glue, hy]

lemma glue_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → ℝ → E) (df : ∀ n x, 0 < x → HasDerivAt (f n) (f (n+1) x) x)
    (hf : ∀ n, Tendsto (f n) (𝓝[>] (0 : ℝ)) (𝓝 0)) : ContDiff ℝ ∞ (glue (f 0)) := by
  have hd (n) := glue_deriv (df n) (hf n) (hf (n+1))
  have A (n : ℕ) : ∀ k, ContDiff ℝ n (glue (f k)) := by
    induction n with
    | zero => exact fun k => contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun x => (hd k x).continuousAt))
    | succ n ih =>
      intro k
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      have he : deriv (glue (f k)) = glue (f (k+1)) := funext (fun x => (hd k x).deriv)
      exact ⟨fun x => (hd k x).differentiableAt, by simp, he ▸ ih (k+1)⟩
  exact contDiff_infty.mpr fun n => A n 0

lemma expdec (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-a * t)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop ha)
  have h' := h.const_mul (a ^ k)⁻¹
  simp only [mul_zero] at h'
  apply h'.congr'
  filter_upwards with x
  simp only [Function.comp_apply, id_eq, mul_pow, ← mul_assoc]
  rw [inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul, neg_mul]

lemma inv_top : Tendsto (fun s : ℝ => s⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
  (tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ))).inv_tendsto_nhdsGT_zero

noncomputable def val (c : ℂ) (p : Polynomial ℂ) (s : ℝ) : ℂ := p.eval ((s⁻¹ : ℝ) : ℂ) * exp (-c * ((s⁻¹ : ℝ) : ℂ))

lemma val_lim (c : ℂ) (hc : 0 < c.re) (p : Polynomial ℂ) : Tendsto (val c p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : val c (p+q) = fun x => val c p x + val c q x := by funext x; simp [val, Polynomial.eval_add, add_mul]
    rw [he]
    simpa only [add_zero] using hp.add hq
  | monomial k a =>
    have h := (expdec k hc).comp inv_top |>.const_mul ‖a‖
    rw [mul_zero] at h
    apply tend_norm h
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsp : 0 < s := hs
    simp [val, Polynomial.eval_monomial, norm_exp, mul_re, abs_of_pos hsp, mul_assoc]

noncomputable def polyD (c : ℂ) (p : Polynomial ℂ) := Polynomial.X ^ 2 * (Polynomial.C c * p - p.derivative)

lemma val_deriv (c : ℂ) (p : Polynomial ℂ) (s : ℝ) (hs : 0 < s) : HasDerivAt (val c p) (val c (polyD c p) s) s := by
  let z : ℂ := ((s⁻¹ : ℝ) : ℂ)
  have hd0 : HasDerivAt (fun z : ℂ => p.eval z * exp (-c * z))
      ((p.derivative.eval z - c * p.eval z) * exp (-c * z)) z := by
    have H := (p.hasDerivAt z).mul ((hasDerivAt_id z).const_mul (-c)).cexp
    convert H using 1 <;> try rfl
    change _ = p.derivative.eval z * exp (-c * z) + p.eval z * (exp (-c * z) * ((-c) * 1))
    ring
  have hd1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(s^2)⁻¹) s := hasDerivAt_inv hs.ne'
  have hd := hd0.comp s hd1.ofReal_comp
  convert hd using 1 <;> try rfl
  simp [val, polyD, z, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, ← ofReal_pow]
  ring

noncomputable def b (c : ℂ) : ℝ → ℂ := glue (fun s => exp (-c / (s : ℂ)))

lemma b_smooth (c : ℂ) (hc : 0 < c.re) : ContDiff ℝ ∞ (b c) := by
  let f (n : ℕ) := val c ((polyD c)^[n] 1)
  have H := glue_smooth f (fun n s hs => by simpa [f, Function.iterate_succ_apply'] using val_deriv c ((polyD c)^[n] 1) s hs) (fun n => val_lim c hc _)
  have he : b c = glue (val c 1) := by funext s; simp [b, glue, val, div_eq_mul_inv]
  rw [he]
  exact H

lemma re_smooth (c ζ : ℂ) (hc : 0 < c.re) : ContDiff ℝ ∞ (fun s => (ζ * b c s).re) :=
  Complex.reCLM.contDiff.comp (contDiff_const.mul (b_smooth c hc))

lemma ftc (f g : ℂ → ℂ) (h : ∀ z, 0 < z.re → HasDerivAt g (f z) z)
    (a b : ℝ) (u v : ℂ) (hab : a ≤ b) (hp : ∀ t ∈ Icc a b, 0 < (u + v * (t : ℂ)).re)
    (hc : DifferentiableOn ℂ f {z | 0 < z.re}) :
    (∫ t in a..b, v * f (u + v * (t : ℂ))) = g (u + v * (b : ℂ)) - g (u + v * (a : ℂ)) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun t : ℝ => g (u + v * (t : ℂ))) (v * f (u + v * (t : ℂ))) t := by
    have hv := ((hasDerivAt_id (t : ℂ)).const_mul v).const_add u
    simpa [mul_comm] using ((h _ (hp _ ht)).comp (t : ℂ) hv).comp_ofReal
  have he : ContinuousOn (fun t : ℝ => v * f (u + v * (t : ℂ))) (Icc a b) :=
    continuousOn_const.mul (hc.continuousOn.comp (by fun_prop) hp)
  rw [← uIcc_of_le hab] at hd he
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd he.intervalIntegrable

noncomputable def kernel (c : ℂ) (l : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  z ^ n * exp (-(l : ℂ) * z - c / z)

lemma diff_kernel (c : ℂ) (l : ℝ) (n : ℕ) : DifferentiableOn ℂ (kernel c l n) {z | 0 < z.re} := by
  intro z hz
  have hz' : z ≠ 0 := fun he => by simpa [he] using hz
  exact (show DifferentiableAt ℂ (kernel c l n) z by unfold kernel; fun_prop).differentiableWithinAt

lemma norm_kernel (c : ℂ) (l : ℝ) (n : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖kernel c l n ((u : ℂ) + I * (v : ℂ))‖ ≤ (u+v)^n * Real.exp (-l*u - (c.re*u+c.im*v)/(u^2+v^2)) := by
  have hn : ‖(u : ℂ) + I * (v : ℂ)‖ ≤ u + v := by
    simpa [norm_mul, abs_of_nonneg hu, abs_of_nonneg hv] using norm_add_le (u : ℂ) (I * (v : ℂ))
  rw [kernel, norm_mul, norm_pow, norm_exp, sub_re, neg_mul, neg_re, mul_re, div_re]
  simp [normSq_apply, pow_two, add_div]
  gcongr

lemma diag_exp (l u cr ci : ℝ) (hl : 0 ≤ l) (hu : 0 < u) (hr : 0 ≤ cr) (hi : 100 ≤ ci) :
    -l*u - (cr*u+ci*u)/(u^2+u^2) ≤ -10*Real.sqrt l := by
  have h1 : 25 / u ≤ (cr*u+ci*u)/(u^2+u^2) := by
    apply (le_div_iff₀ (by positivity)).2
    field_simp
    nlinarith
  have h2 : 10 * Real.sqrt l - l*u ≤ 25/u := (le_div_iff₀ hu).2 (by
    nlinarith [sq_nonneg (Real.sqrt l * u - 5), Real.sq_sqrt hl])
  linarith

lemma rect_exp (l u v cr ci : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ cr) (hi : 0 ≤ ci) :
    -l*u - (cr*u+ci*v)/(u^2+v^2) ≤ -l*u := sub_le_self _ (by positivity)

lemma nsum {X Y Z : ℂ} : ‖X+Y-Z‖ ≤ ‖X‖+‖Y‖+‖Z‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_add_le X Y) le_rfl)

lemma contour (c : ℂ) (hc : 0 < c.re) (hi : 100 ≤ c.im)
    (l : ℝ) (hl : 100 ≤ l) (n : ℕ) {f : ℝ → ℂ} (hf : Continuous f)
    (heq : ∀ t, 0 < t → f t = kernel c l n t) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ≤ (2^(n+1)+2^n : ℝ) * Real.exp (-10 * Real.sqrt l) := by
  let F := kernel c l n
  have hF := diff_kernel c l n
  obtain ⟨g, hg⟩ := (convex_halfSpace_re_gt 0).exists_forall_hasDerivWithinAt hF
  have hG (z : ℂ) (hz : 0 < z.re) : HasDerivAt g (F z) z :=
    (hg z hz).hasDerivAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
  have hl0 : 0 ≤ l := by linarith
  have hb (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ 1) :
      ‖∫ t in δ..1, f t‖ ≤ (2^(n+1)+2^n : ℝ) * Real.exp (-10 * Real.sqrt l) + 2^n * δ := by
    have hbase := ftc F g hG δ 1 0 1 hd (by intro t ht; simpa using hδ.trans_le ht.1) hF
    have hdiag := ftc F g hG δ 1 0 (1+I) hd (by intro t ht; simpa [mul_re] using hδ.trans_le ht.1) hF
    have hright := ftc F g hG 0 1 1 I zero_le_one (by intro t ht; simp [mul_re]) hF
    have hleft := ftc F g hG 0 δ (δ : ℂ) I hδ.le (by intro t ht; simpa [mul_re] using hδ) hF
    have h1 : (∫ t in δ..1, f t) = (∫ t in δ..1, (1+I) * F ((1+I) * (t : ℂ))) +
        (∫ t in 0..δ, I * F ((δ : ℂ) + I * (t : ℂ))) - (∫ t in (0 : ℝ)..1, I * F (1+I * (t : ℂ))) := by
      simp only [zero_add, one_mul, ofReal_one, mul_one, ofReal_zero, mul_zero, add_zero] at hbase hdiag hright hleft
      have he : (∫ t in δ..1, f t) = ∫ t in δ..1, F (t : ℂ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hd] at ht
        exact heq t (hδ.trans_le ht.1)
      simp only [add_mul, one_mul] at hdiag ⊢
      rw [he, hbase, hdiag, hleft, hright]
      ring
    have hdg : ‖∫ t in δ..1, (1+I) * F ((1+I) * (t : ℂ))‖ ≤ 2^(n+1) * Real.exp (-10*Real.sqrt l) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2^(n+1) * Real.exp (-10*Real.sqrt l)) ?_).trans ?_
      · intro t ht
        rw [uIoc_of_le hd] at ht
        have ht0 := hδ.trans ht.1
        rw [norm_mul, add_mul, one_mul]
        have hn : ‖(1:ℂ)+I‖ ≤ (2:ℝ) := by simpa [one_add_one_eq_two] using norm_add_le (1:ℂ) I
        have h2 := norm_kernel c l n t t ht0.le ht0.le
        have he := diag_exp l t c.re c.im hl0 ht0 hc.le hi
        have h3 : (t+t)^n * Real.exp (-l*t-(c.re*t+c.im*t)/(t^2+t^2)) ≤ 2^n * Real.exp (-10*Real.sqrt l) := by
          gcongr
          linarith [ht.2]
        have hh := mul_le_mul hn (h2.trans h3) (norm_nonneg (F ((t:ℂ)+I*(t:ℂ)))) (by norm_num : (0:ℝ) ≤ 2)
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
      · rw [abs_of_nonneg (sub_nonneg.mpr hd)]
        exact mul_le_of_le_one_right (by positivity) (by linarith)
    have hv (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
        ‖I * F ((u : ℂ) + I * (v : ℂ))‖ ≤ 2^n * Real.exp (-l*u) := by
      rw [norm_mul, norm_I, one_mul]
      refine (norm_kernel c l n u v hu hv).trans ?_
      gcongr
      · linarith
      · exact rect_exp l u v c.re c.im hu hv hc.le (by linarith)
    have hr : ‖∫ t in (0 : ℝ)..1, I * F (1+I * (t : ℂ))‖ ≤ 2^n * Real.exp (-10*Real.sqrt l) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2^n * Real.exp (-l)) ?_).trans ?_
      · intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        simpa using hv 1 t zero_le_one le_rfl ht.1.le ht.2
      · simp only [sub_zero, abs_one, mul_one]
        have hs := Real.sq_sqrt hl0
        have ht : 10 ≤ Real.sqrt l := by rw [← Real.sqrt_sq (show 0 ≤ (10:ℝ) by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
        gcongr
        nlinarith
    have hle : ‖∫ t in 0..δ, I * F ((δ : ℂ) + I * (t : ℂ))‖ ≤ 2^n * δ := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2^n) ?_).trans_eq ?_
      · intro t ht
        rw [uIoc_of_le hδ.le] at ht
        refine (hv δ t hδ.le hd ht.1.le (ht.2.trans hd)).trans ?_
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl0) hδ.le))
      · simp [abs_of_nonneg hδ.le]
    rw [h1]
    apply nsum.trans
    linarith only [hdg, hr, hle]
  have hfbd (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : ‖f t‖ ≤ 1 := by
    rw [heq _ ht.1]
    have hh := norm_kernel c l n t 0 ht.1.le le_rfl
    simp at hh
    refine hh.trans ?_
    apply mul_le_one₀ (pow_le_one₀ ht.1.le ht.2) (by positivity)
    apply Real.exp_le_one_iff.mpr
    have h := (rect_exp l t 0 c.re c.im ht.1.le le_rfl hc.le (by linarith)).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl0) ht.1.le)
    simpa using h
  have hall (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ 1) :
      ‖∫ t in (0 : ℝ)..1, f t‖ ≤ (2^(n+1)+2^n : ℝ) * Real.exp (-10 * Real.sqrt l) + (2^n+1)*δ := by
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hf.intervalIntegrable (a := 0) (b := δ)) (hf.intervalIntegrable (a := δ) (b := 1))
    rw [← he]
    have hsmall : ‖∫ t in 0..δ, f t‖ ≤ δ := by
      simpa [abs_of_nonneg hδ.le] using intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := 0) (b := δ) (C := 1)
        (fun t ht => by rw [uIoc_of_le hδ.le] at ht; exact hfbd t ⟨ht.1, ht.2.trans hd⟩)
    exact (norm_add_le _ _).trans (by linarith [hb δ hδ hd])
  have hlim : Tendsto (fun δ : ℝ => (2^(n+1)+2^n : ℝ) * Real.exp (-10 * Real.sqrt l) + (2^n+1)*δ) (𝓝[>] (0:ℝ))
      (𝓝 ((2^(n+1)+2^n : ℝ) * Real.exp (-10 * Real.sqrt l))) := by
    have h : ContinuousAt (fun δ : ℝ => (2^(n+1)+2^n : ℝ) * Real.exp (-10 * Real.sqrt l) + (2^n+1)*δ) 0 := by fun_prop
    simpa using h.continuousWithinAt (s := Ioi (0:ℝ)) |>.tendsto
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)), (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with δ hp ht
  exact hall δ hp (le_of_lt ht)

noncomputable def lap (f : ℝ → ℝ) (n : ℕ) (l : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.exp (-l * s) * s ^ n * f s
noncomputable def Sq (a : ℝ → ℝ) := fun s => a s ^ 2

lemma lap_osc (c ζ : ℂ) (hζ : ‖ζ‖ = 1) (hc : 0 < c.re) (hi : 100 ≤ c.im) (l : ℝ) (hl : 100 ≤ l) (n : ℕ) :
    |lap (fun s => (ζ * b c s).re) n l| ≤ (2^(n+1)+2^n : ℝ)*Real.exp (-10*Real.sqrt l) := by
  let f (s : ℝ) : ℂ := ((Real.exp (-l*s) * s^n : ℝ) : ℂ) * b c s
  have hb := (b_smooth c hc).continuous
  have hf : Continuous f := by unfold f; fun_prop
  have hEq (s : ℝ) (hs : 0 < s) : f s = kernel c l n s := by
    simp [f, kernel, b, glue, hs, sub_eq_add_neg, exp_add, ofReal_exp]
    ring
  have hbd := contour c hc hi l hl n hf hEq
  have he : lap (fun s => (ζ * b c s).re) n l = (ζ * (∫ t in (0 : ℝ)..1, f t)).re := by
    have HH : IntervalIntegrable (fun s => ζ * f s) volume 0 1 := (by fun_prop : Continuous (fun s => ζ * f s)).intervalIntegrable ..
    rw [← intervalIntegral.integral_const_mul]
    change _ = Complex.reCLM (∫ t in (0 : ℝ)..1, ζ * f t)
    rw [← Complex.reCLM.intervalIntegral_comp_comm HH]
    apply intervalIntegral.integral_congr
    intro s hs
    change _ = (ζ * f s).re
    rw [show ζ * f s = ((Real.exp (-l*s) * s^n : ℝ) : ℂ) * (ζ * b c s) by unfold f; ring]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [he]
  exact (abs_re_le_norm _).trans (by simpa [norm_mul, hζ] using hbd)

lemma lap_deriv {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) (l : ℝ) : HasDerivAt (lap f n) (-lap f (n+1) l) l := by
  have H : ∀ t : ℝ, IntervalIntegrable (fun s : ℝ => Real.exp (-t * s) * s ^ n * f s) volume 0 1 :=
    fun t => (by fun_prop : Continuous (fun s : ℝ => Real.exp (-t * s) * s ^ n * f s)).intervalIntegrable ..
  have H' : ∀ t : ℝ, IntervalIntegrable (fun s : ℝ => -(Real.exp (-t * s) * s ^ (n+1) * f s)) volume 0 1 :=
    fun t => (by fun_prop : Continuous (fun s : ℝ => -(Real.exp (-t * s) * s ^ (n+1) * f s))).intervalIntegrable ..
  have hb : IntervalIntegrable (fun s : ℝ => Real.exp (|l| + 1) * |f s|) volume 0 1 :=
    (by fun_prop : Continuous (fun s : ℝ => Real.exp (|l| + 1) * |f s|)).intervalIntegrable ..
  have hdiff (t s : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t * s) * s ^ n * f s)
      (-(Real.exp (-t * s) * s ^ (n+1) * f s)) t := by
    convert ((((hasDerivAt_id t).neg.mul_const s).exp.mul_const (s ^ n)).mul_const (f s)) using 1 <;> try rfl
    simp only [pow_succ, Pi.neg_apply, id_eq]
    ring
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Metric.ball l 1) :
      ‖-(Real.exp (-t * s) * s ^ (n+1) * f s)‖ ≤ Real.exp (|l| + 1) * |f s| := by
    have ht' : |t| ≤ |l| + 1 := calc
      |t| = |l + (t-l)| := by ring_nf
      _ ≤ |l| + |t - l| := abs_add_le ..
      _ ≤ |l| + 1 := by rw [Metric.mem_ball, Real.dist_eq] at ht; linarith
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg hs.1 _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (mul_le_of_le_one_right (Real.exp_nonneg _) (pow_le_one₀ hs.1 hs.2)).trans (Real.exp_le_exp.mpr ?_)
    calc
      -t * s ≤ |t| * s := mul_le_mul_of_nonneg_right (neg_le_abs _) hs.1
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)
      _ ≤ |l| + 1 := by simpa using ht'
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (Metric.ball_mem_nhds l zero_lt_one) (Eventually.of_forall fun t => (H t).1.aestronglyMeasurable) (H l).1
    (H' l).1.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs t ht; exact hbound s (Ioc_subset_Icc_self hs) t ht)
    hb.1 (Eventually.of_forall fun s t _ => hdiff t s)
  have he (k : ℕ) : lap f k = fun n => ∫ a in Ioc (0 : ℝ) 1, Real.exp (-n*a) * a^k * f a := by
    funext l
    rw [lap, intervalIntegral.integral_of_le zero_le_one]
  rw [he n, he (n+1)]
  simpa only [integral_neg] using h.2

lemma sq_lap_pos {f : ℝ → ℝ} (hf : Continuous f) (h1 : f 1 ≠ 0) (l : ℝ) :
    0 < lap (Sq f) 0 l := by
  unfold lap Sq
  apply intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun _ _ => by positivity)
  exact ⟨1, by norm_num, by positivity⟩

lemma sq_lap_rel {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) (l : ℝ) : |lap (Sq f) n l| ≤ lap (Sq f) 0 l := by
  unfold lap Sq
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun s hs => by have := hs.1; positivity))]
  apply intervalIntegral.integral_mono_on zero_le_one ((by fun_prop : Continuous _).intervalIntegrable ..) ((by fun_prop : Continuous _).intervalIntegrable ..)
  intro s hs
  simp only [pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_nonneg _) (pow_le_one₀ hs.1 hs.2)) (sq_nonneg _)

lemma low (a : ℝ → ℝ) (ha : Continuous a) (he : ∀ s, 0 < s → a s = Real.exp (-2/s)) (t : ℝ) (ht : 2 ≤ t) :
    t⁻¹ * Real.exp (-4*t) ≤ lap a 0 (t^2) := by
  have ht0 : 0 < t := by linarith
  have h1 : t⁻¹ ≤ 2/t := by rw [← one_div]; gcongr; norm_num
  have h2 : 2/t ≤ 1 := (div_le_iff₀ ht0).mpr (by simpa using ht)
  let f (s : ℝ) := Real.exp (-(t^2)*s) * s^0 * a s
  have hf : Continuous f := by unfold f; fun_prop
  have hmono := intervalIntegral.integral_mono_interval (inv_nonneg.mpr ht0.le) h1 h2
    (f := f) (μ := volume) (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; simp only [Pi.zero_apply, f, he s hs.1, pow_zero, mul_one]; positivity)
    (hf.intervalIntegrable (a := 0) (b := 1))
  apply LE.le.trans _ hmono
  have hh := intervalIntegral.integral_mono_on h1 (f := fun _ => Real.exp (-4*t)) (g := f) (μ := volume)
    (continuous_const.intervalIntegrable ..) (hf.intervalIntegrable ..) (by
      intro s hs
      have hs0 : 0 < s := (inv_pos.mpr ht0).trans_le hs.1
      simp only [f, pow_zero, mul_one, he s hs0, ← Real.exp_add, Real.exp_le_exp, neg_div]
      have hL : t ^ 2 * s ≤ 2*t := by
        have h := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg t)
        have hh : t^2*(2/t) = 2*t := by field_simp
        simpa only [hh] using h
      have hR : 2 / s ≤ 2*t := (div_le_iff₀ hs0).mpr (by
        have h := mul_le_mul_of_nonneg_left hs.1 (show 0 ≤ 2*t by positivity)
        have h' : 2*t*t⁻¹ = 2 := by field_simp
        linarith)
      linarith only [hL,hR])
  rw [intervalIntegral.integral_const, smul_eq_mul, show 2/t - t⁻¹ = t⁻¹ by ring_nf] at hh
  simpa only [mul_comm] using hh

noncomputable def cc : ℂ := 1 + 100*I
noncomputable def zz : ℂ := exp (100*I)
noncomputable def a (s : ℝ) := (zz * b cc s).re
noncomputable def w (s : ℝ) := expNegInvGlue (s/2)
noncomputable def v (s : ℝ) := ((zz^2) * b (2*cc) s).re

lemma cc_re : cc.re = 1 := by norm_num [cc, mul_re]
lemma cc_im : cc.im = 100 := by norm_num [cc, mul_im]
lemma zz_norm : ‖zz‖ = 1 := by simp [zz, norm_exp, mul_re]
lemma a_one : a 1 = Real.exp (-1) := by
  simp only [a, b, glue, zero_lt_one, if_true, ofReal_one, div_one, zz, ← exp_add, cc]
  rw [show 100*I + -(1+100*I) = (-1:ℂ) by ring]
  simpa using exp_ofReal_re (-1)

lemma w_posarg (s : ℝ) (hs : 0 < s) : w s = Real.exp (-2/s) := by
  rw [w, expNegInvGlue, if_neg (not_le.mpr (by positivity : 0 < s/2))]
  congr 1
  field_simp

lemma square_re (z : ℂ) : z.re^2 = (‖z‖^2 + (z^2).re)/2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, pow_two z, mul_re]
  ring

lemma a_sq (s : ℝ) : a s ^ 2 = (w s + v s)/2 := by
  by_cases hs : 0 < s
  · let z := zz * b cc s
    have hz : z^2 = zz^2 * b (2*cc) s := by
      dsimp only [z]
      rw [mul_pow]
      simp only [b, glue, if_pos hs, pow_two, ← exp_add]
      congr 2
      ring
    have hnorm : ‖z‖^2 = w s := by
      dsimp only [z]
      rw [norm_mul, zz_norm, one_mul, b, glue, if_pos hs, norm_exp, div_ofReal_re, neg_re, cc_re, pow_two, ← Real.exp_add, w_posarg s hs]
      congr 1
      ring
    change z.re^2 = (w s + (zz^2 * b (2*cc) s).re)/2
    rw [← hz, ← hnorm]
    exact square_re z
  · simp [a, v, b, glue, hs, w, expNegInvGlue.zero_of_nonpos (show s/2 ≤ 0 by linarith)]

lemma lapSq (a w v : ℝ → ℝ) (hw : Continuous w) (hv : Continuous v)
    (he : ∀ s, a s ^ 2 = (w s + v s)/2) (l : ℝ) :
    lap (Sq a) 0 l = (lap w 0 l + lap v 0 l)/2 := by
  unfold lap
  simp only [pow_zero, mul_one]
  calc
    _ = ∫ s in (0:ℝ)..1, (2:ℝ)⁻¹ * (Real.exp (-l*s)*w s + Real.exp (-l*s)*v s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp [Sq]
      rw [he]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
      · ring
      · exact (by fun_prop : Continuous (fun s => Real.exp (-l*s)*w s)).intervalIntegrable ..
      · exact (by fun_prop : Continuous (fun s => Real.exp (-l*s)*v s)).intervalIntegrable ..

lemma exp_rel (t : ℝ) : Real.exp (-10*t) = Real.exp (-4*t) * Real.exp (-6*t) := by
  rw [← Real.exp_add]
  congr 1
  ring

noncomputable def rat (a f : ℝ → ℝ) (n : ℕ) (x : ℝ) := lap f n x⁻¹ / lap (Sq a) 0 x⁻¹

def Lg (f : ℝ → ℝ) : Prop := ∃ k : ℕ, ∀ᶠ x in 𝓝[>] (0:ℝ), |f x| ≤ x⁻¹ ^ k
def Sm (f : ℝ → ℝ) : Prop := ∀ k : ℕ, ∀ᶠ x in 𝓝[>] (0:ℝ), |f x| ≤ x ^ k

lemma pos_near : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
lemma near (r : ℝ) (hr : 0 < r) : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x < r :=
  (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds

lemma calc_small (t x A B : ℝ) (k : ℕ) (ht0 : 0 < t) (hx0 : 0 < x) (ht2 : t^2 = x⁻¹)
    (h2 : (4*A)*(t ^ (2*k+1) * Real.exp (-6*t)) ≤ 1) (hD : t⁻¹ * Real.exp (-4*t) / 4 ≤ B) :
    A * (Real.exp (-4*t) * Real.exp (-6*t)) ≤ x^k * B := by
  apply LE.le.trans _ (mul_le_mul_of_nonneg_left hD (pow_nonneg hx0.le k))
  have hxEq : x = (t^2)⁻¹ := by rw [ht2, inv_inv]
  have hk : x^k = ((t^2)^k)⁻¹ := by rw [hxEq, inv_pow]
  rw [hk]
  have hg : A * Real.exp (-6*t) ≤ ((t^2)^k)⁻¹ * t⁻¹ / 4 := by
    have htk : 0 < (t^2)^k * t * 4 := by positivity
    rw [show ((t^2)^k)⁻¹ * t⁻¹ / 4 = 1/((t^2)^k * t * 4) by ring, le_div_iff₀ htk]
    rw [pow_succ, pow_mul] at h2
    convert h2 using 1 <;> (first | rfl | ring)
  calc
    _ = (A * Real.exp (-6*t)) * Real.exp (-4*t) := by ac_rfl
    _ ≤ (((t^2)^k)⁻¹ * t⁻¹ / 4) * Real.exp (-4*t) := mul_le_mul_of_nonneg_right hg (Real.exp_nonneg _)
    _ = _ := by ring

lemma small_rat (a w v : ℝ → ℝ) (hw : Continuous w) (hv : Continuous v)
    (he : ∀ s, a s ^ 2 = (w s + v s)/2)
    (hwl : ∀ t : ℝ, 2 ≤ t → t⁻¹ * Real.exp (-4*t) ≤ lap w 0 (t^2))
    (hvu : ∀ l : ℝ, 100 ≤ l → |lap v 0 l| ≤ 3 * Real.exp (-10*Real.sqrt l))
    (hau : ∀ n (l : ℝ), 100 ≤ l → |lap a n l| ≤ (2^(n+1)+2^n : ℝ)*Real.exp (-10*Real.sqrt l))
    (n : ℕ) : Sm (rat a a n) := by
  intro k
  let C : ℝ := 2^(n+1)+2^n
  have hT : Tendsto (fun x : ℝ => Real.sqrt x⁻¹) (𝓝[>] (0:ℝ)) atTop := Real.tendsto_sqrt_atTop.comp inv_top
  have H1 : ∀ᶠ t : ℝ in atTop, t*Real.exp (-6*t) ≤ 1/6 := by
    have H := (expdec 1 (show 0 < (6:ℝ) by norm_num)).eventually (eventually_le_nhds (show (0:ℝ) < 1/6 by norm_num))
    simpa using H
  have H2 : ∀ᶠ t : ℝ in atTop, (4*C)*(t ^ (2*k+1) * Real.exp (-6*t)) ≤ 1 := by
    have H := (expdec (2*k+1) (show 0 < (6:ℝ) by norm_num)).const_mul (4*C)
    rw [mul_zero] at H
    exact H.eventually (eventually_le_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hT.eventually H1, hT.eventually H2, hT.eventually (eventually_ge_atTop 10), pos_near] with x h1 h2 hx' hx0
  let t := Real.sqrt x⁻¹
  change t * Real.exp (-6*t) ≤ 1/6 at h1
  change (4*C)*(t ^ (2*k+1) * Real.exp (-6*t)) ≤ 1 at h2
  have ht : 10 ≤ t := hx'
  have ht0 : 0 < t := by linarith
  have ht2 : t^2 = x⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hx0.le)
  have hl : 100 ≤ t^2 := by nlinarith
  have hvu' := hvu (t^2) hl
  have hau' := hau n (t^2) hl
  rw [Real.sqrt_sq ht0.le, exp_rel] at hvu' hau'
  have hs : 3*Real.exp (-6*t) ≤ t⁻¹ / 2 := by
    rw [show t⁻¹ / 2 = (1/2)/t by ring, le_div_iff₀ ht0]
    nlinarith
  have hvlow : -(t⁻¹ * Real.exp (-4*t) / 2) ≤ lap v 0 (t^2) := by
    have H := mul_le_mul_of_nonneg_left hs (Real.exp_nonneg (-4*t))
    linarith [neg_abs_le (lap v 0 (t^2))]
  have hD : t⁻¹ * Real.exp (-4*t) / 4 ≤ lap (Sq a) 0 (t^2) := by
    rw [lapSq a w v hw hv he]
    linarith [hwl t (by linarith)]
  have hD' : 0 < lap (Sq a) 0 (t^2) := lt_of_lt_of_le (by positivity) hD
  rw [rat, ← ht2, abs_div, abs_of_pos hD']
  exact (div_le_iff₀ hD').2 (hau'.trans (calc_small t x C _ k ht0 hx0 ht2 h2 hD))

lemma rat_deriv (a f : ℝ → ℝ) (ha : Continuous (Sq a)) (hf : Continuous f)
    (hp : ∀ l, 0 < lap (Sq a) 0 l) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (rat a f n) ((rat a f (n+1) x - rat a f n x * rat a (Sq a) 1 x) * (x⁻¹*x⁻¹)) x := by
  have h := (lap_deriv hf n x⁻¹).div (lap_deriv ha 0 x⁻¹) (hp _).ne'
  have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-(x^2)⁻¹) x := hasDerivAt_inv hx.ne'
  have hh := h.comp x hi
  convert hh using 1 <;> try rfl
  simp only [rat, zero_add, ← pow_two, inv_pow]
  field_simp [(hp x⁻¹).ne']
  ring

lemma Lg.add {f g : ℝ → ℝ} (hf : Lg f) (hg : Lg g) : Lg (fun x => f x + g x) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨k+j+1, ?_⟩
  filter_upwards [hk,hj,pos_near,near (1/2) (by norm_num)] with x hfx hgx hx hxx
  have h2 : 2 ≤ x⁻¹ := by rw [← one_div, le_div_iff₀ hx]; linarith
  have hy : 1 ≤ x⁻¹ := by linarith
  have hf' := hfx.trans (pow_le_pow_right₀ hy (by omega : k ≤ k+j))
  have hg' := hgx.trans (pow_le_pow_right₀ hy (by omega : j ≤ k+j))
  exact (abs_add_le ..).trans (by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg (by positivity : 0 ≤ x⁻¹) (k+j))])

lemma Lg.mul {f g : ℝ → ℝ} (hf : Lg f) (hg : Lg g) : Lg (fun x => f x * g x) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨k+j, ?_⟩
  filter_upwards [hk,hj,pos_near] with x hfx hgx hx
  simpa only [abs_mul, pow_add] using mul_le_mul hfx hgx (abs_nonneg _) (by positivity : 0 ≤ x⁻¹ ^ k)

lemma Lg.neg {f : ℝ → ℝ} (hf : Lg f) : Lg (fun x => -f x) := by simpa only [Lg, abs_neg] using hf

lemma Sm.add {f g : ℝ → ℝ} (hf : Sm f) (hg : Sm g) : Sm (fun x => f x + g x) := by
  intro k
  filter_upwards [hf (k+1),hg (k+1),pos_near,near (1/2) (by norm_num)] with x hfx hgx hx hxx
  exact (abs_add_le ..).trans (by rw [pow_succ] at hfx hgx; nlinarith [mul_le_mul_of_nonneg_left (show 2*x ≤ 1 by linarith) (pow_nonneg hx.le k)])

lemma Sm.mul {f g : ℝ → ℝ} (hf : Sm f) (hg : Lg g) : Sm (fun x => f x * g x) := by
  obtain ⟨j,hj⟩ := hg
  intro k
  filter_upwards [hf (k+j),hj,pos_near] with x hfx hgx hx
  rw [abs_mul]
  refine (mul_le_mul hfx hgx (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx.ne', one_pow, mul_one]

lemma Sm.neg {f : ℝ → ℝ} (hf : Sm f) : Sm (fun x => -f x) := by simpa only [Sm, abs_neg] using hf

lemma Sm.tendsto {f : ℝ → ℝ} (hf : Sm f) : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  filter_upwards [hf 1, near r hr] with x h1 h2
  rw [Real.dist_eq, sub_zero]
  rw [pow_one] at h1
  exact h1.trans_lt h2

inductive LG (S : ℕ → ℝ → ℝ) : (ℝ → ℝ) → Prop
| inv : LG S (fun x => x⁻¹)
| s (n : ℕ) : LG S (S n)
| add {f g} : LG S f → LG S g → LG S (fun x => f x + g x)
| mul {f g} : LG S f → LG S g → LG S (fun x => f x * g x)
| neg {f} : LG S f → LG S (fun x => -f x)

inductive SM (R S : ℕ → ℝ → ℝ) : (ℝ → ℝ) → Prop
| r (n : ℕ) : SM R S (R n)
| add {f g} : SM R S f → SM R S g → SM R S (fun x => f x + g x)
| mul {f g} : SM R S f → LG S g → SM R S (fun x => f x * g x)
| neg {f} : SM R S f → SM R S (fun x => -f x)

lemma LG.bound {S : ℕ → ℝ → ℝ} (hS : ∀ n, Lg (S n)) {f} (hf : LG S f) : Lg f := by
  induction hf with
  | inv => exact ⟨1, pos_near.mono fun x hx => by simp [abs_of_pos hx]⟩
  | s n => exact hS n
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | neg _ hf => exact hf.neg

lemma SM.bound {R S : ℕ → ℝ → ℝ} (hR : ∀ n, Sm (R n)) (hS : ∀ n, Lg (S n)) {f} (hf : SM R S f) : Sm f := by
  induction hf with
  | r n => exact hR n
  | add _ _ hf hg => exact hf.add hg
  | mul _ hg hf => exact hf.mul (hg.bound hS)
  | neg _ hf => exact hf.neg

lemma LG.step {S : ℕ → ℝ → ℝ}
    (dS : ∀ n x, 0 < x → HasDerivAt (S n) ((S (n+1) x - S n x * S 1 x) * (x⁻¹*x⁻¹)) x)
    {f} (hf : LG S f) : ∃ g, LG S g ∧ ∀ x, 0 < x → HasDerivAt f (g x) x := by
  induction hf with
  | inv =>
    refine ⟨_, (LG.inv.mul LG.inv).neg, fun x hx => ?_⟩
    simpa [← pow_two] using hasDerivAt_inv hx.ne'
  | s n => exact ⟨_, ((LG.s (n+1)).add ((LG.s n).mul (LG.s 1)).neg).mul (LG.inv.mul LG.inv), fun x hx => by simpa [sub_eq_add_neg] using dS n x hx⟩
  | add _ _ hf hg =>
    obtain ⟨_, hf', df⟩ := hf
    obtain ⟨_, hg', dg⟩ := hg
    exact ⟨_, hf'.add hg', fun x hx => (df x hx).add (dg x hx)⟩
  | mul hf hg Hf Hg =>
    obtain ⟨_, hf', df⟩ := Hf
    obtain ⟨_, hg', dg⟩ := Hg
    exact ⟨_, (hf'.mul hg).add (hf.mul hg'), fun x hx => (df x hx).mul (dg x hx)⟩
  | neg _ hf =>
    obtain ⟨_, hf', df⟩ := hf
    exact ⟨_, hf'.neg, fun x hx => (df x hx).neg⟩

lemma SM.step {R S : ℕ → ℝ → ℝ}
    (dR : ∀ n x, 0 < x → HasDerivAt (R n) ((R (n+1) x - R n x * S 1 x) * (x⁻¹*x⁻¹)) x)
    (dS : ∀ n x, 0 < x → HasDerivAt (S n) ((S (n+1) x - S n x * S 1 x) * (x⁻¹*x⁻¹)) x)
    {f} (hf : SM R S f) : ∃ g, SM R S g ∧ ∀ x, 0 < x → HasDerivAt f (g x) x := by
  induction hf with
  | r n => exact ⟨_, ((SM.r (n+1)).add ((SM.r n).mul (LG.s 1)).neg).mul (LG.inv.mul LG.inv), fun x hx => by simpa [sub_eq_add_neg] using dR n x hx⟩
  | add _ _ hf hg =>
    obtain ⟨_, hf', df⟩ := hf
    obtain ⟨_, hg', dg⟩ := hg
    exact ⟨_, hf'.add hg', fun x hx => (df x hx).add (dg x hx)⟩
  | mul hf hg Hf =>
    obtain ⟨_, hf', df⟩ := Hf
    obtain ⟨_, hg', dg⟩ := hg.step dS
    exact ⟨_, (hf'.mul hg).add (hf.mul hg'), fun x hx => (df x hx).mul (dg x hx)⟩
  | neg _ hf =>
    obtain ⟨_, hf', df⟩ := hf
    exact ⟨_, hf'.neg, fun x hx => (df x hx).neg⟩

lemma SM.seq {R S : ℕ → ℝ → ℝ}
    (hR : ∀ n, Sm (R n)) (hS : ∀ n, Lg (S n))
    (dR : ∀ n x, 0 < x → HasDerivAt (R n) ((R (n+1) x - R n x * S 1 x) * (x⁻¹*x⁻¹)) x)
    (dS : ∀ n x, 0 < x → HasDerivAt (S n) ((S (n+1) x - S n x * S 1 x) * (x⁻¹*x⁻¹)) x) :
    ∃ f : ℕ → ℝ → ℝ, f 0 = R 0 ∧ (∀ n x, 0 < x → HasDerivAt (f n) (f (n+1) x) x) ∧
      ∀ n, Tendsto (f n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let T := {g // SM R S g}
  let K (f : T) : T := ⟨(f.2.step dR dS).choose, (f.2.step dR dS).choose_spec.1⟩
  let f (n : ℕ) : T := K^[n] ⟨R 0, SM.r 0⟩
  refine ⟨fun n => (f n).1, rfl, ?_, fun n => ((f n).2.bound hR hS).tendsto⟩
  intro n x hx
  change HasDerivAt (f n).1 ((f (n+1)).1 x) x
  have hf : f (n+1) = K (f n) := Function.iterate_succ_apply' ..
  rw [hf]
  exact ((f n).2.step dR dS).choose_spec.2 x hx

lemma a_smooth : ContDiff ℝ ∞ a := re_smooth cc zz (by rw [cc_re]; norm_num)

lemma exists_eta : ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ e 0 = 0 ∧
    ∀ x, 0 < x → lap a 0 x⁻¹ + e x * lap (Sq a) 0 x⁻¹ = 0 := by
  have ha := a_smooth.continuous
  have hsq : Continuous (Sq a) := by unfold Sq; fun_prop
  have hp := sq_lap_pos ha (by rw [a_one]; positivity : a 1 ≠ 0)
  have hw : Continuous w := by
    have hh : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
    exact hh.continuous.comp (by fun_prop : Continuous (fun s : ℝ => s/2))
  have hc : 0 < cc.re := by rw [cc_re]; norm_num
  have hci : 100 ≤ cc.im := by rw [cc_im]
  have hc2 : 0 < (2*cc).re := by norm_num [mul_re, cc_re]
  have hci2 : 100 ≤ (2*cc).im := by norm_num [mul_im, cc_im]
  have hv : Continuous v := (re_smooth (2*cc) (zz^2) hc2).continuous
  have hau n l hl := lap_osc cc zz zz_norm hc hci l hl n
  have hvu (l : ℝ) (hl : 100 ≤ l) : |lap v 0 l| ≤ 3 * Real.exp (-10*Real.sqrt l) := by
    have hh := lap_osc (2*cc) (zz^2) (by simp [norm_pow, zz_norm]) hc2 hci2 l hl 0
    change |lap v 0 l| ≤ _ at hh
    simpa only [show (2:ℝ)^(0+1:ℕ)+2^(0:ℕ) = 3 by norm_num] using hh
  have hR := small_rat a w v hw hv a_sq (low w hw w_posarg) hvu hau
  have hS (n : ℕ) : Lg (rat a (Sq a) n) := by
    refine ⟨0, Eventually.of_forall fun x => ?_⟩
    rw [rat, pow_zero, abs_div, abs_of_pos (hp _), div_le_iff₀ (hp _), one_mul]
    exact sq_lap_rel ha n _
  obtain ⟨f, hf, hd, hlim⟩ := SM.seq hR hS (rat_deriv a a hsq ha hp) (rat_deriv a (Sq a) hsq hsq hp)
  let e := fun x => -glue (rat a a 0) x
  refine ⟨e, ?_, by simp [e, glue], ?_⟩
  · dsimp only [e]
    rw [← hf]
    exact (glue_smooth f hd hlim).neg
  · intro x hx
    simp only [e, glue, if_pos hx, rat]
    field_simp [(hp x⁻¹).ne'] <;> ring

lemma make_example (a e : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (he : ContDiff ℝ ∞ e) (he0 : e 0 = 0)
    (hc : ∀ x, 0 < x → lap a 0 x⁻¹ + e x * lap (Sq a) 0 x⁻¹ = 0) :
    ∃ H, OMA.S_mo_118374.Admissible a H := by
  have had : ContDiff ℝ ∞ (deriv a) := (contDiff_infty_iff_deriv.mp ha).2
  let J := Icc (0 : ℝ) 1
  have hcont : Continuous (fun s => |a s| + |deriv a s|) := ha.continuous.abs.add had.continuous.abs
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (show J.Nonempty from ⟨0, by simp [J]⟩) hcont.continuousOn
  let M : ℝ := |a m| + |deriv a m| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hA (s : ℝ) (hs : s ∈ J) : |a s| ≤ M ∧ |deriv a s| ≤ M := by
    have hb := hmax hs
    dsimp [M] at *
    constructor <;> linarith [abs_nonneg (a s), abs_nonneg (deriv a s)]
  have hn : ∀ᶠ x in 𝓝 (0 : ℝ), |e x| < (4*M)⁻¹ := by
    apply he.continuous.continuousAt.abs.eventually_lt continuousAt_const
    rw [he0, abs_zero]
    positivity
  obtain ⟨r, hr, heB⟩ := Metric.eventually_nhds_iff.mp hn
  let d : ℝ := min (r / 4) (1/4)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hdr : d ≤ r/4 := min_le_left ..
  let η (x : ℝ) := Real.smoothTransition (2-x/d) * e x
  have hη : ContDiff ℝ ∞ η := by
    have hh : ContDiff ℝ ∞ (fun x : ℝ => 2-x/d) := by fun_prop
    exact ((Real.smoothTransition.contDiff (n := ⊤)).comp hh).mul he
  have hηE (x : ℝ) (hx : x ≤ d) : η x = e x := by
    have hh : x/d ≤ 1 := (div_le_iff₀ hd).mpr (by simpa using hx)
    simp [η, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-x/d)]
  have hηB (x : ℝ) (hx : 0 ≤ x) : |η x| ≤ (4*M)⁻¹ := by
    by_cases hh : x < 2*d
    · have hx' : dist x 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx]; linarith
      dsimp only [η]
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (heB hx').le
    · have hz : 2-x/d ≤ 0 := by
        have := (le_div_iff₀ hd).mpr (le_of_not_gt hh)
        linarith
      simp [η, Real.smoothTransition.zero_of_nonpos hz, le_of_lt hM]
  let q (s x : ℝ) := 1 + η x * a s
  let H (p : ℝ × ℝ) := 1 - p.2 * η p.2 * deriv a p.1 / q p.1 p.2
  have hprod (y x : ℝ) (hy : |y| ≤ M) (hx : 0 ≤ x) : |η x * y| ≤ 1/4 := by
    rw [abs_mul]
    refine (mul_le_mul (hηB x hx) hy (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have hq (s x : ℝ) (hs : s ∈ J) (hx : 0 ≤ x) : 3/4 ≤ q s x := by
    have hb := (abs_le.mp (hprod (a s) x (hA s hs).1 hx)).1
    dsimp [q]
    linarith
  have hq0 (s x : ℝ) (hs : s ∈ J) (hx : 0 ≤ x) : 0 < q s x := by linarith [hq s x hs hx]
  have hHb (s x : ℝ) (hs : s ∈ J) (hx : x ∈ J) : (0 < H (s,x)) ∧ H (s,x) ≤ 2 := by
    have hb := hprod (deriv a s) x (hA s hs).2 hx.1
    have ht : |x * η x * deriv a s| ≤ 1/4 := by
      rw [mul_assoc, abs_mul, abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans hb
    have hs' : |x * η x * deriv a s / q s x| ≤ 1/2 := by
      rw [abs_div, abs_of_pos (hq0 s x hs hx.1), div_le_iff₀ (hq0 s x hs hx.1)]
      linarith [hq s x hs hx.1]
    have hh := abs_le.mp hs'
    dsimp [H]
    constructor <;> linarith [hh.1, hh.2]
  have hH : ContDiffOn ℝ ∞ H (J ×ˢ J) := by
    have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 * η p.2 * deriv a p.1) := by fun_prop
    have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2) := by unfold q; fun_prop
    exact contDiffOn_const.sub (hnum.contDiffOn.div hden.contDiffOn (fun p hp => (hq0 p.1 p.2 hp.1 hp.2.1).ne'))
  refine ⟨H, ha.contDiffOn, hH, (fun s hs x hx => (hHb s x hs hx).1), ?_⟩
  let L := d⁻¹
  have hL : 0 < L := inv_pos.mpr hd
  refine ⟨L * (Real.exp (2*L) * M), ?_⟩
  intro l hl
  have hl0 : 0 < l := by linarith
  let x := l⁻¹
  have hx0 : 0 < x := inv_pos.mpr hl0
  have hx : x ∈ J := ⟨hx0.le, inv_le_one_of_one_le₀ hl.le⟩
  have hlx : l*x = 1 := mul_inv_cancel₀ hl0.ne'
  rw [show (1/l : ℝ) = x by simp [x]]
  have hhC : ContinuousOn (fun r => H (r,x)) J := hH.continuousOn.comp (by fun_prop) (fun r hr => ⟨hr, hx⟩)
  have hhF (s : ℝ) (hs : s ∈ J) : (∫ r in s..1, H (r,x)) = (1 - x*Real.log (q 1 x)) - (s - x*Real.log (q s x)) := by
    have hss : uIcc s 1 ⊆ J := by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1
    have hD (t : ℝ) (ht : t ∈ uIcc s 1) : HasDerivAt (fun t : ℝ => t - x*Real.log (q t x)) (H (t,x)) t := by
      have hdq : HasDerivAt (fun t => q t x) (η x * deriv a t) t :=
        (((ha.differentiable (by simp) t).hasDerivAt).const_mul (η x)).const_add 1
      have hdlog := hdq.log (hq0 t x (hss ht) hx0.le).ne'
      convert (hasDerivAt_id t).sub (hdlog.const_mul x) using 1 <;> (first | rfl | simp [H, mul_div_assoc, mul_assoc])
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hhC.mono hss).intervalIntegrable
  have hweight (s : ℝ) (hs : s ∈ J) : Real.exp (l * (∫ r in s..1, H (r,x))) * a s =
      (Real.exp l / q 1 x) * (Real.exp (-l*s) * a s + η x * (Real.exp (-l*s) * a s^2)) := by
    rw [hhF s hs]
    have hh : l * ((1 - x*Real.log (q 1 x)) - (s - x*Real.log (q s x))) =
        (l + (-l*s)) + Real.log (q s x) - Real.log (q 1 x) := by
      calc
        _ = (l + (-l*s)) + (l*x)*Real.log (q s x) - (l*x)*Real.log (q 1 x) := by ring
        _ = _ := by rw [hlx]; ring
    rw [hh, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log (hq0 s x hs hx0.le), Real.exp_log (hq0 1 x (by simp [J]) hx0.le)]
    dsimp only [q]
    ring
  by_cases hll : l ≤ L
  · have heS (s : ℝ) (hs : s ∈ J) : (∫ r in s..1, H (r,x)) ≤ 2 := by
      have hss : uIcc s 1 ⊆ J := by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1
      have hhb (r : ℝ) (hr : r ∈ uIoc s 1) : ‖H (r,x)‖ ≤ 2 := by
        have hp := hHb r x (hss (uIoc_subset_uIcc hr)) hx
        simpa [Real.norm_eq_abs, abs_of_pos hp.1] using hp.2
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hhb
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hi
      linarith [le_abs_self (∫ r in s..1, H (r,x)), hs.1]
    have hi : ‖∫ s in (0:ℝ)..1, Real.exp (l*(∫ r in s..1, H (r,x))) * a s‖ ≤ Real.exp (2*L)*M := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (2*L)*M) ?_).trans_eq (by norm_num)
      intro s hs
      rw [uIoc_of_le zero_le_one] at hs
      have hss : s ∈ J := Ioc_subset_Icc_self hs
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      apply mul_le_mul (Real.exp_le_exp.mpr ?_) (hA s hss).1 (abs_nonneg _) (Real.exp_nonneg _)
      exact (mul_le_mul_of_nonneg_left (heS s hss) hl0.le).trans (by linarith only [hll])
    rw [abs_mul, abs_of_pos hl0, ← Real.norm_eq_abs]
    apply mul_le_mul hll hi (norm_nonneg _) hL.le
  · have hxd : x ≤ d := by
      have ht := (inv_le_inv₀ hl0 hL).mpr (le_of_lt (lt_of_not_ge hll))
      simpa [x, L] using ht
    have hEq := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 1) (μ := volume) (fun s hs => hweight s (by simpa [J, uIcc_of_le zero_le_one] using hs))
    rw [hEq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
    · have hx' : x⁻¹ = l := inv_inv _
      have hh := hc x hx0
      rw [hx'] at hh
      rw [hηE x hxd]
      have heq : (∫ s in (0 : ℝ)..1, Real.exp (-l*s)*a s) + e x * (∫ s in (0 : ℝ)..1, Real.exp (-l*s)*a s^2) = 0 := by simpa [lap, Sq] using hh
      rw [heq]
      simp only [mul_zero, abs_zero]
      positivity
    · exact (by fun_prop : Continuous (fun s => Real.exp (-l*s)*a s)).intervalIntegrable ..
    · exact (by fun_prop : Continuous (fun s => η x * (Real.exp (-l*s)*a s^2))).intervalIntegrable ..

end Oma118374

theorem OMA.solution : type_of% @OMA.S_mo_118374.main := by
  obtain ⟨e, he, he0, hc⟩ := Oma118374.exists_eta
  obtain ⟨H, hH⟩ := Oma118374.make_example _ e Oma118374.a_smooth he he0 hc
  have ha : Oma118374.a 1 ≠ 0 := by rw [Oma118374.a_one]; positivity
  exact ⟨fun h => ha (h _ H hH), fun h => ha (h _ H hH 1 (by norm_num))⟩