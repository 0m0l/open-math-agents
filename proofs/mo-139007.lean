import OMAStatements.S_mo_139007
import Mathlib

/-!
# A sharp two-time bound for the free biharmonic Schrödinger equation

Source: https://mathoverflow.net/questions/139007
Credit: @Cameron-Lyons

We work in arbitrary positive dimension, with the two endpoint data
related by the free propagator. Use angular frequency 2πξ.

On every complex line the transformed data have growth at most
exp(A |Im z|⁴), with A arbitrarily close to 27/(256 a³) for unit
angular direction. Split the quartic phase in half. The two data give
bounds for the same entire function on rays at angles ±π/8. Above
the threshold we have strict exponential decay on both rays. For
each k, tilt by exp(k z⁴) and move both rays slightly inward, keeping
a uniform edge bound. Phragmén–Lindelöf on the logarithmic strip
now forces the value at 1 to vanish.

For sharpness the two Fourier profiles are quartic exponentials with
coefficients t (−1−√2 ± i)/2. We shift the inverse integral by analytic
continuation of real translations. Completing the quartic around a
translated center gives an integrable majorant with the exact exponential
constant even at equality. This avoids any loss in the decay rate.
-/

namespace OMA.S_mo_139007

open Filter Set Function MeasureTheory Real
open scoped Topology BigOperators FourierTransform RealInnerProductSpace ContDiff

noncomputable section

/-! ## Radial integrability and Fourier uniqueness -/

section

def kappa := 1 + √2

lemma kappa_pos : 0 < kappa := by unfold kappa; positivity
lemma kappa_sq : kappa^2 = 2*kappa + 1 := by
  unfold kappa
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma kappa_lt : kappa < 5/2 := by
  unfold kappa
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

variable {n : ℕ} [NeZero n]

lemma integrable_exp_power {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    Integrable (fun x : Space n => exp (-a * ‖x‖ ^ p)) volume := by
  rw [integrable_fun_norm_addHaar (volume : Measure (Space n)) (f := fun r => exp (-a * r^p))]
  have hd : (-1:ℝ) < ((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  simpa only [Real.rpow_natCast, smul_eq_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow hd hp ha

lemma int_four {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Space n => exp (-a * ‖x‖^4)) volume := by
  simpa using integrable_exp_power (n := n) ha (show 0 < ((4:ℕ):ℝ) by norm_num)

lemma Decay.integrable {a : ℝ} {f : Space n → ℂ} (hf : Decay a f) (ha : 0 < a) :
    Integrable f volume := by
  obtain ⟨hm,C,_,H⟩ := hf
  exact ((integrable_exp_power ha (show (0:ℝ) < 4/3 by norm_num)).const_mul C).mono' hm H

end

/-- Cauchy's estimate makes local domination of the integrand sufficient.
No derivative estimate on the original integrand is required. -/
lemma entire_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : ℂ → X → ℂ} (hm : ∀ z, AEStronglyMeasurable (G z) μ)
    (hd : ∀ x, Differentiable ℂ (fun z => G z x))
    (hb : ∀ R : ℝ, 0 < R → ∃ B : X → ℝ, Integrable B μ ∧
      ∀ᵐ x ∂μ, ∀ z : ℂ, ‖z‖ ≤ R → ‖G z x‖ ≤ B x) :
    Differentiable ℂ (fun z => ∫ x, G z x ∂μ) := by
  intro z
  let D (w : ℂ) (x : X) := deriv (fun u => G u x) w
  obtain ⟨B,hB,H⟩ := hb (‖z‖+2) (by positivity)
  have hi : Integrable (G z) μ := hB.mono' (hm z)
    (H.mono (fun x hx => hx z (by linarith)))
  have hD : AEStronglyMeasurable (D z) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z)
      (f := fun w x => slope (fun u => G u x) z w) ?_ ?_
    · intro w
      simp only [slope_def_field, div_eq_mul_inv]
      exact (hm w |>.sub (hm z)).mul_const _
    · exact Eventually.of_forall fun x => (hd x z).hasDerivAt.tendsto_slope
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := D)
    (Metric.ball_mem_nhds z zero_lt_one) (Eventually.of_forall hm)
    hi hD ?_ hB (Eventually.of_forall fun x w _ => (hd x w).hasDerivAt)).2.differentiableAt
  filter_upwards [H] with x hx w hw
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (C := B x)
    zero_lt_one (hd x).diffContOnCl
  rw [div_one] at h
  apply h
  intro u hu
  apply hx
  rw [Metric.mem_sphere] at hu
  rw [Metric.mem_ball] at hw
  rw [dist_eq_norm_sub] at hu hw
  linarith [norm_le_norm_sub_add u w, norm_le_norm_sub_add w z]

section

lemma identity_on_real {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ r : ℝ, f r = g r) : f = g := by
  have hf' : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hg' : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using hr
  exact hf'.eq_of_frequently_eq hg' (ht.frequently (Eventually.of_forall h).frequently)

variable {n : ℕ}

/-- Fourier uniqueness for L¹ data. Test against inverse transforms
of compactly supported smooth functions. -/
lemma fourier_zero {f : Space n → ℂ} (hf : Integrable f)
    (h : ∀ᵐ y ∂volume, 𝓕 f y = 0) : f =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let ψ := hc'.toSchwartzMap hg'
  let u := 𝓕⁻ ψ
  have hu : 𝓕 (⇑u) = (⇑ψ : Space n → ℂ) := by
    change ⇑(𝓕 (𝓕⁻ ψ) : SchwartzMap (Space n) ℂ) = _
    simp
  have he : (∫ y, 𝓕 f y • u y) = ∫ x, f x • 𝓕 (⇑u) x := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space n))
      Real.continuous_fourierChar continuous_inner hf u.integrable)
  calc
    _ = ∫ x, f x • 𝓕 (⇑u) x := by
      rw [hu]
      apply integral_congr_ae
      filter_upwards with x
      simp [ψ, Complex.real_smul, mul_comm]
    _ = ∫ y, 𝓕 f y • u y := he.symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [h] with x hx
      simp [hx]

end

/-! ## Growth of the entire extensions -/

lemma third_pow {x : ℝ} (hx : 0 ≤ x) :
    (x^(1/3:ℝ))^3 = x ∧ (x^(1/3:ℝ))^4 = x^(4/3:ℝ) := by
  rw [← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hx]
  norm_num

def dual (b : ℝ) := 27 / (256*b^3)

lemma dual_pos {b : ℝ} (hb : 0 < b) : 0 < dual b := by unfold dual; positivity

lemma young {b x r : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    r*x ≤ b*x^(4/3:ℝ) + dual b * r^4 := by
  let y := x^(1/3:ℝ)
  let u := 3*r/(4*b)
  have hu : 0 ≤ u := by unfold u; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hi : 4*b*u/3 = r := by unfold u; field_simp
  have he : b/3*u^4 = dual b*r^4 := by unfold dual u; field_simp; ring
  have hh : 0 ≤ b/3 * (y-u)^2 * (3*y^2 + 2*u*y + u^2) := by positivity
  rw [← (third_pow hx).2, ← he]
  change r*x ≤ b*y^4 + b/3*u^4
  have hx' : y^3 = x := (third_pow hx).1
  rw [← hx', ← hi]
  linarith only [hh]

lemma below_critical {a t : ℝ} (ha : 0 < a)
    (h : 27 < 1024 * kappa^2 * t * a^3) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ dual b < 4 * kappa^2 * t := by
  have hc : Continuous (fun u : ℝ => 1024 * kappa^2 * t * u^3) := by fun_prop
  have he : ∀ᶠ b in 𝓝[<] a, 27 < 1024 * kappa^2 * t * b^3 :=
    (hc.continuousWithinAt (s := Iio a)).tendsto.eventually (lt_mem_nhds h)
  obtain ⟨b,hb,hb',hb''⟩ := (he.and ((eventually_gt_nhds ha).filter_mono
    (nhdsWithin_le_nhds (s := Iio a)) |>.and self_mem_nhdsWithin)).exists
  refine ⟨b,hb',hb'',?_⟩
  rw [dual,div_lt_iff₀ (by positivity)]
  linarith

section

variable {n : ℕ}

def radial (v : Space n) := (2 * π * ‖v‖)^4

def phase (v : Space n) (z : ℂ) (x : Space n) :=
  Complex.exp (-Complex.I * z * ((2*π*⟪x,v⟫:ℝ) : ℂ))

def line (f : Space n → ℂ) (v : Space n) (z : ℂ) := ∫ x, phase v z x * f x

lemma line_real (f : Space n → ℂ) (v : Space n) (r : ℝ) :
    line f v r = 𝓕 f (r • v) := by
  rw [line, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [phase, smul_eq_mul, real_inner_smul_right]
  push_cast
  congr 2
  ring

lemma phase_le (v x : Space n) (z : ℂ) :
    ‖phase v z x‖ ≤ exp ((2*π*‖v‖*|z.im|) * ‖x‖) := by
  rw [phase, Complex.norm_exp, exp_le_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  have h : z.im * ⟪x,v⟫ ≤ |z.im| * (‖x‖ * ‖v‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (abs_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

lemma phase_decay {a b C : ℝ} (hb : 0 < b) (hc : 0 < C)
    (v x : Space n) (z : ℂ) (y : ℂ) (hy : ‖y‖ ≤ C * exp (-a * ‖x‖ ^ (4/3:ℝ))) :
    ‖phase v z x * y‖ ≤ exp (dual b * radial v * z.im^4) *
      (C * exp (-(a-b) * ‖x‖ ^ (4/3:ℝ))) := by
  rw [norm_mul]
  apply (mul_le_mul (phase_le v x z) hy (norm_nonneg _) (exp_pos _).le).trans
  rw [mul_left_comm, mul_left_comm (exp (dual b * radial v * z.im^4)),
    ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [exp_le_exp]
  have h := young hb (norm_nonneg x) (show 0 ≤ 2*π*‖v‖*|z.im| by positivity)
  rw [mul_pow, show |z.im|^4 = z.im^4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at h
  unfold radial
  linarith

end

section

variable {n : ℕ} [NeZero n] {f g : Space n → ℂ} {a b t : ℝ}

lemma Decay.bound (hf : Decay a f) (hb : 0 < b) (hba : b < a) (v : Space n) :
    Differentiable ℂ (line f v) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, ‖line f v z‖ ≤ K * exp (dual b * radial v * z.im^4) := by
  obtain ⟨hm,C,hc,H⟩ := hf
  let M (x : Space n) := C * exp (-(a-b) * ‖x‖ ^ (4/3:ℝ))
  have hi : Integrable M := (integrable_exp_power (sub_pos.mpr hba)
    (show (0:ℝ) < 4 / 3 by norm_num)).const_mul C
  have hx (z : ℂ) : AEStronglyMeasurable (fun x => phase v z x * f x) volume := by
    have he : Continuous (phase v z) := by unfold phase; fun_prop
    exact he.aestronglyMeasurable.mul hm
  constructor
  · refine entire_integral (G := fun z x => phase v z x * f x) hx ?_ ?_
    · intro x
      unfold phase
      fun_prop
    intro R hR
    refine ⟨_,hi.const_mul (exp (dual b * radial v * R^4)),?_⟩
    filter_upwards [H] with x hx' z hz
    apply (phase_decay hb hc v x z _ hx').trans
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ M x by unfold M; positivity)
    rw [exp_le_exp, ← show |z.im|^4 = z.im^4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz) _)
      (mul_nonneg (dual_pos hb).le (by unfold radial; positivity))
  · refine ⟨|∫ x, M x|+1,by positivity,fun z => ?_⟩
    have h := norm_integral_le_of_norm_le (hi.const_mul (exp (dual b * radial v * z.im^4)))
      (H.mono fun x hx' => phase_decay hb hc v x z _ hx')
    rw [integral_const_mul, mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (by linarith)) (exp_pos _).le)

omit [NeZero n] in
lemma line_evolve (he : Evolves t f g) (v : Space n)
    (hf : Differentiable ℂ (line f v)) (hg : Differentiable ℂ (line g v)) (z : ℂ) :
    line g v z = Complex.exp (-Complex.I * (t:ℂ) * (radial v:ℂ) * z^4) * line f v z := by
  let G := fun z : ℂ => Complex.exp (-Complex.I * (t:ℂ) * (radial v:ℂ) * z^4) * line f v z
  have h : line g v = G := by
    refine identity_on_real hg (by unfold G; fun_prop) (fun r => ?_)
    unfold G
    rw [line_real, line_real, he, norm_smul, Real.norm_eq_abs]
    unfold radial
    rw [← Complex.ofReal_pow, mul_pow (2*π) (|r| * ‖v‖), mul_pow |r|, ← abs_pow,
      abs_of_nonneg (show 0 ≤ r^4 by positivity)]
    push_cast
    congr 2
    ring
  exact congrFun h z

end

/-! ## The critical angle and the tilted strip -/

lemma sin_eighth : 8 * kappa^2 * sin (π/8)^4 = 1 := by
  have hs : sin (π/8)^2 = (2-√2)/4 := by
    rw [sin_sq_eq_half_sub, show 2*(π/8) = π/4 by ring, cos_pi_div_four]
    ring
  have hr := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, hs]
  unfold kappa
  linarith only [congrArg (fun x : ℝ => x * ((√2)^2 - 2*√2 - 1)) hr, hr,
    congrArg (fun x : ℝ => x * √2) hr]

def indicator (k q A y : ℝ) := k*cos (4*y) - q*sin (4*y) + A * sin y ^ 4

lemma choose_angle {q A : ℝ} (h : A < 8*kappa^2*q) (k : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < π/8 ∧ indicator k q A θ < 0 := by
  have he : indicator k q A (π/8) < 0 := by
    rw [indicator, show 4*(π/8) = π/2 by ring, cos_pi_div_two, sin_pi_div_two]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8*kappa^2 by positivity)
    linarith only [h, congrArg (fun y : ℝ => y*A) sin_eighth]
  have hc : Continuous (indicator k q A) := by unfold indicator; fun_prop
  have ht : ∀ᶠ y in 𝓝[<] (π/8), indicator k q A y < 0 :=
    (hc.continuousWithinAt (s := Iio (π/8))).tendsto.eventually (gt_mem_nhds he)
  exact (ht.and ((eventually_gt_nhds (show 0 < π/8 by positivity)).filter_mono
    (nhdsWithin_le_nhds (s := Iio (π/8))) |>.and self_mem_nhdsWithin)).exists.imp
    (fun _ h => ⟨h.2.1,h.2.2,h.1⟩)

lemma indicator_le {k A : ℝ} (hk : 0 ≤ k) (hA : 0 ≤ A) (q y : ℝ) :
    indicator k q A y ≤ k + |q| + A := by
  have hs : sin y ^ 4 ≤ 1 := by
    rw [← show |sin y|^4 = sin y^4 by rw [← abs_pow,abs_of_nonneg (by positivity)]]
    exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
  have hh : -(q * sin (4*y)) ≤ |q| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  unfold indicator
  linarith [mul_le_mul_of_nonneg_left hs hA, mul_le_mul_of_nonneg_left (cos_le_one (4*y)) hk]

def tilt (k q : ℝ) (F : ℂ → ℂ) (w : ℂ) :=
  Complex.exp (((k:ℂ) + Complex.I * q) * Complex.exp w ^ 4) * F (Complex.exp w)

lemma tilt_bound {F : ℂ → ℂ} {A C : ℝ} (h : ∀ z : ℂ, ‖F z‖ ≤ C * exp (A * z.im^4))
    (k q : ℝ) (w : ℂ) :
    ‖tilt k q F w‖ ≤ C * exp (exp (4*w.re) * indicator k q A w.im) := by
  rw [tilt, norm_mul, Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_left (h _) (exp_pos _).le).trans_eq
  rw [mul_left_comm, ← exp_add]
  congr 2
  rw [← Complex.exp_nat_mul]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Complex.exp_im,Complex.exp_re,
    Complex.natCast_re,Complex.natCast_im]
  norm_num
  unfold indicator
  rw [mul_pow, ← Real.exp_nat_mul]
  norm_num
  ring

lemma tilt_switch {q : ℝ} {F G : ℂ → ℂ}
    (he : ∀ z : ℂ, G z = Complex.exp (-Complex.I * ((2*q:ℝ) : ℂ) * z^4) * F z)
    (k : ℝ) : tilt k (-q) F = tilt k q G := by
  funext w
  rw [tilt,tilt,he,← mul_assoc,← Complex.exp_add]
  push_cast
  congr 2
  ring

lemma tilted_growth {A C k q : ℝ} {F : ℂ → ℂ} (hc : 0 < C)
    (ha : 0 ≤ A) (hk : 0 ≤ k) (h : ∀ z : ℂ, ‖F z‖ ≤ C * exp (A * z.im^4)) (w : ℂ) :
    ‖tilt k q F w‖ ≤ C * ‖exp ((k+|q|+A) * exp (4*|w.re|))‖ := by
  apply (tilt_bound h _ _ w).trans
  rw [Real.norm_eq_abs, Real.abs_exp]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [exp_le_exp, mul_comm (k+|q|+A)]
  exact (mul_le_mul_of_nonneg_left (indicator_le hk ha q w.im) (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))) (by positivity))

/-- Shrink the sector slightly for each tilt. The edge bounds retain
the same constant even as the tilt goes to infinity. -/
lemma strip_bound {F G : ℂ → ℂ} {A C q : ℝ} (hA : 0 ≤ A)
    (hc : 0 < C) (h : A < 8*kappa^2*q)
    (hd : Differentiable ℂ F) (hf : ∀ z : ℂ, ‖F z‖ ≤ C * exp (A * z.im^4))
    (hg : ∀ z : ℂ, ‖G z‖ ≤ C * exp (A * z.im^4))
    (he : ∀ z : ℂ, G z = Complex.exp (-Complex.I * ((2*q:ℝ) : ℂ) * z^4) * F z)
    (k : ℝ) (hk : 0 ≤ k) : exp k * ‖F 1‖ ≤ C := by
  obtain ⟨θ,hθ,hθ',hneg⟩ := choose_angle h k
  have hangle : 4 < π / (θ - -θ) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have htl : Differentiable ℂ (tilt k (-q) F) := by unfold tilt; fun_prop
  have hr (w : ℂ) : C * exp (exp (4*w.re) * indicator k q A θ) ≤ C :=
    mul_le_of_le_one_right hc.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hneg.le))
  have hP : ‖tilt k (-q) F 0‖ ≤ C := by
    refine PhragmenLindelof.horizontal_strip (a := -θ) (b := θ) htl.diffContOnCl
      ⟨4,hangle,k + |-q| + A,?_⟩ ?_ ?_ (by simp; linarith) (by simpa using hθ.le)
    · exact Asymptotics.isBigO_iff.mpr ⟨C,Eventually.of_forall
        (fun w => tilted_growth hc hA hk hf w)⟩
    · intro w hw
      apply (tilt_bound hf k (-q) w).trans
      rw [hw, show indicator k (-q) A (-θ) = indicator k q A θ by
        simp [indicator, mul_neg, sin_neg, cos_neg]; left; ring]
      exact hr w
    · intro w hw
      rw [tilt_switch he]
      apply (tilt_bound hg k q w).trans
      rw [hw]
      exact hr w
  simpa [tilt, norm_mul, Complex.norm_exp] using hP

lemma strip_unique {F G : ℂ → ℂ} {A C q : ℝ} (hA : 0 ≤ A)
    (hc : 0 < C) (h : A < 8*kappa^2*q)
    (hd : Differentiable ℂ F) (hf : ∀ z : ℂ, ‖F z‖ ≤ C * exp (A * z.im^4))
    (hg : ∀ z : ℂ, ‖G z‖ ≤ C * exp (A * z.im^4))
    (he : ∀ z : ℂ, G z = Complex.exp (-Complex.I * ((2*q:ℝ) : ℂ) * z^4) * F z) :
    F 1 = 0 := by
  by_contra hn
  have htop := tendsto_exp_atTop.atTop_mul_const (norm_pos_iff.mpr hn)
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (htop.eventually (eventually_gt_atTop C))).exists
  exact (strip_bound hA hc h hd hf hg he k hk).not_gt hk'

/-! ## Uniqueness above the threshold -/

section

variable {n : ℕ} [NeZero n] {a t : ℝ} {f g : Space n → ℂ}

lemma unique_line (ha : 0 < a) (h : 27 < 1024 * kappa^2 * t * a^3)
    (hf : Decay a f) (hg : Decay a g) (he : Evolves t f g) {v : Space n} (hv : v ≠ 0) :
    𝓕 f v = 0 := by
  obtain ⟨b,hb,hba,hq⟩ := below_critical ha h
  obtain ⟨hdf,C,hc,H⟩ := hf.bound hb hba v
  obtain ⟨hdg,D,hd,G⟩ := hg.bound hb hba v
  have hQ : 0 < radial v := by unfold radial; positivity
  have hi : dual b * radial v < 8*kappa^2*(t*radial v/2) := by
    linarith only [mul_lt_mul_of_pos_right hq hQ]
  have h1 : line f v 1 = 0 := by
    refine strip_unique (G := line g v) (mul_nonneg (dual_pos hb).le hQ.le)
      (add_pos hc hd) hi hdf (fun z => (H z).trans ?_) (fun z => (G z).trans ?_) ?_
    · exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    · exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    · intro z
      rw [line_evolve he v hdf hdg]
      push_cast
      congr 2
      ring
  simpa only [Complex.ofReal_one, one_smul] using
    ((line_real f v 1).symm.trans (by simpa using h1))

lemma uniqueness (ha : 0 < a) (h : 27 < 1024 * kappa^2 * t * a^3)
    (hf : Decay a f) (hg : Decay a g) (he : Evolves t f g) :
    f =ᵐ[volume] 0 ∧ g =ᵐ[volume] 0 := by
  have hs : ∀ᵐ v : Space n ∂volume, v ≠ 0 := by
    simp [ae_iff]
  have hz : ∀ᵐ v ∂volume, 𝓕 f v = 0 := hs.mono (fun _ hv => unique_line ha h hf hg he hv)
  refine ⟨fourier_zero (hf.integrable ha) hz, fourier_zero (hg.integrable ha) ?_⟩
  filter_upwards [hz] with v hv
  rw [he v, hv, mul_zero]

end

/-! ## Exact quartic completion -/

section

/-- Quartic completion after translating the real variable by the saddle. -/
def polynomial (A D : ℝ) := -kappa*A^2 + 4*kappa*D^2 + 4*A*D

lemma quartic_identity (R d Y : ℝ) :
    polynomial (R+2*kappa*d+2*kappa*Y) (d+kappa*Y) =
    8*kappa^2*Y^2 - (kappa*R^2 + 8*kappa*R*d +
      4*(kappa+1)*R*Y + 8*(kappa+1)*d^2) := by
  unfold polynomial
  ring_nf
  have h₃ : kappa^3 = 5*kappa + 2 := by
    linarith only [kappa_sq, congrArg (fun x : ℝ => x*kappa) kappa_sq]
  rw [h₃,kappa_sq]
  ring

lemma quartic_gap (R d Y : ℝ) (h : d^2 ≤ R*Y) :
    kappa/32 * R^2 ≤ kappa*R^2 + 8*kappa*R*d +
      4*(kappa+1)*R*Y + 8*(kappa+1)*d^2 := by
  have hk := kappa_pos
  have hp : 0 ≤ 12-140*kappa/31 := by linarith [kappa_lt]
  have h₁ : 0 ≤ 31*kappa/32 * (R + 128/31*d)^2 := by positivity
  have h₂ := mul_nonneg hp (sq_nonneg d)
  have h₃ := mul_le_mul_of_nonneg_left h (show 0 ≤ kappa+1 by positivity)
  linarith only [h₁,h₂,h₃]

lemma quartic_bound (R d Y : ℝ) (h : d^2 ≤ R*Y) :
    polynomial (R+2*kappa*d+2*kappa*Y) (d+kappa*Y) ≤
      8*kappa^2*Y^2 - kappa/32 * R^2 := by
  rw [quartic_identity]
  exact sub_le_sub_left (quartic_gap R d Y h) _

end

section

variable {n : ℕ}

lemma saddle (w v : Space n) :
    polynomial (‖w‖^2 - ‖v‖^2) (-⟪w,v⟫) ≤
      8*kappa^2 * ‖v‖^4 - kappa/32 * ‖w + kappa • v‖^4 := by
  let u := w + kappa • v
  have hd : -⟪u,v⟫ + kappa*‖v‖^2 = -⟪w,v⟫ := by
    rw [show u = w + kappa • v by rfl, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  have hR : ‖u‖^2 + 2*kappa*(-⟪u,v⟫) + 2*kappa*‖v‖^2 = ‖w‖^2 - ‖v‖^2 := by
    have he := norm_sub_sq_real u (kappa • v)
    rw [show u - kappa • v = w by simp [u], real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos kappa_pos, mul_pow, kappa_sq] at he
    linarith
  have hh : (-⟪u,v⟫)^2 ≤ ‖u‖^2 * ‖v‖^2 := by
    rw [neg_sq, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) _
  have hb := quartic_bound _ _ _ hh
  rw [hR,hd,← pow_mul,← pow_mul] at hb
  exact hb

def coeff (t s : ℝ) : ℂ := (t:ℂ)/2 * (-(kappa:ℂ) + (s:ℂ)*Complex.I)

lemma coeff_real (t s : ℝ) (z : ℂ) (hs : s^2 = 1) :
    (coeff t s * z^2).re = t/2 * polynomial z.re (-(s*z.im/2)) := by
  unfold coeff polynomial
  simp [sq,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  linarith only [congrArg (fun r : ℝ => r * kappa * t * z.im^2) hs]

lemma saddle_scaled {t s : ℝ} (ht : 0 < t) (hs : s^2 = 1)
    (w v : Space n) (z : ℂ) (hr : z.re = ‖w‖^2-‖v‖^2) (hi : z.im = 2*⟪w,v⟫) :
    (coeff t s * z^2).re ≤ 4*kappa^2*t*‖v‖^4 - (t*kappa/64)*‖w + kappa • s • v‖^4 := by
  have hs' : |s| = 1 := by
    nlinarith [sq_abs s, abs_nonneg s]
  have h := saddle w (s • v)
  rw [norm_smul, Real.norm_eq_abs, hs', one_mul,real_inner_smul_right] at h
  rw [coeff_real t s z hs, hr,hi, show s*(2*⟪w,v⟫)/2 = s*⟪w,v⟫ by ring]
  linarith only [mul_le_mul_of_nonneg_left h ht.le]

end

/-! ## Bounds for complex translations -/

section

variable {n : ℕ}

/-- The complex quadratic form at w + z v, and the inverse Fourier integrand. -/
def quad (w v : Space n) (z : ℂ) :=
  ((‖w‖^2:ℝ):ℂ) + 2 * z * (⟪w,v⟫:ℂ) + z^2 * ((‖v‖^2:ℝ):ℂ)

def tube (t s : ℝ) (x w v : Space n) (z : ℂ) :=
  Complex.exp (coeff t s * quad w v z ^ 2 +
    Complex.I * ((⟪w,x⟫:ℂ) + z * (⟪v,x⟫:ℂ)))

lemma quad_re (w v : Space n) (z : ℂ) :
    (quad w v z).re = ‖w + z.re • v‖^2 - ‖z.im • v‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,sq_abs]
  simp [quad,sq,Complex.mul_re,Complex.mul_im]
  ring

lemma quad_im (w v : Space n) (z : ℂ) :
    (quad w v z).im = 2 * ⟪w + z.re • v, z.im • v⟫ := by
  rw [real_inner_smul_right,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  simp [quad,sq,Complex.mul_re,Complex.mul_im]
  ring

lemma tube_bound {t s : ℝ} (ht : 0 < t) (hs : s^2 = 1)
    (x w v : Space n) (z : ℂ) :
    ‖tube t s x w v z‖ ≤ exp (4*kappa^2*t*‖z.im • v‖^4 - z.im * ⟪v,x⟫) *
      exp (-(t*kappa/64)*‖w + (z.re • v + kappa • s • z.im • v)‖^4) := by
  have h := saddle_scaled ht hs _ _ _ (quad_re w v z) (quad_im w v z)
  rw [tube, Complex.norm_exp, ← exp_add, exp_le_exp, Complex.add_re,
    Complex.mul_re Complex.I, Complex.I_re, Complex.I_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, ← add_assoc w]
  linarith

lemma tube_real (t s : ℝ) (x w v : Space n) (r : ℝ) :
    tube t s x w v r =
      Complex.exp (coeff t s * ((‖w + r • v‖:ℝ):ℂ)^4 +
        Complex.I * (⟪w + r • v,x⟫:ℂ)) := by
  have he : quad w v r = ((‖w + r • v‖:ℝ):ℂ)^2 := by
    apply Complex.ext
    · simpa [← Complex.ofReal_pow] using quad_re w v r
    · simpa [← Complex.ofReal_pow] using quad_im w v r
  rw [tube,he,← pow_mul, inner_add_left,real_inner_smul_left]
  push_cast
  rfl

end

section

variable {n : ℕ}

def kernel (b : ℝ) (w : Space n) := exp (-b * ‖w‖^4)

lemma kernel_pos (b : ℝ) (w : Space n) : 0 < kernel b w := exp_pos _

lemma shift_bound {R b : ℝ} (hb : 0 < b) {w h : Space n} (hh : ‖h‖ ≤ R) :
    kernel b (w+h) ≤ exp (b*R^4) * kernel (b/16) w := by
  have hr : 0 ≤ R := (norm_nonneg _).trans hh
  have hle : ‖w‖ ≤ ‖w+h‖+R := by
    have h' := norm_sub_le (w+h) h
    rw [add_sub_cancel_right] at h'
    linarith
  have hp : ‖w‖^4 ≤ 16*(‖w+h‖^4 + R^4) := by
    rcases le_total ‖w+h‖ R with hk | hk
    · have he := pow_le_pow_left₀ (norm_nonneg w) (show ‖w‖ ≤ 2*R by linarith) 4
      linarith [show 0 ≤ ‖w+h‖^4 by positivity]
    · have he := pow_le_pow_left₀ (norm_nonneg w) (show ‖w‖ ≤ 2*‖w+h‖ by linarith) 4
      linarith [show 0 ≤ R^4 by positivity]
  rw [kernel,kernel, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hp hb.le]

lemma tube_local {t s R : ℝ} (ht : 0 < t) (hs : s^2 = 1) (_hR : 0 < R)
    (x v : Space n) :
    ∃ C : ℝ, ∀ w : Space n, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖tube t s x w v z‖ ≤ C * kernel (t*kappa/64/16) w := by
  let b := t*kappa/64
  let L := R*‖v‖ + kappa * (R*‖v‖)
  let P := 4*kappa^2*t*(R*‖v‖)^4 + R*|⟪v,x⟫|
  have hk := kappa_pos
  have hb : 0 < b := by unfold b; positivity
  refine ⟨exp P * exp (b*L^4), fun w z hz => ?_⟩
  have hi := (Complex.abs_im_le_norm z).trans hz
  have hv : ‖z.im • v‖ ≤ R*‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  have hu : ‖z.re • v‖ ≤ R*‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hz) (norm_nonneg _)
  have hs' : |s| = 1 := by nlinarith [sq_abs s,abs_nonneg s]
  have hw : ‖z.re • v + kappa • s • z.im • v‖ ≤ L := by
    apply (norm_add_le _ _).trans
    rw [norm_smul kappa, norm_smul s, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hk, hs',one_mul]
    exact add_le_add hu (mul_le_mul_of_nonneg_left hv hk.le)
  have hP : 4*kappa^2*t*‖z.im • v‖^4 - z.im * ⟪v,x⟫ ≤ P := by
    apply add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv _) (by positivity))
    exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hi (abs_nonneg _))
  rw [mul_assoc]
  exact (tube_bound ht hs x w v z).trans (mul_le_mul (exp_le_exp.mpr hP)
    (shift_bound hb hw) (exp_pos _).le (exp_pos _).le)

end

/-! ## Contour shift by the identity theorem -/

section

variable {n : ℕ}

def freq (y : Space n) := (2*π) • y

lemma freq_add (y h : Space n) : freq (y + (2*π)⁻¹ • h) = freq y + h := by
  unfold freq
  rw [smul_add,smul_inv_smul₀ (by positivity)]

lemma freq_norm (y : Space n) : ‖freq y‖ = 2*π*‖y‖ := by
  rw [freq,norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma kernel_freq [NeZero n] {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : Space n => kernel b (freq y)) := by
  have h := int_four (n := n) (show 0 < b*(2*π)^4 by positivity)
  apply h.congr
  filter_upwards with y
  rw [kernel, freq_norm, mul_pow, neg_mul, neg_mul]
  ring_nf

lemma translate_int [NeZero n] {b : ℝ} (hb : 0 < b) (h : Space n) :
    Integrable (fun y : Space n => kernel b (freq y + h)) ∧
    (∫ y : Space n, kernel b (freq y + h)) = ∫ y : Space n, kernel b (freq y) := by
  have he : (fun y : Space n => kernel b (freq y + h)) =
      (fun y => kernel b (freq (y + (2*π)⁻¹ • h))) := by simp only [freq_add]
  rw [he]
  exact ⟨(kernel_freq hb).comp_add_right _, integral_add_right_eq_self
    (fun y => kernel b (freq y)) _⟩

def spectrum (t s : ℝ) (y : Space n) :=
  Complex.exp (coeff t s * ((‖freq y‖:ℝ):ℂ)^4)

lemma spectrum_cont (t s : ℝ) : Continuous (spectrum (n := n) t s) := by
  unfold spectrum freq
  fun_prop

lemma spectrum_int [NeZero n] {t : ℝ} (ht : 0 < t) (s : ℝ) :
    Integrable (spectrum (n := n) t s) := by
  have hk := kappa_pos
  refine (kernel_freq (show 0 < t*kappa/2 by positivity)).mono'
    (spectrum_cont t s).aestronglyMeasurable ?_
  filter_upwards with y
  rw [spectrum,kernel,Complex.norm_exp,← Complex.ofReal_pow]
  apply le_of_eq
  congr 1
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  simp only [coeff, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im]
  ring

end

section

variable {n : ℕ} {t s : ℝ}

def profile (t s : ℝ) : Space n → ℂ := 𝓕⁻ (spectrum t s)
def displaced (t s : ℝ) (x v : Space n) (z : ℂ) :=
  ∫ y, tube t s x (freq y) v z

lemma real_displacement (x v : Space n) (r : ℝ) :
    displaced t s x v r = profile t s x := by
  let G (y : Space n) :=
    Complex.exp (↑(2*π*⟪y,x⟫) * Complex.I) • spectrum t s y
  unfold displaced profile
  rw [Real.fourierInv_eq']
  change _ = ∫ y, G y
  rw [← integral_add_right_eq_self G ((2*π)⁻¹ • (r • v))]
  apply integral_congr_ae
  filter_upwards with y
  rw [tube_real]
  unfold G spectrum
  rw [freq_add,smul_eq_mul, ← Complex.exp_add]
  have hh (u : Space n) : 2*π*⟪u,x⟫ = ⟪freq u,x⟫ := (real_inner_smul_left _ _ _).symm
  rw [hh,freq_add]
  congr 1
  ring

lemma contour [NeZero n] (ht : 0 < t) (hs : s^2 = 1) (x v : Space n) :
    displaced t s x v Complex.I = profile t s x := by
  have hd : Differentiable ℂ (displaced t s x v) := by
    refine entire_integral (G := fun z y => tube t s x (freq y) v z) ?_ ?_ ?_
    · intro z
      have h : Continuous (fun y => tube t s x (freq y) v z) := by
        unfold tube quad freq
        fun_prop
      exact h.aestronglyMeasurable
    · intro y
      unfold tube quad
      fun_prop
    intro R hR
    obtain ⟨C,H⟩ := tube_local ht hs hR x v
    have hk := kappa_pos
    exact ⟨_,(kernel_freq (show 0 < t*kappa/64/16 by positivity)).const_mul C,
      Eventually.of_forall (fun y => H (freq y))⟩
  have he : displaced t s x v = fun _ => profile t s x :=
    identity_on_real hd (differentiable_const _) (real_displacement x v)
  exact congrFun he _

lemma profile_cont [NeZero n] (ht : 0 < t) (s : ℝ) :
    Continuous (profile (n := n) t s) := by
  have h : Continuous (𝓕 (spectrum (n := n) t s)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (spectrum_int ht s)
  simp only [profile,show (𝓕⁻ (spectrum (n := n) t s)) =
    (fun x => 𝓕 (spectrum t s) (-x)) from funext (Real.fourierInv_eq_fourier_neg _)]
  exact h.comp continuous_neg

end

/-! ## Optimization of the shift and sharpness -/

section

variable {n : ℕ} [NeZero n] {t s : ℝ}

lemma profile_bound (ht : 0 < t) (hs : s^2 = 1) (x v : Space n) :
    ‖profile t s x‖ ≤ (∫ y : Space n, kernel (t*kappa/64) (freq y)) *
      exp (4*kappa^2*t*‖v‖^4 - ⟪v,x⟫) := by
  have hk := kappa_pos
  obtain ⟨hi,he⟩ := translate_int (show 0 < t*kappa/64 by positivity) (kappa • s • v)
  rw [← contour ht hs x v, displaced, ← he, mul_comm, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards with y
  simpa [kernel] using tube_bound ht hs x (freq y) v Complex.I

omit [NeZero n] in
lemma optimum {a : ℝ} (ha : 0 < a) (h : 1024 * kappa^2 * t * a^3 ≤ 27)
    (x : Space n) :
    ∃ v : Space n, 4*kappa^2*t*‖v‖^4 - ⟪v,x⟫ ≤ -a * ‖x‖ ^ (4/3:ℝ) := by
  let y := ‖x‖^(1/3:ℝ)
  have hy : 0 ≤ y := by unfold y; positivity
  rcases eq_or_ne x 0 with hx | hx
  · refine ⟨0,?_⟩
    simp [hx, Real.zero_rpow (show (4/3:ℝ) ≠ 0 by norm_num)]
  have hp := norm_pos_iff.mpr hx
  let v := (4*a/3*y/‖x‖) • x
  have hv : ‖v‖ = 4*a/3*y := by
    rw [show v = _ by rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  have hi : ⟪v,x⟫ = 4*a/3*y*‖x‖ := by
    unfold v
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨v,?_⟩
  rw [hv,hi,← (third_pow hp.le).2]
  change 4*kappa^2*t*(4*a/3*y)^4 - 4*a/3*y*‖x‖ ≤ -a*y^4
  have hr : y^3 = ‖x‖ := (third_pow hp.le).1
  rw [← hr]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a*y^4 by positivity)]

end

section

variable {n : ℕ} [NeZero n] {t a s : ℝ}

lemma profile_decay (ht : 0 < t) (hs : s^2 = 1) (ha : 0 < a)
    (h : 1024 * kappa^2 * t * a^3 ≤ 27) : Decay a (profile (n := n) t s) := by
  let C := ∫ y : Space n, kernel (t*kappa/64) (freq y)
  refine ⟨(profile_cont ht s).aestronglyMeasurable, |C|+1, by positivity, ?_⟩
  filter_upwards with x
  obtain ⟨v,hv⟩ := optimum ha h x
  apply (profile_bound ht hs x v).trans
  exact mul_le_mul ((le_abs_self C).trans (by linarith)) (exp_le_exp.mpr hv)
    (exp_pos _).le (by positivity)

lemma invert_profile (ht : 0 < t) (ha : 0 < a) (hd : Decay a (profile (n := n) t s)) :
    𝓕 (profile (n := n) t s) = spectrum t s := by
  apply (spectrum_cont t s).fourier_fourierInv_eq (spectrum_int ht s)
  have h := (hd.integrable ha).comp_neg
  simpa only [profile,Real.fourierInv_eq_fourier_neg,neg_neg] using h

lemma nonzero_evolution (ht : 0 < t) (ha : 0 < a)
    (h : 1024 * kappa^2 * t * a^3 ≤ 27) :
    ∃ f g : Space n → ℂ, Decay a f ∧ Decay a g ∧ Evolves t f g ∧ ¬ f =ᵐ[volume] 0 := by
  have hf := profile_decay (n := n) ht (show (1:ℝ)^2 = 1 by norm_num) ha h
  have hg := profile_decay (n := n) ht (show (-1:ℝ)^2 = 1 by norm_num) ha h
  have hF := invert_profile ht ha hf
  have hG := invert_profile ht ha hg
  refine ⟨_,_,hf,hg,?_,?_⟩
  · intro ξ
    rw [hG, hF, spectrum, spectrum, freq_norm, ← Complex.exp_add]
    unfold coeff
    push_cast
    congr 1
    ring
  · intro hz
    have he := Real.fourier_congr_ae hz 0
    rw [hF, spectrum, Real.fourier_eq] at he
    simp at he

end

end

end OMA.S_mo_139007

open OMA.S_mo_139007

theorem OMA.solution : type_of% @OMA.S_mo_139007.main := by
  intro n hn t a ht ha
  let : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro h
    by_contra! he
    obtain ⟨f,g,hf,hg,hev,hnz⟩ := nonzero_evolution (n := n) ht ha he
    exact hnz (h f g hf hg hev).1
  · intro h f g hf hg he
    exact uniqueness ha h hf hg he
