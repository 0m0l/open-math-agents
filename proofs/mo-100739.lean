import OMAStatements.S_mo_100739
import Mathlib

/-! Proof of mo-100739 (triple arclength convolution on the unit circle).
Measure side: the triple convolution is the image of the torus measure; shifting t2 = t1 + a,
t3 = t1 + b and averaging over the rotation t1 reduces it to the law of
h(a,b) = |1 + e^{ia} + e^{ib}|^2 = 3 + 2cos b + 4cos(b/2)cos(a - b/2). Two arcsine changes of
variables (a, then c = cos b) and a sine substitution on the middle root interval of
(1-c^2)(c+ - c)(c - c-) give the density R0(|z|^2) with R0 = 4 J1 on [0,1), 4 J2 on (1,9) and
0 beyond 9, where J1, J2 are explicit theta-integrals (meas_eq0, via polar coordinates).
Analytic side: J1, J2 extend to holomorphic parameter integrals (holo_param: dominated
derivative + Cauchy estimate), composed with a complex square root; at 0 the singularity is
removable since the integral is even; real parts give a real-analytic rho on |z| /= 1 equal to
the density a.e. on the closed ball of radius 3. Support: the density is positive a.e. on the
ball of radius 3 and zero outside. Blow-up: J1(t^2) >= log(1/(1-t))/sqrt 2. -/



open MeasureTheory Set Real
open scoped ENNReal

namespace OMA.P_mo_100739
open OMA.S_mo_100739

/-- Shift invariance of a lower integral of a `2π`-periodic function over one period. -/
lemma lint_shift (g : ℝ → ℝ≥0∞) (hper : Function.Periodic g (2 * π)) (c : ℝ) :
    ∫⁻ t in Ioc 0 (2 * π), g (t + c) = ∫⁻ t in Ioc 0 (2 * π), g t := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have h1 : ∫⁻ t in Ioc 0 (2 * π), g (t + c) = ∫⁻ t in Ioc c (c + 2 * π), g t := by
    have hmp : MeasurePreserving (fun t : ℝ => t + c) volume volume :=
      measurePreserving_add_right volume c
    have hpre : (fun t : ℝ => t + c) ⁻¹' Ioc c (c + 2 * π) = Ioc 0 (2 * π) := by
      ext t
      simp only [mem_Ioc, mem_preimage]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight c) g
      (Ioc c (c + 2 * π))
    rw [hpre] at this
    exact this
  rw [h1]
  have h2 := AddCircle.lintegral_preimage (2 * π) c hper.lift
  have h3 := AddCircle.lintegral_preimage (2 * π) 0 hper.lift
  simp only [Function.Periodic.lift_coe, zero_add] at h2 h3
  rw [h2, h3]

/-- The arcsine law as a change of variables: integrating `G (A + β cos a)` over a period. -/
lemma arc (G : ℝ → ℝ≥0∞) (A β : ℝ) (hβ : β ≠ 0) :
    ∫⁻ a in Ioc 0 (2 * π), G (A + β * cos a) =
      2 * ∫⁻ y, G y * ENNReal.ofReal ((√(β ^ 2 - (y - A) ^ 2))⁻¹) := by
  set H : ℝ → ℝ≥0∞ := fun y => G y * ENNReal.ofReal ((√(β ^ 2 - (y - A) ^ 2))⁻¹) with hH
  -- step 1: split the period and reflect the second half
  have hsplit : ∫⁻ a in Ioc 0 (2 * π), G (A + β * cos a) =
      (∫⁻ a in Ioc 0 π, G (A + β * cos a)) + ∫⁻ a in Ioc π (2 * π), G (A + β * cos a) := by
    have hU := lintegral_union (μ := volume) (f := fun a => G (A + β * cos a))
      (measurableSet_Ioc (a := π) (b := 2 * π)) (Set.Ioc_disjoint_Ioc_of_le (a := (0:ℝ)) le_rfl)
    rw [Ioc_union_Ioc_eq_Ioc (by positivity) (by linarith [pi_pos])] at hU
    exact hU
  have hrefl : ∫⁻ a in Ioc π (2 * π), G (A + β * cos a) = ∫⁻ a in Ico 0 π, G (A + β * cos a) := by
    have hmp : MeasurePreserving (fun t : ℝ => 2 * π - t) volume volume :=
      Measure.measurePreserving_sub_left volume (2 * π)
    have hemb : MeasurableEmbedding (fun t : ℝ => 2 * π - t) :=
      (MeasurableEquiv.subLeft (2 * π)).measurableEmbedding
    rw [← hmp.setLIntegral_comp_preimage_emb hemb]
    have hpre : (fun t : ℝ => 2 * π - t) ⁻¹' Ioc π (2 * π) = Ico 0 π := by
      ext t
      simp only [mem_preimage, mem_Ioc, mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre]
    refine setLIntegral_congr_fun measurableSet_Ico (fun t _ => ?_)
    simp only [cos_two_pi_sub]
  -- step 2: change of variables on (0, π)
  have hcov : ∫⁻ y in (fun a => A + β * cos a) '' Ioo 0 π, H y =
      ∫⁻ a in Ioo 0 π, ENNReal.ofReal (|β * -sin a|) * H (A + β * cos a) := by
    apply lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    · intro a _
      exact (((hasDerivAt_cos a).const_mul β).const_add A).hasDerivWithinAt
    · intro x hx y hy hxy
      have : cos x = cos y := by
        have := hxy; simp only at this
        exact mul_left_cancel₀ hβ (by linarith)
      exact strictAntiOn_cos.injOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ this
  have hpt : ∀ a ∈ Ioo 0 π,
      ENNReal.ofReal (|β * -sin a|) * H (A + β * cos a) = G (A + β * cos a) := by
    intro a ha
    have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi ha.1 ha.2
    have hb : 0 < |β| := abs_pos.mpr hβ
    have hsq : β ^ 2 - (A + β * cos a - A) ^ 2 = (|β| * sin a) ^ 2 := by
      have := sin_sq_add_cos_sq a
      rw [mul_pow, sq_abs]; nlinarith
    simp only [hH, hsq, sqrt_sq (by positivity : (0:ℝ) ≤ |β| * sin a)]
    rw [← mul_assoc, mul_comm (ENNReal.ofReal _) (G _), mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
    have : |β * -sin a| * (|β| * sin a)⁻¹ = 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hs]
      field_simp
    rw [this, ENNReal.ofReal_one, mul_one]
  have hsupp : Function.support H ⊆ (fun a => A + β * cos a) '' Ioo 0 π := by
    intro y hy
    by_contra hnot
    apply hy
    have hle : β ^ 2 - (y - A) ^ 2 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have habs : |(y - A) / β| < 1 := by
        rw [abs_div, div_lt_one (abs_pos.mpr hβ)]
        exact sq_lt_sq.mp (by linarith)
      have h1 := (abs_lt.mp habs).1
      have h2 := (abs_lt.mp habs).2
      apply hnot
      refine ⟨arccos ((y - A) / β), ⟨arccos_pos.mpr h2, arccos_lt_pi.mpr h1⟩, ?_⟩
      simp only
      rw [cos_arccos h1.le h2.le]
      field_simp
      ring
    simp only [hH, sqrt_eq_zero'.mpr hle, inv_zero, ENNReal.ofReal_zero, mul_zero]
  have key : ∫⁻ a in Ioc 0 (2 * π), G (A + β * cos a) = 2 * ∫⁻ a in Ioo 0 π, G (A + β * cos a) := by
    rw [hsplit, hrefl, two_mul]
    exact congrArg₂ (· + ·) (setLIntegral_congr Ioo_ae_eq_Ioc.symm)
      (setLIntegral_congr Ioo_ae_eq_Ico.symm)
  rw [key, ← setLIntegral_eq_of_support_subset hsupp, hcov]
  congr 1
  exact (setLIntegral_congr_fun measurableSet_Ioo hpt).symm

/-- Sine substitution onto a symmetric interval. -/
lemma subst_sin (g : ℝ → ℝ≥0∞) (m d : ℝ) (hd : 0 < d) :
    ∫⁻ c in Ioo (m - d) (m + d), g c =
      ∫⁻ θ in Ioo (-(π / 2)) (π / 2), ENNReal.ofReal (d * cos θ) * g (m + d * sin θ) := by
  have himg : (fun θ => m + d * sin θ) '' Ioo (-(π / 2)) (π / 2) = Ioo (m - d) (m + d) := by
    ext c
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      have hs1 : sin θ < 1 := by
        have := strictMonoOn_sin ⟨h1.le, h2.le⟩ ⟨by linarith [pi_pos], le_rfl⟩ h2
        rwa [sin_pi_div_two] at this
      have hs2 : -1 < sin θ := by
        have := strictMonoOn_sin ⟨le_rfl, by linarith [pi_pos]⟩ ⟨h1.le, h2.le⟩ h1
        rwa [sin_neg, sin_pi_div_two] at this
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      have hx1 : -1 < (c - m) / d := by rw [lt_div_iff₀ hd]; linarith
      have hx2 : (c - m) / d < 1 := by rw [div_lt_iff₀ hd]; linarith
      refine ⟨arcsin ((c - m) / d), ⟨neg_pi_div_two_lt_arcsin.mpr hx1,
        arcsin_lt_pi_div_two.mpr hx2⟩, ?_⟩
      rw [sin_arcsin hx1.le hx2.le]
      field_simp
      ring
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun θ => d * cos θ)]
  · refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
    rw [abs_of_nonneg (mul_nonneg hd.le (cos_pos_of_mem_Ioo hθ).le)]
  · intro θ _
    exact ((hasDerivAt_sin θ).const_mul d).const_add m |>.hasDerivWithinAt
  · intro x hx y hy hxy
    have : sin x = sin y := by
      simp only at hxy
      exact mul_left_cancel₀ hd.ne' (by linarith)
    exact strictMonoOn_sin.injOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ this

/-- The quadratic `Q_y(c) = β² - (y - A)²` with `c = cos b`. -/
def Qf (y c : ℝ) : ℝ := 8 + 8 * c - (y - 3 - 2 * c) ^ 2

/-- The `c`-integrand. -/
noncomputable def kc (y c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((√(Qf y c))⁻¹) * ENNReal.ofReal ((√(1 - c ^ 2))⁻¹)

noncomputable def P1 (t θ : ℝ) : ℝ := (t ^ 2 + 1 + 2 * t * sin θ) * (3 - t ^ 2 - 2 * t * sin θ)

noncomputable def P2 (t θ : ℝ) : ℝ := (t ^ 2 - 2 * t + 5 + (3 - t) * (1 + t) * sin θ) *
    (t ^ 2 + 6 * t - 3 - (3 - t) * (1 + t) * sin θ)

noncomputable def J1 (s : ℝ) : ℝ := ∫ θ in (-(π / 2))..(π / 2), 2 / √(P1 (√s) θ)

noncomputable def J2 (s : ℝ) : ℝ := ∫ θ in (-(π / 2))..(π / 2), 4 / √(P2 (√s) θ)

lemma P1_pos (t θ : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) : 0 < P1 t θ := by
  have hs1 := sin_le_one θ
  have hs2 := neg_one_le_sin θ
  unfold P1
  apply mul_pos <;> nlinarith

lemma P2_pos (t θ : ℝ) (h1 : 1 < t) : 0 < P2 t θ := by
  have hs1 := sin_le_one θ
  have hs2 := neg_one_le_sin θ
  unfold P2
  have e1 : t ^ 2 - 2 * t + 5 + (3 - t) * (1 + t) * sin θ =
      4 * (1 + sin θ) + (1 - sin θ) * (t - 1) ^ 2 := by ring
  have e2 : t ^ 2 + 6 * t - 3 - (3 - t) * (1 + t) * sin θ =
      (1 + sin θ) * ((t + 3) * (t - 1)) + 4 * t * (1 - sin θ) := by ring
  rw [e1, e2]
  have ht : 0 < (t - 1) ^ 2 := by positivity
  apply mul_pos
  · rcases eq_or_lt_of_le hs1 with h | h
    · rw [h]; norm_num
    · nlinarith
  · rcases eq_or_lt_of_le hs1 with h | h
    · rw [h]; nlinarith
    · nlinarith

lemma pt_aux (a Qv R W : ℝ) (ha : 0 < a) (hQ : 0 ≤ Qv) (hW : 0 < W) (h : Qv * R = a ^ 2 * W) :
    ENNReal.ofReal a * (ENNReal.ofReal ((√Qv)⁻¹) * ENNReal.ofReal ((√R)⁻¹)) =
      ENNReal.ofReal ((√W)⁻¹) := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (sqrt_nonneg _)), ← ENNReal.ofReal_mul ha.le]
  congr 1
  rw [← mul_inv, ← Real.sqrt_mul hQ, h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have : 0 < √W := Real.sqrt_pos.2 hW
  field_simp

lemma kc_int1 (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    ∫⁻ c, kc y c = ENNReal.ofReal (J1 y / 2) := by
  set t := √y with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hy0
  have hty : t ^ 2 = y := Real.sq_sqrt hy0.le
  have ht1 : t < 1 := by nlinarith
  set m := (y - 1) / 2 with hm
  have hQ : ∀ c, Qf y c = 4 * ((m + t) - c) * (c - (m - t)) := by
    intro c; simp only [Qf, hm]; rw [← hty]; ring
  have hsupp : Function.support (kc y) ⊆ Ioo (m - t) (m + t) := by
    intro c hc
    by_contra hn
    apply hc
    have : Qf y c ≤ 0 := by
      rw [hQ]
      simp only [mem_Ioo, not_and_or, not_lt] at hn
      rcases hn with h | h <;> nlinarith
    simp [kc, Real.sqrt_eq_zero'.2 this]
  rw [← setLIntegral_eq_of_support_subset hsupp, subst_sin _ m t ht0]
  have hpt : ∀ θ ∈ Ioo (-(π / 2)) (π / 2), ENNReal.ofReal (t * cos θ) * kc y (m + t * sin θ) =
      ENNReal.ofReal ((√(P1 t θ))⁻¹) := by
    intro θ hθ
    have hc := cos_pos_of_mem_Ioo hθ
    have hs1 := sin_le_one θ
    have hs2 := neg_one_le_sin θ
    apply pt_aux _ _ _ _ (mul_pos ht0 hc)
    · rw [hQ]
      have e : m + t - (m + t * sin θ) = t * (1 - sin θ) := by ring
      have e2 : m + t * sin θ - (m - t) = t * (1 + sin θ) := by ring
      rw [e, e2]
      have : 0 ≤ 1 - sin θ := by linarith
      have : 0 ≤ 1 + sin θ := by linarith
      positivity
    · exact P1_pos t θ ht0.le ht1
    · simp only [Qf, P1, hm]
      rw [← hty]
      linear_combination (t ^ 2 * (2 * sin θ * t + t ^ 2 - 3) * (2 * sin θ * t + t ^ 2 + 1)) *
        (cos_sq_add_sin_sq θ)
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
  have hcont : Continuous (fun θ => (√(P1 t θ))⁻¹) := by
    apply Continuous.inv₀ (by unfold P1; fun_prop)
    exact fun θ => (Real.sqrt_pos.2 (P1_pos t θ ht0.le ht1)).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (ae_of_all _ (fun θ => inv_nonneg.2 (sqrt_nonneg _)))]
  congr 1
  simp only [J1, ← ht]
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo,
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
  ring

lemma kc_int2 (y : ℝ) (hy1 : 1 < y) (hy9 : y < 9) :
    ∫⁻ c, kc y c = ENNReal.ofReal (J2 y / 2) := by
  set t := √y with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hty : t ^ 2 = y := Real.sq_sqrt (by linarith)
  have ht1 : 1 < t := by nlinarith
  have ht3 : t < 3 := by nlinarith
  set cm := (y - 1) / 2 - t with hcm
  set cp := (y - 1) / 2 + t with hcp
  set m' := (cm + 1) / 2 with hm'
  set d' := (1 - cm) / 2 with hd'
  have hd'pos : 0 < d' := by simp only [hd', hcm]; rw [← hty]; nlinarith
  have hcp1 : 1 < cp := by simp only [hcp]; rw [← hty]; nlinarith
  have hQ : ∀ c, Qf y c = 4 * (cp - c) * (c - cm) := by
    intro c; simp only [Qf, hcp, hcm]; rw [← hty]; ring
  have hlo : m' - d' = cm := by simp only [hm', hd']; ring
  have hhi : m' + d' = 1 := by simp only [hm', hd']; ring
  have hsupp : Function.support (kc y) ⊆ Ioo (m' - d') (m' + d') := by
    rw [hlo, hhi]
    intro c hc
    by_contra hn
    apply hc
    simp only [mem_Ioo, not_and_or, not_lt] at hn
    rcases hn with h | h
    · have : Qf y c ≤ 0 := by
        rw [hQ]
        have : 0 ≤ cp - c := by simp only [hcp, hcm] at h ⊢; linarith
        nlinarith
      simp [kc, Real.sqrt_eq_zero'.2 this]
    · have : 1 - c ^ 2 ≤ 0 := by nlinarith
      simp [kc, Real.sqrt_eq_zero'.2 this]
  rw [← setLIntegral_eq_of_support_subset hsupp, subst_sin _ m' d' hd'pos]
  have hpt : ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
      ENNReal.ofReal (d' * cos θ) * kc y (m' + d' * sin θ) =
      ENNReal.ofReal ((√(P2 t θ / 4))⁻¹) := by
    intro θ hθ
    have hc := cos_pos_of_mem_Ioo hθ
    have hs1 := sin_le_one θ
    have hs2 := neg_one_le_sin θ
    apply pt_aux _ _ _ _ (mul_pos hd'pos hc)
    · rw [hQ]
      have h1 : 0 ≤ cp - (m' + d' * sin θ) := by
        nlinarith [mul_le_mul_of_nonneg_left hs1 hd'pos.le]
      have h2 : 0 ≤ m' + d' * sin θ - cm := by
        rw [← hlo]
        have : m' + d' * sin θ - (m' - d') = d' * (1 + sin θ) := by ring
        rw [this]
        have : 0 ≤ 1 + sin θ := by linarith
        positivity
      have := mul_nonneg h1 h2
      linarith
    · have := P2_pos t θ ht1; positivity
    · simp only [Qf, P2, hm', hd', hcm]
      rw [← hty]
      linear_combination ((t - 3) ^ 2 * (t + 1) ^ 2 *
        (sin θ * t ^ 2 - 2 * sin θ * t - 3 * sin θ - t ^ 2 + 2 * t - 5) *
        (sin θ * t ^ 2 - 2 * sin θ * t - 3 * sin θ + t ^ 2 + 6 * t - 3) / 64) *
        (cos_sq_add_sin_sq θ)
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
  have hcont : Continuous (fun θ => (√(P2 t θ / 4))⁻¹) := by
    apply Continuous.inv₀ (by unfold P2; fun_prop)
    exact fun θ => (Real.sqrt_pos.2 (by have := P2_pos t θ ht1; positivity)).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (ae_of_all _ (fun θ => inv_nonneg.2 (sqrt_nonneg _)))]
  congr 1
  simp only [J2, ← ht]
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo,
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
  have hP := P2_pos t θ ht1
  rw [Real.sqrt_div hP.le, show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have : 0 < √(P2 t θ) := Real.sqrt_pos.2 hP
  field_simp

lemma kc_zero (y c : ℝ) (hy : y ≤ 0 ∨ 9 < y) : kc y c = 0 := by
  rcases le_or_gt 1 c with hc | hc
  · have : 1 - c ^ 2 ≤ 0 := by nlinarith
    simp [kc, Real.sqrt_eq_zero'.2 this]
  · have : Qf y c ≤ 0 := by
      unfold Qf
      rcases hy with hy | hy
      · nlinarith [sq_nonneg (2 * c - y + 1)]
      · nlinarith
    simp [kc, Real.sqrt_eq_zero'.2 this]

noncomputable def hh (a b : ℝ) : ℝ := 3 + 2 * cos a + 2 * cos b + 2 * cos (a - b)

noncomputable def Dd (y : ℝ) : ℝ≥0∞ := 4 * ∫⁻ c, kc y c

lemma hh_eq (a b : ℝ) : hh a b = (3 + 2 * cos b) + 4 * cos (b / 2) * cos (a + -(b / 2)) := by
  have h1 : cos a = cos (a + -(b / 2)) * cos (b / 2) - sin (a + -(b / 2)) * sin (b / 2) := by
    rw [← cos_add]; congr 1; ring
  have h2 : cos (a - b) = cos (a + -(b / 2)) * cos (b / 2) + sin (a + -(b / 2)) * sin (b / 2) := by
    rw [← cos_sub]; congr 1; ring
  unfold hh
  rw [h1, h2]
  ring

lemma Qf_cos (y b : ℝ) : (4 * cos (b / 2)) ^ 2 - (y - (3 + 2 * cos b)) ^ 2 = Qf y (cos b) := by
  have := Real.cos_sq (b / 2)
  rw [show 2 * (b / 2) = b by ring] at this
  unfold Qf
  rw [mul_pow, this]
  ring

lemma push (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ a in Ioc 0 (2 * π), ∫⁻ b in Ioc 0 (2 * π), F (hh a b) = ∫⁻ y, F y * Dd y := by
  have hhc : Continuous (fun p : ℝ × ℝ => hh p.1 p.2) := by unfold hh; fun_prop
  rw [lintegral_lintegral_swap (f := fun a b => F (hh a b)) ((hF.comp hhc.measurable).aemeasurable)]
  have hinner : ∀ b ∈ Ioc 0 (2 * π), b ≠ π →
      ∫⁻ a in Ioc 0 (2 * π), F (hh a b) =
        2 * ∫⁻ y, F y * ENNReal.ofReal ((√(Qf y (cos b)))⁻¹) := by
    intro b hb hbπ
    have hβ : 4 * cos (b / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne hbπ with h | h
      · have := cos_pos_of_mem_Ioo (x := b / 2) ⟨by linarith [pi_pos, hb.1], by linarith⟩
        positivity
      · have := cos_neg_of_pi_div_two_lt_of_lt (x := b / 2) (by linarith) (by linarith [hb.2, pi_pos])
        intro h0; linarith
    simp_rw [hh_eq]
    have hper : Function.Periodic
        (fun a => F ((3 + 2 * cos b) + 4 * cos (b / 2) * cos a)) (2 * π) := by
      intro a; simp only [cos_add_two_pi]
    have hs := lint_shift _ hper (-(b / 2))
    rw [hs, arc F (3 + 2 * cos b) (4 * cos (b / 2)) hβ]
    congr 1
    refine lintegral_congr (fun y => ?_)
    rw [Qf_cos]
  have hae : ∀ᵐ b ∂(volume : Measure ℝ), b ∈ Ioc 0 (2 * π) →
      ∫⁻ a in Ioc 0 (2 * π), F (hh a b) =
        2 * ∫⁻ y, F y * ENNReal.ofReal ((√(Qf y (cos b)))⁻¹) := by
    have : ∀ᵐ b ∂(volume : Measure ℝ), b ≠ π := by
      simp [ae_iff, measure_singleton]
    filter_upwards [this] with b hb hbI using hinner b hbI hb
  rw [setLIntegral_congr_fun_ae measurableSet_Ioc hae, lintegral_const_mul' 2 _ (by simp)]
  have hm : Measurable (fun p : ℝ × ℝ => F p.2 * ENNReal.ofReal ((√(Qf p.2 (cos p.1)))⁻¹)) := by
    refine (hF.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp ?_)
    exact (Real.continuous_sqrt.measurable.comp
      (by unfold Qf; fun_prop : Continuous fun p : ℝ × ℝ => Qf p.2 (cos p.1)).measurable).inv
  rw [lintegral_lintegral_swap (f := fun b y => F y * ENNReal.ofReal ((√(Qf y (cos b)))⁻¹))
    hm.aemeasurable]
  have hb : ∀ y, ∫⁻ b in Ioc 0 (2 * π), F y * ENNReal.ofReal ((√(Qf y (cos b)))⁻¹) =
      F y * (2 * ∫⁻ c, kc y c) := by
    intro y
    have hmb : Measurable (fun b : ℝ => ENNReal.ofReal ((√(Qf y (cos b)))⁻¹)) :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_sqrt.measurable.comp
        (by unfold Qf; fun_prop : Continuous fun b : ℝ => Qf y (cos b)).measurable).inv)
    rw [lintegral_const_mul _ hmb]
    congr 1
    have := arc (fun c => ENNReal.ofReal ((√(Qf y c))⁻¹)) 0 1 one_ne_zero
    simp only [zero_add, one_mul, one_pow, sub_zero] at this
    rw [this]
    rfl
  simp_rw [hb]
  rw [← lintegral_const_mul' 2 _ (by simp)]
  refine lintegral_congr (fun y => ?_)
  unfold Dd
  ring

lemma Dd_1 (y : ℝ) (h0 : 0 < y) (h1 : y < 1) : Dd y = ENNReal.ofReal (2 * J1 y) := by
  unfold Dd
  rw [kc_int1 y h0 h1, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

lemma Dd_2 (y : ℝ) (h1 : 1 < y) (h9 : y < 9) : Dd y = ENNReal.ofReal (2 * J2 y) := by
  unfold Dd
  rw [kc_int2 y h1 h9, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

lemma Dd_0 (y : ℝ) (h : y ≤ 0 ∨ 9 < y) : Dd y = 0 := by
  unfold Dd
  simp [kc_zero y _ h]

open OMA.S_mo_100739

lemma circlePoint_add (s t : ℝ) : circlePoint (s + t) = circlePoint s * circlePoint t := by
  unfold circlePoint; rw [← Complex.exp_add]; push_cast; ring_nf

lemma circlePoint_periodic : Function.Periodic circlePoint (2 * π) := by
  intro t
  rw [circlePoint_add]
  have : circlePoint (2 * π) = 1 := by
    unfold circlePoint; push_cast; exact Complex.exp_two_pi_mul_I
  rw [this, mul_one]

lemma continuous_circlePoint : Continuous circlePoint := by unfold circlePoint; fun_prop

instance circleArclength_finite : IsFiniteMeasure circleArclength := by
  unfold circleArclength; infer_instance

lemma lint_circ (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y ∂circleArclength = ∫⁻ t in Ioc 0 (2 * π), g (circlePoint t) := by
  unfold circleArclength
  exact lintegral_map hg continuous_circlePoint.measurable

/-- Rotation average of `f` over the circle of radius `r`. -/
noncomputable def Psi (f : ℂ → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Ioc 0 (2 * π), f (↑r * circlePoint τ)

lemma Psi_meas (f : ℂ → ℝ≥0∞) (hf : Measurable f) : Measurable (Psi f) := by
  have : Measurable (fun p : ℝ × ℝ => f (↑p.1 * circlePoint p.2)) :=
    hf.comp ((by unfold circlePoint; fun_prop : Continuous fun p : ℝ × ℝ =>
      (↑p.1 : ℂ) * circlePoint p.2).measurable)
  exact this.lintegral_prod_right'

lemma norm_w (a b : ℝ) : ‖1 + circlePoint a + circlePoint b‖ = √(hh a b) := by
  rw [Complex.norm_def]
  congr 1
  rw [Complex.normSq_apply]
  simp only [circlePoint, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  unfold hh
  rw [cos_sub]
  linear_combination (sin_sq_add_cos_sq a) + (sin_sq_add_cos_sq b)

lemma rot_avg (f : ℂ → ℝ≥0∞) (w : ℂ) :
    ∫⁻ t in Ioc 0 (2 * π), f (circlePoint t * w) = Psi f ‖w‖ := by
  have hw : w = ↑‖w‖ * circlePoint (Complex.arg w) := by
    unfold circlePoint; exact (Complex.norm_mul_exp_arg_mul_I w).symm
  have : ∀ t, circlePoint t * w = ↑‖w‖ * circlePoint (t + Complex.arg w) := by
    intro t
    conv_lhs => rw [hw]
    rw [circlePoint_add]; ring
  simp_rw [this]
  have hper : Function.Periodic (fun t => f (↑‖w‖ * circlePoint t)) (2 * π) := by
    intro t; simp only [circlePoint_periodic t]
  exact lint_shift _ hper _

lemma triple_lint (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂circleTriple =
      ∫⁻ a in Ioc 0 (2 * π), ∫⁻ b in Ioc 0 (2 * π), Psi f (√(hh a b)) := by
  have m3 : Measurable (fun q : (ℂ × ℂ) × ℂ => f (q.1.1 + (q.1.2 + q.2))) :=
    hf.comp ((by fun_prop : Continuous fun q : (ℂ × ℂ) × ℂ => q.1.1 + (q.1.2 + q.2)).measurable)
  have T1 : ∫⁻ z, f z ∂circleTriple = ∫⁻ x, ∫⁻ y,
      ∫⁻ z, f (x + (y + z)) ∂circleArclength ∂circleArclength ∂circleArclength := by
    unfold circleTriple
    rw [Measure.lintegral_conv hf]
    refine lintegral_congr (fun x => ?_)
    exact Measure.lintegral_conv (hf.comp (measurable_const_add x))
  have m2 : Measurable (fun p : ℂ × ℂ => ∫⁻ z, f (p.1 + (p.2 + z)) ∂circleArclength) :=
    m3.lintegral_prod_right'
  have m1 : Measurable (fun x : ℂ => ∫⁻ y, ∫⁻ z,
      f (x + (y + z)) ∂circleArclength ∂circleArclength) := m2.lintegral_prod_right'
  have T2 : ∫⁻ x, ∫⁻ y, ∫⁻ z,
      f (x + (y + z)) ∂circleArclength ∂circleArclength ∂circleArclength = ∫⁻ t₁ in Ioc 0 (2 * π), ∫⁻ t₂ in Ioc 0 (2 * π), ∫⁻ t₃ in Ioc 0 (2 * π),
      f (circlePoint t₁ + (circlePoint t₂ + circlePoint t₃)) := by
    refine (lint_circ _ m1).trans ?_
    refine lintegral_congr (fun t₁ => ?_)
    refine (lint_circ _ (m2.comp measurable_prodMk_left)).trans ?_
    refine lintegral_congr (fun t₂ => ?_)
    exact lint_circ _ (hf.comp ((by fun_prop : Continuous fun z : ℂ =>
      circlePoint t₁ + (circlePoint t₂ + z)).measurable))
  have T3 : ∀ t₁, ∫⁻ t₂ in Ioc 0 (2 * π), ∫⁻ t₃ in Ioc 0 (2 * π),
      f (circlePoint t₁ + (circlePoint t₂ + circlePoint t₃)) =
      ∫⁻ a in Ioc 0 (2 * π), ∫⁻ b in Ioc 0 (2 * π),
        f (circlePoint t₁ * (1 + circlePoint a + circlePoint b)) := by
    intro t₁
    have inner : ∀ t₂, ∫⁻ t₃ in Ioc 0 (2 * π),
        f (circlePoint t₁ + (circlePoint t₂ + circlePoint t₃)) =
        ∫⁻ b in Ioc 0 (2 * π), f (circlePoint t₁ + (circlePoint t₂ + circlePoint (b + t₁))) := by
      intro t₂
      have hper : Function.Periodic
          (fun t₃ => f (circlePoint t₁ + (circlePoint t₂ + circlePoint t₃))) (2 * π) := by
        intro t; simp only [circlePoint_periodic t]
      exact (lint_shift _ hper t₁).symm
    simp_rw [inner]
    have hper2 : Function.Periodic (fun t₂ => ∫⁻ b in Ioc 0 (2 * π),
        f (circlePoint t₁ + (circlePoint t₂ + circlePoint (b + t₁)))) (2 * π) := by
      intro t; simp only [circlePoint_periodic t]
    rw [← lint_shift _ hper2 t₁]
    refine lintegral_congr (fun a => lintegral_congr (fun b => ?_))
    simp only [circlePoint_add]
    congr 1
    ring
  have T4 : ∫⁻ t₁ in Ioc 0 (2 * π), ∫⁻ a in Ioc 0 (2 * π), ∫⁻ b in Ioc 0 (2 * π),
      f (circlePoint t₁ * (1 + circlePoint a + circlePoint b)) =
      ∫⁻ a in Ioc 0 (2 * π), ∫⁻ b in Ioc 0 (2 * π), Psi f (√(hh a b)) := by
    have mF : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        f (circlePoint q.1.1 * (1 + circlePoint q.1.2 + circlePoint q.2))) :=
      hf.comp ((by unfold circlePoint; fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
        circlePoint q.1.1 * (1 + circlePoint q.1.2 + circlePoint q.2)).measurable)
    rw [lintegral_lintegral_swap (f := fun t₁ a => ∫⁻ b in Ioc 0 (2 * π),
      f (circlePoint t₁ * (1 + circlePoint a + circlePoint b))) mF.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr (fun a => ?_)
    have mG : Measurable (fun q : ℝ × ℝ =>
        f (circlePoint q.1 * (1 + circlePoint a + circlePoint q.2))) :=
      hf.comp ((by unfold circlePoint; fun_prop : Continuous fun q : ℝ × ℝ =>
        circlePoint q.1 * (1 + circlePoint a + circlePoint q.2)).measurable)
    rw [lintegral_lintegral_swap (f := fun t₁ b =>
      f (circlePoint t₁ * (1 + circlePoint a + circlePoint b))) mG.aemeasurable]
    refine lintegral_congr (fun b => ?_)
    rw [rot_avg f, norm_w]
  rw [T1, T2]
  simp_rw [T3]
  exact T4

lemma lint_Ioc_any (g : ℝ → ℝ≥0∞) (hper : Function.Periodic g (2 * π)) (t : ℝ) :
    ∫⁻ x in Ioc t (t + 2 * π), g x = ∫⁻ x in Ioc 0 (2 * π), g x := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have h2 := AddCircle.lintegral_preimage (2 * π) t hper.lift
  have h3 := AddCircle.lintegral_preimage (2 * π) 0 hper.lift
  simp only [Function.Periodic.lift_coe, zero_add] at h2 h3
  rw [h2, h3]

lemma polar_lint (f : ℂ → ℝ≥0∞) (hf : Measurable f) (R : ℝ → ℝ) (hR : Measurable R) :
    ∫⁻ z, f z * ENNReal.ofReal (R (‖z‖ ^ 2)) =
      ∫⁻ y in Ioi 0, Psi f (√y) * ENNReal.ofReal (R y / 2) := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hc : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      (f (Complex.polarCoord.symm p) * ENNReal.ofReal (R (‖Complex.polarCoord.symm p‖ ^ 2)))) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).smul ?_
    exact (hf.comp hc.measurable).mul (ENNReal.measurable_ofReal.comp
      (hR.comp ((continuous_norm.comp hc).pow 2).measurable))
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hin : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ τ in Ioo (-π) π, ENNReal.ofReal (r, τ).1 •
      (f (Complex.polarCoord.symm (r, τ)) *
        ENNReal.ofReal (R (‖Complex.polarCoord.symm (r, τ)‖ ^ 2))) =
      ENNReal.ofReal r * ENNReal.ofReal (R (r ^ 2)) * Psi f r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have e1 : ∀ τ, ‖Complex.polarCoord.symm (r, τ)‖ = r := by
      intro τ; rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
    have e2 : ∀ τ : ℝ, Complex.polarCoord.symm (r, τ) = ↑r * circlePoint τ := by
      intro τ
      rw [Complex.polarCoord_symm_apply, circlePoint, Complex.exp_mul_I]
      push_cast; ring
    simp_rw [e1, e2, smul_eq_mul]
    have e3 : ∀ τ, ENNReal.ofReal r * (f (↑r * circlePoint τ) * ENNReal.ofReal (R (r ^ 2))) =
        (ENNReal.ofReal r * ENNReal.ofReal (R (r ^ 2))) * f (↑r * circlePoint τ) := by
      intro τ; ring
    simp_rw [e3]
    rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top])]
    congr 1
    rw [setLIntegral_congr (Ioo_ae_eq_Ioc (a := -π) (b := π) (μ := (volume : Measure ℝ)))]
    have hper : Function.Periodic (fun τ => f (↑r * circlePoint τ)) (2 * π) := by
      intro t; simp only [circlePoint_periodic t]
    have := lint_Ioc_any _ hper (-π)
    rw [show -π + 2 * π = π by ring] at this
    exact this
  rw [setLIntegral_congr_fun measurableSet_Ioi hin]
  have himg : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; positivity
    · intro hy; exact ⟨√y, Real.sqrt_pos.2 hy, Real.sq_sqrt hy.le⟩
  symm
  conv_lhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f' := fun r => 2 * r)]
  · refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0:ℝ))) (fun r hr => ?_)
    have hr0 : (0 : ℝ) < r := hr
    rw [Real.sqrt_sq hr0.le, abs_of_pos (by positivity : (0:ℝ) < 2 * r)]
    rw [show ENNReal.ofReal (2 * r) * (Psi f r * ENNReal.ofReal (R (r ^ 2) / 2)) =
      Psi f r * (ENNReal.ofReal (2 * r) * ENNReal.ofReal (R (r ^ 2) / 2)) by ring,
      ← ENNReal.ofReal_mul (by positivity)]
    rw [show 2 * r * (R (r ^ 2) / 2) = r * R (r ^ 2) by ring, ENNReal.ofReal_mul hr0.le]
    ring
  · intro x _
    exact ((hasDerivAt_pow 2 x).congr_deriv (by norm_num)).hasDerivWithinAt
  · intro x hx y hy h
    exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).1 h


/-- The radial density in the squared radius. -/
noncomputable def R0 (s : ℝ) : ℝ := if s < 1 then 4 * J1 s else if s < 9 then 4 * J2 s else 0

lemma J1_meas : Measurable J1 := by
  have e : J1 = fun s => ∫ θ in Ioc (-(π / 2)) (π / 2), 2 / √(P1 (√s) θ) := by
    funext s; unfold J1; rw [intervalIntegral.integral_of_le (by linarith [pi_pos])]
  rw [e]
  have hc : Continuous (fun p : ℝ × ℝ => P1 (√p.1) p.2) := by unfold P1; fun_prop
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => 2 / √(P1 (√p.1) p.2)) :=
    (measurable_const.div (Real.continuous_sqrt.comp hc).measurable).stronglyMeasurable
  exact hm.integral_prod_right'.measurable

lemma J2_meas : Measurable J2 := by
  have e : J2 = fun s => ∫ θ in Ioc (-(π / 2)) (π / 2), 4 / √(P2 (√s) θ) := by
    funext s; unfold J2; rw [intervalIntegral.integral_of_le (by linarith [pi_pos])]
  rw [e]
  have hc : Continuous (fun p : ℝ × ℝ => P2 (√p.1) p.2) := by unfold P2; fun_prop
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => 4 / √(P2 (√p.1) p.2)) :=
    (measurable_const.div (Real.continuous_sqrt.comp hc).measurable).stronglyMeasurable
  exact hm.integral_prod_right'.measurable

lemma R0_meas : Measurable R0 := by
  unfold R0
  refine Measurable.ite measurableSet_Iio (measurable_const.mul J1_meas) ?_
  exact Measurable.ite measurableSet_Iio (measurable_const.mul J2_meas) measurable_const

lemma Dd_R0 (y : ℝ) (h0 : 0 < y) (h1 : y ≠ 1) (h9 : y ≠ 9) :
    Dd y = ENNReal.ofReal (R0 y / 2) := by
  unfold R0
  rcases lt_or_gt_of_ne h1 with hy1 | hy1
  · rw [if_pos hy1, Dd_1 y h0 hy1]; congr 1; ring
  · rw [if_neg (not_lt.mpr hy1.le)]
    rcases lt_or_gt_of_ne h9 with hy9 | hy9
    · rw [if_pos hy9, Dd_2 y hy1 hy9]; congr 1; ring
    · rw [if_neg (not_lt.mpr hy9.le), Dd_0 y (Or.inr hy9)]; simp

lemma meas_eq0 : circleTriple = volume.withDensity (fun z => ENNReal.ofReal (R0 (‖z‖ ^ 2))) := by
  refine Measure.ext (fun E hE => ?_)
  rw [withDensity_apply _ hE]
  have hf : Measurable (E.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator hE
  have h1 := triple_lint _ hf
  rw [lintegral_indicator_one hE] at h1
  rw [h1]
  have hF : Measurable (fun y => Psi (E.indicator 1) √y) :=
    (Psi_meas _ hf).comp Real.continuous_sqrt.measurable
  refine (push (fun y => Psi (E.indicator 1) √y) hF).trans ?_
  have hR : ∫⁻ z in E, ENNReal.ofReal (R0 (‖z‖ ^ 2)) =
      ∫⁻ z, E.indicator 1 z * ENNReal.ofReal (R0 (‖z‖ ^ 2)) := by
    rw [← lintegral_indicator hE]
    refine lintegral_congr (fun z => ?_)
    by_cases hz : z ∈ E <;> simp [hz]
  rw [hR, polar_lint _ hf R0 R0_meas]
  have hsupp : Function.support (fun y => Psi (E.indicator 1) √y * Dd y) ⊆ Ioi 0 := by
    intro y hy
    by_contra h
    apply hy
    simp only [Dd_0 y (Or.inl (not_lt.mp h)), mul_zero]
  rw [← setLIntegral_eq_of_support_subset hsupp]
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 1 ∧ y ≠ 9 := by
    have h1' : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 1 := by simp [ae_iff, measure_singleton]
    have h9' : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 9 := by simp [ae_iff, measure_singleton]
    filter_upwards [h1', h9'] with y a b using ⟨a, b⟩
  refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
  filter_upwards [hae] with y hy hy0
  rw [Dd_R0 y hy0 hy.1 hy.2]


/-! ## Holomorphic parameter integrals -/

open Filter Topology in
lemma holo_param (U : Set ℂ) (hU : IsOpen U) (a b : ℝ) (hab : a ≤ b) (F : ℂ → ℝ → ℂ)
    (hcont : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (U ×ˢ Icc a b))
    (hdiff : ∀ θ ∈ Icc a b, DifferentiableOn ℂ (fun ζ => F ζ θ) U) :
    DifferentiableOn ℂ (fun ζ => ∫ θ in a..b, F ζ θ) U := by
  have hfun : (fun ζ => ∫ θ in a..b, F ζ θ) = fun ζ => ∫ θ in Ioc a b, F ζ θ := by
    funext ζ; exact intervalIntegral.integral_of_le hab
  rw [hfun]
  intro ζ₀ hζ₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU ζ₀ hζ₀
  set r := ε / 3 with hr
  have hr0 : 0 < r := by positivity
  have hcb : Metric.closedBall ζ₀ (2 * r) ⊆ U := fun z hz => hball (by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz; linarith)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall ζ₀ (2 * r)).prod isCompact_Icc).exists_bound_of_continuousOn
    (hcont.mono (prod_mono hcb subset_rfl))
  have hcθ : ∀ ζ ∈ U, ContinuousOn (fun θ => F ζ θ) (Icc a b) := fun ζ hζ =>
    hcont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id :
      Continuous fun θ : ℝ => (ζ, θ))) (fun θ hθ => ⟨hζ, hθ⟩)
  have hdat : ∀ θ ∈ Icc a b, ∀ ζ ∈ U,
      HasDerivAt (fun w => F w θ) (deriv (fun w => F w θ) ζ) ζ :=
    fun θ hθ ζ hζ => ((hdiff θ hθ).differentiableAt (hU.mem_nhds hζ)).hasDerivAt
  have hIoc : ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Ioc a b)), θ ∈ Icc a b :=
    ae_restrict_of_forall_mem measurableSet_Ioc (fun θ hθ => Ioc_subset_Icc_self hθ)
  have hsub : ∀ ζ ∈ Metric.ball ζ₀ r, ζ ∈ U := fun ζ hζ => hcb (by
    rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hζ; linarith)
  have key : HasDerivAt (fun ζ => ∫ θ in Ioc a b, F ζ θ)
      (∫ θ in Ioc a b, deriv (fun w => F w θ) ζ₀) ζ₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M / r)
      (F' := fun ζ θ => deriv (fun w => F w θ) ζ) (Metric.ball_mem_nhds ζ₀ hr0)
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hU.mem_nhds hζ₀] with ζ hζ
      exact ((hcθ ζ hζ).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact ((hcθ ζ₀ hζ₀).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · set h : ℕ → ℂ := fun n => ((r / 2 : ℝ) : ℂ) * (1 / ((n : ℂ) + 1)) with hh
      have hnorm : ∀ n, ‖h n‖ ≤ r / 2 := by
        intro n
        show ‖((r / 2 : ℝ) : ℂ) * (1 / ((n : ℂ) + 1))‖ ≤ r / 2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr0), norm_div,
          norm_one]
        have : 1 ≤ ‖(n : ℂ) + 1‖ := by
          rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
          exact_mod_cast Nat.succ_pos n
        calc r / 2 * (1 / ‖(n : ℂ) + 1‖) ≤ r / 2 * 1 := by
              gcongr; exact div_le_one_of_le₀ this (norm_nonneg _)
          _ = r / 2 := mul_one _
      have hne : ∀ n, h n ≠ 0 := by
        intro n
        simp only [hh]
        refine mul_ne_zero (by exact_mod_cast (half_pos hr0).ne') (one_div_ne_zero ?_)
        rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring]
        exact_mod_cast Nat.succ_ne_zero n
      have hmem : ∀ n, ζ₀ + h n ∈ U := fun n => hsub _ (by
        rw [Metric.mem_ball, dist_eq_norm]; simp only [add_sub_cancel_left]
        exact lt_of_le_of_lt (hnorm n) (by linarith))
      apply aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n θ => (h n)⁻¹ • (F (ζ₀ + h n) θ - F ζ₀ θ))
      · intro n
        have hc : ContinuousOn (fun θ => (h n)⁻¹ • (F (ζ₀ + h n) θ - F ζ₀ θ)) (Icc a b) :=
          ((hcθ _ (hmem n)).sub (hcθ _ hζ₀)).const_smul (h n)⁻¹
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [hIoc] with θ hθ
        have hd := (hasDerivAt_iff_tendsto_slope_zero.1 (hdat θ hθ ζ₀ hζ₀))
        refine hd.comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (fun n => hne n)⟩
        have := (tendsto_const_nhds (x := ((r / 2 : ℝ) : ℂ))).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
        simpa [hh] using this
    · filter_upwards [hIoc] with θ hθ ζ hζ
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
      · apply DifferentiableOn.diffContOnCl
        apply (hdiff θ hθ).mono
        rw [closure_ball ζ hr0.ne']
        intro w hw
        apply hcb
        rw [Metric.mem_closedBall] at hw ⊢
        rw [Metric.mem_ball] at hζ
        linarith [dist_triangle w ζ ζ₀]
      · intro w hw
        have : w ∈ Metric.closedBall ζ₀ (2 * r) := by
          rw [mem_sphere_iff_norm] at hw
          rw [Metric.mem_ball] at hζ
          rw [Metric.mem_closedBall]
          have := dist_triangle w ζ ζ₀
          rw [dist_eq_norm w ζ] at this
          linarith
        exact hM (w, θ) ⟨this, hθ⟩
    · exact integrable_const _
    · filter_upwards [hIoc] with θ hθ ζ hζ
      exact hdat θ hθ ζ (hsub ζ hζ)
  exact key.differentiableAt.differentiableWithinAt

/-! ## Complex square root and the complexified integrands -/

noncomputable def sqrtC (w : ℂ) : ℂ := w ^ ((2 : ℂ)⁻¹)

lemma sqrtC_sq (w : ℂ) : sqrtC w ^ 2 = w := by
  unfold sqrtC
  exact Complex.cpow_ofNat_inv_pow w 2

lemma sqrtC_ofReal (x : ℝ) (hx : 0 ≤ x) : sqrtC (x : ℂ) = ((√x : ℝ) : ℂ) := by
  unfold sqrtC
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

lemma norm_sqrtC (w : ℂ) : ‖sqrtC w‖ = √‖w‖ := by
  have h := congrArg norm (sqrtC_sq w)
  rw [norm_pow] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

lemma sqrtC_diff (w : ℂ) (hw : w ∈ Complex.slitPlane) : DifferentiableAt ℂ sqrtC w := by
  unfold sqrtC
  exact differentiableAt_id.cpow (differentiableAt_const _) hw

lemma sqrtC_cont (w : ℂ) (hw : w ∈ Complex.slitPlane) : ContinuousAt sqrtC w :=
  (sqrtC_diff w hw).continuousAt

noncomputable def F3 (ζ : ℂ) (θ : ℝ) : ℂ := ζ ^ 2 + 1 + 2 * ζ * (sin θ : ℂ)
noncomputable def F4 (ζ : ℂ) (θ : ℝ) : ℂ := 3 - ζ ^ 2 - 2 * ζ * (sin θ : ℂ)
noncomputable def F1c (ζ : ℂ) (θ : ℝ) : ℂ :=
  ζ ^ 2 - 2 * ζ + 5 + (3 - ζ) * (1 + ζ) * (sin θ : ℂ)
noncomputable def F2c (ζ : ℂ) (θ : ℝ) : ℂ :=
  ζ ^ 2 + 6 * ζ - 3 - (3 - ζ) * (1 + ζ) * (sin θ : ℂ)

noncomputable def G1 (ζ : ℂ) (θ : ℝ) : ℂ := 2 * (sqrtC (F3 ζ θ))⁻¹ * (sqrtC (F4 ζ θ))⁻¹
noncomputable def G2 (ζ : ℂ) (θ : ℝ) : ℂ := 4 * (sqrtC (F1c ζ θ))⁻¹ * (sqrtC (F2c ζ θ))⁻¹

noncomputable def Jh1 (ζ : ℂ) : ℂ := ∫ θ in (-(π / 2))..(π / 2), G1 ζ θ
noncomputable def Jh2 (ζ : ℂ) : ℂ := ∫ θ in (-(π / 2))..(π / 2), G2 ζ θ

def U1 : Set ℂ := {ζ | |ζ.re| < 1 ∧ ζ.im ^ 2 < (1 - |ζ.re|) ^ 2}
def U2 : Set ℂ := {ζ | 1 < ζ.re ∧ ζ.im ^ 2 < (ζ.re - 1) ^ 2}

lemma isOpen_U1 : IsOpen U1 := by
  unfold U1
  rw [ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) (by fun_prop))

lemma isOpen_U2 : IsOpen U2 := by
  unfold U2
  rw [ofPred_and]
  exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

lemma F3_re (ζ : ℂ) (θ : ℝ) : (F3 ζ θ).re = ζ.re ^ 2 - ζ.im ^ 2 + 1 + 2 * ζ.re * sin θ := by
  simp [F3, sq, Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]

lemma F4_re (ζ : ℂ) (θ : ℝ) : (F4 ζ θ).re = 3 - ζ.re ^ 2 + ζ.im ^ 2 - 2 * ζ.re * sin θ := by
  simp [F4, sq, Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]; ring

lemma F1c_re (ζ : ℂ) (θ : ℝ) : (F1c ζ θ).re =
    ζ.re ^ 2 - ζ.im ^ 2 - 2 * ζ.re + 5 + sin θ * (3 + 2 * ζ.re - ζ.re ^ 2 + ζ.im ^ 2) := by
  simp [F1c, sq, Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]; ring

lemma F2c_re (ζ : ℂ) (θ : ℝ) : (F2c ζ θ).re =
    ζ.re ^ 2 - ζ.im ^ 2 + 6 * ζ.re - 3 - sin θ * (3 + 2 * ζ.re - ζ.re ^ 2 + ζ.im ^ 2) := by
  simp [F2c, sq, Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]; ring

lemma abs_mul_sin (x θ : ℝ) : -|x| ≤ x * sin θ ∧ x * sin θ ≤ |x| := by
  have : |x * sin θ| ≤ |x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ)
  exact ⟨by linarith [(abs_le.mp this).1], (abs_le.mp this).2⟩

lemma F3_pos (ζ : ℂ) (hζ : ζ ∈ U1) (θ : ℝ) : 0 < (F3 ζ θ).re := by
  rw [F3_re]
  obtain ⟨h1, h2⟩ := hζ
  have h3 := (abs_mul_sin ζ.re θ).1
  have e : (1 - |ζ.re|) ^ 2 = 1 - 2 * |ζ.re| + ζ.re ^ 2 := by rw [← sq_abs ζ.re]; ring
  nlinarith

lemma F4_pos (ζ : ℂ) (hζ : ζ ∈ U1) (θ : ℝ) : 0 < (F4 ζ θ).re := by
  rw [F4_re]
  obtain ⟨h1, h2⟩ := hζ
  have h3 := (abs_mul_sin ζ.re θ).2
  have e : ζ.re ^ 2 = |ζ.re| ^ 2 := (sq_abs _).symm
  have h4 : 0 < (1 - |ζ.re|) * (3 + |ζ.re|) := mul_pos (by linarith) (by positivity)
  nlinarith [sq_nonneg ζ.im]

lemma F1c_pos (ζ : ℂ) (hζ : ζ ∈ U2) (θ : ℝ) : 0 < (F1c ζ θ).re := by
  rw [F1c_re]
  obtain ⟨h1, h2⟩ := hζ
  have hs1 := sin_le_one θ
  have hs2 := neg_one_le_sin θ
  have e : ζ.re ^ 2 - ζ.im ^ 2 - 2 * ζ.re + 5 + sin θ * (3 + 2 * ζ.re - ζ.re ^ 2 + ζ.im ^ 2) =
      4 * (1 + sin θ) + (1 - sin θ) * ((ζ.re - 1) ^ 2 - ζ.im ^ 2) := by ring
  rw [e]
  have hD : 0 < (ζ.re - 1) ^ 2 - ζ.im ^ 2 := by linarith
  rcases le_or_gt 0 (sin θ) with h | h
  · have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - sin θ) hD.le
    linarith
  · have := mul_pos (by linarith : (0:ℝ) < 1 - sin θ) hD
    linarith

lemma F2c_pos (ζ : ℂ) (hζ : ζ ∈ U2) (θ : ℝ) : 0 < (F2c ζ θ).re := by
  rw [F2c_re]
  obtain ⟨h1, h2⟩ := hζ
  have hs1 := sin_le_one θ
  have hs2 := neg_one_le_sin θ
  have e : ζ.re ^ 2 - ζ.im ^ 2 + 6 * ζ.re - 3 - sin θ * (3 + 2 * ζ.re - ζ.re ^ 2 + ζ.im ^ 2) =
      (1 + sin θ) * ((ζ.re + 3) * (ζ.re - 1) - ζ.im ^ 2) + 4 * ζ.re * (1 - sin θ) := by ring
  rw [e]
  have hD : 0 < (ζ.re + 3) * (ζ.re - 1) - ζ.im ^ 2 := by nlinarith
  rcases le_or_gt (sin θ) 0 with h | h
  · have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 + sin θ) hD.le
    have := mul_pos (by linarith : (0:ℝ) < 4 * ζ.re) (by linarith : (0:ℝ) < 1 - sin θ)
    linarith
  · have := mul_pos (by linarith : (0:ℝ) < 1 + sin θ) hD
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 4 * ζ.re) (by linarith : (0:ℝ) ≤ 1 - sin θ)
    linarith

lemma slit_of_re {z : ℂ} (h : 0 < z.re) : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl h)

lemma sqrtC_ne {z : ℂ} (h : z ∈ Complex.slitPlane) : sqrtC z ≠ 0 := by
  intro h0
  have := sqrtC_sq z
  rw [h0] at this
  exact Complex.slitPlane_ne_zero h (by rw [← this]; ring)

/-- Generic: `c * (sqrtC (A ζ θ))⁻¹ * (sqrtC (B ζ θ))⁻¹` is holomorphic and jointly continuous
where both `A` and `B` have positive real part. -/
lemma G_props (c : ℂ) (A B : ℂ → ℝ → ℂ) (U : Set ℂ)
    (hA : Continuous (fun p : ℂ × ℝ => A p.1 p.2)) (hB : Continuous (fun p : ℂ × ℝ => B p.1 p.2))
    (hAd : ∀ θ, Differentiable ℂ (fun ζ => A ζ θ)) (hBd : ∀ θ, Differentiable ℂ (fun ζ => B ζ θ))
    (hApos : ∀ ζ ∈ U, ∀ θ, 0 < (A ζ θ).re) (hBpos : ∀ ζ ∈ U, ∀ θ, 0 < (B ζ θ).re) :
    ContinuousOn (fun p : ℂ × ℝ => c * (sqrtC (A p.1 p.2))⁻¹ * (sqrtC (B p.1 p.2))⁻¹)
      (U ×ˢ Icc (-(π / 2)) (π / 2)) ∧
    ∀ θ, DifferentiableOn ℂ (fun ζ => c * (sqrtC (A ζ θ))⁻¹ * (sqrtC (B ζ θ))⁻¹) U := by
  constructor
  · intro p hp
    apply ContinuousAt.continuousWithinAt
    have sA := slit_of_re (hApos p.1 hp.1 p.2)
    have sB := slit_of_re (hBpos p.1 hp.1 p.2)
    have cA : ContinuousAt (fun p : ℂ × ℝ => sqrtC (A p.1 p.2)) p :=
      (sqrtC_cont _ sA).comp (f := fun p : ℂ × ℝ => A p.1 p.2) hA.continuousAt
    have cB : ContinuousAt (fun p : ℂ × ℝ => sqrtC (B p.1 p.2)) p :=
      (sqrtC_cont _ sB).comp (f := fun p : ℂ × ℝ => B p.1 p.2) hB.continuousAt
    exact (continuousAt_const.mul (cA.inv₀ (sqrtC_ne sA))).mul (cB.inv₀ (sqrtC_ne sB))
  · intro θ ζ hζ
    apply DifferentiableAt.differentiableWithinAt
    have sA := slit_of_re (hApos ζ hζ θ)
    have sB := slit_of_re (hBpos ζ hζ θ)
    have dA : DifferentiableAt ℂ (fun ζ => sqrtC (A ζ θ)) ζ :=
      DifferentiableAt.comp (g := sqrtC) ζ (sqrtC_diff _ sA) (hAd θ ζ)
    have dB : DifferentiableAt ℂ (fun ζ => sqrtC (B ζ θ)) ζ :=
      DifferentiableAt.comp (g := sqrtC) ζ (sqrtC_diff _ sB) (hBd θ ζ)
    exact ((differentiableAt_const _).mul (dA.inv (sqrtC_ne sA))).mul (dB.inv (sqrtC_ne sB))

lemma Jh1_diff : DifferentiableOn ℂ Jh1 U1 := by
  obtain ⟨h1, h2⟩ := G_props 2 F3 F4 U1 (by unfold F3; fun_prop) (by unfold F4; fun_prop)
    (fun θ => by unfold F3; fun_prop) (fun θ => by unfold F4; fun_prop) F3_pos F4_pos
  exact holo_param U1 isOpen_U1 _ _ (by linarith [pi_pos]) G1 h1 (fun θ _ => h2 θ)

lemma Jh2_diff : DifferentiableOn ℂ Jh2 U2 := by
  obtain ⟨h1, h2⟩ := G_props 4 F1c F2c U2 (by unfold F1c; fun_prop) (by unfold F2c; fun_prop)
    (fun θ => by unfold F1c; fun_prop) (fun θ => by unfold F2c; fun_prop) F1c_pos F2c_pos
  exact holo_param U2 isOpen_U2 _ _ (by linarith [pi_pos]) G2 h1 (fun θ _ => h2 θ)

lemma Jh1_even (ζ : ℂ) : Jh1 (-ζ) = Jh1 ζ := by
  unfold Jh1
  have : ∀ θ, G1 (-ζ) θ = G1 ζ (-θ) := by
    intro θ; simp only [G1, F3, F4, sin_neg]; push_cast; ring_nf
  simp_rw [this]
  rw [intervalIntegral.integral_comp_neg (fun θ => G1 ζ θ)]
  simp


/-! ## The functions `K1`, `K2` and the density `rho` -/

noncomputable def K1 (w : ℂ) : ℂ := Jh1 (sqrtC w)
noncomputable def K2 (w : ℂ) : ℂ := Jh2 (sqrtC w)

lemma small_U1 (ζ : ℂ) (h : ‖ζ‖ < 1 / 2) : ζ ∈ U1 := by
  have hre : |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
  have him : |ζ.im| ≤ ‖ζ‖ := Complex.abs_im_le_norm ζ
  refine ⟨by linarith, ?_⟩
  have h1 : ζ.im ^ 2 < 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ζ.im]
  have h2 : 1 / 2 ≤ 1 - |ζ.re| := by linarith
  nlinarith

lemma sqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma K1_diff_ball : DifferentiableOn ℂ K1 (Metric.ball 0 (1 / 4)) := by
  have hsmall : ∀ w : ℂ, ‖w‖ < 1 / 4 → sqrtC w ∈ U1 := by
    intro w hw
    apply small_U1
    rw [norm_sqrtC, ← sqrt_quarter]
    exact Real.sqrt_lt_sqrt (norm_nonneg _) hw
  have hJ : ∀ ζ ∈ U1, DifferentiableAt ℂ Jh1 ζ :=
    fun ζ hζ => Jh1_diff.differentiableAt (isOpen_U1.mem_nhds hζ)
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Metric.ball_mem_nhds 0 (by norm_num))]
  constructor
  · intro w hw
    obtain ⟨hwb, hw0⟩ := hw
    have hw0' : w ≠ 0 := hw0
    have hwn : ‖w‖ < 1 / 4 := by rwa [Metric.mem_ball, dist_zero_right] at hwb
    apply DifferentiableAt.differentiableWithinAt
    by_cases hs : w ∈ Complex.slitPlane
    · exact DifferentiableAt.comp (g := Jh1) w (hJ _ (hsmall w hwn)) (sqrtC_diff w hs)
    · have hs' : -w ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hs ⊢
        push Not at hs
        have hre : w.re ≠ 0 := by
          intro h; apply hw0'; exact Complex.ext h hs.2
        left
        simp only [Complex.neg_re]
        exact neg_pos.mpr (lt_of_le_of_ne hs.1 hre)
      set g : ℂ → ℂ := fun v => Complex.I * sqrtC (-v) with hgdef
      have hg : K1 = Jh1 ∘ g := by
        funext v
        simp only [K1, Function.comp]
        have h2 : (sqrtC v) ^ 2 = (g v) ^ 2 := by
          simp only [hgdef]; rw [mul_pow, sqrtC_sq, sqrtC_sq, Complex.I_sq]; ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
        · rw [h]
        · rw [h, Jh1_even]
      have hgd : DifferentiableAt ℂ g w := by
        simp only [hgdef]
        exact (differentiableAt_const _).mul
          (DifferentiableAt.comp (g := sqrtC) (f := fun v : ℂ => -v) w (sqrtC_diff _ hs')
            differentiableAt_id.neg)
      have hgU : g w ∈ U1 := by
        apply small_U1
        simp only [hgdef, norm_mul, Complex.norm_I, one_mul, norm_sqrtC, norm_neg]
        rw [← sqrt_quarter]
        exact Real.sqrt_lt_sqrt (norm_nonneg _) hwn
      rw [hg]
      exact DifferentiableAt.comp (g := Jh1) w (hJ _ hgU) hgd
  · have h0 : sqrtC 0 = 0 := by unfold sqrtC; exact Complex.zero_cpow (by norm_num)
    have hc : ContinuousAt sqrtC 0 := by
      unfold sqrtC
      exact Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
    have hJc : ContinuousAt Jh1 (sqrtC 0) := by
      rw [h0]; exact (hJ 0 (small_U1 0 (by norm_num))).continuousAt
    exact ContinuousAt.comp (g := Jh1) hJc hc

lemma isOpen_W (U : Set ℂ) (hU : IsOpen U) : IsOpen (Complex.slitPlane ∩ sqrtC ⁻¹' U) :=
  ContinuousOn.isOpen_inter_preimage (fun w hw => (sqrtC_cont w hw).continuousWithinAt)
    Complex.isOpen_slitPlane hU

lemma K1_diff_W : DifferentiableOn ℂ K1 (Complex.slitPlane ∩ sqrtC ⁻¹' U1) := fun w hw =>
  (DifferentiableAt.comp (g := Jh1) w (Jh1_diff.differentiableAt (isOpen_U1.mem_nhds hw.2))
    (sqrtC_diff w hw.1)).differentiableWithinAt

lemma K2_diff_W : DifferentiableOn ℂ K2 (Complex.slitPlane ∩ sqrtC ⁻¹' U2) := fun w hw =>
  (DifferentiableAt.comp (g := Jh2) w (Jh2_diff.differentiableAt (isOpen_U2.mem_nhds hw.2))
    (sqrtC_diff w hw.1)).differentiableWithinAt

lemma K1_analytic (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) : AnalyticAt ℂ K1 (s : ℂ) := by
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h, Complex.ofReal_zero]
    exact K1_diff_ball.analyticAt (Metric.ball_mem_nhds 0 (by norm_num))
  · refine K1_diff_W.analyticAt ((isOpen_W U1 isOpen_U1).mem_nhds ⟨Complex.ofReal_mem_slitPlane.2 h, ?_⟩)
    show sqrtC ↑s ∈ U1
    rw [sqrtC_ofReal s h0]
    have hs : √s < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
    show |(↑√s : ℂ).re| < 1 ∧ (↑√s : ℂ).im ^ 2 < (1 - |(↑√s : ℂ).re|) ^ 2
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_of_nonneg (Real.sqrt_nonneg s)]
    refine ⟨hs, ?_⟩
    have : 0 < 1 - √s := by linarith
    nlinarith [mul_pos this this]

lemma K2_analytic (s : ℝ) (h1 : 1 < s) : AnalyticAt ℂ K2 (s : ℂ) := by
  have h0 : 0 < s := by linarith
  refine K2_diff_W.analyticAt ((isOpen_W U2 isOpen_U2).mem_nhds ⟨Complex.ofReal_mem_slitPlane.2 h0, ?_⟩)
  show sqrtC ↑s ∈ U2
  rw [sqrtC_ofReal s h0.le]
  have hs : 1 < √s := by rw [Real.lt_sqrt (by norm_num)]; simpa using h1
  show 1 < (↑√s : ℂ).re ∧ (↑√s : ℂ).im ^ 2 < ((↑√s : ℂ).re - 1) ^ 2
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨hs, ?_⟩
  have : 0 < √s - 1 := by linarith
  nlinarith [mul_pos this this]

lemma re_analytic {K : ℂ → ℂ} {s : ℝ} (h : AnalyticAt ℂ K (s : ℂ)) :
    AnalyticAt ℝ (fun x : ℝ => (K (x : ℂ)).re) s := by
  have h1 : AnalyticAt ℝ K (s : ℂ) := h.restrictScalars
  have h2 : AnalyticAt ℝ (fun x : ℝ => K (x : ℂ)) s :=
    AnalyticAt.comp (g := K) (f := fun x : ℝ => (x : ℂ)) h1 (Complex.ofRealCLM.analyticAt s)
  exact AnalyticAt.comp (g := fun z : ℂ => z.re) (Complex.reCLM.analyticAt _) h2

lemma normsq_analytic (z : ℂ) : AnalyticAt ℝ (fun w : ℂ => ‖w‖ ^ 2) z := by
  have e : (fun w : ℂ => ‖w‖ ^ 2) = fun w => (Complex.reCLM w) ^ 2 + (Complex.imCLM w) ^ 2 := by
    funext w; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [e]
  exact ((Complex.reCLM.analyticAt z).pow 2).add ((Complex.imCLM.analyticAt z).pow 2)

lemma P1_fac (t θ : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    0 < t ^ 2 + 1 + 2 * t * sin θ ∧ 0 < 3 - t ^ 2 - 2 * t * sin θ := by
  have hs1 := sin_le_one θ
  have hs2 := neg_one_le_sin θ
  have a : 0 < (1 - t) ^ 2 := by have : 0 < 1 - t := by linarith
                                 positivity
  have b := mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 + sin θ)
  have c := mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 - sin θ)
  have d : 0 < (1 - t) * (3 + t) := mul_pos (by linarith) (by linarith)
  constructor <;> nlinarith

lemma P2_fac (t θ : ℝ) (h1 : 1 < t) :
    0 < t ^ 2 - 2 * t + 5 + (3 - t) * (1 + t) * sin θ ∧
      0 < t ^ 2 + 6 * t - 3 - (3 - t) * (1 + t) * sin θ := by
  have hs1 := sin_le_one θ
  have hs2 := neg_one_le_sin θ
  have e1 : t ^ 2 - 2 * t + 5 + (3 - t) * (1 + t) * sin θ =
      4 * (1 + sin θ) + (1 - sin θ) * (t - 1) ^ 2 := by ring
  have e2 : t ^ 2 + 6 * t - 3 - (3 - t) * (1 + t) * sin θ =
      (1 + sin θ) * ((t + 3) * (t - 1)) + 4 * t * (1 - sin θ) := by ring
  rw [e1, e2]
  have ht : 0 < (t - 1) ^ 2 := by have : 0 < t - 1 := by linarith
                                  positivity
  have ht2 : 0 < (t + 3) * (t - 1) := mul_pos (by linarith) (by linarith)
  constructor
  · rcases le_or_gt 0 (sin θ) with h | h
    · have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - sin θ) ht.le; linarith
    · have := mul_pos (by linarith : (0:ℝ) < 1 - sin θ) ht; linarith
  · rcases le_or_gt (sin θ) 0 with h | h
    · have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 + sin θ) ht2.le
      have := mul_pos (by linarith : (0:ℝ) < 4 * t) (by linarith : (0:ℝ) < 1 - sin θ); linarith
    · have := mul_pos (by linarith : (0:ℝ) < 1 + sin θ) ht2
      have := mul_nonneg (by linarith : (0:ℝ) ≤ 4 * t) (by linarith : (0:ℝ) ≤ 1 - sin θ); linarith

lemma two_inv_sqrt (c a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (c : ℂ) * (((√a : ℝ) : ℂ))⁻¹ * (((√b : ℝ) : ℂ))⁻¹ = ((c / √(a * b) : ℝ) : ℂ) := by
  rw [Real.sqrt_mul ha.le]
  push_cast
  rw [div_eq_mul_inv, mul_inv]
  ring

lemma Jh1_real (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    Jh1 (t : ℂ) = ((∫ θ in (-(π / 2))..(π / 2), 2 / √(P1 t θ) : ℝ) : ℂ) := by
  unfold Jh1
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  obtain ⟨p3, p4⟩ := P1_fac t θ h0 h1
  have e3 : F3 (t : ℂ) θ = ((t ^ 2 + 1 + 2 * t * sin θ : ℝ) : ℂ) := by unfold F3; push_cast; ring
  have e4 : F4 (t : ℂ) θ = ((3 - t ^ 2 - 2 * t * sin θ : ℝ) : ℂ) := by unfold F4; push_cast; ring
  simp only [G1, e3, e4, sqrtC_ofReal _ p3.le, sqrtC_ofReal _ p4.le]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, two_inv_sqrt 2 _ _ p3 p4]
  rfl

lemma Jh2_real (t : ℝ) (h1 : 1 < t) :
    Jh2 (t : ℂ) = ((∫ θ in (-(π / 2))..(π / 2), 4 / √(P2 t θ) : ℝ) : ℂ) := by
  unfold Jh2
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  obtain ⟨p1, p2⟩ := P2_fac t θ h1
  have e1 : F1c (t : ℂ) θ = ((t ^ 2 - 2 * t + 5 + (3 - t) * (1 + t) * sin θ : ℝ) : ℂ) := by
    unfold F1c; push_cast; ring
  have e2 : F2c (t : ℂ) θ = ((t ^ 2 + 6 * t - 3 - (3 - t) * (1 + t) * sin θ : ℝ) : ℂ) := by
    unfold F2c; push_cast; ring
  simp only [G2, e1, e2, sqrtC_ofReal _ p1.le, sqrtC_ofReal _ p2.le]
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, two_inv_sqrt 4 _ _ p1 p2]
  rfl

lemma K1_real (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) : (K1 (s : ℂ)).re = J1 s := by
  have hs : √s < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  rw [K1, sqrtC_ofReal s h0, Jh1_real _ (Real.sqrt_nonneg s) hs, Complex.ofReal_re]
  rfl

lemma K2_real (s : ℝ) (h1 : 1 < s) : (K2 (s : ℂ)).re = J2 s := by
  have hs : 1 < √s := by rw [Real.lt_sqrt (by norm_num)]; simpa using h1
  rw [K2, sqrtC_ofReal s (by linarith), Jh2_real _ hs, Complex.ofReal_re]
  rfl

/-- The analytic density. -/
noncomputable def rho (z : ℂ) : ℝ :=
  if ‖z‖ < 1 then 4 * (K1 ((‖z‖ ^ 2 : ℝ) : ℂ)).re else 4 * (K2 ((‖z‖ ^ 2 : ℝ) : ℂ)).re

lemma rho_analytic : AnalyticOnNhd ℝ rho {z : ℂ | ‖z‖ ≠ 1} := by
  intro z hz
  rcases lt_or_gt_of_ne hz with h | h
  · have hev : (fun w : ℂ => 4 * (K1 ((‖w‖ ^ 2 : ℝ) : ℂ)).re) =ᶠ[nhds z] rho := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
      simp only [rho, if_pos (show ‖w‖ < 1 from hw)]
    refine AnalyticAt.congr ?_ hev
    have hK := K1_analytic (‖z‖ ^ 2) (sq_nonneg _) (by nlinarith [norm_nonneg z])
    exact analyticAt_const.mul (AnalyticAt.comp (g := fun x : ℝ => (K1 (x : ℂ)).re)
      (re_analytic hK) (normsq_analytic z))
  · have hev : (fun w : ℂ => 4 * (K2 ((‖w‖ ^ 2 : ℝ) : ℂ)).re) =ᶠ[nhds z] rho := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
      simp only [rho, if_neg (not_lt.mpr (le_of_lt (show 1 < ‖w‖ from hw)))]
    refine AnalyticAt.congr ?_ hev
    have hK := K2_analytic (‖z‖ ^ 2) (by nlinarith [norm_nonneg z])
    exact analyticAt_const.mul (AnalyticAt.comp (g := fun x : ℝ => (K2 (x : ℂ)).re)
      (re_analytic hK) (normsq_analytic z))

lemma rho_contDiffOn : ContDiffOn ℝ ⊤ rho {z : ℂ | ‖z‖ ≠ 1} :=
  rho_analytic.contDiffOn (isOpen_ne_fun continuous_norm continuous_const).uniqueDiffOn

lemma rho_eq (z : ℂ) (h1 : ‖z‖ ≠ 1) (h3 : ‖z‖ < 3) : rho z = R0 (‖z‖ ^ 2) := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have hs : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rw [rho, if_pos h, K1_real _ (sq_nonneg _) hs, R0, if_pos hs]
  · have hs : 1 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hs9 : ‖z‖ ^ 2 < 9 := by nlinarith [norm_nonneg z]
    rw [rho, if_neg (not_lt.mpr h.le), K2_real _ hs, R0, if_neg (not_lt.mpr hs.le), if_pos hs9]

lemma sqrtC_meas : Measurable sqrtC := by unfold sqrtC; exact measurable_id.pow_const _

lemma Jh1_meas : Measurable Jh1 := by
  have e : Jh1 = fun ζ => ∫ θ in Ioc (-(π / 2)) (π / 2), G1 ζ θ := by
    funext ζ; unfold Jh1; rw [intervalIntegral.integral_of_le (by linarith [pi_pos])]
  rw [e]
  have h3 : Measurable (fun p : ℂ × ℝ => F3 p.1 p.2) :=
    (by unfold F3; fun_prop : Continuous fun p : ℂ × ℝ => F3 p.1 p.2).measurable
  have h4 : Measurable (fun p : ℂ × ℝ => F4 p.1 p.2) :=
    (by unfold F4; fun_prop : Continuous fun p : ℂ × ℝ => F4 p.1 p.2).measurable
  have hm : Measurable (fun p : ℂ × ℝ => G1 p.1 p.2) :=
    (measurable_const.mul (sqrtC_meas.comp h3).inv).mul (sqrtC_meas.comp h4).inv
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma Jh2_meas : Measurable Jh2 := by
  have e : Jh2 = fun ζ => ∫ θ in Ioc (-(π / 2)) (π / 2), G2 ζ θ := by
    funext ζ; unfold Jh2; rw [intervalIntegral.integral_of_le (by linarith [pi_pos])]
  rw [e]
  have h3 : Measurable (fun p : ℂ × ℝ => F1c p.1 p.2) :=
    (by unfold F1c; fun_prop : Continuous fun p : ℂ × ℝ => F1c p.1 p.2).measurable
  have h4 : Measurable (fun p : ℂ × ℝ => F2c p.1 p.2) :=
    (by unfold F2c; fun_prop : Continuous fun p : ℂ × ℝ => F2c p.1 p.2).measurable
  have hm : Measurable (fun p : ℂ × ℝ => G2 p.1 p.2) :=
    (measurable_const.mul (sqrtC_meas.comp h3).inv).mul (sqrtC_meas.comp h4).inv
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma rho_meas : Measurable rho := by
  unfold rho K1 K2
  have hn : Measurable (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (continuous_norm.measurable.pow_const 2)
  refine Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const) ?_ ?_
  · exact measurable_const.mul (Complex.measurable_re.comp ((Jh1_meas.comp sqrtC_meas).comp hn))
  · exact measurable_const.mul (Complex.measurable_re.comp ((Jh2_meas.comp sqrtC_meas).comp hn))


/-! ## Positivity, lower bound, support and blow-up -/

lemma J1_pos (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) : 0 < J1 s := by
  have hs : √s < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  have hP : ∀ θ, 0 < P1 (√s) θ := fun θ => P1_pos _ θ (Real.sqrt_nonneg s) hs
  unfold J1
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · apply Continuous.intervalIntegrable
    exact continuous_const.div (Real.continuous_sqrt.comp (by unfold P1; fun_prop))
      (fun θ => (Real.sqrt_pos.2 (hP θ)).ne')
  · intro θ _; exact div_pos two_pos (Real.sqrt_pos.2 (hP θ))
  · linarith [pi_pos]

lemma J2_pos (s : ℝ) (h1 : 1 < s) : 0 < J2 s := by
  have hs : 1 < √s := by rw [Real.lt_sqrt (by norm_num)]; simpa using h1
  have hP : ∀ θ, 0 < P2 (√s) θ := fun θ => P2_pos _ θ hs
  unfold J2
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · apply Continuous.intervalIntegrable
    exact continuous_const.div (Real.continuous_sqrt.comp (by unfold P2; fun_prop))
      (fun θ => (Real.sqrt_pos.2 (hP θ)).ne')
  · intro θ _; exact div_pos (by norm_num) (Real.sqrt_pos.2 (hP θ))
  · linarith [pi_pos]

lemma R0_pos (s : ℝ) (h0 : 0 ≤ s) (h9 : s < 9) (h1 : s ≠ 1) : 0 < R0 s := by
  unfold R0
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [if_pos h]; have := J1_pos s h0 h; linarith
  · rw [if_neg (not_lt.mpr h.le), if_pos h9]; have := J2_pos s h; linarith

lemma J1_lower (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    Real.log (1 / (1 - t)) / √2 ≤ J1 (t ^ 2) := by
  unfold J1
  rw [Real.sqrt_sq h0.le]
  set δ := 1 - t with hδ
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by linarith
  have hP : ∀ θ, 0 < P1 t θ := fun θ => P1_pos t θ h0.le h1
  have hfc : Continuous (fun θ => 2 / √(P1 t θ)) :=
    continuous_const.div (Real.continuous_sqrt.comp (by unfold P1; fun_prop))
      (fun θ => (Real.sqrt_pos.2 (hP θ)).ne')
  have hpi : (1:ℝ) < π := by linarith [pi_gt_three]
  have step1 : ∫ θ in (-(π / 2) + δ)..(-(π / 2) + 1), 2 / √(P1 t θ) ≤
      ∫ θ in (-(π / 2))..(π / 2), 2 / √(P1 t θ) := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall (fun θ => (div_pos two_pos (Real.sqrt_pos.2 (hP θ))).le)
    · exact hfc.intervalIntegrable _ _
  have step2 : ∫ θ in (-(π / 2) + δ)..(-(π / 2) + 1), (√2)⁻¹ * (θ + π / 2)⁻¹ ≤
      ∫ θ in (-(π / 2) + δ)..(-(π / 2) + 1), 2 / √(P1 t θ) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · apply ContinuousOn.intervalIntegrable
      apply continuousOn_const.mul
      apply ContinuousOn.inv₀ (by fun_prop)
      intro θ hθ
      rw [uIcc_of_le (by linarith)] at hθ
      have := hθ.1
      intro h; linarith
    · exact hfc.intervalIntegrable _ _
    · intro θ hθ
      set φ := θ + π / 2 with hφ
      have hφ1 : δ ≤ φ := by linarith [hθ.1]
      have hφ2 : φ ≤ 1 := by linarith [hθ.2]
      have hφ0 : 0 < φ := by linarith
      have hsin : 1 + sin θ ≤ φ ^ 2 / 2 := by
        have e : sin θ = - cos φ := by rw [hφ, cos_add_pi_div_two]; ring
        have hc := one_sub_sq_div_two_le_cos (x := φ)
        linarith
      set u := t ^ 2 + 1 + 2 * t * sin θ with hu
      have hu0 : 0 ≤ u := (P1_fac t θ h0.le h1).1.le
      have hu1 : u ≤ 2 * φ ^ 2 := by
        have e : u = δ ^ 2 + 2 * t * (1 + sin θ) := by rw [hu, hδ]; ring
        rw [e]
        have h2 : 2 * t * (1 + sin θ) ≤ 2 * 1 * (φ ^ 2 / 2) :=
          mul_le_mul (by linarith) hsin (by linarith [neg_one_le_sin θ]) (by norm_num)
        nlinarith [mul_le_mul hφ1 hφ1 hδ0.le hφ0.le]
      have hP8 : P1 t θ ≤ 8 * φ ^ 2 := by
        have e : P1 t θ = u * (4 - u) := by unfold P1; rw [hu]; ring
        rw [e]
        nlinarith
      have hsq : √(P1 t θ) ≤ 2 * √2 * φ := by
        have e : 2 * √2 * φ = √(8 * φ ^ 2) := by
          rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8), Real.sqrt_sq hφ0.le,
            show (8:ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2 ^ 2),
            Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
        rw [e]; exact Real.sqrt_le_sqrt hP8
      have e : (√2)⁻¹ * φ⁻¹ = 2 / (2 * √2 * φ) := by
        have : 0 < √2 := by positivity
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (hP θ)) hsq
  have step3 : ∫ θ in (-(π / 2) + δ)..(-(π / 2) + 1), (√2)⁻¹ * (θ + π / 2)⁻¹ =
      Real.log (1 / δ) / √2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x => x⁻¹)]
    rw [show -(π / 2) + δ + π / 2 = δ by ring, show -(π / 2) + 1 + π / 2 = 1 by ring,
      integral_inv_of_pos hδ0 one_pos]
    ring
  linarith

lemma J1_large (C : ℝ) : ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ t, 1 - δ < t → t < 1 → C < 4 * J1 (t ^ 2) := by
  have hs2 : 0 < √2 := by positivity
  have hδ1 : Real.exp (-((|C| + 1) * √2 / 4)) < 1 := by
    have : 0 < (|C| + 1) * √2 / 4 := by positivity
    calc Real.exp (-((|C| + 1) * √2 / 4)) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  refine ⟨Real.exp (-((|C| + 1) * √2 / 4)), Real.exp_pos _, hδ1, ?_⟩
  intro t ht1 ht2
  have ht0 : 0 < t := by linarith
  have hlow := J1_lower t ht0 ht2
  have hlog : (|C| + 1) * √2 / 4 < Real.log (1 / (1 - t)) := by
    rw [one_div, Real.log_inv, lt_neg]
    exact (Real.log_lt_iff_lt_exp (by linarith)).2 (by linarith)
  have h2 : (|C| + 1) / 4 < J1 (t ^ 2) := by
    calc (|C| + 1) / 4 = ((|C| + 1) * √2 / 4) / √2 := by field_simp
      _ < Real.log (1 / (1 - t)) / √2 := by gcongr
      _ ≤ J1 (t ^ 2) := hlow
  nlinarith [le_abs_self C]

lemma ae_norm_ne (r : ℝ) : ∀ᵐ z ∂(volume : Measure ℂ), ‖z‖ ≠ r := by
  have e : {z : ℂ | ¬ ‖z‖ ≠ r} = Metric.sphere 0 r := by
    ext z; simp [mem_sphere_zero_iff_norm]
  apply ae_iff.2
  rw [e]
  exact Measure.addHaar_sphere volume 0 r

lemma R0_big (s : ℝ) (h : 9 < s) : R0 s = 0 := by
  unfold R0
  rw [if_neg (by linarith), if_neg (by linarith)]

lemma support_eq : circleTriple.support = Metric.closedBall 0 3 := by
  have hR : Measurable (fun z : ℂ => ENNReal.ofReal (R0 (‖z‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp (R0_meas.comp (continuous_norm.measurable.pow_const 2))
  ext x
  constructor
  · intro hx
    by_contra hn
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
    rw [Measure.mem_support_iff_forall] at hx
    have hU : {z : ℂ | 3 < ‖z‖} ∈ nhds x :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hn
    have h := hx _ hU
    have hms : MeasurableSet {z : ℂ | 3 < ‖z‖} :=
      measurableSet_lt measurable_const continuous_norm.measurable
    rw [meas_eq0, withDensity_apply _ hms] at h
    have hz : ∫⁻ z in {z : ℂ | 3 < ‖z‖}, ENNReal.ofReal (R0 (‖z‖ ^ 2)) = 0 := by
      rw [setLIntegral_congr_fun hms (g := fun _ => 0) (fun z hz => ?_)]
      · simp
      · have hz' : 3 < ‖z‖ := hz
        rw [R0_big _ (by nlinarith), ENNReal.ofReal_zero]
    rw [hz] at h
    exact lt_irrefl _ h
  · intro hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    set η := min (ε / 12) (1 / 2) with hη
    have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
    have hη1 : η ≤ ε / 12 := min_le_left _ _
    have hη2 : η ≤ 1 / 2 := min_le_right _ _
    set y : ℂ := ((1 - η : ℝ) : ℂ) * x with hy
    set r := min (ε / 2) (3 * η) with hr
    have hr0 : 0 < r := lt_min (by positivity) (by positivity)
    have hyx : ‖y - x‖ ≤ 3 * η := by
      rw [hy, show ((1 - η : ℝ) : ℂ) * x - x = ((-η : ℝ) : ℂ) * x by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hη0]
      nlinarith [norm_nonneg x]
    have hyn : ‖y‖ ≤ 3 * (1 - η) := by
      rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith [norm_nonneg x]
    have hsub : Metric.ball y r ⊆ U ∩ Metric.ball 0 3 := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      constructor
      · apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖w - x‖ = ‖(w - y) + (y - x)‖ := by ring_nf
          _ ≤ ‖w - y‖ + ‖y - x‖ := norm_add_le _ _
          _ < ε := by have := min_le_left (ε / 2) (3 * η); linarith
      · rw [Metric.mem_ball, dist_zero_right]
        calc ‖w‖ = ‖(w - y) + y‖ := by ring_nf
          _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
          _ < 3 := by have := min_le_right (ε / 2) (3 * η); linarith
    calc (0 : ℝ≥0∞) < circleTriple (Metric.ball y r) := ?_
      _ ≤ circleTriple U := measure_mono (fun w hw => (hsub hw).1)
    rw [meas_eq0, withDensity_apply _ measurableSet_ball]
    apply pos_iff_ne_zero.2
    intro h0
    rw [lintegral_eq_zero_iff' hR.aemeasurable] at h0
    have hF : ∀ᵐ z ∂(volume.restrict (Metric.ball y r)), False := by
      filter_upwards [h0, ae_restrict_of_ae (ae_norm_ne 1), ae_restrict_mem measurableSet_ball]
        with z hz h1 hzb
      have hz3 : ‖z‖ < 3 := by
        have := (hsub hzb).2; rwa [Metric.mem_ball, dist_zero_right] at this
      have hne : ‖z‖ ^ 2 ≠ 1 := by
        intro h
        apply h1
        exact (pow_left_inj₀ (norm_nonneg z) zero_le_one two_ne_zero).1 (by rw [h, one_pow])
      have := R0_pos (‖z‖ ^ 2) (sq_nonneg _) (by nlinarith [norm_nonneg z]) hne
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hz
      linarith
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hF
    exact (Metric.measure_ball_pos volume y hr0).ne' hF

lemma blowup (z : ℂ) (hz : ‖z‖ = 1) (ε : ℝ) (hε : 0 < ε) (C : NNReal) :
    ¬ (circleTriple.restrict (Metric.ball z ε) ≤ (C : ℝ≥0∞) • (volume : Measure ℂ)) := by
  intro hle
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := J1_large ((C : ℝ) + 1)
  set E : Set ℂ := Metric.ball z ε ∩ ({w | 1 - δ < ‖w‖} ∩ {w | ‖w‖ < 1}) with hE
  have hEo : IsOpen E := Metric.isOpen_ball.inter
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hEm : MeasurableSet E := hEo.measurableSet
  have hEne : E.Nonempty := by
    set η := min (δ / 2) (ε / 2) with hη
    have hη0 : 0 < η := lt_min (by positivity) (by positivity)
    have hη1 : η ≤ δ / 2 := min_le_left _ _
    have hη2 : η ≤ ε / 2 := min_le_right _ _
    have hn : ‖((1 - η : ℝ) : ℂ) * z‖ = 1 - η := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hz, mul_one]
    refine ⟨((1 - η : ℝ) : ℂ) * z, ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((1 - η : ℝ) : ℂ) * z - z = ((-η : ℝ) : ℂ) * z by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hη0, hz, mul_one]
      linarith
    · show 1 - δ < ‖((1 - η : ℝ) : ℂ) * z‖
      rw [hn]; linarith
    · show ‖((1 - η : ℝ) : ℂ) * z‖ < 1
      rw [hn]; linarith
  have hEpos : 0 < volume E := hEo.measure_pos volume hEne
  have hEfin : volume E < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top
  have h1 := hle E
  rw [Measure.restrict_apply hEm, inter_eq_left.2 inter_subset_left, Measure.smul_apply,
    smul_eq_mul, meas_eq0, withDensity_apply _ hEm] at h1
  have hR : Measurable (fun w : ℂ => ENNReal.ofReal (R0 (‖w‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp (R0_meas.comp (continuous_norm.measurable.pow_const 2))
  have h2 : ENNReal.ofReal ((C : ℝ) + 1) * volume E ≤
      ∫⁻ w in E, ENNReal.ofReal (R0 (‖w‖ ^ 2)) := by
    rw [← setLIntegral_const]
    apply setLIntegral_mono hR
    intro w hw
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨_, hw1, hw2⟩ := hw
    have hw1' : 1 - δ < ‖w‖ := hw1
    have hw2' : ‖w‖ < 1 := hw2
    have hs : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    rw [R0, if_pos hs]
    exact (hδ ‖w‖ hw1' hw2').le
  have h3 := h2.trans h1
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one,
    ENNReal.ofReal_coe_nnreal] at h3
  have h4 : (C : ℝ≥0∞) * volume E + volume E ≤ (C : ℝ≥0∞) * volume E + 0 := by
    rw [add_zero]
    calc (C : ℝ≥0∞) * volume E + volume E = ((C : ℝ≥0∞) + 1) * volume E := by ring
      _ ≤ (C : ℝ≥0∞) * volume E := h3
  have h5 := ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top ENNReal.coe_ne_top hEfin.ne) h4
  exact absurd (le_antisymm h5 zero_le) hEpos.ne'

theorem main_proof :
    circleTriple.support = Metric.closedBall (0 : ℂ) 3 ∧
    (∃ ρ : ℂ → ℝ, Measurable ρ ∧ ContDiffOn ℝ ⊤ ρ {z : ℂ | ‖z‖ ≠ 1} ∧
      circleTriple = ((volume : Measure ℂ).withDensity
        (fun z => ENNReal.ofReal (ρ z))).restrict (Metric.closedBall 0 3)) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∀ ε : ℝ, 0 < ε → ∀ C : NNReal,
      ¬ (circleTriple.restrict (Metric.ball z ε) ≤
        (C : ℝ≥0∞) • (volume : Measure ℂ)) := by
  refine ⟨support_eq, ⟨rho, rho_meas, rho_contDiffOn, ?_⟩, fun z hz ε hε C => blowup z hz ε hε C⟩
  rw [meas_eq0, restrict_withDensity measurableSet_closedBall,
    ← withDensity_indicator measurableSet_closedBall]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_norm_ne 1, ae_norm_ne 3] with z h1 h3
  by_cases hz : ‖z‖ < 3
  · rw [indicator_of_mem (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.le),
      rho_eq z h1 hz]
  · have hz' : 3 < ‖z‖ := lt_of_le_of_ne (not_lt.1 hz) (Ne.symm h3)
    rw [indicator_of_notMem (by rw [Metric.mem_closedBall, dist_zero_right]; linarith),
      R0_big _ (by nlinarith), ENNReal.ofReal_zero]

end OMA.P_mo_100739

theorem OMA.solution : type_of% @OMA.S_mo_100739.main := by
  exact OMA.P_mo_100739.main_proof
