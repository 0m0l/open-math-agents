import OMAStatements.S_mo_228950
import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace OMA.Aux228950

lemma phi_hasDeriv (z : ℝ) : HasDerivAt (fun z => -gaussianPDFReal 0 1 z) (z * gaussianPDFReal 0 1 z) z := by
  unfold gaussianPDFReal
  have h1 : HasDerivAt (fun z : ℝ => -(z - 0) ^ 2 / (2 * ((1:ℝ≥0):ℝ))) (-z) z := by
    have := ((((hasDerivAt_id z).sub_const 0).pow 2).neg.div_const (2 * ((1:ℝ≥0):ℝ)))
    convert! this using 1
    simp; ring
  have := ((h1.exp).const_mul (√(2 * Real.pi * ((1:ℝ≥0):ℝ)))⁻¹).neg
  convert! this using 1
  ring

lemma phi_eq (z : ℝ) : z * gaussianPDFReal 0 1 z
    = (√(2 * Real.pi))⁻¹ * (z * Real.exp (-(1/2) * z ^ 2)) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [show -z ^ 2 / 2 = -(1/2) * z ^ 2 by ring]; ring

lemma phi_int : Integrable (fun z => z * gaussianPDFReal 0 1 z) := by
  simp_rw [phi_eq]
  exact (integrable_mul_exp_neg_mul_sq (by norm_num)).const_mul _

lemma phi_even (z : ℝ) : gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := by
  simp [gaussianPDFReal]

lemma phi_top : Tendsto (fun z => -gaussianPDFReal 0 1 z) atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => Real.exp (-(z ^ 2 / 2))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_neg_atTop_nhds_zero.comp
    exact (tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
  have := (h.const_mul (√(2 * Real.pi))⁻¹).neg
  simp only [mul_zero, neg_zero] at this
  refine this.congr fun z => ?_
  unfold gaussianPDFReal; simp; ring_nf; simp

lemma phi_bot : Tendsto (fun z => -gaussianPDFReal 0 1 z) atBot (𝓝 0) := by
  have := phi_top.comp tendsto_neg_atBot_atTop
  refine this.congr fun z => ?_
  simp [phi_even]

lemma sign_meas (c : ℝ) : Measurable (fun z : ℝ => (SignType.sign (z - c) : ℝ)) := by
  have : (fun z : ℝ => (SignType.sign (z - c) : ℝ)) = fun z => if c < z then 1 else if z < c then -1 else 0 := by
    ext z; rcases lt_trichotomy z c with h | h | h
    · simp [sign_neg (sub_neg.2 h), h, h.not_gt]
    · simp [h]
    · simp [sign_pos (sub_pos.2 h), h]
  rw [this]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma gsign (c : ℝ) : ∫ z, (SignType.sign (z - c) : ℝ) * z ∂(gaussianReal 0 1)
    = 2 * gaussianPDFReal 0 1 c := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hI : Integrable (fun z => gaussianPDFReal 0 1 z • ((SignType.sign (z - c) : ℝ) * z)) := by
    have hm := sign_meas c
    refine phi_int.norm.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    simp only [smul_eq_mul, norm_mul]
    have : ‖(SignType.sign (z - c) : ℝ)‖ ≤ 1 := by
      rcases SignType.sign (z-c) <;> simp
    nlinarith [norm_nonneg (gaussianPDFReal 0 1 z), norm_nonneg z, mul_nonneg (norm_nonneg (gaussianPDFReal 0 1 z)) (norm_nonneg z)]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hI.integrableOn hI.integrableOn]
  have h1 : ∫ z in Ioi c, gaussianPDFReal 0 1 z • ((SignType.sign (z - c) : ℝ) * z) = gaussianPDFReal 0 1 c := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun z => z * gaussianPDFReal 0 1 z)]
    · rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => phi_hasDeriv z) phi_int.integrableOn phi_top]; simp
    · intro z hz
      simp only [mem_Ioi] at hz
      simp [sign_pos (sub_pos.2 hz)]; ring
  have h2 : ∫ z in Iic c, gaussianPDFReal 0 1 z • ((SignType.sign (z - c) : ℝ) * z) = gaussianPDFReal 0 1 c := by
    rw [integral_Iic_eq_integral_Iio, setIntegral_congr_fun measurableSet_Iio (g := fun z => -(z * gaussianPDFReal 0 1 z)),
      ← integral_Iic_eq_integral_Iio, integral_neg]
    · rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun z _ => phi_hasDeriv z) phi_int.integrableOn phi_bot]; simp
    · intro z hz
      simp only [mem_Iio] at hz
      simp [sign_neg (sub_neg.2 hz)]; ring
  rw [h1, h2]; ring

lemma gauss_abs_deriv (a s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun s => ∫ z, |a + s * z| ∂(gaussianReal 0 1)) (2 * gaussianPDFReal 0 1 (a / s)) s := by
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := IsGaussian.integrable_id
  have := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := gaussianReal 0 1) (F := fun s z => |a + s * z|)
    (F' := fun z => (SignType.sign (z - (-(a/s))) : ℝ) * z) (x₀ := s) (bound := fun z => |z|) (s := univ) univ_mem
    (Eventually.of_forall fun s => by fun_prop) (by exact ((integrable_const a).add (hz.const_mul s)).abs) ?_ ?_ hz.abs ?_).2
  · rw [gsign, phi_even] at this; exact this
  · exact ((sign_meas _).mul measurable_id).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [lipschitzOnWith_univ]
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, Real.coe_nnabs, abs_abs]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [← abs_mul]; apply le_of_eq; congr 1; ring
  · have hna : ∀ᵐ z ∂(gaussianReal 0 1), z ≠ -(a/s) := by
      rw [ae_iff]
      have : {z : ℝ | ¬ z ≠ -(a/s)} = {-(a/s)} := by ext; simp
      rw [this]
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact measure_singleton _
    filter_upwards [hna] with z hz
    have hne : a + s * z ≠ 0 := by
      intro h; apply hz; field_simp; linarith
    have h1 : HasDerivAt (fun s => a + s * z) z s := by
      simpa using ((hasDerivAt_id s).mul_const z).const_add a
    have := (hasDerivAt_abs hne).comp s h1
    have e : SignType.sign (a + s * z) = SignType.sign (z - (-(a/s))) := by
      have : a + s * z = s * (z - (-(a/s))) := by field_simp; ring
      rw [this, sign_mul, sign_pos hs, one_mul]
    rw [e] at this; exact this

lemma gauss_abs_cont (a : ℝ) : Continuous (fun s => ∫ z, |a + s * z| ∂(gaussianReal 0 1)) := by
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := IsGaussian.integrable_id
  rw [continuous_iff_continuousAt]; intro s0
  refine continuousAt_of_dominated (bound := fun z => |a| + (|s0|+1) * |z|) (Eventually.of_forall fun s => by fun_prop) ?_
    ((integrable_const _).add (hz.abs.const_mul _)) (ae_of_all _ fun z => by fun_prop)
  filter_upwards [Metric.ball_mem_nhds s0 one_pos] with s hs
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs, abs_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]; gcongr
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have := abs_sub_abs_le_abs_sub s s0; linarith

lemma gauss_map (y : ℝ) (t : ℝ≥0) : gaussianReal y t = (gaussianReal 0 1).map (fun w => y + √t * w) := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(t:ℝ))
  have h2 := gaussianReal_map_const_add (μ := 0) (v := t) y
  have e : (NNReal.mk (√(t:ℝ) ^ 2) (sq_nonneg _)) * 1 = t := by
    ext; simp
  rw [mul_zero] at h1
  have h1' : (gaussianReal 0 1).map (fun w => √t * w) = gaussianReal 0 t := by
    rw [h1]; congr 1
  rw [show (fun w : ℝ => y + √t * w) = (fun w => y + w) ∘ (fun w => √t * w) from rfl, ← Measure.map_map (by fun_prop) (by fun_prop), h1', h2, zero_add]

/-- Gaussian kernel -/
noncomputable def Q (f : ℝ → ℝ) (y r : ℝ) : ℝ := ∫ w, f (y + √r * w) ∂(gaussianReal 0 1)

lemma Q_eq (f : ℝ → ℝ) (hf : Measurable f) (y r : ℝ) : Q f y r = ∫ w, f w ∂(gaussianReal y r.toNNReal) := by
  rw [gauss_map, integral_map (by fun_prop) (by fun_prop)]
  unfold Q
  rcases le_total 0 r with h | h
  · rw [Real.coe_toNNReal _ h]
  · rw [Real.toNNReal_of_nonpos h, Real.sqrt_eq_zero_of_nonpos h]; simp

lemma gauss_abs (y z : ℝ) (t : ℝ) (ht : 0 ≤ t) : Q (fun w => |w - z|) y t
    = |y - z| + ∫ r in (0:ℝ)..t, gaussianPDFReal y r.toNNReal z ∧
    IntervalIntegrable (fun r => gaussianPDFReal y r.toNNReal z) volume 0 t := by
  unfold Q
  set g := fun s => ∫ w, |(y - z) + s * w| ∂(gaussianReal 0 1) with hg
  have hcont : Continuous (fun r : ℝ => g (√r)) := (gauss_abs_cont (y-z)).comp Real.continuous_sqrt
  have hder : ∀ r ∈ Ioo (0:ℝ) t, HasDerivAt (fun r : ℝ => g (√r)) (gaussianPDFReal y r.toNNReal z) r := by
    intro r hr
    have hs : 0 < √r := Real.sqrt_pos.2 hr.1
    have := (gauss_abs_deriv (y-z) (√r) hs).comp r (Real.hasDerivAt_sqrt hr.1.ne')
    convert! this using 1
    unfold gaussianPDFReal
    rw [Real.coe_toNNReal _ hr.1.le, Real.sqrt_mul (by positivity) r]
    have e : -(z - y) ^ 2 / (2 * r) = -((y - z) / √r - 0) ^ 2 / (2 * ((1:ℝ≥0):ℝ)) := by
      rw [sub_zero, div_pow, Real.sq_sqrt hr.1.le]; simp; field_simp; ring
    rw [e]; simp only [NNReal.coe_one, mul_one]; field_simp
  have hii := intervalIntegral.intervalIntegrable_deriv_of_nonneg (a := 0) (b := t) hcont.continuousOn
    (g' := fun r => gaussianPDFReal y r.toNNReal z) (by rw [min_eq_left ht, max_eq_right ht]; exact hder) (fun x _ => gaussianPDFReal_nonneg _ _ _)
  refine ⟨?_, hii⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont.continuousOn hder hii]
  simp only [hg, Real.sqrt_zero, zero_mul, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [add_sub_cancel]; congr 1; ext w; congr 1; ring

/-! ### heat formula for one-dimensional potentials -/
structure Good (q : ℝ → ℝ) (C R : ℝ) : Prop where
  meas : Measurable q
  nn : ∀ z, 0 ≤ q z
  le : ∀ z, q z ≤ C
  supp : ∀ z, R < |z| → q z = 0

noncomputable def hh (q : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z, |y - z| * q z

lemma Good.int {q C R} (h : Good q C R) : Integrable q := by
  have : Integrable (Set.indicator (Icc (-R) R) (fun _ => C)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (by simp)
  refine this.mono' h.meas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (h.nn z)]
  by_cases hz : R < |z|
  · rw [h.supp z hz]; apply Set.indicator_nonneg; intro _ _; exact (h.nn z).trans (h.le z)
  · rw [Set.indicator_of_mem (by rw [mem_Icc, ← abs_le]; linarith)]; exact h.le z

lemma Good.int' {q C R} (h : Good q C R) : Integrable (fun z => |z| * q z) := by
  refine (h.int.const_mul |R|).mono' (by have := h.meas; fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (h.nn z))]
  by_cases hz : R < |z|
  · simp [h.supp z hz]
  · exact mul_le_mul_of_nonneg_right ((not_lt.1 hz).trans (le_abs_self _)) (h.nn z)

lemma Good.int2 {q C R} (h : Good q C R) (y : ℝ) : Integrable (fun z => |y - z| * q z) := by
  refine ((h.int.const_mul |y|).add h.int').mono' (by have := h.meas; fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (h.nn z))]
  simp only [Pi.add_apply]
  nlinarith [abs_sub y z, h.nn z]

lemma hh_lip {q C R} (h : Good q C R) (x y : ℝ) : |hh q x - hh q y| ≤ |x - y| * ∫ z, q z := by
  unfold hh
  rw [← integral_sub (h.int2 x) (h.int2 y), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (((h.int2 x).sub (h.int2 y)).abs) (h.int.const_mul _) fun z => ?_)
  simp only
  rw [← sub_mul, abs_mul, abs_of_nonneg (h.nn z)]
  refine mul_le_mul_of_nonneg_right ?_ (h.nn z)
  have := abs_abs_sub_abs_le_abs_sub (x - z) (y - z)
  simpa using this

lemma hh_cont {q C R} (h : Good q C R) : Continuous (hh q) := by
  have : LipschitzWith (Real.toNNReal (∫ z, q z)) (hh q) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (integral_nonneg h.nn), mul_comm]
    exact hh_lip h x y
  exact this.continuous

lemma gint : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := IsGaussian.integrable_id

lemma heat {q C R} (h : Good q C R) (y t : ℝ) (ht : 0 ≤ t) :
    Q (hh q) y t = hh q y + ∫ r in (0:ℝ)..t, Q q y r := by
  have hq := h.meas
  have I1 : Integrable (fun p : ℝ × ℝ => |y + √t * p.1 - p.2| * q p.2) ((gaussianReal 0 1).prod volume) := by
    have i1 : Integrable (fun w : ℝ => |y + √t * w|) (gaussianReal 0 1) :=
      ((integrable_const y).add (gint.const_mul _)).abs
    have i2 := (i1.mul_prod h.int).add ((integrable_const (1:ℝ) (μ := gaussianReal 0 1)).mul_prod h.int')
    refine i2.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (h.nn _))]
    simp only [Pi.add_apply]
    nlinarith [abs_sub (y + √t * p.1) p.2, h.nn p.2]
  have e1 : Q (hh q) y t = ∫ z, Q (fun w => |w - z|) y t * q z := by
    unfold Q hh
    rw [integral_integral_swap (f := fun w z => |y + √t * w - z| * q z) I1]
    congr 1; ext z; rw [integral_mul_const]
  have mm : Measurable (fun p : ℝ × ℝ => gaussianPDFReal y p.2.toNNReal p.1 * q p.1) := by
    have : Measurable (fun p : ℝ × ℝ => gaussianPDFReal y p.2.toNNReal p.1) := by
      unfold gaussianPDFReal; fun_prop
    fun_prop
  have key : ∀ z, ∫ r in (0:ℝ)..t, gaussianPDFReal y r.toNNReal z = Q (fun w => |w - z|) y t - |y - z| := by
    intro z; rw [(gauss_abs y z t ht).1]; ring
  have I2 : Integrable (fun p : ℝ × ℝ => gaussianPDFReal y p.2.toNNReal p.1 * q p.1) (volume.prod (volume.restrict (Ioc 0 t))) := by
    rw [integrable_prod_iff mm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z => by simpa using ((gauss_abs y z t ht).2.1).mul_const (q z), ?_⟩
    have : ∀ z, ∫ r in Ioc 0 t, ‖gaussianPDFReal y r.toNNReal z * q z‖ = (Q (fun w => |w - z|) y t - |y - z|) * q z := by
      intro z
      rw [← key, intervalIntegral.integral_of_le ht, ← integral_mul_const]
      congr 1; ext r
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (h.nn _))]
    simp only [this]
    have hk : ∀ z, Q (fun w => |w - z|) y t - |y - z| ≤ ∫ w, |√t * w| ∂(gaussianReal 0 1) := by
      intro z
      unfold Q
      rw [sub_le_iff_le_add]
      have : |y - z| = ∫ w, |y - z| ∂(gaussianReal 0 1) := by simp
      rw [this, ← integral_add ((gint.const_mul _).abs) (integrable_const _)]
      refine integral_mono (((integrable_const y).add (gint.const_mul _)).sub (integrable_const z)).abs (((gint.const_mul _).abs).add (integrable_const _)) fun w => ?_
      simp only
      have := abs_add_le (√t * w) (y - z)
      rwa [show √t * w + (y - z) = y + √t * w - z by ring] at this
    have hk0 : ∀ z, 0 ≤ Q (fun w => |w - z|) y t - |y - z| := by
      intro z; rw [← key]; exact intervalIntegral.integral_nonneg ht fun r _ => gaussianPDFReal_nonneg _ _ _
    refine (h.int.const_mul (∫ w, |√t * w| ∂(gaussianReal 0 1))).mono' ?_ (ae_of_all _ fun z => ?_)
    · simp only [← this]
      exact (mm.norm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 t))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hk0 z) (h.nn z))]
      exact mul_le_mul_of_nonneg_right (hk z) (h.nn z)
  have e2 : ∫ z, (Q (fun w => |w - z|) y t) * q z = hh q y + ∫ z, ∫ r in Ioc 0 t, gaussianPDFReal y r.toNNReal z * q z := by
    unfold hh
    rw [← integral_add (h.int2 y) I2.integral_prod_left]
    congr 1; ext z
    simp only
    rw [integral_mul_const, ← intervalIntegral.integral_of_le ht, key]; ring
  rw [e1, e2, integral_integral_swap (f := fun (z r : ℝ) => gaussianPDFReal y r.toNNReal z * q z) I2, intervalIntegral.integral_of_le ht]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [Q_eq q hq, integral_gaussianReal_eq_integral_smul (by simpa using hr.1)]
  rfl

/-! ### optional stopping -/
section stop
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

noncomputable def Fil (hm : ∀ t, Measurable (B t)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural B (fun t => (hm t).stronglyMeasurable)

def WST (F : Filtration ℝ≥0 mΩ) (θ : Ω → ℝ≥0) : Prop := ∀ u, MeasurableSet[F u] {ω | θ ω < u}

noncomputable def grid (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌊t * ((n:ℝ≥0)+1)⌋₊ : ℝ≥0) + 1) / ((n:ℝ≥0)+1)

lemma grid_tendsto (t : ℝ≥0) : Tendsto (fun n => grid n t) atTop (𝓝 t) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ≥0) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => t + 1 / ((n:ℝ≥0) + 1)) atTop (𝓝 t) := by simpa using h0.const_add t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => ?_) (fun n => ?_)
  · simp only [grid]; rw [le_div_iff₀ (by positivity)]; exact (Nat.lt_floor_add_one _).le
  · simp only [grid]; rw [add_div]; gcongr
    rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)

lemma grid_le (n : ℕ) (t u : ℝ≥0) : grid n t ≤ u ↔ t < (⌊u * ((n:ℝ≥0)+1)⌋₊ : ℝ≥0) / ((n:ℝ≥0)+1) := by
  rw [grid, div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity), ← Nat.floor_lt (by positivity), ← Nat.cast_add_one,
    ← Nat.le_floor_iff (by positivity)]
  exact Nat.succ_le_iff

lemma os {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) (hMc : ∀ ω, Continuous fun u => M u ω)
    {θ : Ω → ℝ≥0} (hθ : WST F θ) {U : ℝ≥0} (hU : ∀ ω, θ ω ≤ U) :
    Integrable (fun ω => M (θ ω) ω) P ∧ ∫ ω, M (θ ω) ω ∂P = ∫ ω, M 0 ω ∂P := by
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => (grid n (θ ω) : ℝ≥0)
  have hst : ∀ n, IsStoppingTime F (τ n) := by
    intro n u
    simp only [τ, WithTop.coe_le_coe, grid_le]
    refine F.mono ?_ _ (hθ _)
    rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
  have hle : ∀ n ω, τ n ω ≤ ((U + 1 : ℝ≥0) : WithTop ℝ≥0) := by
    intro n ω
    simp only [τ, WithTop.coe_le_coe, grid]
    rw [add_div]; gcongr
    · rw [div_le_iff₀ (by positivity)]; exact (Nat.floor_le (by positivity)).trans (by gcongr; exact hU ω)
    · rw [div_le_one (by positivity)]; simp
  have hcr : ∀ n, (range (τ n)).Countable := by
    intro n
    refine (countable_range (fun k : ℕ => ((((k:ℝ≥0) + 1) / ((n:ℝ≥0)+1) : ℝ≥0) : WithTop ℝ≥0))).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨⌊θ ω * ((n:ℝ≥0)+1)⌋₊, rfl⟩
  have hce := fun n => hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hst n) (hle n) (hcr n)
  have hui : UniformIntegrable (fun n => stoppedValue M (τ n)) 1 P :=
    ((hM.integrable (U+1)).uniformIntegrable_condExp (fun n => (hst n).measurableSpace_le)).ae_eq
      (fun n => (hce n).symm)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => stoppedValue M (τ n) ω) atTop (𝓝 (M (θ ω) ω)) := by
    refine ae_of_all _ fun ω => ?_
    exact ((hMc ω).tendsto (θ ω)).comp (grid_tendsto (θ ω))
  have hL := hui.memLp_of_ae_tendsto hlim
  have hInt := memLp_one_iff_integrable.1 hL
  refine ⟨hInt, ?_⟩
  have ht := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hui.1 hL hui.2.1 hlim
  have hT := tendsto_integral_of_L1' _ hInt.1 (Eventually.of_forall fun n => memLp_one_iff_integrable.1 (hui.memLp n)) ht
  refine tendsto_nhds_unique hT ?_
  refine tendsto_const_nhds.congr fun n => ?_
  rw [integral_congr_ae (hce n), integral_condExp, ← integral_condExp (F.le 0) (f := M (U+1)), integral_congr_ae (hM.2 0 (U+1) zero_le)]
end stop

section mart
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

structure BM (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  hB : IsBrownianReal B P
  hm : ∀ t, Measurable (B t)
  hc : ∀ ω, Continuous (fun t => B t ω)

variable (b : BM B P)
include b

lemma BM.indep (s r : ℝ≥0) {G : Set Ω} (hG : MeasurableSet[Fil b.hm s] G) :
    IndepFun (fun ω => (B s ω, G.indicator (fun _ => (1:ℝ)) ω)) (fun ω => B (s + r) ω - B s ω) P := by
  have h := (b.hB.indepFun_shift s).symm
  rw [IndepFun_iff_Indep] at h ⊢
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
  · rw [← measurable_iff_comap_le]
    exact (measurable_pi_apply r).comp (comap_measurable (fun ω t => B (s + t) ω - B s ω))
  · rw [← measurable_iff_comap_le]
    have hF : (Fil b.hm s : MeasurableSpace Ω) ≤ MeasurableSpace.comap (fun ω (t : Set.Iic s) => B t ω) inferInstance := by
      refine iSup₂_le fun j hj => ?_
      rw [← measurable_iff_comap_le]
      exact (measurable_pi_apply (⟨j, hj⟩ : Set.Iic s)).comp (comap_measurable (fun ω (t : Set.Iic s) => B t ω))
    have h1 : Measurable[Fil b.hm s] (B s) := by
      rw [measurable_iff_comap_le]; exact le_iSup₂_of_le s le_rfl le_rfl
    exact (h1.mono hF le_rfl).prodMk ((measurable_const.indicator hG).mono hF le_rfl)

lemma BM.cond (x : ℝ) (s r : ℝ≥0) {G : Set Ω} (hG : MeasurableSet[Fil b.hm s] G) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ω => f (x + B (s + r) ω)) P) :
    ∫ ω in G, f (x + B (s + r) ω) ∂P = ∫ ω in G, Q f (x + B s ω) r ∂P := by
  have hG' : MeasurableSet G := (Fil b.hm).le s _ hG
  have hX : Measurable (fun ω => (B s ω, G.indicator (fun _ => (1:ℝ)) ω)) :=
    (b.hm s).prodMk (measurable_const.indicator hG')
  have hY : Measurable (fun ω => B (s + r) ω - B s ω) := (b.hm _).sub (b.hm _)
  have hjoint := (b.indep s r hG).map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hlaw : P.map (fun ω => B (s + r) ω - B s ω) = (gaussianReal 0 1).map (fun w => √r * w) := by
    rw [((b.hB.shift s).hasLaw_eval r).map_eq, gauss_map]; simp
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.2 * f (x + p.1.1 + p.2)
  have hΦ : Measurable Φ := by fun_prop
  have eΦ : ∀ ω, Φ ((B s ω, G.indicator (fun _ => (1:ℝ)) ω), B (s + r) ω - B s ω) = G.indicator (fun ω => f (x + B (s + r) ω)) ω := by
    intro ω
    simp only [Φ]
    rw [show x + B s ω + (B (s + r) ω - B s ω) = x + B (s + r) ω by ring]
    by_cases h : ω ∈ G <;> simp [h]
  have hi' : Integrable Φ ((P.map (fun ω => (B s ω, G.indicator (fun _ => (1:ℝ)) ω))).prod (P.map (fun ω => B (s + r) ω - B s ω))) := by
    rw [← hjoint, integrable_map_measure hΦ.aestronglyMeasurable (hX.prodMk hY).aemeasurable]
    refine (hi.indicator hG').congr (ae_of_all _ fun ω => (eΦ ω).symm)
  have e1 : ∫ ω in G, f (x + B (s + r) ω) ∂P = ∫ p, Φ p ∂((P.map (fun ω => (B s ω, G.indicator (fun _ => (1:ℝ)) ω))).prod (P.map (fun ω => B (s + r) ω - B s ω))) := by
    rw [← hjoint, integral_map (hX.prodMk hY).aemeasurable hΦ.aestronglyMeasurable, ← integral_indicator hG']
    exact integral_congr_ae (ae_of_all _ fun ω => (eΦ ω).symm)
  have : IsProbabilityMeasure (P.map (fun ω => B (s + r) ω - B s ω)) := Measure.isProbabilityMeasure_map hY.aemeasurable
  rw [e1, integral_prod _ hi', integral_map hX.aemeasurable hΦ.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable, ← integral_indicator hG']
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Φ]
  rw [hlaw, integral_map (by fun_prop) (by have : Measurable fun y => f (x + B s ω + y) := by fun_prop
                                           exact (this.const_mul _).aestronglyMeasurable)]
  by_cases h : ω ∈ G <;> simp [h, Q]

omit b in
lemma Q_bd {q : ℝ → ℝ} {C R : ℝ} (h : Good q C R) (y r : ℝ) : 0 ≤ Q q y r ∧ Q q y r ≤ C := by
  refine ⟨integral_nonneg fun _ => h.nn _, ?_⟩
  have hq := h.meas
  have : Q q y r ≤ ∫ w, C ∂(gaussianReal 0 1) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => h.nn _) (integrable_const _) (ae_of_all _ fun _ => h.le _)
  simpa using this

omit b in
lemma Q_meas {q : ℝ → ℝ} (hq : Measurable q) : Measurable (fun p : ℝ × ℝ => Q q p.1 p.2) := by
  unfold Q
  have : Measurable (fun p : (ℝ × ℝ) × ℝ => q (p.1.1 + √p.1.2 * p.2)) := by fun_prop
  exact (this.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)).measurable

lemma BM.adapt (t : ℝ≥0) : Measurable[Fil b.hm t] (B t) := by
  rw [measurable_iff_comap_le]; exact le_iSup₂_of_le t le_rfl le_rfl

/-- joint measurability up to time u -/
lemma BM.jm (u : ℝ≥0) : Measurable[(Fil b.hm u).prod (inferInstance : MeasurableSpace ℝ)] (fun p : Ω × ℝ => B (min p.2.toNNReal u) p.1) := by
  have h := @measurable_uncurry_of_continuous_of_measurable Ω ℝ ℝ≥0 _ _ _ _ _ _ _ _ _ (Fil b.hm u)
    (fun v ω => B (min v u) ω) (fun ω => (b.hc ω).comp (by fun_prop))
    (fun v => (b.adapt _).mono ((Fil b.hm).mono (min_le_right _ _)) le_rfl)
  let _ : MeasurableSpace Ω := Fil b.hm u
  exact h.comp (f := fun p : Ω × ℝ => (p.2.toNNReal, p.1)) (by fun_prop)

lemma BM.jm' : Measurable (fun p : Ω × ℝ => B p.2.toNNReal p.1) := by
  have h := measurable_uncurry_of_continuous_of_measurable b.hc b.hm
  exact h.comp (f := fun p : Ω × ℝ => (p.2.toNNReal, p.1)) (by fun_prop)

lemma BM.int (x : ℝ) (t : ℝ≥0) : Integrable (fun ω => x + B t ω) P := (integrable_const x).add (b.hB.integrable_eval t)

lemma BM.hint {q : ℝ → ℝ} {C R : ℝ} (h : Good q C R) (x : ℝ) (t : ℝ≥0) : Integrable (fun ω => hh q (x + B t ω)) P := by
  refine ((integrable_const |hh q x|).add ((b.hB.integrable_eval t).abs.mul_const (∫ z, q z))).mono'
    ((hh_cont h).measurable.comp (measurable_const.add (b.hm t))).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have := hh_lip h (x + B t ω) x
  simp only [add_sub_cancel_left] at this
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have h2 := abs_sub_abs_le_abs_sub (hh q (x + B t ω)) (hh q x)
  linarith

noncomputable def Mq (B : ℝ≥0 → Ω → ℝ) (q : ℝ → ℝ) (x : ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  hh q (x + B u ω) - ∫ r in (0:ℝ)..u, q (x + B r.toNNReal ω)

lemma BM.path_ii {q : ℝ → ℝ} {C R : ℝ} (h : Good q C R) (x : ℝ) (ω : Ω) (a c : ℝ) :
    IntervalIntegrable (fun r : ℝ => q (x + B r.toNNReal ω)) volume a c := by
  have hq := h.meas
  have : Continuous (fun r : ℝ => B r.toNNReal ω) := (b.hc ω).comp continuous_real_toNNReal
  refine (intervalIntegrable_const (c := C)).mono_fun' (hq.comp (measurable_const.add this.measurable)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  simp only
  rw [Real.norm_of_nonneg (h.nn _)]; exact h.le _

lemma BM.Mq_cont {q : ℝ → ℝ} {C R : ℝ} (h : Good q C R) (x : ℝ) (ω : Ω) : Continuous (fun u => Mq B q x u ω) := by
  unfold Mq
  refine ((hh_cont h).comp (continuous_const.add (b.hc ω))).sub ?_
  exact (intervalIntegral.continuous_primitive (fun a c => b.path_ii h x ω a c) 0).comp NNReal.continuous_coe

lemma BM.I_int {q : ℝ → ℝ} {C R : ℝ} (h : Good q C R) (x : ℝ) (u : ℝ≥0) :
    Integrable (fun p : Ω × ℝ => q (x + B p.2.toNNReal p.1)) (P.prod (volume.restrict (Ioc 0 (u:ℝ)))) := by
  have hq := h.meas
  refine (integrable_const C).mono' (hq.comp (measurable_const.add b.jm')).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (h.nn _)]; exact h.le _

lemma BM.Mq_int {q : ℝ → ℝ} {C R : ℝ} (h : Good q C R) (x : ℝ) (u : ℝ≥0) : Integrable (Mq B q x u) P := by
  refine (b.hint h x u).sub ?_
  simp_rw [intervalIntegral.integral_of_le u.coe_nonneg]
  exact (b.I_int h x u).integral_prod_left

lemma BM.Mq_mart {q : ℝ → ℝ} {C R : ℝ} (h : Good q C R) (x : ℝ) : Martingale (Mq B q x) (Fil b.hm) P := by
  have hq := h.meas
  have had : StronglyAdapted (Fil b.hm) (Mq B q x) := by
    intro u
    refine Measurable.stronglyMeasurable ?_
    refine Measurable.sub ((hh_cont h).measurable.comp (measurable_const.add (b.adapt u))) ?_
    have e : (fun ω => ∫ r in (0:ℝ)..u, q (x + B r.toNNReal ω)) = fun ω => ∫ r in Ioc (0:ℝ) u, q (x + B (min r.toNNReal u) ω) := by
      ext ω
      rw [intervalIntegral.integral_of_le u.coe_nonneg]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
    rw [e]
    have hj := b.jm u
    let _ : MeasurableSpace Ω := Fil b.hm u
    have hj2 : Measurable (fun p : Ω × ℝ => q (x + B (min p.2.toNNReal u) p.1)) := hq.comp (measurable_const.add hj)
    exact (hj2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) u))).measurable
  refine ⟨had, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((Fil b.hm).le s) (b.Mq_int h x t) (fun _ _ _ => (b.Mq_int h x s).integrableOn) ?_ (had s).aestronglyMeasurable).symm
  intro G hG _
  have hG' : MeasurableSet G := (Fil b.hm).le s _ hG
  obtain ⟨d, rfl⟩ := exists_add_of_le hst
  have hI : ∀ u, Integrable (fun ω => ∫ r in (0:ℝ)..(u:ℝ≥0), q (x + B r.toNNReal ω)) P := fun u => by
    simp_rw [intervalIntegral.integral_of_le u.coe_nonneg]
    exact (b.I_int h x u).integral_prod_left
  have hII : Integrable (fun p : Ω × ℝ => q (x + B (s + p.2.toNNReal) p.1)) ((P.restrict G).prod (volume.restrict (Ioc 0 (d:ℝ)))) := by
    have hj : Measurable (fun p : Ω × ℝ => B (s + p.2.toNNReal) p.1) :=
      (measurable_uncurry_of_continuous_of_measurable b.hc b.hm).comp (f := fun p : Ω × ℝ => (s + p.2.toNNReal, p.1)) (by fun_prop)
    refine (integrable_const C).mono' (hq.comp (measurable_const.add hj)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (h.nn _)]; exact h.le _
  have hQI : Integrable (fun p : Ω × ℝ => Q q (x + B s p.1) p.2) ((P.restrict G).prod (volume.restrict (Ioc 0 (d:ℝ)))) := by
    have hj : Measurable (fun p : Ω × ℝ => (x + B s p.1, p.2)) := by have := b.hm s; fun_prop
    refine (integrable_const C).mono' ((Q_meas hq).comp hj).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (Q_bd h _ _).1]; exact (Q_bd h _ _).2
  have e1 : ∫ ω in G, hh q (x + B (s + d) ω) ∂P = (∫ ω in G, hh q (x + B s ω) ∂P) + ∫ ω in G, (∫ r in Ioc (0:ℝ) d, q (x + B (s + r.toNNReal) ω)) ∂P := by
    rw [b.cond x s d hG (hh_cont h).measurable (b.hint h x _)]
    simp_rw [heat h _ _ d.coe_nonneg, intervalIntegral.integral_of_le d.coe_nonneg]
    rw [integral_add (b.hint h x s).integrableOn hQI.integral_prod_left]
    congr 1
    rw [integral_integral_swap (f := fun ω (r:ℝ) => Q q (x + B s ω) r) hQI, integral_integral_swap (f := fun ω (r:ℝ) => q (x + B (s + r.toNNReal) ω)) hII]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    rw [b.cond x s r.toNNReal hG hq, Real.coe_toNNReal _ hr.1.le]
    refine (integrable_const C).mono' (hq.comp (measurable_const.add (b.hm _))).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (h.nn _)]; exact h.le _
  have e2 : ∀ ω, ∫ r in (0:ℝ)..((s + d : ℝ≥0):ℝ), q (x + B r.toNNReal ω) = (∫ r in (0:ℝ)..s, q (x + B r.toNNReal ω)) + ∫ r in Ioc (0:ℝ) d, q (x + B (s + r.toNNReal) ω) := by
    intro ω
    rw [← intervalIntegral.integral_add_adjacent_intervals (b.path_ii h x ω 0 s) (b.path_ii h x ω s _)]
    congr 1
    rw [← intervalIntegral.integral_of_le d.coe_nonneg]
    have : ∫ r in (0:ℝ)..d, q (x + B (s + r.toNNReal) ω) = ∫ r in (0:ℝ)..d, (fun r : ℝ => q (x + B r.toNNReal ω)) (r + s) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le d.coe_nonneg] at hr
      simp only
      rw [Real.toNNReal_add hr.1 s.coe_nonneg, Real.toNNReal_coe, add_comm r.toNNReal]
    rw [this, intervalIntegral.integral_comp_add_right (fun r : ℝ => q (x + B r.toNNReal ω)) (s:ℝ)]
    simp [add_comm]
  simp only [Mq]
  rw [integral_sub (b.hint h x s).integrableOn (hI s).integrableOn, integral_sub (b.hint h x (s+d)).integrableOn (hI (s+d)).integrableOn, e1]
  simp_rw [e2]
  rw [integral_add (hI s).integrableOn hII.integral_prod_left]
  ring

lemma BM.B_mart (x : ℝ) : Martingale (fun t ω => x + B t ω) (Fil b.hm) P := by
  have had : StronglyAdapted (Fil b.hm) (fun t ω => x + B t ω) := fun u => (measurable_const.add (b.adapt u)).stronglyMeasurable
  refine ⟨had, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((Fil b.hm).le s) (b.int x t) (fun _ _ _ => (b.int x s).integrableOn) ?_ (had s).aestronglyMeasurable).symm
  intro G hG _
  obtain ⟨d, rfl⟩ := exists_add_of_le hst
  have := b.cond x s d hG (f := fun z => z) measurable_id (b.int x _)
  rw [this]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Q]
  rw [integral_add (integrable_const _) (gint.const_mul _), integral_const_mul]
  simp
end mart

lemma trim_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} (hm : m ≤ mΩ) {D : Set Ω} (hD : MeasurableSet[m] D) {f g w : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hw : Measurable[m] w)
    (H : ∀ G, MeasurableSet[m] G → G ⊆ D → ∫⁻ ω in G, f ω ∂P ≤ ∫⁻ ω in G, g ω ∂P) :
    ∫⁻ ω in D, f ω * w ω ∂P ≤ ∫⁻ ω in D, g ω * w ω ∂P := by
  have hle : ((P.restrict D).withDensity f).trim hm ≤ ((P.restrict D).withDensity g).trim hm := by
    refine Measure.le_iff.2 fun G hG => ?_
    rw [trim_measurableSet_eq hm hG, trim_measurableSet_eq hm hG, withDensity_apply _ (hm _ hG), withDensity_apply _ (hm _ hG),
      Measure.restrict_restrict (hm _ hG)]
    exact H _ (hG.inter hD) inter_subset_right
  have hw' : Measurable w := hw.mono hm le_rfl
  have e : ∀ f : Ω → ℝ≥0∞, Measurable f → ∫⁻ ω in D, f ω * w ω ∂P = ∫⁻ ω, w ω ∂((P.restrict D).withDensity f).trim hm := by
    intro f hf
    rw [lintegral_trim hm hw, lintegral_withDensity_eq_lintegral_mul (P.restrict D) hf hw']; rfl
  rw [e f hf, e g hg]
  exact lintegral_mono' hle le_rfl


section ito
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

noncomputable def Acc (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (W : ℝ → ℝ≥0∞) (ω : Ω) (u : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Icc 0 (u : ℝ), W (x + B s.toNNReal ω)

noncomputable def ker (x y z : ℝ) : ℝ≥0∞ := if x ≤ z then ENNReal.ofReal (2 * (y - z)) else ENNReal.ofReal (2 * (z - y))

lemma ker_meas (x : ℝ) : Measurable (fun p : ℝ × ℝ => ker x p.1 p.2) := by
  unfold ker
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd) (by fun_prop) (by fun_prop)

noncomputable def bet (q : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, (if x ≤ z then -1 else 1) * q z

lemma ker_real {q C R} (h : Good q C R) (x y : ℝ) :
    Integrable (fun z => |y - z| * q z - |x - z| * q z - (if x ≤ z then (-1:ℝ) else 1) * q z * (y - x)) ∧
    (∀ z, 0 ≤ |y - z| * q z - |x - z| * q z - (if x ≤ z then (-1:ℝ) else 1) * q z * (y - x)) ∧
    ∫ z, (|y - z| * q z - |x - z| * q z - (if x ≤ z then (-1:ℝ) else 1) * q z * (y - x)) = hh q y - hh q x - bet q x * (y - x) := by
  have hm : Measurable (fun z : ℝ => if x ≤ z then (-1:ℝ) else 1) := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hi : Integrable (fun z => (if x ≤ z then (-1:ℝ) else 1) * q z) := by
    refine h.int.mono' (hm.mul h.meas).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (h.nn z)]
    split_ifs <;> simp
  refine ⟨((h.int2 y).sub (h.int2 x)).sub (hi.mul_const (y - x)), ?_, ?_⟩
  · intro z
    split_ifs with hz
    · rw [abs_of_nonpos (by linarith : x - z ≤ 0)]
      nlinarith [h.nn z, mul_nonneg (sub_nonneg.2 (neg_le_abs (y-z))) (h.nn z)]
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - z)]
      nlinarith [h.nn z, mul_nonneg (sub_nonneg.2 (le_abs_self (y-z))) (h.nn z)]
  · unfold hh bet
    have i1 : Integrable (fun z => |y - z| * q z - |x - z| * q z) := (h.int2 y).sub (h.int2 x)
    rw [integral_sub i1 (hi.mul_const _), integral_sub (h.int2 y) (h.int2 x), integral_mul_const]

lemma ker_hh {q C R} (h : Good q C R) (x y : ℝ) :
    ∫⁻ z, ker x y z * ENNReal.ofReal (q z) = ENNReal.ofReal (hh q y - hh q x - bet q x * (y - x)) := by
  have e : ∀ z, ker x y z * ENNReal.ofReal (q z) = ENNReal.ofReal (|y - z| * q z - |x - z| * q z - (if x ≤ z then (-1:ℝ) else 1) * q z * (y - x)) := by
    intro z
    unfold ker
    split_ifs with hz
    · rw [← ENNReal.ofReal_mul' (h.nn z), abs_of_nonpos (by linarith : x - z ≤ 0)]
      rcases le_total y z with hy | hy
      · rw [abs_of_nonpos (by linarith), ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (h.nn z))]
        ring_nf; simp
      · rw [abs_of_nonneg (by linarith)]; ring_nf
    · rw [← ENNReal.ofReal_mul' (h.nn z), abs_of_nonneg (by linarith : 0 ≤ x - z)]
      rcases le_total y z with hy | hy
      · rw [abs_of_nonpos (by linarith)]; ring_nf
      · rw [abs_of_nonneg (by linarith), ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (h.nn z))]
        ring_nf; simp
  simp_rw [e]
  obtain ⟨h1, h2, h3⟩ := ker_real h x y
  rw [← h3, ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ h2)]

variable (b : BM B P)
include b

omit [IsProbabilityMeasure P] b in
lemma WST.meas {F : Filtration ℝ≥0 mΩ} {θ : Ω → ℝ≥0} (h : WST F θ) : Measurable θ :=
  measurable_of_Iio fun u => F.le u _ (h u)

lemma BM.meas_at {θ : Ω → ℝ≥0} (h : Measurable θ) : Measurable (fun ω => B (θ ω) ω) :=
  (measurable_uncurry_of_continuous_of_measurable b.hc b.hm).comp (f := fun ω => (θ ω, ω)) (by fun_prop)

lemma BM.Acc_meas (x : ℝ) {W : ℝ → ℝ≥0∞} (hW : Measurable W) {θ : Ω → ℝ≥0} (h : Measurable θ) :
    Measurable (fun ω => Acc B x W ω (θ ω)) := by
  have e : ∀ ω, Acc B x W ω (θ ω) = ∫⁻ s, (Icc 0 (θ ω : ℝ)).indicator (fun s => W (x + B s.toNNReal ω)) s := fun ω => by
    rw [lintegral_indicator measurableSet_Icc]; rfl
  simp_rw [e]
  have hs : MeasurableSet {p : Ω × ℝ | p.2 ∈ Icc 0 (θ p.1 : ℝ)} := by
    simp only [mem_Icc]
    exact (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop))
  have := (hW.comp (measurable_const.add b.jm' : Measurable fun p : Ω × ℝ => x + B p.2.toNNReal p.1)).indicator hs
  exact this.lintegral_prod_right'

omit [IsProbabilityMeasure P] in
lemma BM.ito_good {q C R} (h : Good q C R) (x : ℝ) {θ : Ω → ℝ≥0} (hθ : WST (Fil b.hm) θ) {U : ℝ≥0} (hU : ∀ ω, θ ω ≤ U) [IsProbabilityMeasure P] :
    ∫⁻ ω, (∫⁻ z, ker x (x + B (θ ω) ω) z * ENNReal.ofReal (q z)) ∂P = ∫⁻ ω, Acc B x (fun z => ENNReal.ofReal (q z)) ω (θ ω) ∂P := by
  have hq := h.meas
  obtain ⟨i1, e1⟩ := os (b.Mq_mart h x) (b.Mq_cont h x) hθ hU
  obtain ⟨i2, e2⟩ := os (b.B_mart x) (fun ω => continuous_const.add (b.hc ω)) hθ hU
  have h0 := b.hB.eval_zero_ae_eq_zero
  have e1' : ∫ ω, Mq B q x 0 ω ∂P = hh q x := by
    rw [integral_congr_ae (g := fun _ => hh q x)]
    · simp
    · filter_upwards [h0] with ω hω; simp [Mq, hω]
  have e2' : ∫ ω, x + B 0 ω ∂P = x := by
    rw [integral_congr_ae (g := fun _ => x)]
    · simp
    · filter_upwards [h0] with ω hω; simp [hω]
  rw [e1'] at e1; rw [e2'] at e2
  set I : Ω → ℝ := fun ω => ∫ r in (0:ℝ)..θ ω, q (x + B r.toNNReal ω) with hI
  have hA : ∀ ω, Acc B x (fun z => ENNReal.ofReal (q z)) ω (θ ω) = ENNReal.ofReal (I ω) := by
    intro ω
    unfold Acc
    simp only [hI]
    rw [intervalIntegral.integral_of_le (θ ω).coe_nonneg, ← restrict_Ioc_eq_restrict_Icc, ofReal_integral_eq_lintegral_ofReal (b.path_ii h x ω _ _).1 (ae_of_all _ fun _ => h.nn _)]
  have hI0 : ∀ ω, 0 ≤ I ω := fun ω => intervalIntegral.integral_nonneg (θ ω).coe_nonneg fun _ _ => h.nn _
  have hIm : Measurable I := by
    have : I = fun ω => (Acc B x (fun z => ENNReal.ofReal (q z)) ω (θ ω)).toReal := by
      ext ω; rw [hA, ENNReal.toReal_ofReal (hI0 ω)]
    rw [this]; exact (b.Acc_meas x (by fun_prop) hθ.meas).ennreal_toReal
  have hIi : Integrable I P := by
    refine (integrable_const (C * U)).mono' hIm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have hC : 0 ≤ C := (h.nn 0).trans (h.le 0)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (θ ω : ℝ)) (f := fun r : ℝ => q (x + B r.toNNReal ω)) (C := C)
      (fun r _ => by rw [Real.norm_of_nonneg (h.nn _)]; exact h.le _)
    refine this.trans ?_
    rw [sub_zero, abs_of_nonneg (θ ω).coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hU ω) hC
  have hhi : Integrable (fun ω => hh q (x + B (θ ω) ω)) P := by
    refine (i1.add hIi).congr (ae_of_all _ fun ω => ?_)
    simp [Mq, hI]
  have e3 : ∫ ω, hh q (x + B (θ ω) ω) ∂P = hh q x + ∫ ω, I ω ∂P := by
    rw [← e1, ← integral_add i1 hIi]
    congr 1; ext ω; simp [Mq, hI]
  simp_rw [ker_hh h, hA]
  have hdi : Integrable (fun ω => hh q (x + B (θ ω) ω) - hh q x - bet q x * (x + B (θ ω) ω - x)) P :=
    (hhi.sub (integrable_const _)).sub ((i2.sub (integrable_const x)).const_mul _)
  have hd0 : ∀ y, 0 ≤ hh q y - hh q x - bet q x * (y - x) := by
    intro y
    obtain ⟨h1, h2, h3⟩ := ker_real h x y
    rw [← h3]; exact integral_nonneg h2
  rw [← ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ fun ω => hd0 _), ← ofReal_integral_eq_lintegral_ofReal hIi (ae_of_all _ hI0)]
  congr 1
  have j1 : Integrable (fun ω => hh q (x + B (θ ω) ω) - hh q x) P := hhi.sub (integrable_const _)
  have j2 : Integrable (fun ω => x + B (θ ω) ω - x) P := i2.sub (integrable_const x)
  rw [integral_sub j1 (j2.const_mul _), integral_sub hhi (integrable_const _), integral_const_mul, integral_sub i2 (integrable_const _), e3, e2]
  simp

noncomputable def trunc (W : ℝ → ℝ≥0∞) (n : ℕ) (z : ℝ) : ℝ := if |z| ≤ n then (min (W z) n).toReal else 0

omit b [IsProbabilityMeasure P] mΩ in
lemma trunc_good {W : ℝ → ℝ≥0∞} (hW : Measurable W) (n : ℕ) : Good (trunc W n) n n where
  meas := by
    unfold trunc
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  nn z := by unfold trunc; split_ifs <;> positivity
  le z := by
    unfold trunc; split_ifs
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (by simp)
    · positivity
  supp z hz := by unfold trunc; rw [if_neg (not_le.2 hz)]

omit b [IsProbabilityMeasure P] mΩ in
lemma trunc_of (W : ℝ → ℝ≥0∞) (n : ℕ) (z : ℝ) : ENNReal.ofReal (trunc W n z) = if |z| ≤ n then min (W z) n else 0 := by
  unfold trunc
  split_ifs
  · rw [ENNReal.ofReal_toReal]; exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  · simp

omit b [IsProbabilityMeasure P] mΩ in
lemma trunc_mono (W : ℝ → ℝ≥0∞) (z : ℝ) : Monotone fun n => ENNReal.ofReal (trunc W n z) := by
  intro n m hnm
  simp only [trunc_of]
  have : (n:ℝ) ≤ m := by exact_mod_cast hnm
  split_ifs with h1 h2
  · exact min_le_min_left _ (by exact_mod_cast hnm)
  · exact absurd (h1.trans this) h2
  · simp
  · simp

omit b [IsProbabilityMeasure P] mΩ in
lemma trunc_sup (W : ℝ → ℝ≥0∞) (z : ℝ) : ⨆ n, ENNReal.ofReal (trunc W n z) = W z := by
  refine le_antisymm (iSup_le fun n => ?_) ?_
  · rw [trunc_of]; split_ifs <;> simp
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hc)
    obtain ⟨m, hm⟩ := exists_nat_ge |z|
    refine lt_of_lt_of_le ?_ (le_iSup _ (max n m))
    rw [trunc_of, if_pos (hm.trans (by simp))]
    exact lt_min hc (hn.trans_le (by simp))

lemma BM.ito {W : ℝ → ℝ≥0∞} (hW : Measurable W) (x : ℝ) {θ : Ω → ℝ≥0} (hθ : WST (Fil b.hm) θ) {U : ℝ≥0} (hU : ∀ ω, θ ω ≤ U) :
    ∫⁻ ω, (∫⁻ z, ker x (x + B (θ ω) ω) z * W z) ∂P = ∫⁻ ω, Acc B x W ω (θ ω) ∂P := by
  have hb := b.meas_at hθ.meas
  have hk := ker_meas x
  have hm1 : ∀ n, Measurable (fun z => ENNReal.ofReal (trunc W n z)) := fun n => (trunc_good hW n).meas.ennreal_ofReal
  have e1 : ∀ ω, ∫⁻ z, ker x (x + B (θ ω) ω) z * W z = ⨆ n, ∫⁻ z, ker x (x + B (θ ω) ω) z * ENNReal.ofReal (trunc W n z) := by
    intro ω
    have hkk : Measurable fun z => ker x (x + B (θ ω) ω) z := hk.comp (f := fun z => (x + B (θ ω) ω, z)) (by fun_prop)
    refine Eq.trans ?_ (lintegral_iSup (f := fun n z => ker x (x + B (θ ω) ω) z * ENNReal.ofReal (trunc W n z)) (fun n => hkk.mul (hm1 n)) (fun n m hnm z => mul_le_mul_right (trunc_mono W z hnm) _))
    congr 1; ext z; rw [← ENNReal.mul_iSup, trunc_sup]
  have e2 : ∀ ω, Acc B x W ω (θ ω) = ⨆ n, Acc B x (fun z => ENNReal.ofReal (trunc W n z)) ω (θ ω) := by
    intro ω
    unfold Acc
    have hp : Measurable fun s : ℝ => x + B s.toNNReal ω := measurable_const.add ((b.hc ω).comp continuous_real_toNNReal).measurable
    refine Eq.trans ?_ (lintegral_iSup (f := fun n (s:ℝ) => ENNReal.ofReal (trunc W n (x + B s.toNNReal ω))) (fun n => (hm1 n).comp hp) (fun n m hnm z => trunc_mono W _ hnm))
    congr 1; ext z; rw [trunc_sup]
  simp_rw [e1, e2]
  rw [lintegral_iSup, lintegral_iSup]
  · congr 1; ext n; exact b.ito_good (trunc_good hW n) x hθ hU
  · exact fun n => b.Acc_meas x (hm1 n) hθ.meas
  · intro n m hnm ω; exact lintegral_mono fun s => trunc_mono W _ hnm
  · intro n
    have : Measurable (fun p : Ω × ℝ => ker x (x + B (θ p.1) p.1) p.2 * ENNReal.ofReal (trunc W n p.2)) :=
      (hk.comp (f := fun p : Ω × ℝ => (x + B (θ p.1) p.1, p.2)) ((measurable_const.add (hb.comp measurable_fst)).prodMk measurable_snd)).mul ((hm1 n).comp measurable_snd)
    exact this.lintegral_prod_right'
  · intro n m hnm ω; refine lintegral_mono fun z => ?_
    exact mul_le_mul_right (trunc_mono W z hnm) _

lemma BM.stopG (x : ℝ) {θ : Ω → ℝ≥0} (hθ : WST (Fil b.hm) θ) {U : ℝ≥0} (hU : ∀ ω, θ ω ≤ U) (s : ℝ≥0)
    {G : Set Ω} (hG : MeasurableSet[Fil b.hm s] G) (hs : ∀ ω ∈ G, s ≤ θ ω) :
    ∫ ω in G, x + B (θ ω) ω ∂P = ∫ ω in G, x + B s ω ∂P := by
  classical
  have hG' : MeasurableSet G := (Fil b.hm).le s _ hG
  let θ' : Ω → ℝ≥0 := fun ω => if ω ∈ G then s else θ ω
  have hθ' : WST (Fil b.hm) θ' := by
    intro u
    rcases le_or_gt u s with hus | hus
    · have : {ω | θ' ω < u} = {ω | θ ω < u} := by
        ext ω
        simp only [θ', mem_setOf_eq]
        split_ifs with h
        · exact iff_of_false (not_lt.2 hus) (not_lt.2 (hus.trans (hs ω h)))
        · rfl
      rw [this]; exact hθ u
    · have : {ω | θ' ω < u} = G ∪ {ω | θ ω < u} := by
        ext ω
        simp only [θ', mem_setOf_eq, mem_union]
        split_ifs with h <;> simp [h, hus]
      rw [this]; exact ((Fil b.hm).mono hus.le _ hG).union (hθ u)
  have hU' : ∀ ω, θ' ω ≤ max U s := fun ω => by
    simp only [θ']; split_ifs
    · exact le_max_right _ _
    · exact (hU ω).trans (le_max_left _ _)
  obtain ⟨i1, e1⟩ := os (b.B_mart x) (fun ω => continuous_const.add (b.hc ω)) hθ hU
  obtain ⟨i2, e2⟩ := os (b.B_mart x) (fun ω => continuous_const.add (b.hc ω)) hθ' hU'
  rw [← e1, ← integral_add_compl hG' i1, ← integral_add_compl hG' i2] at e2
  have e3 : ∫ ω in G, x + B (θ' ω) ω ∂P = ∫ ω in G, x + B s ω ∂P :=
    setIntegral_congr_fun hG' fun ω hω => by simp [θ', hω]
  have e4 : ∫ ω in Gᶜ, x + B (θ' ω) ω ∂P = ∫ ω in Gᶜ, x + B (θ ω) ω ∂P :=
    setIntegral_congr_fun hG'.compl fun ω hω => by simp [θ', show ω ∉ G from hω]
  rw [e3, e4] at e2
  linarith

lemma BM.lin_swap (x : ℝ) {W : ℝ → ℝ≥0∞} (hW : Measurable W) {θ : Ω → ℝ≥0} (hθ : Measurable θ) {f : ℝ × Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ s in Icc 0 (θ ω : ℝ), f (s, ω) * W (x + B s.toNNReal ω)) ∂P
      = ∫⁻ s in Ici (0:ℝ), (∫⁻ ω in {ω | s.toNNReal ≤ θ ω}, f (s, ω) * W (x + B s.toNNReal ω) ∂P) := by
  have hs : MeasurableSet {p : Ω × ℝ | p.2 ∈ Icc 0 (θ p.1 : ℝ)} := by
    simp only [mem_Icc]
    exact (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop))
  have hjm := b.jm'
  have hmm : Measurable (fun p : Ω × ℝ => {p : Ω × ℝ | p.2 ∈ Icc 0 (θ p.1 : ℝ)}.indicator (fun p => f (p.2, p.1) * W (x + B p.2.toNNReal p.1)) p) :=
    Measurable.indicator ((hf.comp measurable_swap).mul (hW.comp (measurable_const.add hjm))) hs
  have e1 : ∀ ω, ∫⁻ s in Icc 0 (θ ω : ℝ), f (s, ω) * W (x + B s.toNNReal ω) = ∫⁻ s, {p : Ω × ℝ | p.2 ∈ Icc 0 (θ p.1 : ℝ)}.indicator (fun p => f (p.2, p.1) * W (x + B p.2.toNNReal p.1)) (ω, s) := by
    intro ω; rw [← lintegral_indicator measurableSet_Icc]; rfl
  simp_rw [e1]
  rw [lintegral_lintegral_swap hmm.aemeasurable, ← lintegral_indicator measurableSet_Ici]
  congr 1; ext s
  by_cases h : 0 ≤ s
  · rw [indicator_of_mem (show s ∈ Ici 0 from h), ← lintegral_indicator (measurableSet_le measurable_const hθ)]
    congr 1; ext ω
    simp only [indicator, mem_setOf_eq, mem_Icc, h, true_and, Real.toNNReal_le_iff_le_coe]
  · rw [indicator_of_notMem (show s ∉ Ici 0 from h)]
    simp [indicator, h]

lemma BM.lin1 (x : ℝ) {W : ℝ → ℝ≥0∞} (hW : Measurable W) {θ : Ω → ℝ≥0} (hθ : WST (Fil b.hm) θ) {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ)
    {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (H : ∀ (s : ℝ≥0) G, MeasurableSet[Fil b.hm s] G → (∀ ω ∈ G, s ≤ θ ω) → ∫⁻ ω in G, Φ (x + B s ω) ∂P ≤ ∫⁻ ω in G, g ω ∂P) :
    ∫⁻ ω, Acc B x (fun z => Φ z * W z) ω (θ ω) ∂P ≤ ∫⁻ ω, g ω * Acc B x W ω (θ ω) ∂P := by
  have h1 := b.lin_swap x hW hθ.meas (f := fun p => Φ (x + B p.1.toNNReal p.2)) (hΦ.comp (measurable_const.add (b.jm'.comp measurable_swap)))
  have h2 := b.lin_swap x hW hθ.meas (f := fun p => g p.2) (by fun_prop)
  have e : ∀ ω, g ω * Acc B x W ω (θ ω) = ∫⁻ s in Icc 0 (θ ω : ℝ), g ω * W (x + B s.toNNReal ω) := by
    intro ω
    have hp : Measurable fun s : ℝ => x + B s.toNNReal ω := measurable_const.add ((b.hc ω).comp continuous_real_toNNReal).measurable
    exact (lintegral_const_mul (f := fun s : ℝ => W (x + B s.toNNReal ω)) _ (hW.comp hp)).symm
  simp_rw [e]
  unfold Acc
  rw [h1, h2]
  refine lintegral_mono fun s => ?_
  have hD : MeasurableSet[Fil b.hm s.toNNReal] {ω | s.toNNReal ≤ θ ω} := by
    have := (hθ s.toNNReal).compl
    convert! this using 1; ext ω; simp
  exact trim_le ((Fil b.hm).le _) hD (hΦ.comp (measurable_const.add (b.hm s.toNNReal))) hg (hW.comp (measurable_const.add (b.adapt s.toNNReal)))
    fun G hG hGD => H _ G hG fun ω hω => hGD hω

lemma BM.lin2 (x : ℝ) {W : ℝ → ℝ≥0∞} (hW : Measurable W) {θ : Ω → ℝ≥0} (hθ : WST (Fil b.hm) θ) {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ)
    {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (H : ∀ (s : ℝ≥0) G, MeasurableSet[Fil b.hm s] G → (∀ ω ∈ G, s ≤ θ ω) → ∫⁻ ω in G, g ω ∂P ≤ ∫⁻ ω in G, Φ (x + B s ω) ∂P) :
    ∫⁻ ω, g ω * Acc B x W ω (θ ω) ∂P ≤ ∫⁻ ω, Acc B x (fun z => Φ z * W z) ω (θ ω) ∂P := by
  have h1 := b.lin_swap x hW hθ.meas (f := fun p => Φ (x + B p.1.toNNReal p.2)) (hΦ.comp (measurable_const.add (b.jm'.comp measurable_swap)))
  have h2 := b.lin_swap x hW hθ.meas (f := fun p => g p.2) (by fun_prop)
  have e : ∀ ω, g ω * Acc B x W ω (θ ω) = ∫⁻ s in Icc 0 (θ ω : ℝ), g ω * W (x + B s.toNNReal ω) := by
    intro ω
    have hp : Measurable fun s : ℝ => x + B s.toNNReal ω := measurable_const.add ((b.hc ω).comp continuous_real_toNNReal).measurable
    exact (lintegral_const_mul (f := fun s : ℝ => W (x + B s.toNNReal ω)) _ (hW.comp hp)).symm
  simp_rw [e]
  unfold Acc
  rw [h1, h2]
  refine lintegral_mono fun s => ?_
  have hD : MeasurableSet[Fil b.hm s.toNNReal] {ω | s.toNNReal ≤ θ ω} := by
    have := (hθ s.toNNReal).compl
    convert! this using 1; ext ω; simp
  exact trim_le ((Fil b.hm).le _) hD hg (hΦ.comp (measurable_const.add (b.hm s.toNNReal))) (hW.comp (measurable_const.add (b.adapt s.toNNReal)))
    fun G hG hGD => H _ G hG fun ω hω => hGD hω
end ito

/-! ### the clock and stopping times -/
section clk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

noncomputable def st (E : ℝ≥0 → Set Ω) (U : ℝ≥0) (ω : Ω) : ℝ≥0 := sInf ({v | ω ∈ E v} ∪ {U})

lemma st_le (E : ℝ≥0 → Set Ω) (U : ℝ≥0) (ω : Ω) : st E U ω ≤ U := csInf_le (OrderBot.bddBelow _) (Or.inr rfl)

lemma st_lt {E : ℝ≥0 → Set Ω} {U u : ℝ≥0} {ω : Ω} : st E U ω < u ↔ U < u ∨ ∃ v < u, ω ∈ E v := by
  unfold st
  rw [csInf_lt_iff (OrderBot.bddBelow _) ⟨U, Or.inr rfl⟩]
  constructor
  · rintro ⟨v, hv | hv, hu⟩
    · exact Or.inr ⟨v, hu, hv⟩
    · rw [mem_singleton_iff] at hv; subst hv; exact Or.inl hu
  · rintro (h | ⟨v, hu, hv⟩)
    · exact ⟨U, Or.inr rfl, h⟩
    · exact ⟨v, Or.inl hv, hu⟩

lemma st_notMem {E : ℝ≥0 → Set Ω} {U u : ℝ≥0} {ω : Ω} (h : u < st E U ω) : ω ∉ E u := fun hu =>
  absurd (csInf_le (OrderBot.bddBelow _) (Or.inl hu) : st E U ω ≤ u) (not_le.2 h)

lemma st_wst {F : Filtration ℝ≥0 mΩ} {E : ℝ≥0 → Set Ω} (U : ℝ≥0) (hE : ∀ v, MeasurableSet[F v] (E v))
    (hO : ∀ ω v u, ω ∈ E v → v < u → ∃ O : Set ℝ≥0, IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, r < u ∧ ω ∈ E r) :
    WST F (st E U) := by
  intro u
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have e : {ω | st E U ω < u} = {ω | U < u} ∪ ⋃ r ∈ D, ⋃ (_ : r < u), E r := by
    ext ω
    simp only [mem_setOf_eq, st_lt, mem_union, mem_iUnion]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨v, hv, hω⟩
      obtain ⟨O, hO1, hO2, hO3⟩ := hO ω v u hω hv
      obtain ⟨r, hr1, hr2⟩ := hDd.inter_open_nonempty O hO1 hO2
      exact ⟨r, hr2, (hO3 r hr1).1, (hO3 r hr1).2⟩
    · rintro ⟨r, _, h1, h2⟩; exact ⟨r, h1, h2⟩
  rw [e]
  refine MeasurableSet.union (MeasurableSet.const _) (MeasurableSet.biUnion hDc fun r _ => MeasurableSet.iUnion fun hr => F.mono hr.le _ (hE r))

lemma Acc_mono (x : ℝ) (W : ℝ → ℝ≥0∞) (ω : Ω) : Monotone (Acc B x W ω) := fun u v h =>
  lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast h))

lemma Acc_left (x : ℝ) (W : ℝ → ℝ≥0∞) (ω : Ω) {u : ℝ≥0} {t : ℝ≥0∞} (h : ∀ v < u, Acc B x W ω v ≤ t) : Acc B x W ω u ≤ t := by
  rcases eq_or_ne u 0 with rfl | hu
  · unfold Acc; simp
  have hu0 : 0 < u := pos_of_ne_zero hu
  unfold Acc at h ⊢
  rw [← restrict_Ico_eq_restrict_Icc]
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_seq_strictMono_tendsto' hu0
  have : Ico (0:ℝ) u = ⋃ n, Icc (0:ℝ) (f n) := by
    ext s
    simp only [mem_Ico, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨h0, h1⟩
      have : ∀ᶠ n in atTop, (⟨s, h0⟩ : ℝ≥0) < f n := hf3.eventually (lt_mem_nhds (by exact_mod_cast h1))
      obtain ⟨n, hn⟩ := this.exists
      exact ⟨n, h0, (show s < f n from by exact_mod_cast hn).le⟩
    · rintro ⟨n, h0, h1⟩
      exact ⟨h0, h1.trans_lt (by exact_mod_cast (hf2 n).2)⟩
  rw [this, setLIntegral_iUnion_of_directed _ ((monotone_nat_of_le_succ fun n => Icc_subset_Icc le_rfl (by exact_mod_cast (hf1 (Nat.lt_succ_self n)).le)).directed_le)]
  exact iSup_le fun n => h _ (hf2 n).2

lemma Acc_right (x : ℝ) {W : ℝ → ℝ≥0∞} (ω : Ω) {u : ℝ≥0} {t : ℝ≥0∞} (hfin : ∀ v, Acc B x W ω v ≠ ∞)
    (h : ∀ v > u, t ≤ Acc B x W ω v) : t ≤ Acc B x W ω u := by
  set μ : Measure ℝ := volume.withDensity (fun s => W (x + B s.toNNReal ω)) with hμ
  have hA : ∀ v, Acc B x W ω v = μ (Icc 0 (v:ℝ)) := fun v => by rw [hμ, withDensity_apply _ measurableSet_Icc]; rfl
  simp_rw [hA] at h hfin ⊢
  have ht : Tendsto (fun n : ℕ => μ (Icc (0:ℝ) ((u + 1/((n:ℝ≥0)+1) : ℝ≥0) : ℝ))) atTop (𝓝 (μ (⋂ n : ℕ, Icc (0:ℝ) ((u + 1/((n:ℝ≥0)+1) : ℝ≥0) : ℝ)))) := by
    refine tendsto_measure_iInter_atTop (fun n => measurableSet_Icc.nullMeasurableSet) ?_ ⟨0, hfin _⟩
    intro n m hnm
    refine Icc_subset_Icc le_rfl ?_
    have : (u + 1/((m:ℝ≥0)+1) : ℝ≥0) ≤ u + 1/((n:ℝ≥0)+1) := by gcongr
    exact_mod_cast this
  have e : (⋂ n : ℕ, Icc (0:ℝ) ((u + 1/((n:ℝ≥0)+1) : ℝ≥0) : ℝ)) = Icc 0 (u:ℝ) := by
    ext s
    simp only [mem_iInter, mem_Icc]
    constructor
    · intro hs
      refine ⟨(hs 0).1, ?_⟩
      have h0 : Tendsto (fun n : ℕ => (u:ℝ) + 1 / ((n:ℝ) + 1)) atTop (𝓝 u) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (u:ℝ)
      refine ge_of_tendsto' h0 fun n => ?_
      have := (hs n).2; push_cast at this; exact this
    · rintro ⟨h0, h1⟩ n
      refine ⟨h0, h1.trans ?_⟩
      push_cast
      have : (0:ℝ) ≤ 1 / ((n:ℝ)+1) := by positivity
      linarith
  rw [e] at ht
  exact ge_of_tendsto' ht fun n => h _ (lt_add_of_pos_right _ (by positivity))

lemma Acc_strict (b : BM B P) (x : ℝ) {W : ℝ → ℝ≥0∞} (hW : Measurable W) (hp : ∀ z, 0 < W z) (ω : Ω) {u v : ℝ≥0} (huv : u < v)
    (hf : Acc B x W ω u ≠ ∞) : Acc B x W ω u < Acc B x W ω v := by
  have hm : Measurable fun s : ℝ => W (x + B s.toNNReal ω) := hW.comp (measurable_const.add ((b.hc ω).comp continuous_real_toNNReal).measurable)
  have e : Acc B x W ω v = Acc B x W ω u + ∫⁻ s in Ioc (u:ℝ) v, W (x + B s.toNNReal ω) := by
    unfold Acc
    rw [← Icc_union_Ioc_eq_Icc u.coe_nonneg (show (u:ℝ) ≤ v by exact_mod_cast huv.le), lintegral_union measurableSet_Ioc]
    rw [Set.disjoint_left]; intro s h1 h2; exact absurd h1.2 (not_le.2 h2.1)
  rw [e]
  refine ENNReal.lt_add_right hf ?_
  rw [Ne, setLIntegral_eq_zero_iff measurableSet_Ioc hm, ae_iff]
  intro h
  have h2 : volume (Ioc (u:ℝ) v) = 0 := by
    refine measure_mono_null ?_ h
    intro s hs
    simp only [mem_setOf_eq, Classical.not_imp]
    exact ⟨hs, (hp _).ne'⟩
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h2
  have : (u:ℝ) < v := by exact_mod_cast huv
  linarith

variable (b : BM B P)
include b

lemma BM.Acc_adapt (x : ℝ) {W : ℝ → ℝ≥0∞} (hW : Measurable W) (v : ℝ≥0) : Measurable[Fil b.hm v] (fun ω => Acc B x W ω v) := by
  have e : (fun ω => Acc B x W ω v) = fun ω => ∫⁻ s in Icc 0 (v:ℝ), W (x + B (min s.toNNReal v) ω) := by
    ext ω
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  rw [e]
  have hj := b.jm v
  let _ : MeasurableSpace Ω := Fil b.hm v
  exact Measurable.lintegral_prod_right' (f := fun p : Ω × ℝ => W (x + B (min p.2.toNNReal v) p.1)) (hW.comp (measurable_const.add hj))

lemma BM.st_clock (x : ℝ) {W : ℝ → ℝ≥0∞} (hW : Measurable W) (t : ℝ≥0∞) (U : ℝ≥0) :
    WST (Fil b.hm) (st (fun v => {ω | t ≤ Acc B x W ω v}) U) := by
  refine st_wst U (fun v => ?_) ?_
  · have := b.Acc_adapt x hW v
    exact measurableSet_le measurable_const this
  · intro ω v u h hvu
    exact ⟨Ioo v u, isOpen_Ioo, nonempty_Ioo.2 hvu, fun r hr => ⟨hr.2, le_trans h (Acc_mono x W ω hr.1.le)⟩⟩

omit b [IsProbabilityMeasure P] in
lemma Acc_st_le (x : ℝ) (W : ℝ → ℝ≥0∞) (t : ℝ≥0∞) (U : ℝ≥0) (ω : Ω) (E : ℝ≥0 → Set Ω) (hE : ∀ v, {ω | t ≤ Acc B x W ω v} ⊆ E v) :
    Acc B x W ω (st E U ω) ≤ t :=
  Acc_left x W ω fun v hv => by
    have := st_notMem hv
    exact (not_le.1 fun h => this (hE v h)).le

omit b [IsProbabilityMeasure P] in
lemma ker_bd (x y z : ℝ) : ker x y z ≤ ENNReal.ofReal (2 * (|y| + |z|)) := by
  unfold ker
  have := abs_nonneg z; have := abs_nonneg y; have := le_abs_self y; have := neg_abs_le y; have := le_abs_self z; have := neg_abs_le z
  split_ifs <;> exact ENNReal.ofReal_le_ofReal (by linarith)

lemma BM.Acc_fin (x : ℝ) {W : ℝ → ℝ≥0∞} (hW : Measurable W) (hL : ∀ n : ℕ, ∫⁻ z in Icc (-(n:ℝ)) n, W z ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ v, Acc B x W ω v ≠ ∞ := by
  have key : ∀ n U : ℕ, ∀ᵐ ω ∂P, Acc B x ((Icc (-(n:ℝ)) n).indicator W) ω (U:ℝ≥0) ≠ ∞ := by
    intro n U
    have hWn : Measurable ((Icc (-(n:ℝ)) n).indicator W) := hW.indicator measurableSet_Icc
    have hst : WST (Fil b.hm) (fun _ : Ω => (U:ℝ≥0)) := fun u => MeasurableSet.const _
    have h := b.ito hWn x hst (U := U) (fun _ => le_rfl)
    have hfin : ∫⁻ ω, Acc B x ((Icc (-(n:ℝ)) n).indicator W) ω (U:ℝ≥0) ∂P ≠ ∞ := by
      rw [← h]
      have hle : ∀ ω, ∫⁻ z, ker x (x + B U ω) z * (Icc (-(n:ℝ)) n).indicator W z ≤ ENNReal.ofReal (2 * (|x + B U ω| + n)) * ∫⁻ z in Icc (-(n:ℝ)) n, W z := by
        intro ω
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_const_mul _ hWn]
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ Icc (-(n:ℝ)) n
        · refine mul_le_mul_left ((ker_bd _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)) _
          have := abs_le.2 hz; linarith
        · rw [indicator_of_notMem hz]; simp
      refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
      have hme : Measurable fun ω => ENNReal.ofReal (2 * (|x + B U ω| + n)) := by have := b.hm U; fun_prop
      rw [lintegral_mul_const _ hme]
      refine ENNReal.mul_ne_top ?_ (hL n)
      exact ((((b.int x U).abs).add (integrable_const _)).const_mul 2).lintegral_lt_top.ne
    exact (ae_lt_top' (b.Acc_meas x hWn (θ := fun _ => (U:ℝ≥0)) measurable_const).aemeasurable hfin).mono fun ω h => h.ne
  have key2 : ∀ᵐ ω ∂P, ∀ n U : ℕ, Acc B x ((Icc (-(n:ℝ)) n).indicator W) ω (U:ℝ≥0) ≠ ∞ := ae_all_iff.2 fun n => ae_all_iff.2 fun U => key n U
  filter_upwards [key2] with ω hω v
  obtain ⟨U, hU⟩ := exists_nat_ge v
  refine ne_top_of_le_ne_top ?_ (Acc_mono x W ω hU)
  have hcont : Continuous fun s : ℝ => x + B s.toNNReal ω := continuous_const.add ((b.hc ω).comp continuous_real_toNNReal)
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) (U:ℝ≥0)) hcont.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have e : Acc B x W ω U = Acc B x ((Icc (-(n:ℝ)) n).indicator W) ω (U:ℝ≥0) := by
    unfold Acc
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [indicator_of_mem]
    exact abs_le.1 ((hR s hs).trans hn)
  rw [e]; exact hω n U

lemma BM.gauss_small (L : ℝ) (hL : 0 ≤ L) : Tendsto (fun n : ℕ => P {ω | |B (n:ℝ≥0) ω| ≤ L}) atTop (𝓝 0) := by
  have hb : ∀ n : ℕ, n ≠ 0 → P {ω | |B (n:ℝ≥0) ω| ≤ L} ≤ ENNReal.ofReal ((√(2 * Real.pi * n))⁻¹ * (2 * L)) := by
    intro n hn
    have hn' : (n:ℝ≥0) ≠ 0 := by exact_mod_cast hn
    have hset : MeasurableSet {y : ℝ | |y| ≤ L} := measurableSet_le (by fun_prop) measurable_const
    have e : P {ω | |B (n:ℝ≥0) ω| ≤ L} = gaussianReal 0 n {y | |y| ≤ L} := by
      rw [← (b.hB.hasLaw_eval n).map_eq, Measure.map_apply (b.hm _) hset]; rfl
    rw [e, gaussianReal_apply _ hn']
    have hIcc : {y : ℝ | |y| ≤ L} = Icc (-L) L := by ext y; simp [abs_le]
    rw [hIcc]
    calc ∫⁻ y in Icc (-L) L, gaussianPDF 0 n y ≤ ∫⁻ y in Icc (-L) L, ENNReal.ofReal ((√(2 * Real.pi * n))⁻¹) := by
          refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
          unfold gaussianPDFReal
          simp only [NNReal.coe_natCast]
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [Real.exp_le_one_iff, neg_div]
          exact neg_nonpos.2 (by positivity)
      _ = _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((√(2 * Real.pi * n))⁻¹ * (2 * L))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    rw [← zero_mul (2 * L)]
    refine Tendsto.mul_const _ (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_))
    exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn using hb n hn

lemma BM.Acc_top (x : ℝ) {W : ℝ → ℝ≥0∞} (hW : Measurable W) (hp : ∀ z, 0 < W z) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ u, (t:ℝ≥0∞) ≤ Acc B x W ω u := by
  set c1 := ∫⁻ z in Icc x (x + 1/2), W z with hc1
  set c2 := ∫⁻ z in Ico (x - 1/2) x, W z with hc2
  set c := min (min c1 c2) 1 with hc
  have hpos : ∀ S : Set ℝ, MeasurableSet S → volume S ≠ 0 → 0 < ∫⁻ z in S, W z := by
    intro S hS hv
    rw [pos_iff_ne_zero, Ne, setLIntegral_eq_zero_iff hS hW, ae_iff]
    intro h
    refine hv (measure_mono_null ?_ h)
    intro s hs
    simp only [mem_setOf_eq, Classical.not_imp]
    exact ⟨hs, (hp _).ne'⟩
  have hc0 : 0 < c := by
    refine lt_min (lt_min (hpos _ measurableSet_Icc ?_) (hpos _ measurableSet_Ico ?_)) one_pos
    · rw [Real.volume_Icc, Ne, ENNReal.ofReal_eq_zero]; norm_num
    · rw [Real.volume_Ico, Ne, ENNReal.ofReal_eq_zero]; norm_num
  have hlow : ∀ y, ENNReal.ofReal (|y - x| - 1) * c ≤ ∫⁻ z, ker x y z * W z := by
    intro y
    rcases le_or_gt (|y - x|) 1 with h | h
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]; simp
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonneg (by linarith)] at h ⊢
      calc ENNReal.ofReal (y - x - 1) * c ≤ ENNReal.ofReal (y - x - 1) * c1 := by gcongr; exact (min_le_left _ _).trans (min_le_left _ _)
        _ = ∫⁻ z in Icc x (x+1/2), ENNReal.ofReal (y - x - 1) * W z := (lintegral_const_mul _ hW).symm
        _ ≤ ∫⁻ z in Icc x (x+1/2), ker x y z * W z := by
            refine setLIntegral_mono' measurableSet_Icc fun z hz => ?_
            refine mul_le_mul_left ?_ _
            unfold ker; rw [if_pos hz.1]; exact ENNReal.ofReal_le_ofReal (by linarith [hz.2])
        _ ≤ _ := setLIntegral_le_lintegral _ _
    · rw [abs_of_nonpos (by linarith)] at h ⊢
      calc ENNReal.ofReal (-(y - x) - 1) * c ≤ ENNReal.ofReal (-(y - x) - 1) * c2 := by gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
        _ = ∫⁻ z in Ico (x-1/2) x, ENNReal.ofReal (-(y - x) - 1) * W z := (lintegral_const_mul _ hW).symm
        _ ≤ ∫⁻ z in Ico (x-1/2) x, ker x y z * W z := by
            refine setLIntegral_mono' measurableSet_Ico fun z hz => ?_
            refine mul_le_mul_left ?_ _
            unfold ker; rw [if_neg (not_le.2 hz.2)]; exact ENNReal.ofReal_le_ofReal (by linarith [hz.1])
        _ ≤ _ := setLIntegral_le_lintegral _ _
  have main : ∀ t : ℕ, P {ω | ∀ u, Acc B x W ω u < t} = 0 := by
    intro t
    have hbd : ∀ (n L : ℕ), 1 ≤ L → P {ω | ∀ u, Acc B x W ω u < t} ≤ P {ω | |B (n:ℝ≥0) ω| ≤ (L+1:ℕ)} + (t:ℝ≥0∞) / c / L := by
      intro n L hL
      set θ := st (fun v => {ω | (t:ℝ≥0∞) ≤ Acc B x W ω v}) (n:ℝ≥0) with hθ
      have hw := b.st_clock x hW t n
      have hi := b.ito hW x hw (st_le _ _)
      have h1 : ∫⁻ ω, Acc B x W ω (θ ω) ∂P ≤ t := by
        calc _ ≤ ∫⁻ ω, (t:ℝ≥0∞) ∂P := lintegral_mono fun ω => Acc_st_le x W t n ω _ fun v => subset_rfl
          _ = t := by simp
      have hmb := b.meas_at hw.meas
      have hme : Measurable fun ω => ENNReal.ofReal (|B (θ ω) ω| - 1) := ((continuous_abs.measurable.comp hmb).sub_const 1).ennreal_ofReal
      have h2 : (∫⁻ ω, ENNReal.ofReal (|B (θ ω) ω| - 1) ∂P) * c ≤ t := by
        rw [← lintegral_mul_const _ hme]
        refine le_trans (lintegral_mono fun ω => ?_) (hi.le.trans h1)
        have := hlow (x + B (θ ω) ω); rwa [add_sub_cancel_left] at this
      have hct : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
      have h3 : ∫⁻ ω, ENNReal.ofReal (|B (θ ω) ω| - 1) ∂P ≤ t / c := (ENNReal.le_div_iff_mul_le (Or.inl hc0.ne') (Or.inl hct)).2 h2
      have h4 : P {ω | (L:ℝ≥0∞) ≤ ENNReal.ofReal (|B (θ ω) ω| - 1)} ≤ t / c / L :=
        (meas_ge_le_lintegral_div hme.aemeasurable (by exact_mod_cast (by omega : L ≠ 0)) (ENNReal.natCast_ne_top L)).trans (by gcongr)
      refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add_right h4 _))
      intro ω hω
      simp only [mem_setOf_eq] at hω
      have hθn : θ ω = n := by
        refine le_antisymm (st_le _ _ _) (le_of_not_gt fun h => ?_)
        rw [hθ, st_lt] at h
        rcases h with h | ⟨v, _, hv⟩
        · exact lt_irrefl _ h
        · exact absurd hv (not_le.2 (hω v))
      by_cases hB : |B (n:ℝ≥0) ω| ≤ (L+1:ℕ)
      · exact Or.inl hB
      · refine Or.inr ?_
        simp only [mem_setOf_eq, hθn]
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast at hB; linarith
    have hbd2 : ∀ L : ℕ, 1 ≤ L → P {ω | ∀ u, Acc B x W ω u < t} ≤ (t:ℝ≥0∞) / c / L := by
      intro L hL
      have := (b.gauss_small ((L+1:ℕ):ℝ) (by positivity)).add_const ((t:ℝ≥0∞) / c / L)
      rw [zero_add] at this
      exact ge_of_tendsto' this fun n => hbd n L hL
    have hlim : Tendsto (fun L : ℕ => (t:ℝ≥0∞) / c / L) atTop (𝓝 0) := by
      refine ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (Or.inr ?_) |>.trans (by simp)
      exact ENNReal.div_ne_top (ENNReal.natCast_ne_top t) hc0.ne'
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [eventually_ge_atTop 1] with L hL using hbd2 L hL
  have : ∀ᵐ ω ∂P, ∀ t : ℕ, ¬ ∀ u, Acc B x W ω u < t := ae_all_iff.2 fun t => by
    rw [ae_iff]; simpa using main t
  filter_upwards [this] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have := hω n
  push Not at this
  obtain ⟨u, hu⟩ := this
  exact ⟨u, le_trans (by exact_mod_cast hn) hu⟩
end clk

open OMA.S_mo_228950
lemma meas_Iio_aux {Ω : Type*} (m : MeasurableSpace Ω) {θ : Ω → ℝ≥0} (h : ∀ u, MeasurableSet[m] {ω | θ ω < u}) :
    Measurable[m] θ := measurable_of_Iio h

section fwd
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

noncomputable def VV (σ : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((σ y ^ 2)⁻¹)

structure SS (σ : ℝ → ℝ) : Prop where
  m : Measurable σ
  nz : ∀ x, σ x ≠ 0
  li : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b)

lemma SS.meas {σ : ℝ → ℝ} (h : SS σ) : Measurable (VV σ) := by have := h.m; unfold VV; fun_prop
lemma SS.pos {σ : ℝ → ℝ} (h : SS σ) (z : ℝ) : 0 < VV σ z := by
  have := h.nz z; unfold VV; rw [ENNReal.ofReal_pos]; positivity
lemma SS.loc {σ : ℝ → ℝ} (h : SS σ) (a c : ℝ) : ∫⁻ z in Icc a c, VV σ z ≠ ∞ := (h.li a c).lintegral_lt_top.ne

lemma clock_eq (σ : ℝ → ℝ) (x : ℝ) (ω : Ω) (u : ℝ≥0) : clock B σ x ω u = Acc B x (VV σ) ω u := rfl

lemma st_eq {t : ℝ≥0∞} {x : ℝ} {W : ℝ → ℝ≥0∞} {ω : Ω} {U : ℝ≥0} (h : t ≤ Acc B x W ω U) :
    st (fun v => {ω | t ≤ Acc B x W ω v}) U ω = sInf {v | t ≤ Acc B x W ω v} := by
  unfold st
  congr 1
  rw [union_singleton]; exact insert_eq_of_mem h

/-- trace sigma-algebra -/
abbrev trMS (m : MeasurableSpace Ω) (D : Set Ω) (hD : MeasurableSet[m] D) : MeasurableSpace Ω where
  MeasurableSet' G := MeasurableSet[m] (G ∩ D)
  measurableSet_empty := by simp
  measurableSet_compl G hG := by
    have : Gᶜ ∩ D = D \ (G ∩ D) := by ext; simp; tauto
    rw [this]; exact MeasurableSet.diff hD hG
  measurableSet_iUnion f hf := by
    rw [iUnion_inter]; exact MeasurableSet.iUnion hf

lemma BM.hist (b : BM B P) {σ : ℝ → ℝ} (hσ : SS σ) (x : ℝ) {s : ℝ≥0} {G : Set Ω}
    (hG : MeasurableSet[history (diffusion B σ x) s] G) (v : ℝ≥0) :
    MeasurableSet[Fil b.hm v] (G ∩ {ω | (s:ℝ≥0∞) ≤ Acc B x (VV σ) ω v}) := by
  have hD : MeasurableSet[Fil b.hm v] {ω | (s:ℝ≥0∞) ≤ Acc B x (VV σ) ω v} :=
    measurableSet_le measurable_const (b.Acc_adapt x hσ.meas v)
  have hle : history (diffusion B σ x) s ≤ trMS (Fil b.hm v) _ hD := by
    refine iSup_le fun r => ?_
    rintro _ ⟨C, hC, rfl⟩
    change MeasurableSet[Fil b.hm v] _
    set θ := st (fun w => {ω | (r.1:ℝ≥0∞) ≤ Acc B x (VV σ) ω w}) v with hθ
    have hw := b.st_clock x hσ.meas r.1 v
    have hθm : Measurable[Fil b.hm v] θ := by
      refine meas_Iio_aux (Fil b.hm v) fun u => ?_
      rcases le_or_gt u v with h | h
      · exact (Fil b.hm).mono h _ (hw u)
      · have : {ω | θ ω < u} = univ := by
          ext ω; simp only [mem_setOf_eq, mem_univ, iff_true]; exact (st_le _ _ _).trans_lt h
        rw [this]; exact MeasurableSet.univ
    have h := @measurable_uncurry_of_continuous_of_measurable Ω ℝ ℝ≥0 _ _ _ _ _ _ _ _ _ (Fil b.hm v)
      (fun u ω => B (min u v) ω) (fun ω => (b.hc ω).comp (by fun_prop))
      (fun u => (b.adapt _).mono ((Fil b.hm).mono (min_le_right _ _)) le_rfl)
    have hY : Measurable[Fil b.hm v] (fun ω => x + B (min (θ ω) v) ω) := by
      let _ : MeasurableSpace Ω := Fil b.hm v
      exact measurable_const.add (h.comp (f := fun ω => (θ ω, ω)) (hθm.prodMk measurable_id))
    have e : diffusion B σ x r.1 ⁻¹' C ∩ {ω | (s:ℝ≥0∞) ≤ Acc B x (VV σ) ω v} = (fun ω => x + B (min (θ ω) v) ω) ⁻¹' C ∩ {ω | (s:ℝ≥0∞) ≤ Acc B x (VV σ) ω v} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_setOf_eq]
      refine and_congr_left fun hs => ?_
      have hr : (r.1:ℝ≥0∞) ≤ Acc B x (VV σ) ω v := le_trans (by exact_mod_cast r.2) hs
      have : diffusion B σ x r.1 ω = x + B (min (θ ω) v) ω := by
        rw [min_eq_left (st_le _ _ _), st_eq hr]; rfl
      rw [this]
    rw [e]
    exact (hY hC).inter hD
  exact hle _ hG

lemma superlin {σ : ℝ → ℝ} (hσ : SS σ) (x : ℝ)
    (hl : (∫⁻ y in Set.Iio (-1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞)
    (hr : (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ y, M * ENNReal.ofReal (1 + |y|) ≤ (∫⁻ z, ker x y z * (ENNReal.ofReal (1 + |z|) * VV σ z)) + C := by
  have hm : Measurable (fun z => ENNReal.ofReal (1 + |z|) * VV σ z) := by have := hσ.meas; fun_prop
  have hle : ∀ y, ENNReal.ofReal (|y| / σ y ^ 2) ≤ ENNReal.ofReal (1 + |y|) * VV σ y := by
    intro y
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (abs_nonneg _)]
    unfold VV; gcongr; linarith
  obtain ⟨m, hmm⟩ := exists_nat_ge (|x| + 1)
  have hx1 : x ≤ m := by linarith [le_abs_self x]
  have hx2 : -(m:ℝ) ≤ x := by linarith [neg_abs_le x]
  have hfin : ∫⁻ z in Icc (-(m:ℝ)) m, ENNReal.ofReal (1 + |z|) * VV σ z ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 + m)) (hσ.loc (-m) m)) ?_
    rw [← lintegral_const_mul _ hσ.meas]
    refine setLIntegral_mono' measurableSet_Icc fun z hz => ?_
    have : |z| ≤ m := abs_le.2 hz
    gcongr
  have hR : ∫⁻ z in Ici x, ENNReal.ofReal (1 + |z|) * VV σ z = ∞ := by
    by_contra hc
    refine absurd hr (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hc⟩) ?_)
    calc _ ≤ ∫⁻ z in Ioi 1, ENNReal.ofReal (1 + |z|) * VV σ z := lintegral_mono hle
      _ ≤ ∫⁻ z in Icc (-(m:ℝ)) m ∪ Ici x, ENNReal.ofReal (1 + |z|) * VV σ z := by
          refine lintegral_mono_set fun z hz => ?_
          rcases le_total z m with h | h
          · left; exact ⟨by have : (1:ℝ) < z := hz; linarith [abs_nonneg x], h⟩
          · right; exact hx1.trans h
      _ ≤ _ := lintegral_union_le _ _ _
  have hLf : ∫⁻ z in Iio x, ENNReal.ofReal (1 + |z|) * VV σ z = ∞ := by
    by_contra hc
    refine absurd hl (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hc⟩) ?_)
    calc _ ≤ ∫⁻ z in Iio (-1), ENNReal.ofReal (1 + |z|) * VV σ z := lintegral_mono hle
      _ ≤ ∫⁻ z in Icc (-(m:ℝ)) m ∪ Iio x, ENNReal.ofReal (1 + |z|) * VV σ z := by
          refine lintegral_mono_set fun z hz => ?_
          rcases lt_or_ge z (-m) with h | h
          · right; exact h.trans_le hx2
          · left; exact ⟨h, by have : z < (-1:ℝ) := hz; linarith [abs_nonneg x]⟩
      _ ≤ _ := lintegral_union_le _ _ _
  have hR2 : ∃ n : ℕ, (M:ℝ≥0∞) < ∫⁻ z in Icc x n, ENNReal.ofReal (1 + |z|) * VV σ z := by
    have e : Ici x = ⋃ n : ℕ, Icc x n := by
      ext z; simp only [mem_Ici, mem_iUnion, mem_Icc]
      exact ⟨fun h => (exists_nat_ge z).imp fun n hn => ⟨h, hn⟩, fun ⟨n, h, _⟩ => h⟩
    rw [e, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun a c hac => Icc_subset_Icc le_rfl (by exact_mod_cast hac))] at hR
    have : (M:ℝ≥0∞) < ⨆ n : ℕ, ∫⁻ z in Icc x n, ENNReal.ofReal (1 + |z|) * VV σ z := by rw [hR]; exact ENNReal.coe_lt_top
    exact lt_iSup_iff.1 this
  have hL2 : ∃ n : ℕ, (M:ℝ≥0∞) < ∫⁻ z in Ico (-(n:ℝ)) x, ENNReal.ofReal (1 + |z|) * VV σ z := by
    have e : Iio x = ⋃ n : ℕ, Ico (-(n:ℝ)) x := by
      ext z; simp only [mem_Iio, mem_iUnion, mem_Ico]
      exact ⟨fun h => (exists_nat_ge (-z)).imp fun n hn => ⟨by linarith, h⟩, fun ⟨n, _, h⟩ => h⟩
    rw [e, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun a c hac => Ico_subset_Ico (neg_le_neg (by exact_mod_cast hac)) le_rfl)] at hLf
    have : (M:ℝ≥0∞) < ⨆ n : ℕ, ∫⁻ z in Ico (-(n:ℝ)) x, ENNReal.ofReal (1 + |z|) * VV σ z := by rw [hLf]; exact ENNReal.coe_lt_top
    exact lt_iSup_iff.1 this
  obtain ⟨n1, hn1⟩ := hR2
  obtain ⟨n2, hn2⟩ := hL2
  refine ⟨M * Real.toNNReal (1 + (2 * (n1 + n2) + 1 + m)), fun y => ?_⟩
  rcases le_or_gt (|y|) (2 * (n1 + n2) + 1 + m) with hy | hy
  · refine le_trans ?_ le_add_self
    push_cast
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith)) _
  · refine le_trans ?_ le_self_add
    have h1 : (0:ℝ) ≤ n1 := by positivity
    have h2 : (0:ℝ) ≤ n2 := by positivity
    have h3 : (0:ℝ) ≤ m := by positivity
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy ⊢
      calc (M:ℝ≥0∞) * ENNReal.ofReal (1 + y) ≤ ENNReal.ofReal (1 + y) * ∫⁻ z in Icc x n1, ENNReal.ofReal (1 + |z|) * VV σ z := by rw [mul_comm]; gcongr
        _ = ∫⁻ z in Icc x n1, ENNReal.ofReal (1 + y) * (ENNReal.ofReal (1 + |z|) * VV σ z) := (lintegral_const_mul _ hm).symm
        _ ≤ ∫⁻ z in Icc x n1, ker x y z * (ENNReal.ofReal (1 + |z|) * VV σ z) := by
            refine setLIntegral_mono' measurableSet_Icc fun z hz => ?_
            refine mul_le_mul_left ?_ _
            unfold ker; rw [if_pos hz.1]; exact ENNReal.ofReal_le_ofReal (by linarith [hz.2])
        _ ≤ _ := setLIntegral_le_lintegral _ _
    · rw [abs_of_nonpos h0] at hy ⊢
      calc (M:ℝ≥0∞) * ENNReal.ofReal (1 + -y) ≤ ENNReal.ofReal (1 + -y) * ∫⁻ z in Ico (-(n2:ℝ)) x, ENNReal.ofReal (1 + |z|) * VV σ z := by rw [mul_comm]; gcongr
        _ = ∫⁻ z in Ico (-(n2:ℝ)) x, ENNReal.ofReal (1 + -y) * (ENNReal.ofReal (1 + |z|) * VV σ z) := (lintegral_const_mul _ hm).symm
        _ ≤ ∫⁻ z in Ico (-(n2:ℝ)) x, ker x y z * (ENNReal.ofReal (1 + |z|) * VV σ z) := by
            refine setLIntegral_mono' measurableSet_Ico fun z hz => ?_
            refine mul_le_mul_left ?_ _
            unfold ker; rw [if_neg (not_le.2 hz.2)]; exact ENNReal.ofReal_le_ofReal (by linarith [hz.1])
        _ ≤ _ := setLIntegral_le_lintegral _ _

variable (b : BM B P)
include b

lemma BM.y_int (x : ℝ) {θ : Ω → ℝ≥0} (hθ : WST (Fil b.hm) θ) {U : ℝ≥0} (hU : ∀ ω, θ ω ≤ U) :
    Integrable (fun ω => x + B (θ ω) ω) P ∧ ∫ ω, x + B (θ ω) ω ∂P = x := by
  obtain ⟨i, e⟩ := os (b.B_mart x) (fun ω => continuous_const.add (b.hc ω)) hθ hU
  refine ⟨i, e.trans ?_⟩
  rw [integral_congr_ae (g := fun _ => x)]
  · simp
  · filter_upwards [b.hB.eval_zero_ae_eq_zero] with ω hω; simp [hω]

/-- `E[(1+|y_s|); G] ≤ E[(1+|y_θ|); G]` -/
lemma BM.submart (x : ℝ) {θ : Ω → ℝ≥0} (hθ : WST (Fil b.hm) θ) {U : ℝ≥0} (hU : ∀ ω, θ ω ≤ U) (s : ℝ≥0)
    {G : Set Ω} (hG : MeasurableSet[Fil b.hm s] G) (hs : ∀ ω ∈ G, s ≤ θ ω) :
    ∫⁻ ω in G, ENNReal.ofReal (1 + |x + B s ω|) ∂P ≤ ∫⁻ ω in G, ENNReal.ofReal (1 + |x + B (θ ω) ω|) ∂P := by
  have hG' : MeasurableSet G := (Fil b.hm).le s _ hG
  have i1 := (b.y_int x hθ hU).1
  have i2 := b.int x s
  have j1 : Integrable (fun ω => 1 + |x + B (θ ω) ω|) (P.restrict G) := ((integrable_const _).add i1.abs).integrableOn
  have j2 : Integrable (fun ω => 1 + |x + B s ω|) (P.restrict G) := ((integrable_const _).add i2.abs).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal j2 (ae_of_all _ fun ω => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal j1 (ae_of_all _ fun ω => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (integrable_const _) i2.abs.integrableOn, integral_add (integrable_const _) i1.abs.integrableOn]
  gcongr 1
  set N : Set Ω := {ω | 0 ≤ x + B s ω} with hN
  have hNm : MeasurableSet[Fil b.hm s] N := measurableSet_le measurable_const (measurable_const.add (b.adapt s))
  have hNm' : MeasurableSet N := (Fil b.hm).le s _ hNm
  have e1 := b.stopG x hθ hU s (hG.inter hNm) (fun ω h => hs ω h.1)
  have e2 := b.stopG x hθ hU s (MeasurableSet.diff hG hNm) (fun ω h => hs ω h.1)
  rw [← integral_inter_add_diff hNm' i2.abs.integrableOn, ← integral_inter_add_diff hNm' i1.abs.integrableOn]
  refine add_le_add ?_ ?_
  · rw [setIntegral_congr_fun (g := fun ω => x + B s ω) (hG'.inter hNm') (fun ω h => abs_of_nonneg h.2), ← e1]
    exact integral_mono i1.integrableOn i1.abs.integrableOn fun ω => le_abs_self _
  · rw [setIntegral_congr_fun (g := fun ω => -(x + B s ω)) (hG'.diff hNm') (fun ω h => abs_of_neg (not_le.1 h.2)), integral_neg, ← e2, ← integral_neg]
    exact integral_mono i1.neg.integrableOn i1.abs.integrableOn fun ω => neg_le_abs _

lemma BM.UI {σ : ℝ → ℝ} (hσ : SS σ) (x : ℝ)
    (hl : (∫⁻ y in Set.Iio (-1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞)
    (hr : (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞) (t : ℝ≥0) :
    UniformIntegrable (fun (n : ℕ) ω => x + B (st (fun v => {ω | (t:ℝ≥0∞) ≤ Acc B x (VV σ) ω v}) n ω) ω) 1 P := by
  set θ : ℕ → Ω → ℝ≥0 := fun n => st (fun v => {ω | (t:ℝ≥0∞) ≤ Acc B x (VV σ) ω v}) n with hθ
  have hw : ∀ n, WST (Fil b.hm) (θ n) := fun n => b.st_clock x hσ.meas t n
  have hU : ∀ n ω, θ n ω ≤ n := fun n ω => st_le _ _ _
  have hi := fun n => (b.y_int x (hw n) (hU n)).1
  have hmy : ∀ n, Measurable fun ω => x + B (θ n ω) ω := fun n => measurable_const.add (b.meas_at (hw n).meas)
  have hmg : ∀ n, Measurable fun ω => ENNReal.ofReal (1 + |x + B (θ n ω) ω|) := fun n => by have := hmy n; fun_prop
  have hΦ : Measurable fun z : ℝ => ENNReal.ofReal (1 + |z|) := by fun_prop
  set K : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, ENNReal.ofReal (1 + |x + B (θ n ω) ω|) ∂P with hK
  have hKf : ∀ n, K n ≠ ∞ := fun n => ((integrable_const (1:ℝ)).add (hi n).abs).lintegral_lt_top.ne
  set H : ℝ → ℝ≥0∞ := fun y => ∫⁻ z, ker x y z * (ENNReal.ofReal (1 + |z|) * VV σ z) with hH
  have hHb : ∀ n, ∫⁻ ω, H (x + B (θ n ω) ω) ∂P ≤ t * K n := by
    intro n
    have h1 := b.ito (hΦ.mul hσ.meas) x (hw n) (hU n)
    have h2 := b.lin1 x hσ.meas (hw n) hΦ (hmg n) (fun s G hG hs => b.submart x (hw n) (hU n) s hG hs)
    refine h1.le.trans (h2.trans ?_)
    rw [hK, mul_comm, ← lintegral_mul_const _ (hmg n)]
    exact lintegral_mono fun ω => mul_le_mul_right (Acc_st_le x _ _ _ _ _ fun v => subset_rfl) _
  have hHm : ∀ n, Measurable fun ω => H (x + B (θ n ω) ω) := by
    intro n
    have : Measurable (fun p : Ω × ℝ => ker x (x + B (θ n p.1) p.1) p.2 * (ENNReal.ofReal (1 + |p.2|) * VV σ p.2)) :=
      ((ker_meas x).comp (f := fun p : Ω × ℝ => (x + B (θ n p.1) p.1, p.2)) (((hmy n).comp measurable_fst).prodMk measurable_snd)).mul ((hΦ.mul hσ.meas).comp measurable_snd)
    exact this.lintegral_prod_right'
  obtain ⟨C, hC⟩ := superlin hσ x hl hr (t + 1)
  have hKb : ∀ n, K n ≤ C := by
    intro n
    have h1 : ((t:ℝ≥0∞) + 1) * K n ≤ t * K n + C := by
      calc ((t:ℝ≥0∞) + 1) * K n = ∫⁻ ω, ((t:ℝ≥0∞) + 1) * ENNReal.ofReal (1 + |x + B (θ n ω) ω|) ∂P := (lintegral_const_mul _ (hmg n)).symm
        _ ≤ ∫⁻ ω, (H (x + B (θ n ω) ω) + C) ∂P := lintegral_mono fun ω => by have := hC (x + B (θ n ω) ω); push_cast at this; exact this
        _ = (∫⁻ ω, H (x + B (θ n ω) ω) ∂P) + C := by rw [lintegral_add_right _ measurable_const]; simp
        _ ≤ _ := by gcongr; exact hHb n
    rw [add_mul, one_mul] at h1
    exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.coe_ne_top (hKf n))).1 h1
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hi n).1) fun ε hε => ?_
  obtain ⟨R, hR⟩ := exists_nat_gt ((t:ℝ) * C / ε)
  obtain ⟨C', hC'⟩ := superlin hσ x hl hr (R + 2)
  refine ⟨C', fun n => ?_⟩
  set D : Set Ω := {ω | C' ≤ ‖x + B (θ n ω) ω‖₊} with hD
  have hDm : MeasurableSet D := measurableSet_le measurable_const (hmy n).nnnorm
  rw [eLpNorm_one_eq_lintegral_enorm]
  have hpt : ∀ ω, ((R:ℝ≥0∞) + 1) * ‖D.indicator (fun ω => x + B (θ n ω) ω) ω‖ₑ ≤ H (x + B (θ n ω) ω) := by
    intro ω
    by_cases hω : ω ∈ D
    · rw [indicator_of_mem hω]
      have h1 := hC' (x + B (θ n ω) ω)
      have h2 : ‖x + B (θ n ω) ω‖ₑ ≤ ENNReal.ofReal (1 + |x + B (θ n ω) ω|) := by
        rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (by linarith)
      have h3 : (C':ℝ≥0∞) ≤ ‖x + B (θ n ω) ω‖ₑ := by
        have : C' ≤ ‖x + B (θ n ω) ω‖₊ := hω
        rw [enorm_eq_nnnorm]; exact_mod_cast this
      push_cast at h1
      have h4 : ((R:ℝ≥0∞) + 1) * ‖x + B (θ n ω) ω‖ₑ + ‖x + B (θ n ω) ω‖ₑ ≤ H (x + B (θ n ω) ω) + ‖x + B (θ n ω) ω‖ₑ := by
        calc _ = ((R:ℝ≥0∞) + 2) * ‖x + B (θ n ω) ω‖ₑ := by ring
          _ ≤ ((R:ℝ≥0∞) + 2) * ENNReal.ofReal (1 + |x + B (θ n ω) ω|) := by gcongr
          _ ≤ _ := h1
          _ ≤ _ := by gcongr
      exact (ENNReal.add_le_add_iff_right enorm_ne_top).1 h4
    · rw [indicator_of_notMem hω]; simp
  have hsum : ((R:ℝ≥0∞) + 1) * ∫⁻ ω, ‖D.indicator (fun ω => x + B (θ n ω) ω) ω‖ₑ ∂P ≤ t * C := by
    rw [← lintegral_const_mul _ ((hmy n).indicator hDm).enorm]
    exact (lintegral_mono hpt).trans ((hHb n).trans (by gcongr; exact hKb n))
  have h5 : ∫⁻ ω, ‖D.indicator (fun ω => x + B (θ n ω) ω) ω‖ₑ ∂P ≤ (t * C) / ((R:ℝ≥0∞) + 1) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), mul_comm]; exact hsum
  refine h5.trans ?_
  refine ENNReal.div_le_of_le_mul ?_
  have e1 : (t:ℝ≥0∞) * C = ENNReal.ofReal (t * C) := by
    rw [ENNReal.ofReal_mul (by positivity)]; simp
  have e2 : (R:ℝ≥0∞) + 1 = ENNReal.ofReal ((R:ℝ) + 1) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]; simp
  rw [e1, e2, ← ENNReal.ofReal_mul (by exact_mod_cast hε.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  rw [div_lt_iff₀ hε'] at hR
  nlinarith

lemma BM.forward {σ : ℝ → ℝ} (hσ : SS σ) (x : ℝ)
    (hl : (∫⁻ y in Set.Iio (-1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞)
    (hr : (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞) :
    IsMartingaleInHistory P (diffusion B σ x) := by
  set θ : ℝ≥0 → ℕ → Ω → ℝ≥0 := fun t n => st (fun v => {ω | (t:ℝ≥0∞) ≤ Acc B x (VV σ) ω v}) n with hθ
  have hw : ∀ t n, WST (Fil b.hm) (θ t n) := fun t n => b.st_clock x hσ.meas t n
  have hU : ∀ t n ω, θ t n ω ≤ n := fun t n ω => st_le _ _ _
  have htop := b.Acc_top x hσ.meas hσ.pos
  have hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => x + B (θ t n ω) ω) atTop (𝓝 (diffusion B σ x t ω)) := by
    intro t
    filter_upwards [htop] with ω hω
    obtain ⟨u, hu⟩ := hω t
    obtain ⟨m, hm⟩ := exists_nat_ge u
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have : (t:ℝ≥0∞) ≤ Acc B x (VV σ) ω n := hu.trans (Acc_mono x _ ω (hm.trans (by exact_mod_cast hn)))
    simp only [hθ]
    rw [st_eq this]; rfl
  have hui := fun t => b.UI hσ x hl hr t
  have hL : ∀ t, MemLp (diffusion B σ x t) 1 P := fun t => (hui t).memLp_of_ae_tendsto (hlim t)
  have hI : ∀ t, Integrable (diffusion B σ x t) P := fun t => memLp_one_iff_integrable.1 (hL t)
  refine ⟨hI, fun s t hst G hG => ?_⟩
  have hLp : ∀ t, Tendsto (fun n => eLpNorm ((fun ω => x + B (θ t n ω) ω) - diffusion B σ x t) 1 P) atTop (𝓝 0) := fun t =>
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top (hui t).1 (hL t) (hui t).2.1 (hlim t)
  set G' : Set Ω := ⋃ k : ℕ, (G ∩ {ω | (s:ℝ≥0∞) ≤ Acc B x (VV σ) ω (k:ℝ≥0)}) with hG'
  have hGm : MeasurableSet G' := MeasurableSet.iUnion fun k => (Fil b.hm).le _ _ (b.hist hσ x hG k)
  have hGG : (G' : Set Ω) =ᵐ[P] G := by
    filter_upwards [htop] with ω hω
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hk.1
    · obtain ⟨u, hu⟩ := hω s
      obtain ⟨m, hm⟩ := exists_nat_ge u
      exact mem_iUnion.2 ⟨m, h, hu.trans (Acc_mono x _ ω hm)⟩
  have key : ∀ n, ∫ ω in G', x + B (θ t n ω) ω ∂P = ∫ ω in G', x + B (θ s n ω) ω ∂P := by
    intro n
    set E : ℝ≥0 → Set Ω := fun v => (G ∩ {ω | (s:ℝ≥0∞) ≤ Acc B x (VV σ) ω v}) ∪ {ω | (t:ℝ≥0∞) ≤ Acc B x (VV σ) ω v} with hE
    have hwE : WST (Fil b.hm) (st E n) := by
      refine st_wst _ (fun v => (b.hist hσ x hG v).union (measurableSet_le measurable_const (b.Acc_adapt x hσ.meas v))) ?_
      intro ω v u h hvu
      refine ⟨Ioo v u, isOpen_Ioo, nonempty_Ioo.2 hvu, fun r hr => ⟨hr.2, ?_⟩⟩
      rcases h with h | h
      · exact Or.inl ⟨h.1, le_trans h.2 (Acc_mono x _ ω hr.1.le)⟩
      · exact Or.inr (le_trans h (Acc_mono x _ ω hr.1.le))
    have h1 : ∀ ω ∈ G', st E n ω = θ s n ω := by
      intro ω hω
      obtain ⟨k, hk⟩ := mem_iUnion.1 hω
      simp only [hθ, st]
      congr 2
      ext v
      simp only [hE, mem_setOf_eq, mem_union, mem_inter_iff, hk.1, true_and]
      exact ⟨fun h => h.elim id fun h => le_trans (by exact_mod_cast hst) h, Or.inl⟩
    have h2 : ∀ ω ∈ G'ᶜ, st E n ω = θ t n ω := by
      intro ω hω
      simp only [hθ, st]
      congr 2
      ext v
      simp only [hE, mem_setOf_eq, mem_union, mem_inter_iff]
      refine ⟨fun h => h.elim (fun h => absurd ?_ hω) id, Or.inr⟩
      obtain ⟨k, hk⟩ := exists_nat_ge v
      exact mem_iUnion.2 ⟨k, h.1, h.2.trans (Acc_mono x _ ω hk)⟩
    obtain ⟨i1, e1⟩ := b.y_int x hwE (st_le _ _)
    obtain ⟨i2, e2⟩ := b.y_int x (hw t n) (hU t n)
    replace e1 := e1.trans e2.symm
    rw [← integral_add_compl hGm i1, ← integral_add_compl hGm i2,
      setIntegral_congr_fun (g := fun ω => x + B (θ s n ω) ω) hGm (fun ω h => by simp only [h1 ω h]),
      setIntegral_congr_fun (g := fun ω => x + B (θ t n ω) ω) hGm.compl (fun ω h => by simp only [h2 ω h])] at e1
    linarith
  rw [← setIntegral_congr_set hGG, ← setIntegral_congr_set hGG]
  have T : ∀ t, Tendsto (fun n => ∫ ω in G', x + B (θ t n ω) ω ∂P) atTop (𝓝 (∫ ω in G', diffusion B σ x t ω ∂P)) := fun t =>
    tendsto_setIntegral_of_L1' _ (hI t).1 (Eventually.of_forall fun n => (b.y_int x (hw t n) (hU t n)).1) (hLp t) G'
  refine tendsto_nhds_unique (T t) ((T s).congr fun n => (key n).symm)
end fwd

section bwd
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

noncomputable def dy (t : ℝ≥0) (k j : ℕ) : ℝ≥0 := t * j / 2 ^ k

lemma dy_dense (t a c : ℝ≥0) (hac : a < c) (hct : c ≤ t) : ∃ k j : ℕ, j ≤ 2 ^ k ∧ a < dy t k j ∧ dy t k j < c := by
  have ht : 0 < t := (zero_le.trans_lt hac).trans_le hct
  have hε : 0 < (c - a : ℝ≥0) := tsub_pos_of_lt hac
  obtain ⟨k, hk⟩ := exists_nat_gt (t / (c - a))
  have hk2 : t < (c - a) * 2 ^ k := by
    rw [div_lt_iff₀ hε] at hk
    calc t < k * (c - a) := hk
      _ ≤ 2 ^ k * (c - a) := by gcongr; exact_mod_cast Nat.lt_two_pow_self.le
      _ = _ := mul_comm _ _
  have h1 : a * 2 ^ k / t < ((⌊a * 2 ^ k / t⌋₊ + 1 : ℕ) : ℝ≥0) := by push_cast; exact Nat.lt_floor_add_one _
  have h2 : ((⌊a * 2 ^ k / t⌋₊ : ℕ) : ℝ≥0) ≤ a * 2 ^ k / t := Nat.floor_le zero_le
  set j := ⌊a * 2 ^ k / t⌋₊ with hj
  have h3 : a < dy t k (j+1) := by
    unfold dy
    rw [lt_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ ht] at h1; rw [mul_comm t]; exact h1
  have h4 : dy t k (j+1) < c := by
    unfold dy
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    calc t * ((j:ℝ≥0) + 1) = t * j + t := by ring
      _ ≤ a * 2 ^ k + t := by
          have h7 := (le_div_iff₀ ht).1 h2
          rw [mul_comm] at h7; exact add_le_add h7 le_rfl
      _ < a * 2 ^ k + (c - a) * 2 ^ k := by gcongr
      _ = (a + (c - a)) * 2 ^ k := by ring
      _ = c * 2 ^ k := by rw [add_tsub_cancel_of_le hac.le]
  refine ⟨k, j + 1, ?_, h3, h4⟩
  have h5 := h4.trans_le hct
  unfold dy at h5
  rw [div_lt_iff₀ (by positivity)] at h5
  have h6 : ((j + 1 : ℕ) : ℝ≥0) < 2 ^ k := lt_of_mul_lt_mul_left h5 zero_le
  exact_mod_cast h6.le

lemma diff_zero (x : ℝ) (σ : ℝ → ℝ) (ω : Ω) : diffusion B σ x 0 ω = x + B 0 ω := by
  unfold diffusion
  have : {u : ℝ≥0 | ((0:ℝ≥0):ℝ≥0∞) ≤ clock B σ x ω u} = univ := by ext; simp
  rw [this]; congr 2
  exact le_antisymm (csInf_le (OrderBot.bddBelow _) (mem_univ 0)) zero_le

variable (b : BM B P)
include b

lemma BM.dyad {σ : ℝ → ℝ} (hX : IsMartingaleInHistory P (diffusion B σ 2)) (t : ℝ≥0) (k : ℕ) (m : ℕ) :
    1 ≤ ∫ ω in {ω | ∀ j ≤ m, 1 < diffusion B σ 2 (dy t k j) ω}, (diffusion B σ 2 (dy t k m) ω - 1) ∂P := by
  set X := diffusion B σ 2 with hXd
  have hnm : ∀ r, NullMeasurableSet {ω | 1 < X r ω} P := fun r => nullMeasurableSet_lt aemeasurable_const (hX.1 r).1.aemeasurable
  have hS : ∀ m, NullMeasurableSet {ω | ∀ j ≤ m, 1 < X (dy t k j) ω} P := by
    intro m
    have : {ω | ∀ j ≤ m, 1 < X (dy t k j) ω} = ⋂ j : ℕ, ⋂ (_ : j ≤ m), {ω | 1 < X (dy t k j) ω} := by ext; simp
    rw [this]
    exact NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun _ => hnm _
  induction m with
  | zero =>
    have e : ∀ᵐ ω ∂P, X (dy t k 0) ω = 2 := by
      filter_upwards [b.hB.eval_zero_ae_eq_zero] with ω hω
      simp [dy, hXd, diff_zero, hω]
    have e2 : ({ω | ∀ j ≤ 0, 1 < X (dy t k j) ω} : Set Ω) =ᵐ[P] (univ : Set Ω) := by
      filter_upwards [e] with ω hω
      refine propext ⟨fun _ => trivial, fun _ j hj => ?_⟩
      rw [Nat.le_zero.1 hj, hω]; norm_num
    rw [setIntegral_congr_set e2, setIntegral_univ, integral_congr_ae (g := fun _ => (1:ℝ))]
    · simp
    · filter_upwards [e] with ω hω; rw [hω]; norm_num
  | succ m ih =>
    have hle : dy t k m ≤ dy t k (m+1) := by unfold dy; gcongr; simp
    have hh : MeasurableSet[history X (dy t k m)] {ω | ∀ j ≤ m, 1 < X (dy t k j) ω} := by
      have : {ω | ∀ j ≤ m, 1 < X (dy t k j) ω} = ⋂ j : ℕ, ⋂ (_ : j ≤ m), {ω | 1 < X (dy t k j) ω} := by ext; simp
      rw [this]
      refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
      have hj' : dy t k j ≤ dy t k m := by unfold dy; gcongr
      have : MeasurableSpace.comap (X (dy t k j)) inferInstance ≤ history X (dy t k m) :=
        le_iSup (fun s : Set.Iic (dy t k m) => MeasurableSpace.comap (X s.val) inferInstance) ⟨_, hj'⟩
      exact this _ ⟨Ioi 1, measurableSet_Ioi, rfl⟩
    have h1 := hX.2 _ _ hle _ hh
    have hsub : ∀ r, ∫ ω in {ω | ∀ j ≤ m, 1 < X (dy t k j) ω}, (X r ω - 1) ∂P = (∫ ω in {ω | ∀ j ≤ m, 1 < X (dy t k j) ω}, X r ω ∂P) - ∫ ω in {ω | ∀ j ≤ m, 1 < X (dy t k j) ω}, (1:ℝ) ∂P :=
      fun r => integral_sub (hX.1 r).integrableOn (integrable_const _)
    have hi1 : Integrable (fun ω => X (dy t k (m+1)) ω - 1) P := (hX.1 _).sub (integrable_const _)
    rw [hsub, ← h1, ← hsub, ← integral_inter_add_sdiff₀ (hnm (dy t k (m+1))) hi1.integrableOn] at ih
    have hneg : ∫ ω in {ω | ∀ j ≤ m, 1 < X (dy t k j) ω} \ {ω | 1 < X (dy t k (m+1)) ω}, (X (dy t k (m+1)) ω - 1) ∂P ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      rw [Filter.EventuallyLE, ae_restrict_iff'₀ ((hS m).diff (hnm _))]
      refine ae_of_all _ fun ω h => ?_
      have : ¬ 1 < X (dy t k (m+1)) ω := h.2
      simp only [Pi.zero_apply]; linarith
    have e : {ω | ∀ j ≤ m + 1, 1 < X (dy t k j) ω} = {ω | ∀ j ≤ m, 1 < X (dy t k j) ω} ∩ {ω | 1 < X (dy t k (m+1)) ω} := by
      ext ω
      simp only [mem_setOf_eq, mem_inter_iff]
      refine ⟨fun h => ⟨fun j hj => h j (by omega), h _ le_rfl⟩, fun h j hj => ?_⟩
      rcases Nat.lt_or_ge m j with h' | h'
      · have : j = m + 1 := by omega
        rw [this]; exact h.2
      · exact h.1 j h'
    rw [e]; linarith

lemma BM.right {σ : ℝ → ℝ} (hσ : SS σ) (hX : IsMartingaleInHistory P (diffusion B σ 2)) :
    (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞ := by
  by_contra hfin
  set D := ∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2) with hD
  obtain ⟨t', ht'⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 4)) hfin)
  set t : ℝ≥0 := (t' : ℝ≥0) with ht
  set E : ℝ≥0 → Set Ω := fun v => {ω | (t:ℝ≥0∞) ≤ Acc B 2 (VV σ) ω v} ∪ {ω | 2 + B v ω < 1} with hE
  set θ : ℕ → Ω → ℝ≥0 := fun n => st E n with hθ
  have hw : ∀ n, WST (Fil b.hm) (θ n) := by
    intro n
    refine st_wst _ (fun v => (measurableSet_le measurable_const (b.Acc_adapt 2 hσ.meas v)).union (measurableSet_lt (measurable_const.add (b.adapt v)) measurable_const)) ?_
    intro ω v u h hvu
    rcases h with h | h
    · exact ⟨Ioo v u, isOpen_Ioo, nonempty_Ioo.2 hvu, fun r hr => ⟨hr.2, Or.inl (le_trans h (Acc_mono 2 _ ω hr.1.le))⟩⟩
    · refine ⟨{r | 2 + B r ω < 1} ∩ Iio u, (isOpen_lt (continuous_const.add (b.hc ω)) continuous_const).inter isOpen_Iio, ⟨v, h, hvu⟩, fun r hr => ⟨hr.2, Or.inr hr.1⟩⟩
  have hU : ∀ n ω, θ n ω ≤ n := fun n ω => st_le _ _ _
  have hge : ∀ᵐ ω ∂P, ∀ n, ∀ v ≤ θ n ω, 1 ≤ 2 + B v ω := by
    filter_upwards [b.hB.eval_zero_ae_eq_zero] with ω hω n v hv
    rcases eq_or_ne (θ n ω) 0 with h | h
    · rw [h] at hv; rw [nonpos_iff_eq_zero.1 hv, hω]; norm_num
    · have hcl : IsClosed {r | 1 ≤ 2 + B r ω} := isClosed_le continuous_const (continuous_const.add (b.hc ω))
      have hsub : Iio (θ n ω) ⊆ {r | 1 ≤ 2 + B r ω} := fun r hr => by
        have := st_notMem (E := E) hr
        simp only [hE, mem_union, mem_setOf_eq, not_or, not_lt] at this
        exact this.2
      have := closure_minimal hsub hcl
      rw [closure_Iio' ⟨0, pos_of_ne_zero h⟩] at this
      exact this hv
  have hi := fun n => b.y_int 2 (hw n) (hU n)
  have hmy : ∀ n, Measurable fun ω => 2 + B (θ n ω) ω := fun n => measurable_const.add (b.meas_at (hw n).meas)
  have hΦ : Measurable fun z : ℝ => ENNReal.ofReal (z - 1) := by fun_prop
  have hbound : ∀ n, ∫⁻ ω, ENNReal.ofReal (2 + B (θ n ω) ω - 1) * Acc B 2 (VV σ) ω (θ n ω) ∂P ≤ 4 * D := by
    intro n
    have h1 := b.ito (hΦ.mul hσ.meas) 2 (hw n) (hU n)
    have h2 := b.lin2 2 hσ.meas (hw n) hΦ (hΦ.comp (hmy n)) (by
      intro s G hG hs
      have hG' : MeasurableSet G := (Fil b.hm).le s _ hG
      have j1 : Integrable (fun ω => 2 + B (θ n ω) ω - 1) (P.restrict G) := ((hi n).1.sub (integrable_const _)).integrableOn
      have j2 : Integrable (fun ω => 2 + B s ω - 1) (P.restrict G) := ((b.int 2 s).sub (integrable_const _)).integrableOn
      simp only [Function.comp]
      rw [← ofReal_integral_eq_lintegral_ofReal j1, ← ofReal_integral_eq_lintegral_ofReal j2,
        integral_sub (hi n).1.integrableOn (integrable_const _), integral_sub (b.int 2 s).integrableOn (integrable_const _),
        b.stopG 2 (hw n) (hU n) s hG hs]
      · rw [Filter.EventuallyLE, ae_restrict_iff' hG']
        filter_upwards [hge] with ω hω h
        have := hω n s (hs ω h); simp only [Pi.zero_apply]; linarith
      · rw [Filter.EventuallyLE, ae_restrict_iff' hG']
        filter_upwards [hge] with ω hω h
        have := hω n _ le_rfl; simp only [Pi.zero_apply]; linarith)
    refine h2.trans (h1.symm.le.trans ?_)
    have h3 : ∀ᵐ ω ∂P, ∫⁻ z, ker 2 (2 + B (θ n ω) ω) z * (ENNReal.ofReal (z - 1) * VV σ z) ≤ ENNReal.ofReal (2 * (2 + B (θ n ω) ω)) * D := by
      filter_upwards [hge] with ω hω
      have hy := hω n _ le_rfl
      rw [hD, ← lintegral_indicator measurableSet_Ioi]
      have hmm : Measurable ((Ioi (1:ℝ)).indicator fun y => ENNReal.ofReal (|y| / σ y ^ 2)) := by
        have := hσ.m
        exact Measurable.indicator (by fun_prop) measurableSet_Ioi
      rw [← lintegral_const_mul _ hmm]
      refine lintegral_mono fun z => ?_
      by_cases hz : 1 < z
      · rw [indicator_of_mem (show z ∈ Ioi (1:ℝ) from hz)]
        refine mul_le_mul' ?_ ?_
        · unfold ker; split_ifs <;> exact ENNReal.ofReal_le_ofReal (by linarith)
        · unfold VV
          rw [← ENNReal.ofReal_mul (by linarith), abs_of_pos (by linarith), div_eq_mul_inv]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · rw [ENNReal.ofReal_of_nonpos (by linarith : z - 1 ≤ 0)]; simp
    refine (lintegral_mono_ae h3).trans ?_
    rw [lintegral_mul_const _ (by have := hmy n; fun_prop)]
    gcongr
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi n).1.const_mul 2), integral_const_mul, (hi n).2]
    · norm_num
    · filter_upwards [hge] with ω hω
      have := hω n _ le_rfl; simp only [Pi.zero_apply]; linarith
  set X := diffusion B σ 2 with hXd
  set S : ℕ → Set Ω := fun k => {ω | ∀ j ≤ 2 ^ k, 1 < X (dy t k j) ω} with hSd
  have hnm : ∀ r, NullMeasurableSet {ω | 1 < X r ω} P := fun r => nullMeasurableSet_lt aemeasurable_const (hX.1 r).1.aemeasurable
  have hSm : ∀ k, NullMeasurableSet (S k) P := by
    intro k
    have : S k = ⋂ j : ℕ, ⋂ (_ : j ≤ 2 ^ k), {ω | 1 < X (dy t k j) ω} := by ext; simp [hSd]
    rw [this]
    exact NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun _ => hnm _
  have hSa : Antitone S := by
    refine antitone_nat_of_succ_le fun k ω h j hj => ?_
    have h2 := h (2 * j) (by rw [pow_succ]; omega)
    have e : dy t (k+1) (2 * j) = dy t k j := by
      unfold dy; push_cast; rw [pow_succ]; field_simp
    rwa [e] at h2
  have hdt : ∀ k, dy t k (2 ^ k) = t := by intro k; unfold dy; push_cast; field_simp
  set T : Set Ω := ⋂ k, S k with hT
  have hTm : NullMeasurableSet T P := NullMeasurableSet.iInter hSm
  have hXi : Integrable (fun ω => X t ω - 1) P := (hX.1 t).sub (integrable_const _)
  have hlim : Tendsto (fun k => ∫ ω, (S k).indicator (fun ω => X t ω - 1) ω ∂P) atTop (𝓝 (∫ ω, T.indicator (fun ω => X t ω - 1) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖X t ω - 1‖) (fun k => hXi.1.indicator₀ (hSm k)) hXi.norm
      (fun k => ae_of_all _ fun ω => norm_indicator_le_norm_self _ _) (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ T
    · rw [indicator_of_mem h]
      refine tendsto_const_nhds.congr fun k => ?_
      rw [indicator_of_mem (mem_iInter.1 h k)]
    · rw [indicator_of_notMem h]
      obtain ⟨k0, hk0⟩ : ∃ k, ω ∉ S k := by simpa [hT] using h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k0] with k hk
      rw [indicator_of_notMem fun h' => hk0 (hSa hk h')]
  have hT1 : 1 ≤ ∫ ω in T, (X t ω - 1) ∂P := by
    rw [← integral_indicator₀ hTm]
    refine ge_of_tendsto' hlim fun k => ?_
    rw [integral_indicator₀ (hSm k)]
    have := b.dyad hX t k (2 ^ k)
    rw [hdt] at this; exact this
  have hTpos : ∀ ω ∈ T, 1 < X t ω := fun ω h => by
    have := (mem_iInter.1 h 0) (2 ^ 0) le_rfl
    rwa [hdt] at this
  have hT2 : (1:ℝ≥0∞) ≤ ∫⁻ ω in T, ENNReal.ofReal (X t ω - 1) ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal hXi.integrableOn]
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hT1
    · rw [Filter.EventuallyLE, ae_restrict_iff'₀ hTm]
      exact ae_of_all _ fun ω h => by have := hTpos ω h; simp only [Pi.zero_apply]; linarith
  -- on T the stopped path reaches clock level t
  have hev : ∀ᵐ ω ∂P, ω ∈ T → ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (X t ω - 1) * t ≤ ENNReal.ofReal (2 + B (θ n ω) ω - 1) * Acc B 2 (VV σ) ω (θ n ω) := by
    filter_upwards [b.Acc_fin 2 hσ.meas (fun n => hσ.loc _ _), b.Acc_top 2 hσ.meas hσ.pos] with ω hf htop hω
    have hlow : ∀ v, 2 + B v ω < 1 → (t:ℝ≥0∞) ≤ Acc B 2 (VV σ) ω v := by
      intro v hv
      by_contra hc
      rw [not_le] at hc
      have ho : IsOpen {r | 2 + B r ω < 1} := isOpen_lt (continuous_const.add (b.hc ω)) continuous_const
      obtain ⟨v', hv', hIcc⟩ := exists_Icc_mem_subset_of_mem_nhdsGE (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv))
      obtain ⟨w, hw1, hw2⟩ : ∃ w, v < w ∧ Icc v w ⊆ {r | 2 + B r ω < 1} := by
        have h1 := hIcc.1
        rw [mem_nhdsGE_iff_exists_Icc_subset] at h1
        obtain ⟨w, hw, hsub⟩ := h1
        exact ⟨w, hw, hsub.trans hIcc.2⟩
      have hst := Acc_strict b 2 hσ.meas hσ.pos ω hw1 (hf v)
      set a := (Acc B 2 (VV σ) ω v).toNNReal with ha
      set c := min (Acc B 2 (VV σ) ω w).toNNReal t with hc'
      have ea : (a:ℝ≥0∞) = Acc B 2 (VV σ) ω v := ENNReal.coe_toNNReal (hf v)
      have ec : (((Acc B 2 (VV σ) ω w).toNNReal : ℝ≥0) : ℝ≥0∞) = Acc B 2 (VV σ) ω w := ENNReal.coe_toNNReal (hf w)
      have hac : a < c := by
        refine lt_min ?_ ?_
        · rw [← ENNReal.coe_lt_coe, ea, ec]; exact hst
        · rw [← ENNReal.coe_lt_coe, ea]; exact hc
      obtain ⟨k, j, hj, h1, h2⟩ := dy_dense t a c hac (min_le_right _ _)
      have hXr := (mem_iInter.1 hω k) j hj
      set r := dy t k j with hr
      have hmem : w ∈ {u : ℝ≥0 | (r : ℝ≥0∞) ≤ clock B σ 2 ω u} := by
        rw [mem_setOf_eq, clock_eq, ← ec]; exact_mod_cast (h2.le.trans (min_le_left _ _))
      have hlo : v ≤ sInf {u : ℝ≥0 | (r : ℝ≥0∞) ≤ clock B σ 2 ω u} := by
        refine le_csInf ⟨w, hmem⟩ fun u hu => ?_
        by_contra hlt
        rw [not_le] at hlt
        have h3 : (r:ℝ≥0∞) ≤ a := by rw [ea]; exact le_trans hu (Acc_mono 2 _ ω hlt.le)
        exact absurd (by exact_mod_cast h3 : r ≤ a) (not_le.2 h1)
      have hhi : sInf {u : ℝ≥0 | (r : ℝ≥0∞) ≤ clock B σ 2 ω u} ≤ w := csInf_le (OrderBot.bddBelow _) hmem
      have h4 : X r ω < 1 := hw2 ⟨hlo, hhi⟩
      linarith
    obtain ⟨u, hu⟩ := htop t
    obtain ⟨m, hm⟩ := exists_nat_ge u
    filter_upwards [eventually_ge_atTop m] with n hn
    have htn : (t:ℝ≥0∞) ≤ Acc B 2 (VV σ) ω (n:ℝ≥0) := hu.trans (Acc_mono 2 _ ω (hm.trans (by exact_mod_cast hn)))
    have eθ : θ n ω = sInf {v | (t:ℝ≥0∞) ≤ Acc B 2 (VV σ) ω v} := by
      rw [← st_eq htn]
      simp only [hθ, st]
      congr 2
      ext v
      simp only [hE, mem_setOf_eq, mem_union]
      exact ⟨fun h => h.elim id (hlow v), Or.inl⟩
    have eX : X t ω = 2 + B (θ n ω) ω := by rw [eθ]; rfl
    rw [eX]
    gcongr
    refine Acc_right 2 ω hf fun v hv => ?_
    rw [eθ, gt_iff_lt, csInf_lt_iff (OrderBot.bddBelow _) ⟨(n:ℝ≥0), htn⟩] at hv
    obtain ⟨w, hw1, hw2⟩ := hv
    exact le_trans hw1 (Acc_mono 2 _ ω hw2.le)
  have hfatou : ∫⁻ ω in T, ENNReal.ofReal (X t ω - 1) * t ∂P ≤ 4 * D := by
    rw [← lintegral_indicator₀ hTm]
    calc _ ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal (2 + B (θ n ω) ω - 1) * Acc B 2 (VV σ) ω (θ n ω)) atTop ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hev] with ω hω
          by_cases h : ω ∈ T
          · rw [indicator_of_mem h]; exact le_liminf_of_le (by isBoundedDefault) (hω h)
          · rw [indicator_of_notMem h]; exact zero_le
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (2 + B (θ n ω) ω - 1) * Acc B 2 (VV σ) ω (θ n ω) ∂P) atTop :=
          lintegral_liminf_le fun n => (hΦ.comp (hmy n)).mul (b.Acc_meas 2 hσ.meas (hw n).meas)
      _ ≤ 4 * D := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top] at hfatou
  have : (t:ℝ≥0∞) ≤ 4 * D := by
    calc (t:ℝ≥0∞) = 1 * t := (one_mul _).symm
      _ ≤ _ := by gcongr
      _ ≤ _ := hfatou
  have ht2 : (t:ℝ≥0∞) = (t':ℝ≥0∞) := by simp [ht]
  rw [ht2] at this
  exact absurd this (not_le.2 ht')

omit [IsProbabilityMeasure P] in
lemma BM.neg : BM (-B) P where
  hB := b.hB.neg
  hm t := (b.hm t).neg
  hc ω := (b.hc ω).neg

lemma BM.left {σ : ℝ → ℝ} (hσ : SS σ) (hX : IsMartingaleInHistory P (diffusion B σ (-2))) :
    (∫⁻ y in Set.Iio (-1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞ := by
  have hσ' : SS (fun y => σ (-y)) := by
    refine ⟨hσ.m.comp measurable_neg, fun x => hσ.nz _, fun a c => ?_⟩
    have h := hσ.li (-c) (-a)
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding (f := fun y => (σ y ^ 2)⁻¹) (s := Icc (-c) (-a))
    have h2 := this.2 h
    simpa [Function.comp_def] using h2
  have hd : ∀ t ω, diffusion (-B) (fun y => σ (-y)) 2 t ω = - diffusion B σ (-2) t ω := by
    intro t ω
    have hc : ∀ u, clock (-B) (fun y => σ (-y)) 2 ω u = clock B σ (-2) ω u := by
      intro u
      unfold clock
      refine lintegral_congr fun s => ?_
      simp only [Pi.neg_apply]
      congr 4; ring
    unfold diffusion
    simp_rw [hc]
    simp only [Pi.neg_apply]; ring
  have hX' : IsMartingaleInHistory P (diffusion (-B) (fun y => σ (-y)) 2) := by
    have e : diffusion (-B) (fun y => σ (-y)) 2 = fun t ω => - diffusion B σ (-2) t ω := by ext t ω; exact hd t ω
    rw [e]
    refine ⟨fun t => (hX.1 t).neg, fun s t hst A hA => ?_⟩
    rw [integral_neg, integral_neg, hX.2 s t hst A]
    refine (show history (fun t ω => - diffusion B σ (-2) t ω) s ≤ history (diffusion B σ (-2)) s from ?_) _ hA
    refine iSup_mono fun r => ?_
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨Neg.neg ⁻¹' C, measurable_neg hC, rfl⟩
  have h := b.neg.right hσ' hX'
  rw [← h, ← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi, ← lintegral_neg_eq_self]
  refine lintegral_congr fun y => ?_
  by_cases hy : 1 < y
  · rw [indicator_of_mem (show -y ∈ Iio (-1:ℝ) from neg_lt_neg hy), indicator_of_mem (show y ∈ Ioi (1:ℝ) from hy), abs_neg]
  · rw [indicator_of_notMem (show -y ∉ Iio (-1:ℝ) from fun h => hy (by have : -y < -1 := h; linarith)), indicator_of_notMem (show y ∉ Ioi (1:ℝ) from hy)]
end bwd
end OMA.Aux228950

open MeasureTheory ProbabilityTheory OMA.Aux228950 in
theorem OMA.solution : type_of% @OMA.S_mo_228950.main := by
  intro Ω _ P _ B σ hB hm hc hσm hσ hli
  have b : BM B P := ⟨hB, hm, hc⟩
  have s : SS σ := ⟨hσm, hσ, hli⟩
  constructor
  · intro h
    exact ⟨b.left s (h (-2)), b.right s (h 2)⟩
  · rintro ⟨hl, hr⟩ x
    exact b.forward s x hl hr
