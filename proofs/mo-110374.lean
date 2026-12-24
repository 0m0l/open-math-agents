import OMAStatements.S_mo_110374

/-!
# Sharp Perron inversion with a joint Hadamard cutoff

Source: https://mathoverflow.net/questions/110374
Credit: @asieke. The conjugate product convention follows Patterson as
cited in the question's comments. Abel summation uses Mathlib's
LSeries_eq_mul_integral'. The transform of the unit Gaussian and the
Riemann–Lebesgue lemma are also from Mathlib.

The symmetric sum of the two translates of the weighted floor, minus
a suitable Gaussian, is divisible by position in L¹. Its Fourier integral
is then a boundary difference of a function vanishing at infinity.
This proves the midpoint convention without inverting a Dirichlet series
term by term. Insert each paired zero into a finite-frequency seed by
differentiation. The missing product is close to one in relative error.
This lets us use a bound for the full quotient on the line, avoiding
any exponentially large bound for the bare reciprocal gamma factor.
-/

open Filter Topology MeasureTheory FourierTransform
open scoped Real ComplexConjugate
open OMA.S_mo_110374
noncomputable section
namespace ZeroInversion

variable {c x y u t T : ℝ} {f g : ℝ → ℂ} {s r : ℂ} {ρ : ℕ → ℂ} {N M : ℕ}

lemma point_re (c t : ℝ) : (point c t).re = c := by
  simp [point]

lemma point_ne (hc : 1 < c) (t : ℝ) : point c t ≠ 0 := by
  intro h
  have := point_re c t
  rw [h, Complex.zero_re] at this
  linarith

lemma point_cont (c : ℝ) : Continuous (point c) := by
  unfold point
  fun_prop

lemma abel (hs : 1 < s.re) :
    riemannZeta s / s = ∫ r in Set.Ioi (1 : ℝ), (⌊r⌋₊ : ℂ) * (r : ℂ) ^ (-(s + 1)) := by
  have hne : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs,
    mul_div_cancel_left₀ _ hne]
  · simp [Nat.card_Icc]
  · simpa [Nat.card_Icc] using
      (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)

def staircase (c y : ℝ) : ℂ := (⌊Real.exp y⌋₊ : ℂ) * (Real.exp (-c*y) : ℂ)

lemma stair_zero (hy : y < 0) : staircase c y = 0 := by
  simp [staircase, Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr hy)]

lemma stair_int (hc : 1 < c) : Integrable (staircase c) := by
  have hm : IntegrableOn (fun y => Real.exp ((1-c)*y)) (Set.Ici (0 : ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (sub_neg.mpr hc) 0)
  apply ((integrable_indicator_iff measurableSet_Ici).mpr hm).mono'
  · unfold staircase
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · exact (measurable_of_countable (fun n : ℕ => (n : ℂ))).comp Real.continuous_exp.measurable.nat_floor
    · fun_prop
  filter_upwards with y
  by_cases h : 0 ≤ y
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr h)]
    simp only [staircase, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rw [show (1-c)*y = y + -c*y by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos y).le) (Real.exp_pos _).le
  · rw [Set.indicator_of_notMem (show y ∉ Set.Ici (0 : ℝ) from h), stair_zero (lt_of_not_ge h),
      norm_zero]

def mass (c : ℝ) : ℝ := ∫ y, ‖staircase c y‖

lemma mass_nonneg (c : ℝ) : 0 ≤ mass c := integral_nonneg (fun _ => norm_nonneg _)

lemma mellin (hc : 1 < c) (t : ℝ) :
    𝓕 (staircase c) t = riemannZeta (point c t) / point c t := by
  rw [abel (by rwa [point_re] : 1 < (point c t).re),
    Real.fourier_real_eq_integral_exp_smul]
  have hcng := integral_comp_exp_Ioi
    (fun r : ℝ => (⌊r⌋₊ : ℂ) * (r : ℂ) ^ (-(point c t + 1))) 0
  rw [Real.exp_zero] at hcng
  rw [← hcng, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : 0 ≤ y
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hy), smul_eq_mul, Complex.real_smul,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
      ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp, staircase,
      Complex.ofReal_exp, Complex.ofReal_exp]
    rw [mul_left_comm, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    unfold point
    push_cast
    ring_nf
  · rw [Set.indicator_of_notMem (show y ∉ Set.Ici (0 : ℝ) from hy),
      stair_zero (lt_of_not_ge hy), smul_zero]

lemma quotient_bound (hc : 1 < c) (t : ℝ) :
    ‖riemannZeta (point c t) / point c t‖ ≤ mass c := by
  rw [← mellin hc, Real.fourier_eq]
  apply (norm_integral_le_integral_norm _).trans
  simp only [Circle.norm_smul, mass, le_refl]

lemma ft_cont (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

lemma ft_add (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    𝓕 (fun u => f u + g u) t = 𝓕 f t + 𝓕 g t := by
  simp only [Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff _).mpr hf)
    ((Real.fourierIntegral_convergent_iff _).mpr hg)

lemma ft_sub (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    𝓕 (fun u => f u - g u) t = 𝓕 f t - 𝓕 g t := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff _).mpr hf)
    ((Real.fourierIntegral_convergent_iff _).mpr hg)

lemma ft_mul (s : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    𝓕 (fun u => s * f u) t = s * 𝓕 f t := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

lemma primitive (hf : Integrable f) (hb : Integrable (fun u : ℝ => u⁻¹ • f u)) :
    Tendsto (fun T : ℝ => ∫ t in -T..T, 𝓕 f t) atTop (𝓝 0) := by
  let b (u : ℝ) := u⁻¹ • f u
  let a : ℂ := -2 * π * Complex.I
  have ha : a ≠ 0 := by
    unfold a
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have he : (fun u : ℝ => u • b u) =ᵐ[volume] f := by
    have hne : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with u hu
    exact smul_inv_smul₀ hu _
  have hd (t : ℝ) : HasDerivAt (𝓕 b) (a * 𝓕 f t) t := by
    rw [← ft_mul]
    have he' : (fun u : ℝ => (a * (u : ℂ)) • b u) =ᵐ[volume] (fun u => a * f u) := by
      filter_upwards [he] with u hu
      change u • b u = f u at hu
      rw [← hu, Complex.real_smul, smul_eq_mul, mul_assoc]
    rw [← Real.fourier_congr_ae he']
    exact Real.hasDerivAt_fourier hb (hf.congr he.symm) t
  have hi (T : ℝ) : (∫ t in -T..T, 𝓕 f t) = (𝓕 b T - 𝓕 b (-T)) / a := by
    rw [eq_div_iff ha, mul_comm, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_const.mul (ft_cont hf)).intervalIntegrable _ _)
  simp_rw [hi]
  have hl := Real.zero_at_infty_fourier b
  simpa only [sub_zero, zero_div, Function.comp_def] using
    ((hl.mono_left atTop_le_cocompact).sub
      ((hl.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot)).div_const a

def gauss (u : ℝ) : ℂ := Complex.exp (-(π : ℂ) * (u : ℂ)^2)

lemma gauss_zero : gauss 0 = 1 := by simp [gauss]

lemma gauss_neg (u : ℝ) : gauss (-u) = gauss u := by simp [gauss]

lemma gauss_deriv : Differentiable ℝ gauss := by
  unfold gauss
  fun_prop

lemma gauss_int : Integrable gauss :=
  integrable_cexp_neg_mul_sq (b := (π : ℂ)) Real.pi_pos

lemma gauss_lim :
    Tendsto (fun T : ℝ => ∫ t in -T..T, 𝓕 gauss t) atTop (𝓝 1) := by
  have hf : 𝓕 gauss = gauss := by
    unfold gauss
    simpa using fourier_gaussian_pi (b := 1) (by simp)
  have hi : (∫ u, gauss u) = 1 := by
    simpa [gauss, div_self (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')] using
      integral_gaussian_complex (b := (π : ℂ)) Real.pi_pos
  rw [hf, ← hi]
  exact intervalIntegral_tendsto_integral gauss_int tendsto_neg_atTop_atBot tendsto_id

lemma quotient_int (hf : Integrable f) (hev : ∀ u, f (-u) = f u)
    (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 = 0)
    (he : ∀ᶠ u in 𝓝[>] (0 : ℝ), f u = g u) :
    Integrable (fun u : ℝ => u⁻¹ • f u) := by
  let B := ‖deriv g 0‖ + 1
  have hB : 0 ≤ B := by unfold B; positivity
  have hlim := ((hasDerivAt_iff_tendsto_slope_zero.mp hg.hasDerivAt).mono_left
    (nhdsGT_le_nhdsNE 0)).norm
  have hle : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖u⁻¹ • f u‖ ≤ B := by
    filter_upwards [he, hlim.eventually (gt_mem_nhds (show ‖deriv g 0‖ < B by
      unfold B; linarith))] with u hu h
    rw [hu]
    simpa only [zero_add, hg0, sub_zero] using h.le
  obtain ⟨δ, hδ, hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hle
  change 0 < δ at hδ
  have hi : IntegrableOn (fun _ : ℝ => B) (Set.Ioo (-δ) δ) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  apply (((integrable_indicator_iff measurableSet_Ioo).mpr hi).add
    (hf.norm.const_mul δ⁻¹)).mono'
  · exact (measurable_id.inv.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  filter_upwards with u
  simp only [Pi.add_apply]
  by_cases hu : |u| < δ
  · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr (abs_lt.mp hu))]
    apply le_add_of_le_of_nonneg _ (by positivity)
    by_cases h0 : u = 0
    · simpa [h0]
    have heq : f |u| = f u := by
      rcases le_total 0 u with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hev]
    have ha : ‖|u|⁻¹ • f |u|‖ ≤ B := hh ⟨abs_pos.mpr h0, hu⟩
    simpa only [heq, norm_smul, norm_inv, Real.norm_eq_abs, abs_abs] using ha
  · rw [Set.indicator_of_notMem (fun h => hu (abs_lt.mpr (Set.mem_Ioo.mp h))), zero_add,
      norm_smul, norm_inv, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hδ (le_of_not_gt hu)
      |>.trans_eq (one_div δ) |>.trans' (one_div |u|).symm.le) (norm_nonneg _)

lemma oscillation (hf : Integrable f) (hev : ∀ u, f (-u) = f u)
    (hg : DifferentiableAt ℝ g 0) (he : ∀ᶠ u in 𝓝[>] (0 : ℝ), f u = g u) :
    Tendsto (fun T : ℝ => ∫ t in -T..T, 𝓕 f t) atTop (𝓝 (g 0)) := by
  let p (u : ℝ) := g 0 * gauss u
  have hp : Integrable p := gauss_int.const_mul _
  have hsub : Integrable (fun u => f u - p u) := hf.sub hp
  have hb : Integrable (fun u : ℝ => u⁻¹ • (f u - p u)) := by
    apply quotient_int (g := fun u => g u - p u) hsub
    · intro u
      simp only [hev, p, gauss_neg]
    · exact hg.sub ((gauss_deriv 0).const_mul _)
    · simp [p, gauss_zero]
    · filter_upwards [he] with u hu
      rw [hu]
  have hr := primitive hsub hb
  have hlim : Tendsto (fun T : ℝ => ∫ t in -T..T, 𝓕 p t) atTop (𝓝 (g 0)) := by
    simp_rw [show 𝓕 p = fun t => g 0 * 𝓕 gauss t from funext (fun t => ft_mul _ _ t),
      intervalIntegral.integral_const_mul]
    simpa using gauss_lim.const_mul (g 0)
  have hfn (T : ℝ) : (∫ t in -T..T, 𝓕 (fun u => f u - p u) t) +
      (∫ t in -T..T, 𝓕 p t) = ∫ t in -T..T, 𝓕 f t := by
    simp_rw [ft_sub hf hp]
    rw [intervalIntegral.integral_sub ((ft_cont hf).intervalIntegrable _ _)
      ((ft_cont hp).intervalIntegrable _ _), sub_add_cancel]
  simpa only [hfn, zero_add] using hr.add hlim

lemma right_mid (hx : 0 < x) :
    ∀ᶠ z in 𝓝[>] x, 0 < z ∧ midpoint z = (⌊x⌋₊ : ℂ) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Nat.lt_floor_add_one x))] with z h₁ h₂
  change x < z at h₁
  have hz := hx.trans h₁
  have hf := (Nat.floor_eq_iff hz.le).mpr ⟨(Nat.floor_le hx.le).trans h₁.le, h₂⟩
  have hc : ⌈z⌉₊ = ⌊x⌋₊ + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact ⟨lt_of_le_of_lt (Nat.floor_le hx.le) h₁, le_of_lt h₂⟩
  refine ⟨hz, ?_⟩
  rw [OMA.S_mo_110374.midpoint, hf, hc, Nat.add_sub_cancel]
  ring

def symm (f : ℝ → ℂ) (y u : ℝ) := f (u+y) + f (-u+y)

lemma symm_even (f : ℝ → ℂ) (y u : ℝ) : symm f y (-u) = symm f y u := by
  simp only [symm, neg_neg, add_comm]

lemma symm_int (hf : Integrable f) (y : ℝ) : Integrable (symm f y) :=
  (hf.comp_add_right y).add (hf.comp_add_right y).comp_neg

def sides (c y u : ℝ) : ℂ :=
  (⌊Real.exp y⌋₊ : ℂ) * (Real.exp (-c*(u+y)) : ℂ) +
    ((⌈Real.exp y⌉₊ - 1 : ℕ) : ℂ) * (Real.exp (-c*(-u+y)) : ℂ)

lemma local_model (c y : ℝ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), symm (staircase c) y u = sides c y u := by
  have hx := Real.exp_pos y
  have hp : 1 ≤ ⌈Real.exp y⌉₊ := Nat.ceil_pos.mpr hx
  have hh := (Nat.ceil_eq_iff (Nat.ne_of_gt hp)).mp (rfl : ⌈Real.exp y⌉₊ = ⌈Real.exp y⌉₊)
  have h₁ : Tendsto (fun u : ℝ => Real.exp (u+y)) (𝓝[>] 0) (𝓝 (Real.exp y)) := by
    simpa using (show Continuous (fun u : ℝ => Real.exp (u+y)) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  have h₂ : Tendsto (fun u : ℝ => Real.exp (-u+y)) (𝓝[>] 0) (𝓝 (Real.exp y)) := by
    simpa using (show Continuous (fun u : ℝ => Real.exp (-u+y)) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, h₁.eventually (gt_mem_nhds (Nat.lt_floor_add_one _)),
    h₂.eventually (lt_mem_nhds hh.1)] with u hu hur hul
  change 0 < u at hu
  have hr : ⌊Real.exp (u+y)⌋₊ = ⌊Real.exp y⌋₊ :=
    (Nat.floor_eq_iff (Real.exp_pos _).le).mpr
      ⟨(Nat.floor_le hx.le).trans (Real.exp_le_exp.mpr (by linarith)), hur⟩
  have hl : ⌊Real.exp (-u+y)⌋₊ = ⌈Real.exp y⌉₊ - 1 := by
    apply (Nat.floor_eq_iff (Real.exp_pos _).le).mpr
    refine ⟨le_of_lt hul, ?_⟩
    rw [Nat.cast_sub hp, Nat.cast_one, sub_add_cancel]
    exact (Real.exp_lt_exp.mpr (by linarith : -u+y < y)).trans_le hh.2
  simp only [symm, staircase, hr, hl, sides]

lemma symm_lim (hc : 1 < c) (y : ℝ) :
    Tendsto (fun T : ℝ => ∫ t in -T..T, 𝓕 (symm (staircase c) y) t) atTop
      (𝓝 (sides c y 0)) := by
  apply oscillation (symm_int (stair_int hc) y) (symm_even _ _) _ (local_model _ _)
  unfold sides
  fun_prop

lemma translate (f : ℝ → ℂ) (y t : ℝ) :
    𝓕 (fun u => f (u+y)) t =
      Complex.exp (2 * π * Complex.I * t * y) * 𝓕 f t := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_add_right_eq_self
    (fun u : ℝ => Complex.exp (↑(-2 * π * u * t) * Complex.I) * f u) y,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

lemma reflect (f : ℝ → ℂ) (t : ℝ) : 𝓕 (fun u => f (-u)) t = 𝓕 f (-t) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_neg_eq_self
    (fun u : ℝ => Complex.exp (↑(-2 * π * u * -t) * Complex.I) * f u) volume]
  apply integral_congr_ae
  filter_upwards with u
  ring_nf

lemma double (hf : Integrable f) (y T : ℝ) :
    (∫ t in -T..T, 𝓕 (symm f y) t) = 2 * (∫ t in -T..T, 𝓕 (fun u => f (u+y)) t) := by
  let g (u : ℝ) := f (u+y)
  have hg : Integrable g := hf.comp_add_right y
  have h (t : ℝ) : 𝓕 (symm f y) t = 𝓕 g t + 𝓕 g (-t) := by
    rw [← reflect g]
    exact ft_add hg hg.comp_neg t
  simp_rw [h]
  rw [intervalIntegral.integral_add (g := fun t => 𝓕 g (-t)) ((ft_cont hg).intervalIntegrable _ _)
    (((ft_cont hg).comp continuous_neg).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg, neg_neg, two_mul]

def cut (c T : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ t in -T..T, Complex.exp (point c t * y) * f t

def quotient (c t : ℝ) : ℂ := riemannZeta (point c t) / point c t

lemma quotient_cont (hc : 1 < c) : Continuous (quotient c) := by
  rw [show quotient c = 𝓕 (staircase c) from funext fun t => (mellin hc t).symm]
  exact ft_cont (stair_int hc)

lemma symmetric (hc : 1 < c) (y T : ℝ) : cut c T (quotient c) y =
    (Complex.exp (c * (y : ℂ)) / 2) * ∫ t in -T..T, 𝓕 (symm (staircase c) y) t := by
  rw [double (stair_int hc), ← mul_assoc, div_mul_cancel₀ _ (by norm_num),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [translate (staircase c) y t, mellin hc, ← mul_assoc, ← Complex.exp_add]
  unfold quotient point
  rw [add_mul]

lemma midpoint_formula (c y : ℝ) :
    Complex.exp (c * (y : ℂ)) / 2 * sides c y 0 = midpoint (Real.exp y) := by
  simp only [sides, zero_add, neg_zero, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, neg_mul, Complex.exp_neg, OMA.S_mo_110374.midpoint]
  field_simp

lemma perron_lim (hc : 1 < c) (hx : 0 < x) :
    Tendsto (perron c x) atTop (𝓝 (midpoint x)) := by
  have h := (symm_lim hc (Real.log x)).const_mul (Complex.exp (c * (Real.log x : ℂ)) / 2)
  rw [midpoint_formula, Real.exp_log hx] at h
  exact h.congr (fun T => (symmetric hc (Real.log x) T).symm)

lemma base_cont (hc : 1 < c) : Continuous (fun t => base (point c t)) := by
  have hpos (t : ℝ) : 0 < (1 + point c t / 2).re := by
    simp [point_re]
    linarith
  have hg : Continuous (fun t => Complex.Gamma (1 + point c t / 2)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h : ∀ n : ℕ, 1 + point c t / 2 ≠ -(n : ℂ) := by
      intro n he
      have hh := hpos t
      rw [he, Complex.neg_re, Complex.natCast_re] at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (Complex.differentiableAt_Gamma _ h).continuousAt.comp
      (f := fun t => 1 + point c t / 2)
      (continuous_const.add ((point_cont c).div_const _)).continuousAt
  unfold base
  apply Continuous.div
  · exact ((point_cont c).div_const _).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  · exact (continuous_const.mul ((point_cont c).sub continuous_const)).mul hg
  · intro t
    refine mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ?_))
      (Complex.Gamma_ne_zero_of_re_pos (hpos t))
    intro h
    have := point_re c t
    rw [h, Complex.one_re] at this
    linarith

def approx (ρ : ℕ → ℂ) (c : ℝ) (N : ℕ) (t : ℝ) :=
  base (point c t) * pairedProd ρ N (point c t) / point c t

lemma approx_cont (hc : 1 < c) (ρ : ℕ → ℂ) (N : ℕ) : Continuous (approx ρ c N) := by
  have hp := point_cont c
  unfold approx
  apply Continuous.div _ hp (point_ne hc)
  apply (base_cont hc).mul
  unfold pairedProd pairing
  fun_prop

lemma exp_norm (c t y : ℝ) :
    ‖Complex.exp (point c t * y)‖ = Real.exp (c*y) := by
  simp [Complex.norm_exp, point_re]

lemma cut_cont (hf : Continuous f) (c y : ℝ) :
    Continuous (fun t => Complex.exp (point c t * y) * f t) :=
  ((point_cont c).mul continuous_const).cexp.mul hf

lemma cut_deriv (hc : 1 < c) (hf : Continuous f) (T y : ℝ) :
    deriv (cut c T f) y = cut c T (fun t => point c t * f t) y := by
  let F (x t : ℝ) := Complex.exp (point c t * x) * f t
  let D (x t : ℝ) := Complex.exp (point c t * x) * (point c t * f t)
  let B (t : ℝ) := Real.exp (c*(y+1)) * ‖point c t * f t‖
  have hB : Continuous B := continuous_const.mul ((point_cont c).mul hf).norm
  have hF (x : ℝ) : Continuous (F x) := cut_cont hf c x
  have hD (x : ℝ) : Continuous (D x) := cut_cont ((point_cont c).mul hf) c x
  have hb (t x : ℝ) (hx : x < y+1) : ‖D x t‖ ≤ B t := by
    dsimp only [D, B]
    rw [norm_mul, exp_norm]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le (by linarith))) (norm_nonneg _)
  have hd (t x : ℝ) : HasDerivAt (fun u => F u t) (D x t) x := by
    have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
      simpa using (hasDerivAt_id' x).ofReal_comp
    simpa only [F, D, mul_one, mul_assoc] using
      ((h.const_mul (point c t)).cexp.mul_const (f t))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := B) (a := -T) (b := T) (μ := volume)
    (gt_mem_nhds (show y < y + 1 by linarith))
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    ((hF y).intervalIntegrable _ _) (hD y).aestronglyMeasurable
    (Eventually.of_forall fun t _ x hx => hb t x hx) (hB.intervalIntegrable _ _)
    (Eventually.of_forall fun t _ x _ => hd t x)).2.deriv

lemma insert (hc : 1 < c) (hf : Continuous f) (T : ℝ) (r : ℂ) :
    insertZero r (cut c T f) = cut c T (fun t => f t * (1-point c t/r)) := by
  funext y
  rw [insertZero, cut_deriv hc hf]
  unfold cut
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub]
  · apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    simp only [div_eq_mul_inv]
    ring
  · exact (cut_cont hf c y).intervalIntegrable _ _
  · exact ((cut_cont ((point_cont c).mul hf) c y).div_const r).intervalIntegrable _ _

lemma recover_cut (hc : 1 < c) (ρ : ℕ → ℂ) (T : ℝ) (N : ℕ) :
    recover ρ c T N = cut c T (approx ρ c N) := by
  induction N with
  | zero =>
    funext y
    simp [recover, seed, approx, cut, pairedProd]
  | succ N ih =>
    rw [recover, ih, insert hc (approx_cont hc ρ N),
      insert hc (f := fun t => approx ρ c N t * (1 - point c t / ρ N))
        ((approx_cont hc ρ N).mul (continuous_const.sub ((point_cont c).div_const _)))]
    congr 1
    funext t
    rw [approx, approx, pairedProd, pairedProd, Finset.prod_range_succ, pairing]
    ring

lemma norm_point (hc : 1 < c) (ht : |t| ≤ T) :
    ‖point c t‖ ≤ c + 2*π*T := by
  apply (norm_add_le _ _).trans
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos (show 0 < c by linarith), mul_one]
  gcongr

lemma pair_error (hc : 1 < c) (ht : |t| ≤ T) (hr : 0 < r.re) (hr' : r.re < 1) :
    ‖pairing r (point c t) - 1‖ ≤ (c + 2*π*T + 2)^2 * (‖r‖^2)⁻¹ := by
  have hne : r ≠ 0 := by
    rintro rfl
    simp at hr
  have he : ∀ z : ℂ, pairing r z - 1 = z*(z-(r + conj r))/(r*conj r) := by
    intro z
    unfold pairing
    have hn : conj r ≠ 0 := (map_ne_zero _).mpr hne
    field_simp
    ring
  have hp := norm_point hc ht
  have hq : ‖r + conj r‖ ≤ 2 := by
    rw [Complex.add_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  rw [he, norm_div, norm_mul, norm_mul, Complex.norm_conj, ← sq, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sq]
  apply mul_le_mul _ _ (norm_nonneg _) (by linarith [norm_nonneg (point c t)])
  · linarith
  · exact (norm_sub_le _ _).trans (add_le_add hp hq)

def budget (ρ : ℕ → ℂ) (c T : ℝ) (N : ℕ) : ℝ :=
  (c + 2*π*T + 2)^2 * tail ρ N

lemma budget_nonneg : 0 ≤ budget ρ c T N := by
  unfold budget tail
  exact mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => by positivity)

lemma budget_zero (ρ : ℕ → ℂ) (c T : ℝ) :
    Tendsto (budget ρ c T) atTop (𝓝 0) := by
  unfold budget tail
  simpa only [mul_zero] using
    (tendsto_sum_nat_add (fun j => (‖ρ j‖^2)⁻¹)).const_mul ((c+2*π*T+2)^2)

lemma small_exp {d : ℝ} (hd : 0 ≤ d) (h : d ≤ 1/8) : Real.exp d - 1 ≤ 2*d := by
  have hd' : d < 1 := by linarith
  have he := Real.exp_bound_div_one_sub_of_interval hd hd'
  rw [sub_le_iff_le_add]
  apply he.trans
  rw [div_le_iff₀ (by linarith : 0 < 1-d)]
  nlinarith

lemma tail_factor (hρ : Hadamard ρ) (hc : 1 < c) (ht : |t| ≤ T)
    (hd : budget ρ c T N ≤ 1/8) (m : ℕ) :
    ‖(∏ j ∈ Finset.range m, pairing (ρ (N+j)) (point c t)) - 1‖ ≤
      2 * budget ρ c T N := by
  have hp := Finset.norm_prod_one_add_sub_one_le (Finset.range m)
    (fun j => pairing (ρ (N+j)) (point c t) - 1)
  simp only [add_sub_cancel] at hp
  apply hp.trans
  apply le_trans _ (small_exp budget_nonneg hd)
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  have hs := (summable_nat_add_iff N).mpr hρ.summable
  calc
    _ ≤ ∑ j ∈ Finset.range m, (c+2*π*T+2)^2 * (‖ρ (j+N)‖^2)⁻¹ := by
      apply Finset.sum_le_sum
      intro j _
      rw [Nat.add_comm N j]
      exact pair_error hc ht (hρ.zeros _).1 (hρ.zeros _).2.1
    _ ≤ budget ρ c T N := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ (fun i _ => by positivity)) (sq_nonneg _)

lemma remainder (hρ : Hadamard ρ) (hc : 1 < c) (ht : |t| ≤ T)
    (hd : budget ρ c T N ≤ 1/8) :
    ‖quotient c t - approx ρ c N t‖ ≤ ‖approx ρ c N t‖ * (2 * budget ρ c T N) := by
  have hl : Tendsto (fun m => approx ρ c (N+m) t) atTop (𝓝 (quotient c t)) :=
    ((hρ.product (point c t) (by rwa [point_re])).div_const _).comp
      (tendsto_atTop_mono (fun m => Nat.le_add_left m N) tendsto_id)
  apply le_of_tendsto ((hl.sub_const (approx ρ c N t)).norm)
  filter_upwards with m
  have he : approx ρ c (N+m) t =
      approx ρ c N t * (∏ j ∈ Finset.range m, pairing (ρ (N+j)) (point c t)) := by
    unfold approx pairedProd
    rw [Finset.prod_range_add]
    ring
  rw [he, ← mul_sub_one, norm_mul]
  exact mul_le_mul_of_nonneg_left (tail_factor hρ hc ht hd m) (norm_nonneg _)

lemma density_error (hρ : Hadamard ρ) (hc : 1 < c) (ht : |t| ≤ T)
    (hd : budget ρ c T N ≤ 1/8) :
    ‖approx ρ c N t - quotient c t‖ ≤ 4 * mass c * budget ρ c T N := by
  have hh := remainder hρ hc ht hd
  have h1 : ‖approx ρ c N t‖ ≤ ‖quotient c t - approx ρ c N t‖ + ‖quotient c t‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_sub_add _ _
  have h2 : ‖quotient c t‖ ≤ mass c := quotient_bound hc t
  have h3 : ‖approx ρ c N t‖ ≤ 2 * mass c := by
    nlinarith [norm_nonneg (approx ρ c N t)]
  rw [norm_sub_rev]
  apply hh.trans
  nlinarith [mul_le_mul_of_nonneg_right h3 (budget_nonneg (ρ := ρ) (c := c) (T := T) (N := N))]

lemma trunc_error (hρ : Hadamard ρ) (hc : 1 < c) (hT : 0 < T)
    (hd : budget ρ c T N ≤ 1/8) (y : ℝ) :
    ‖recover ρ c T N y - cut c T (quotient c) y‖ ≤
      (8 * Real.exp (c*y) * mass c * T) * budget ρ c T N := by
  rw [recover_cut hc]
  unfold cut
  rw [← intervalIntegral.integral_sub
    ((cut_cont (approx_cont hc ρ N) c y).intervalIntegrable _ _)
    ((cut_cont (quotient_cont hc) c y).intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (c*y) * (4 * mass c * budget ρ c T N)) _).trans
  · rw [abs_of_pos (by linarith : 0 < T - -T)]
    exact le_of_eq (by ring)
  · intro t ht
    rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
    rw [← mul_sub, norm_mul, exp_norm]
    exact mul_le_mul_of_nonneg_left
      (density_error hρ hc (abs_le.mpr ⟨ht.1.le, ht.2⟩) hd) (Real.exp_pos _).le

lemma enough_eventually (ρ : ℕ → ℂ) (c : ℝ) (hT : 0 < T) :
    ∀ᶠ N in atTop, enough ρ c T N :=
  (budget_zero ρ c T).eventually (gt_mem_nhds
    (show 0 < 1 / (8*(1+T)^2) by positivity)) |>.mono (fun _ h => h.le)

lemma enough_small (hT : 0 < T) (h : enough ρ c T N) : budget ρ c T N ≤ 1/8 := by
  apply le_trans h
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

lemma fixed (hρ : Hadamard ρ) (hc : 1 < c) (hT : 0 < T) (x : ℝ) :
    Tendsto (fun N => recover ρ c T N (Real.log x)) atTop (𝓝 (perron c x T)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (budget_zero ρ c T).const_mul (8 * Real.exp (c*Real.log x) * mass c * T)
  rw [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [enough_eventually ρ c hT] with N hN
  exact trunc_error hρ hc hT (enough_small hT hN) _

lemma uniform_error (hρ : Hadamard ρ) (hc : 1 < c) (hT : 0 < T)
    (h : enough ρ c T N) (x : ℝ) :
    ‖recover ρ c T N (Real.log x) - perron c x T‖ ≤
      (Real.exp (c*Real.log x) * mass c) / T := by
  have hm := mass_nonneg c
  apply (trunc_error hρ hc hT (enough_small hT h) _).trans
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hT]
  have hp : T^2 ≤ (1+T)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 8 * Real.exp (c*Real.log x) * mass c by positivity)]

lemma joint (hρ : Hadamard ρ) (hc : 1 < c) {K : ℝ → ℕ}
    (hK : ∀ᶠ T in atTop, enough ρ c T (K T)) (hx : 0 < x) :
    Tendsto (fun T => recover ρ c T (K T) (Real.log x)) atTop (𝓝 (midpoint x)) := by
  have hb : Tendsto (fun T => Real.exp (c*Real.log x) * mass c / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he : Tendsto (fun T => recover ρ c T (K T) (Real.log x) - perron c x T) atTop
      (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hb
    filter_upwards [hK, eventually_gt_atTop 0] with T h hT
    exact uniform_error hρ hc hT h x
  simpa only [sub_add_cancel, zero_add] using he.add (perron_lim hc hx)


end ZeroInversion
end


open ZeroInversion

theorem OMA.solution : type_of% @OMA.S_mo_110374.main := by
  intro c hc
  refine ⟨fun _ hx => perron_lim hc hx, ?_⟩
  intro ρ hρ
  refine ⟨fun _ hT => (enough_eventually ρ c hT).exists, fun _ x hT _ => fixed hρ hc hT x, ?_⟩
  intro K hK x hx
  refine ⟨joint hρ hc hK hx, ?_⟩
  filter_upwards [right_mid hx] with z hz
  rw [← hz.2]
  exact joint hρ hc hK hz.1
