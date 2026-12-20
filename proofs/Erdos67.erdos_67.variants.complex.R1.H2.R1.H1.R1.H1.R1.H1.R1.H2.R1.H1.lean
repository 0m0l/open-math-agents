import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1` (Matomäki–Radziwiłł Lemma 14)

Following Lemma 14 of Matomäki–Radziwiłł, *Multiplicative functions in short intervals* (arXiv:1501.04585).
-/

open MeasureTheory Set Complex
open scoped FourierTransform

/-
# Proof of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1` (Matomäki–Radziwiłł Lemma 14)

Following Lemma 14 of Matomäki–Radziwiłł, *Multiplicative functions in short intervals*
(arXiv:1501.04585), we compare both the short average over `[x, x + h₁]` and the medium average
over `[x, x + h₂]` (where `h₂ = X / (log X)^(1/5)`) against a smooth reference multiplicative
average `L(x)` of logarithmic width `Δ = (log X)^(-2/15)`.

1. **Bilinear Mellin–Plancherel identity** (`herm_lincomb`): from the Fourier inversion of
   `e^{-|x|}` (giving `∫ e^{itx}/(1+t²) dt = π e^{-|x|}`), we compute the exact cross-correlation
   of `ψ_δ(z) = e^z 1_{[0,δ]}(z)` and `ψ_Δ`, giving an exact Plancherel identity for linear
   combinations `ψ_δ - λ ψ_Δ` with zero `L²` Plancherel machinery.
2. **Low-frequency bound** (`low_freq_dirpoly_bound`): applying the single-window Plancherel
   identity at width `δ₀ = 1/(2 T₀)` (`T₀ = (log X)^(1/15)`) gives `∫_{-T₀}^{T₀} |A(1+it)|² dt ≪ 1`.
3. **Pointwise weight bounds** (`diff_wt_bound`): using `ψ̂_γ(t) = ∫₀^γ e^{(1+it)s} ds`, the
   difference weight `|ψ̂_δ(t) - (u/u_Δ) ψ̂_Δ(t)|²` is `≪ U² Δ² T₀²` for `|t| ≤ T₀`, `≪ U²` for
   `T₀ ≤ |t| ≤ H`, and `≪ U² H²/t²` for `|t| ≥ H`.
4. **Saffari–Vaughan averaging & reference smoothness** (`sv_diff_point`, `Lfun_lipschitz`):
   averaging over the window length `w ∈ [h, 3h]`, applying Fubini on `(x, u)`, using conjugate
   symmetry `|A(1-it)|² = |A(1+it)|²` together with the dyadic tail bound on `[H, ∞)`, and
   combining `h = h₁` and `h = h₂` yields Lemma 14.
-/

namespace MRLemma14

/- Section 1: Cauchy integral and bilinear exponential kernel -/

noncomputable def f0 : ℝ → ℂ := fun x => ((Real.exp (-|x|) : ℝ) : ℂ)

lemma f0_cont : Continuous f0 := by unfold f0; fun_prop

lemma f0_Ioi (x : ℝ) (hx : 0 < x) : f0 x = Complex.exp ((-1 : ℂ) * x) := by
  simp [f0, abs_of_pos hx, Complex.ofReal_exp]

lemma f0_Iic (x : ℝ) (hx : x ≤ 0) : f0 x = Complex.exp ((1 : ℂ) * x) := by
  simp [f0, abs_of_nonpos hx, Complex.ofReal_exp]

lemma f0_integrable : Integrable f0 := by
  have h1 : IntegrableOn f0 (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -1) (by simp) 0).congr_fun
      (fun x hx => (f0_Ioi x hx).symm) measurableSet_Ioi
  have h2 : IntegrableOn f0 (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := 1) (by simp) 0).congr_fun
      (fun x hx => (f0_Iic x hx).symm) measurableSet_Iic
  have := h2.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma one_add_ne (c : ℝ) : (1 : ℂ) + c * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma one_sub_ne (c : ℝ) : (1 : ℂ) - c * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma f0_fourier (ξ : ℝ) : 𝓕 f0 ξ = ((2 / (1 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set g : ℝ → ℂ := fun v => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f0 v with hg
  have hg_int : Integrable g := by
    refine f0_integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact (Continuous.smul (by fun_prop : Continuous fun v : ℝ =>
        Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I)) f0_cont).aestronglyMeasurable
    · simp only [hg, smul_eq_mul, norm_mul]
      rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hg_int, compl_Ioi]
  set c : ℝ := 2 * Real.pi * ξ with hc
  have e1 : ∫ v in Ioi (0 : ℝ), g v = ∫ v in Ioi (0 : ℝ), Complex.exp ((-1 - c * I) * v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    simp only [hg, smul_eq_mul, f0_Ioi v hv, ← Complex.exp_add]
    congr 1; rw [hc]; push_cast; ring
  have e2 : ∫ v in Iic (0 : ℝ), g v = ∫ v in Iic (0 : ℝ), Complex.exp ((1 - c * I) * v) := by
    refine setIntegral_congr_fun measurableSet_Iic fun v hv => ?_
    simp only [hg, smul_eq_mul, f0_Iic v hv, ← Complex.exp_add]
    congr 1; rw [hc]; push_cast; ring
  rw [e1, e2, integral_exp_mul_complex_Ioi (by simp) 0, integral_exp_mul_complex_Iic (by simp) 0]
  have h1 := one_add_ne c
  have h2 := one_sub_ne c
  have h3 : (-1 : ℂ) - c * I ≠ 0 := by intro h; apply h1; linear_combination -h
  have hden : ((1 + c ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + c ^ 2 : ℝ) ≠ 0)
  have hden' : (1 : ℂ) + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
  have hcc : ((2 / (1 + c ^ 2) : ℝ) : ℂ) = 2 / (1 + (c : ℂ) ^ 2) := by push_cast; ring
  rw [hcc]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  linear_combination (-2 * (c : ℂ) ^ 2) * Complex.I_sq

lemma f0_fourier_integrable : Integrable (𝓕 f0) := by
  have h : Integrable fun ξ : ℝ => ((2 * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) :=
    ((integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)).const_mul 2).ofReal
  refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
  rw [f0_fourier]; push_cast; ring

theorem cauchy_integral (x : ℝ) :
    ∫ t : ℝ, Complex.exp (↑(t * x) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ = Real.pi * Real.exp (-|x|) := by
  have hinv := congrFun (Continuous.fourierInv_fourier_eq f0_cont f0_integrable f0_fourier_integrable) x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  simp only [f0_fourier, smul_eq_mul] at hinv
  set G : ℝ → ℂ := fun t => Complex.exp (↑(t * x) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ with hG
  have hsub : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * -x) * I) *
      ((2 / (1 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ)) = fun v => 2 * G (2 * Real.pi * v) := by
    funext v; simp only [hG]; push_cast; ring_nf
  rw [hsub, integral_const_mul, Measure.integral_comp_mul_left G (2 * Real.pi)] at hinv
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 2 * Real.pi))] at hinv
  have hf0 : f0 x = ((Real.exp (-|x|) : ℝ) : ℂ) := rfl
  rw [hf0, Complex.real_smul] at hinv
  have : (2 : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = ((Real.pi : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp
  calc ∫ t, G t = (Real.pi : ℂ) * (2 * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t, G t)) := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc (Real.pi : ℂ), this,
          mul_inv_cancel₀ (by exact_mod_cast hpi.ne'), one_mul]
    _ = _ := by rw [hinv]

lemma cauchy_int (x : ℝ) :
    Integrable fun t : ℝ => Complex.exp (↑(t * x) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ := by
  refine integrable_inv_one_add_sq.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop)
      (fun t => by exact_mod_cast (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]

/-- Exponential window `ψ_δ(z) = e^z 1_{[0, δ]}(z)`. -/
noncomputable def ψ (δ : ℝ) : ℝ → ℝ := Set.indicator (Icc 0 δ) Real.exp

/-- Fourier transform `ψ̂_δ(t) = ∫₀^δ e^{(1 + it)s} ds = (e^{(1+it)δ} - 1) / (1 + it)`. -/
noncomputable def ψhat (δ t : ℝ) : ℂ :=
  (Complex.exp ((1 + Complex.I * t) * δ) - 1) / (1 + Complex.I * t)

/-- Bilinear cross-correlation kernel `∫ ψ_{δ₁}(z + c) ψ_{δ₂}(z) dz`. -/
noncomputable def Kbilin (δ₁ δ₂ c : ℝ) : ℝ :=
  (Real.exp (δ₁ + δ₂ - |δ₁ - δ₂ - c|) - Real.exp (δ₁ - |δ₁ - c|) -
    Real.exp (δ₂ - |-δ₂ - c|) + Real.exp (-|c|)) / 2

lemma ψ_nonneg (δ z : ℝ) : 0 ≤ ψ δ z :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z

lemma ψ_le (δ z : ℝ) : ψ δ z ≤ Real.exp δ := by
  unfold ψ; rw [Set.indicator_apply]
  split_ifs with h
  · exact Real.exp_le_exp.2 h.2
  · exact (Real.exp_pos δ).le

lemma ψ_meas (δ : ℝ) : Measurable (ψ δ) :=
  Real.measurable_exp.indicator measurableSet_Icc

lemma ψ_int (δ a : ℝ) : Integrable fun v => ψ δ (a - v) :=
  ((Real.continuous_exp.integrableOn_Icc).integrable_indicator measurableSet_Icc).comp_sub_left a

lemma integral_exp_two (c a b : ℝ) (hab : a ≤ b) :
    ∫ z in Icc a b, Real.exp (2 * z + c) = (Real.exp (2 * b + c) - Real.exp (2 * a + c)) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ z ∈ Set.uIcc a b, HasDerivAt (fun z => Real.exp (2 * z + c) / 2) (Real.exp (2 * z + c)) z := by
    intro z _
    exact (((hasDerivAt_id z).const_mul 2 |>.add_const c).exp.div_const 2).congr_deriv
      (by simp only [id]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun z => Real.exp (2 * z + c)).intervalIntegrable a b)]
  ring

lemma bilin_spatial (δ₁ δ₂ : ℝ) (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) (c : ℝ) :
    ∫ z, ψ δ₁ (z + c) * ψ δ₂ z = Kbilin δ₁ δ₂ c := by
  have hprod : (fun z => ψ δ₁ (z + c) * ψ δ₂ z) =
      Set.indicator (Icc (max 0 (-c)) (min δ₂ (δ₁ - c))) (fun z => Real.exp (2 * z + c)) := by
    funext z
    simp only [ψ, Set.indicator_apply, Set.mem_Icc, max_le_iff, le_min_iff]
    by_cases hp1 : 0 ≤ z + c ∧ z + c ≤ δ₁ <;> by_cases hp2 : 0 ≤ z ∧ z ≤ δ₂
    · rw [if_pos hp1, if_pos hp2,
        if_pos ⟨⟨hp2.1, by linarith [hp1.1]⟩, ⟨hp2.2, by linarith [hp1.2]⟩⟩, ← Real.exp_add]
      ring_nf
    · rw [if_neg hp2, mul_zero, if_neg (fun h => hp2 ⟨h.1.1, h.2.1⟩)]
    · rw [if_neg hp1, zero_mul, if_neg (fun h => hp1 ⟨by linarith [h.1.2], by linarith [h.2.2]⟩)]
    · rw [if_neg hp1, zero_mul, if_neg (fun h => hp2 ⟨h.1.1, h.2.1⟩)]
  rw [hprod, integral_indicator measurableSet_Icc]
  set A := max 0 (-c) with hA
  set B := min δ₂ (δ₁ - c) with hB
  set E₁ := Real.exp δ₁
  set E₂ := Real.exp δ₂
  set Ec := Real.exp c
  have hE1 : 0 < E₁ := Real.exp_pos _
  have hE2 : 0 < E₂ := Real.exp_pos _
  have hEc : 0 < Ec := Real.exp_pos _
  have hKeq : Kbilin δ₁ δ₂ c =
      (Real.exp (δ₁ + δ₂ - |δ₁ - δ₂ - c|) - Real.exp (δ₁ - |δ₁ - c|) -
        Real.exp (δ₂ - |-δ₂ - c|) + Real.exp (-|c|)) / 2 := rfl
  rcases le_or_gt A B with hAB | hAB
  · rw [integral_exp_two c A B hAB, hKeq]
    have hA_cases : (0 ≤ c ∧ A = 0) ∨ (c < 0 ∧ A = -c) := by
      rcases le_or_gt 0 c with hc | hc
      · exact Or.inl ⟨hc, max_eq_left (by linarith)⟩
      · exact Or.inr ⟨hc, max_eq_right (by linarith)⟩
    have hB_cases : (δ₁ - δ₂ ≤ c ∧ B = δ₁ - c) ∨ (c < δ₁ - δ₂ ∧ B = δ₂) := by
      rcases le_or_gt (δ₁ - δ₂) c with hc | hc
      · exact Or.inl ⟨hc, min_eq_right (by linarith)⟩
      · exact Or.inr ⟨hc, min_eq_left (by linarith)⟩
    rcases hA_cases with ⟨hc0, hAe⟩ | ⟨hc0, hAe⟩ <;> rcases hB_cases with ⟨hc3, hBe⟩ | ⟨hc3, hBe⟩
    · -- 0 ≤ c, δ₁ - δ₂ ≤ c, A = 0, B = δ₁ - c, so c ≤ δ₁ and -δ₂ ≤ c
      have hc1 : c ≤ δ₁ := by linarith [hAB, hAe, hBe]
      have hc2 : -δ₂ ≤ c := by linarith
      rw [hAe, hBe, abs_of_nonpos (by linarith : δ₁ - δ₂ - c ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ δ₁ - c),
        abs_of_nonpos (by linarith : -δ₂ - c ≤ 0),
        abs_of_nonneg hc0]
      simp only [show δ₁ + δ₂ - -(δ₁ - δ₂ - c) = 2 * (δ₁ - c) + c by ring,
        show δ₁ - (δ₁ - c) = c by ring,
        show δ₂ - -(-δ₂ - c) = -c by ring,
        show 2 * (0 : ℝ) + c = c by ring]
      ring
    · -- 0 ≤ c, c < δ₁ - δ₂, A = 0, B = δ₂, so c ≤ δ₁ and -δ₂ ≤ c
      have hc1 : c ≤ δ₁ := by linarith
      have hc2 : -δ₂ ≤ c := by linarith
      rw [hAe, hBe, abs_of_pos (by linarith : 0 < δ₁ - δ₂ - c),
        abs_of_nonneg (by linarith : 0 ≤ δ₁ - c),
        abs_of_nonpos (by linarith : -δ₂ - c ≤ 0),
        abs_of_nonneg hc0]
      simp only [show δ₁ + δ₂ - (δ₁ - δ₂ - c) = 2 * δ₂ + c by ring,
        show δ₁ - (δ₁ - c) = c by ring,
        show δ₂ - -(-δ₂ - c) = -c by ring,
        show 2 * (0 : ℝ) + c = c by ring]
      ring
    · -- c < 0, δ₁ - δ₂ ≤ c, A = -c, B = δ₁ - c, so c ≤ δ₁ and -δ₂ ≤ c
      have hc1 : c ≤ δ₁ := by linarith
      have hc2 : -δ₂ ≤ c := by linarith [hAB, hAe, hBe]
      rw [hAe, hBe, abs_of_nonpos (by linarith : δ₁ - δ₂ - c ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ δ₁ - c),
        abs_of_nonpos (by linarith : -δ₂ - c ≤ 0),
        abs_of_neg hc0]
      simp only [show δ₁ + δ₂ - -(δ₁ - δ₂ - c) = 2 * (δ₁ - c) + c by ring,
        show δ₁ - (δ₁ - c) = c by ring,
        show δ₂ - -(-δ₂ - c) = 2 * -c + c by ring,
        show -(-c) = c by ring]
      ring
    · -- c < 0, c < δ₁ - δ₂, A = -c, B = δ₂, so c ≤ δ₁ and -δ₂ ≤ c
      have hc1 : c ≤ δ₁ := by linarith
      have hc2 : -δ₂ ≤ c := by linarith [hAB, hAe, hBe]
      rw [hAe, hBe, abs_of_pos (by linarith : 0 < δ₁ - δ₂ - c),
        abs_of_nonneg (by linarith : 0 ≤ δ₁ - c),
        abs_of_nonpos (by linarith : -δ₂ - c ≤ 0),
        abs_of_neg hc0]
      simp only [show δ₁ + δ₂ - (δ₁ - δ₂ - c) = 2 * δ₂ + c by ring,
        show δ₁ - (δ₁ - c) = c by ring,
        show δ₂ - -(-δ₂ - c) = 2 * -c + c by ring,
        show -(-c) = c by ring]
      ring
  · have hemp : Icc A B = ∅ := Icc_eq_empty (not_le.2 hAB)
    rw [hemp, Measure.restrict_empty, integral_zero_measure, hKeq]
    have hcases : δ₁ < c ∨ c < -δ₂ := by
      by_contra hcon; push Not at hcon
      have : max 0 (-c) ≤ min δ₂ (δ₁ - c) :=
        max_le (le_min h₂.le (by linarith)) (le_min (by linarith) (by linarith))
      exact not_le_of_gt hAB this
    rcases hcases with hc1 | hc2
    · rw [abs_of_neg (by linarith : δ₁ - δ₂ - c < 0), abs_of_neg (by linarith : δ₁ - c < 0),
        abs_of_neg (by linarith : -δ₂ - c < 0), abs_of_pos (by linarith : 0 < c)]
      simp only [show δ₁ + δ₂ - -(δ₁ - δ₂ - c) = 2 * δ₁ - c by ring,
        show δ₁ - -(δ₁ - c) = 2 * δ₁ - c by ring,
        show δ₂ - -(-δ₂ - c) = -c by ring]
      ring
    · rw [abs_of_pos (by linarith : 0 < δ₁ - δ₂ - c), abs_of_pos (by linarith : 0 < δ₁ - c),
        abs_of_pos (by linarith : 0 < -δ₂ - c), abs_of_neg (by linarith : c < 0)]
      simp only [show δ₁ + δ₂ - (δ₁ - δ₂ - c) = 2 * δ₂ + c by ring,
        show δ₁ - (δ₁ - c) = c by ring,
        show δ₂ - (-δ₂ - c) = 2 * δ₂ + c by ring,
        show -(-c) = c by ring]
      ring

lemma ψhat_mul_conj_eq (δ₁ δ₂ t : ℝ) :
    ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t) =
      ((Real.exp δ₁ : ℂ) * Complex.exp (↑(t * δ₁) * I) - 1) *
        ((Real.exp δ₂ : ℂ) * Complex.exp (↑(-(t * δ₂)) * I) - 1) *
        ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ := by
  have h1 : (1 : ℂ) + I * t ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have h2 : (1 : ℂ) - I * t ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have hprod : ((1 : ℂ) + I * t) * ((1 : ℂ) - I * t) = ((1 + t ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -((t : ℂ) ^ 2) * Complex.I_sq
  have hc1 : (starRingEnd ℂ) (1 + I * t) = 1 - I * t := by
    simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have hc2 : (starRingEnd ℂ) (Complex.exp ((1 + I * t) * δ₂) - 1) =
      (Real.exp δ₂ : ℂ) * Complex.exp (↑(-(t * δ₂)) * I) - 1 := by
    rw [map_sub, map_one, ← Complex.exp_conj, map_mul, map_add, map_one, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    have : (1 + -I * (t : ℂ)) * (δ₂ : ℂ) = (δ₂ : ℂ) + ↑(-(t * δ₂)) * I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.ofReal_exp]
  have he1 : Complex.exp ((1 + I * t) * δ₁) = (Real.exp δ₁ : ℂ) * Complex.exp (↑(t * δ₁) * I) := by
    have : (1 + I * (t : ℂ)) * (δ₁ : ℂ) = (δ₁ : ℂ) + ↑(t * δ₁) * I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.ofReal_exp]
  unfold ψhat
  rw [map_div₀, hc1, hc2, he1, div_mul_div_comm, hprod, div_eq_mul_inv]

lemma one_add_I_mul_ne (t : ℝ) : (1 : ℂ) + I * t ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma ψhat_cont (δ : ℝ) : Continuous (ψhat δ) := by
  unfold ψhat
  have h1 : Continuous fun t : ℝ => (1 : ℂ) + Complex.I * t :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  exact ((Complex.continuous_exp.comp (h1.mul continuous_const)).sub continuous_const).div
    h1 one_add_I_mul_ne

lemma ψhat_pair_int (δ₁ δ₂ c : ℝ) :
    Integrable fun t : ℝ =>
      Complex.exp (↑(-(t * c)) * I) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) := by
  have hbound : ∀ t : ℝ, ‖ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)‖ ≤
      (Real.exp δ₁ + 1) * (Real.exp δ₂ + 1) * (1 + t ^ 2)⁻¹ := by
    intro t
    rw [ψhat_mul_conj_eq, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have b1 : ‖(Real.exp δ₁ : ℂ) * Complex.exp (↑(t * δ₁) * I) - 1‖ ≤ Real.exp δ₁ + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]
    have b2 : ‖(Real.exp δ₂ : ℂ) * Complex.exp (↑(-(t * δ₂)) * I) - 1‖ ≤ Real.exp δ₂ + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]
    gcongr
  refine (integrable_inv_one_add_sq.const_mul ((Real.exp δ₁ + 1) * (Real.exp δ₂ + 1))).mono'
    ?_ (Filter.Eventually.of_forall fun t => ?_)
  · refine (Continuous.mul (by fun_prop) (Continuous.mul ?_ ?_)).aestronglyMeasurable
    · unfold ψhat; exact Continuous.div (by fun_prop) (by fun_prop) one_add_I_mul_ne
    · unfold ψhat; exact Complex.continuous_conj.comp
        (Continuous.div (by fun_prop) (by fun_prop) one_add_I_mul_ne)
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hbound t

lemma bilin_fourier (δ₁ δ₂ c : ℝ) :
    ∫ t : ℝ, Complex.exp (↑(-(t * c)) * I) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) =
      (2 * Real.pi * Kbilin δ₁ δ₂ c : ℝ) := by
  have hexp : ∀ t : ℝ,
      Complex.exp (↑(-(t * c)) * I) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) =
        ((Real.exp (δ₁ + δ₂) : ℝ) : ℂ) *
            (Complex.exp (↑(t * (δ₁ - δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
          ((Real.exp δ₁ : ℝ) : ℂ) *
            (Complex.exp (↑(t * (δ₁ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
          ((Real.exp δ₂ : ℝ) : ℂ) *
            (Complex.exp (↑(t * (-δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) +
          (Complex.exp (↑(t * (-c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) := by
    intro t
    rw [ψhat_mul_conj_eq]
    have e1 : Complex.exp (↑(-(t * c)) * I) * Complex.exp (↑(t * δ₁) * I) *
        Complex.exp (↑(-(t * δ₂)) * I) = Complex.exp (↑(t * (δ₁ - δ₂ - c)) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (↑(-(t * c)) * I) * Complex.exp (↑(t * δ₁) * I) =
        Complex.exp (↑(t * (δ₁ - c)) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e3 : Complex.exp (↑(-(t * c)) * I) * Complex.exp (↑(-(t * δ₂)) * I) =
        Complex.exp (↑(t * (-δ₂ - c)) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e4 : Complex.exp (↑(-(t * c)) * I) = Complex.exp (↑(t * (-c)) * I) := by
      congr 1; push_cast; ring
    have he : ((Real.exp (δ₁ + δ₂) : ℝ) : ℂ) = (Real.exp δ₁ : ℂ) * (Real.exp δ₂ : ℂ) := by
      rw [Real.exp_add, Complex.ofReal_mul]
    rw [he]
    calc Complex.exp (↑(-(t * c)) * I) * (((Real.exp δ₁ : ℂ) * Complex.exp (↑(t * δ₁) * I) - 1) *
            ((Real.exp δ₂ : ℂ) * Complex.exp (↑(-(t * δ₂)) * I) - 1) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹)
        = ((Real.exp δ₁ : ℂ) * (Real.exp δ₂ : ℂ)) *
              ((Complex.exp (↑(-(t * c)) * I) * Complex.exp (↑(t * δ₁) * I) *
                  Complex.exp (↑(-(t * δ₂)) * I)) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
            (Real.exp δ₁ : ℂ) *
              ((Complex.exp (↑(-(t * c)) * I) * Complex.exp (↑(t * δ₁) * I)) *
                ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
            (Real.exp δ₂ : ℂ) *
              ((Complex.exp (↑(-(t * c)) * I) * Complex.exp (↑(-(t * δ₂)) * I)) *
                ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) +
            (Complex.exp (↑(-(t * c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) := by ring
      _ = _ := by rw [e1, e2, e3, e4]
  simp_rw [hexp]
  have i1 := (cauchy_int (δ₁ - δ₂ - c)).const_mul ((Real.exp (δ₁ + δ₂) : ℝ) : ℂ)
  have i2 := (cauchy_int (δ₁ - c)).const_mul ((Real.exp δ₁ : ℝ) : ℂ)
  have i3 := (cauchy_int (-δ₂ - c)).const_mul ((Real.exp δ₂ : ℝ) : ℂ)
  have i4 := cauchy_int (-c)
  have h12 : Integrable fun t : ℝ =>
      ((Real.exp (δ₁ + δ₂) : ℝ) : ℂ) * (Complex.exp (↑(t * (δ₁ - δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
      ((Real.exp δ₁ : ℝ) : ℂ) * (Complex.exp (↑(t * (δ₁ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) := i1.sub i2
  have h123 : Integrable fun t : ℝ =>
      (((Real.exp (δ₁ + δ₂) : ℝ) : ℂ) * (Complex.exp (↑(t * (δ₁ - δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
       ((Real.exp δ₁ : ℝ) : ℂ) * (Complex.exp (↑(t * (δ₁ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹)) -
      ((Real.exp δ₂ : ℝ) : ℂ) * (Complex.exp (↑(t * (-δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) := h12.sub i3
  rw [integral_add h123 i4, integral_sub h12 i3, integral_sub i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    cauchy_integral, cauchy_integral, cauchy_integral, cauchy_integral, abs_neg, Kbilin]
  push_cast
  simp only [sub_eq_add_neg, Complex.exp_add]
  ring

/-- Cross-correlation Plancherel identity for a single pair `(δ₁, δ₂)`. -/
lemma herm_cross (δ₁ δ₂ : ℝ) (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) (M : Finset ℕ) (ℓ : ℕ → ℝ) (b : ℕ → ℂ) :
    ((∫ v : ℝ, (∑ m ∈ M, b m * (ψ δ₁ (ℓ m - v) : ℂ)) *
        (starRingEnd ℂ) (∑ n ∈ M, b n * (ψ δ₂ (ℓ n - v) : ℂ))) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 *
          (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) := by
  -- spatial side
  have hL : (∫ v : ℝ, (∑ m ∈ M, b m * (ψ δ₁ (ℓ m - v) : ℂ)) *
        (starRingEnd ℂ) (∑ n ∈ M, b n * (ψ δ₂ (ℓ n - v) : ℂ))) =
      ∑ m ∈ M, ∑ n ∈ M, b m * (starRingEnd ℂ) (b n) * (Kbilin δ₁ δ₂ (ℓ m - ℓ n) : ℂ) := by
    simp_rw [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
    have hterm : ∀ m n : ℕ, Integrable fun v : ℝ =>
        b m * (ψ δ₁ (ℓ m - v) : ℂ) * ((starRingEnd ℂ) (b n) * (ψ δ₂ (ℓ n - v) : ℂ)) := by
      intro m n
      refine ((ψ_int δ₂ (ℓ n)).const_mul (‖b m‖ * ‖b n‖ * Real.exp δ₁)).mono' ?_ ?_
      · exact (((by fun_prop : Continuous fun _ : ℝ => b m).aestronglyMeasurable.mul
          (Complex.measurable_ofReal.comp ((ψ_meas δ₁).comp (measurable_const.sub measurable_id))).aestronglyMeasurable).mul
          ((by fun_prop : Continuous fun _ : ℝ => (starRingEnd ℂ) (b n)).aestronglyMeasurable.mul
          (Complex.measurable_ofReal.comp ((ψ_meas δ₂).comp (measurable_const.sub measurable_id))).aestronglyMeasurable))
      · refine Filter.Eventually.of_forall fun v => ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_conj,
          Real.norm_of_nonneg (ψ_nonneg _ _), Real.norm_of_nonneg (ψ_nonneg _ _)]
        have h1' := ψ_le δ₁ (ℓ m - v)
        have h2' := ψ_nonneg δ₂ (ℓ n - v)
        have := norm_nonneg (b m); have := norm_nonneg (b n)
        calc ‖b m‖ * ψ δ₁ (ℓ m - v) * (‖b n‖ * ψ δ₂ (ℓ n - v))
            = ‖b m‖ * ‖b n‖ * ψ δ₁ (ℓ m - v) * ψ δ₂ (ℓ n - v) := by ring
          _ ≤ ‖b m‖ * ‖b n‖ * Real.exp δ₁ * ψ δ₂ (ℓ n - v) := by gcongr
    rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => hterm m n))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ (fun n _ => hterm m n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : (fun v : ℝ => b m * (ψ δ₁ (ℓ m - v) : ℂ) * ((starRingEnd ℂ) (b n) * (ψ δ₂ (ℓ n - v) : ℂ))) =
        fun v => (b m * (starRingEnd ℂ) (b n)) * ((ψ δ₁ (ℓ m - v) * ψ δ₂ (ℓ n - v) : ℝ) : ℂ) := by
      funext v; push_cast; ring
    rw [e, integral_const_mul, integral_complex_ofReal]
    congr 2
    have := integral_sub_left_eq_self (fun z => ψ δ₁ (z + (ℓ m - ℓ n)) * ψ δ₂ z) (μ := volume) (ℓ n)
    rw [← bilin_spatial δ₁ δ₂ h₁ h₂ (ℓ m - ℓ n), ← this]
    congr 1; funext v; congr 2; ring
  -- Fourier side
  have hsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
    intro w; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hexpc : ∀ (t x : ℝ), (starRingEnd ℂ) (Complex.exp (↑(-(t * x)) * I)) = Complex.exp (↑(t * x) * I) := by
    intro t x; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf
  have hR : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 *
          (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) =
      ∑ m ∈ M, ∑ n ∈ M, b m * (starRingEnd ℂ) (b n) * (Kbilin δ₁ δ₂ (ℓ m - ℓ n) : ℂ) := by
    have hint : ∀ m n : ℕ, Integrable fun t : ℝ =>
        b m * (starRingEnd ℂ) (b n) *
          (Complex.exp (↑(-(t * (ℓ m - ℓ n))) * I) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t))) :=
      fun m n => (ψhat_pair_int δ₁ δ₂ (ℓ m - ℓ n)).const_mul _
    have e : ∀ t : ℝ, ((‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 : ℝ) : ℂ) *
          (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) =
        ∑ m ∈ M, ∑ n ∈ M, b m * (starRingEnd ℂ) (b n) *
          (Complex.exp (↑(-(t * (ℓ m - ℓ n))) * I) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t))) := by
      intro t
      rw [hsq, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, hexpc]
      have : Complex.exp (↑(-(t * (ℓ m - ℓ n))) * I) =
          Complex.exp (↑(-(t * ℓ m)) * I) * Complex.exp (↑(t * ℓ n) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    have e' : (fun t : ℝ => ((‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ : ℂ) ^ 2) *
          (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t))) = fun t : ℝ =>
        ∑ m ∈ M, ∑ n ∈ M, b m * (starRingEnd ℂ) (b n) *
          (Complex.exp (↑(-(t * (ℓ m - ℓ n))) * I) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t))) := by
      funext t; simpa [Complex.ofReal_pow] using e t
    rw [e']
    rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => hint m n)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ (fun n _ => hint m n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, bilin_fourier]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [hL, hR]

lemma ψ_mul_int (δ₁ δ₂ : ℝ) (M : Finset ℕ) (ℓ : ℕ → ℝ) (b : ℕ → ℂ) :
    Integrable fun v : ℝ =>
      (∑ m ∈ M, b m * (ψ δ₁ (ℓ m - v) : ℂ)) *
        (starRingEnd ℂ) (∑ n ∈ M, b n * (ψ δ₂ (ℓ n - v) : ℂ)) := by
  set B1 := ∑ m ∈ M, ‖b m‖ * Real.exp δ₁
  have hF1 : ∀ v, ‖∑ m ∈ M, b m * (ψ δ₁ (ℓ m - v) : ℂ)‖ ≤ B1 := fun v =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ψ_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (ψ_le _ _) (norm_nonneg _))
  have hF2 : ∀ v, ‖∑ n ∈ M, b n * (ψ δ₂ (ℓ n - v) : ℂ)‖ ≤ ∑ n ∈ M, ‖b n‖ * ψ δ₂ (ℓ n - v) := fun v =>
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ψ_nonneg _ _)]))
  have hG2 : Integrable fun v => ∑ n ∈ M, ‖b n‖ * ψ δ₂ (ℓ n - v) :=
    integrable_finsetSum _ fun n _ => (ψ_int δ₂ _).const_mul _
  have hm1 : Measurable fun v : ℝ => ∑ m ∈ M, b m * (ψ δ₁ (ℓ m - v) : ℂ) :=
    Finset.measurable_sum M fun m _ => measurable_const.mul
      (Complex.measurable_ofReal.comp ((ψ_meas δ₁).comp (measurable_const.sub measurable_id)))
  have hm2 : Measurable fun v : ℝ => (starRingEnd ℂ) (∑ n ∈ M, b n * (ψ δ₂ (ℓ n - v) : ℂ)) :=
    Complex.continuous_conj.measurable.comp (Finset.measurable_sum M fun n _ => measurable_const.mul
      (Complex.measurable_ofReal.comp ((ψ_meas δ₂).comp (measurable_const.sub measurable_id))))
  refine (hG2.const_mul B1).mono' (hm1.mul hm2).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (hF1 v) (hF2 v) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

lemma Dψ_pair_int (δ₁ δ₂ : ℝ) (M : Finset ℕ) (ℓ : ℕ → ℝ) (b : ℕ → ℂ) :
    Integrable fun t : ℝ =>
      ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 *
        (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) := by
  set F0 := (∑ m ∈ M, ‖b m‖) ^ 2
  have hDb : ∀ t : ℝ, ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 ≤ F0 := fun t =>
    pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])) 2
  have hp := ψhat_pair_int δ₁ δ₂ 0
  have hp' : Integrable fun t : ℝ => ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t) := by
    simpa using hp
  have hcD : Continuous fun t : ℝ => ((‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.comp (Continuous.norm (continuous_finsetSum _ fun m _ => by fun_prop))).pow 2
  have hcψ : Continuous fun t : ℝ => ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t) := by
    have h1 : Continuous fun t : ℝ => ψhat δ₁ t := by
      unfold ψhat; exact Continuous.div (by fun_prop) (by fun_prop) one_add_I_mul_ne
    have h2 : Continuous fun t : ℝ => ψhat δ₂ t := by
      unfold ψhat; exact Continuous.div (by fun_prop) (by fun_prop) one_add_I_mul_ne
    exact h1.mul (Complex.continuous_conj.comp h2)
  refine (hp'.norm.const_mul F0).mono' (hcD.mul hcψ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hDb t) (norm_nonneg _)

/-- **Plancherel identity for linear combinations `ψ_δ - λ ψ_Δ`**. -/
theorem herm_lincomb (δ Δ lam : ℝ) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (M : Finset ℕ) (ℓ : ℕ → ℝ) (b : ℕ → ℂ) :
    ∫ v : ℝ, ‖∑ m ∈ M, b m * ((ψ δ (ℓ m - v) - lam * ψ Δ (ℓ m - v)) : ℂ)‖ ^ 2 =
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 *
          ‖ψhat δ t - (lam : ℂ) * ψhat Δ t‖ ^ 2 := by
  have hsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
    intro w; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  set F1 : ℝ → ℂ := fun v => ∑ m ∈ M, b m * (ψ δ (ℓ m - v) : ℂ)
  set F2 : ℝ → ℂ := fun v => ∑ m ∈ M, b m * (ψ Δ (ℓ m - v) : ℂ)
  set D : ℝ → ℝ := fun t => ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2
  set lamc : ℂ := (lam : ℂ)
  have hsplit_v : ∀ v : ℝ,
      (((‖∑ m ∈ M, b m * ((ψ δ (ℓ m - v) - lam * ψ Δ (ℓ m - v)) : ℂ)‖ ^ 2 : ℝ)) : ℂ) =
        F1 v * (starRingEnd ℂ) (F1 v) - lamc * (F1 v * (starRingEnd ℂ) (F2 v)) -
          lamc * (F2 v * (starRingEnd ℂ) (F1 v)) + (lamc * lamc) * (F2 v * (starRingEnd ℂ) (F2 v)) := by
    intro v
    have hsum : ∑ m ∈ M, b m * ((ψ δ (ℓ m - v) - lam * ψ Δ (ℓ m - v)) : ℂ) = F1 v - lamc * F2 v := by
      simp only [F1, F2, lamc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_; ring
    rw [hsum, hsq, map_sub, map_mul, Complex.conj_ofReal]
    ring
  have hsplit_t : ∀ t : ℝ,
      (((D t * ‖ψhat δ t - lamc * ψhat Δ t‖ ^ 2 : ℝ)) : ℂ) =
        (D t : ℂ) * (ψhat δ t * (starRingEnd ℂ) (ψhat δ t)) -
          lamc * ((D t : ℂ) * (ψhat δ t * (starRingEnd ℂ) (ψhat Δ t))) -
          lamc * ((D t : ℂ) * (ψhat Δ t * (starRingEnd ℂ) (ψhat δ t))) +
          (lamc * lamc) * ((D t : ℂ) * (ψhat Δ t * (starRingEnd ℂ) (ψhat Δ t))) := by
    intro t
    rw [Complex.ofReal_mul, hsq (ψhat δ t - lamc * ψhat Δ t), map_sub, map_mul, Complex.conj_ofReal]
    ring
  rw [← integral_complex_ofReal, Complex.ofReal_mul, ← integral_complex_ofReal]
  have hL_eq : (fun v : ℝ => (((‖∑ m ∈ M, b m * ((ψ δ (ℓ m - v) - lam * ψ Δ (ℓ m - v)) : ℂ)‖ ^ 2 : ℝ)) : ℂ)) =
      fun v => (F1 v * (starRingEnd ℂ) (F1 v) - lamc * (F1 v * (starRingEnd ℂ) (F2 v)) -
        lamc * (F2 v * (starRingEnd ℂ) (F1 v))) + (lamc * lamc) * (F2 v * (starRingEnd ℂ) (F2 v)) :=
    funext hsplit_v
  have hR_eq : (fun t : ℝ => (((D t * ‖ψhat δ t - lamc * ψhat Δ t‖ ^ 2 : ℝ)) : ℂ)) =
      fun t => ((D t : ℂ) * (ψhat δ t * (starRingEnd ℂ) (ψhat δ t)) -
        lamc * ((D t : ℂ) * (ψhat δ t * (starRingEnd ℂ) (ψhat Δ t))) -
        lamc * ((D t : ℂ) * (ψhat Δ t * (starRingEnd ℂ) (ψhat δ t)))) +
        (lamc * lamc) * ((D t : ℂ) * (ψhat Δ t * (starRingEnd ℂ) (ψhat Δ t))) :=
    funext hsplit_t
  rw [hL_eq, hR_eq]
  have iv11 : Integrable (fun v : ℝ => F1 v * (starRingEnd ℂ) (F1 v)) := ψ_mul_int δ δ M ℓ b
  have iv12 : Integrable (fun v : ℝ => lamc * (F1 v * (starRingEnd ℂ) (F2 v))) := (ψ_mul_int δ Δ M ℓ b).const_mul lamc
  have iv21 : Integrable (fun v : ℝ => lamc * (F2 v * (starRingEnd ℂ) (F1 v))) := (ψ_mul_int Δ δ M ℓ b).const_mul lamc
  have iv22 : Integrable (fun v : ℝ => (lamc * lamc) * (F2 v * (starRingEnd ℂ) (F2 v))) := (ψ_mul_int Δ Δ M ℓ b).const_mul (lamc * lamc)
  have it11 : Integrable (fun t : ℝ => (D t : ℂ) * (ψhat δ t * (starRingEnd ℂ) (ψhat δ t))) := by
    simpa [D, Complex.ofReal_pow] using Dψ_pair_int δ δ M ℓ b
  have it12 : Integrable (fun t : ℝ => lamc * ((D t : ℂ) * (ψhat δ t * (starRingEnd ℂ) (ψhat Δ t)))) := by
    simpa [D, Complex.ofReal_pow] using (Dψ_pair_int δ Δ M ℓ b).const_mul lamc
  have it21 : Integrable (fun t : ℝ => lamc * ((D t : ℂ) * (ψhat Δ t * (starRingEnd ℂ) (ψhat δ t)))) := by
    simpa [D, Complex.ofReal_pow] using (Dψ_pair_int Δ δ M ℓ b).const_mul lamc
  have it22 : Integrable (fun t : ℝ => (lamc * lamc) * ((D t : ℂ) * (ψhat Δ t * (starRingEnd ℂ) (ψhat Δ t)))) := by
    simpa [D, Complex.ofReal_pow] using (Dψ_pair_int Δ Δ M ℓ b).const_mul (lamc * lamc)
  have iv1 : Integrable (fun v : ℝ => F1 v * (starRingEnd ℂ) (F1 v) - lamc * (F1 v * (starRingEnd ℂ) (F2 v))) := iv11.sub iv12
  have iv2 : Integrable (fun v : ℝ => (F1 v * (starRingEnd ℂ) (F1 v) - lamc * (F1 v * (starRingEnd ℂ) (F2 v))) - lamc * (F2 v * (starRingEnd ℂ) (F1 v))) := iv1.sub iv21
  have it1 : Integrable (fun t : ℝ => (D t : ℂ) * (ψhat δ t * (starRingEnd ℂ) (ψhat δ t)) - lamc * ((D t : ℂ) * (ψhat δ t * (starRingEnd ℂ) (ψhat Δ t)))) := it11.sub it12
  have it2 : Integrable (fun t : ℝ => ((D t : ℂ) * (ψhat δ t * (starRingEnd ℂ) (ψhat δ t)) - lamc * ((D t : ℂ) * (ψhat δ t * (starRingEnd ℂ) (ψhat Δ t)))) - lamc * ((D t : ℂ) * (ψhat Δ t * (starRingEnd ℂ) (ψhat δ t)))) := it1.sub it21
  rw [integral_add iv2 iv22, integral_sub iv1 iv21, integral_sub iv11 iv12,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add it2 it22, integral_sub it1 it21, integral_sub it11 it12,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have c11 := herm_cross δ δ hδ hδ M ℓ b
  have c12 := herm_cross δ Δ hδ hΔ M ℓ b
  have c21 := herm_cross Δ δ hΔ hδ M ℓ b
  have c22 := herm_cross Δ Δ hΔ hΔ M ℓ b
  have hnorm_eq : ∀ (g : ℝ → ℂ),
      (∫ t : ℝ, (D t : ℂ) * g t) =
      ∫ t : ℝ, ((‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ : ℂ) ^ 2) * g t := by
    intro g; congr 1; funext t; simp [D, Complex.ofReal_pow]
  rw [hnorm_eq, hnorm_eq, hnorm_eq, hnorm_eq, c11, c12, c21, c22]
  ring

/-- Single-window Plancherel identity (`lam = 0` specialization of `herm_lincomb`). -/
theorem herm_single (δ : ℝ) (hδ : 0 < δ) (M : Finset ℕ) (ℓ : ℕ → ℝ) (b : ℕ → ℂ) :
    ∫ v : ℝ, ‖∑ m ∈ M, b m * (ψ δ (ℓ m - v) : ℂ)‖ ^ 2 =
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 * ‖ψhat δ t‖ ^ 2 := by
  have h := herm_lincomb δ δ 0 hδ hδ M ℓ b
  simpa using h

/- Section 2: Integral representation & pointwise bounds for `ψhat` -/

lemma ψhat_eq_integral (γ t : ℝ) :
    ψhat γ t = ∫ s in (0 : ℝ)..γ, Complex.exp ((1 + I * t) * s) := by
  have hne : (1 : ℂ) + I * t ≠ 0 := one_add_I_mul_ne t
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) γ,
      HasDerivAt (fun s : ℝ => Complex.exp ((1 + I * t) * s) / (1 + I * t))
        (Complex.exp ((1 + I * t) * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (1 + I * t) * (s : ℂ)) (1 + I * t) s := by
      simpa using h1.const_mul (1 + I * t)
    exact (h2.cexp.div_const (1 + I * t)).congr_deriv (mul_div_cancel_right₀ _ hne)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 γ)]
  simp [ψhat, sub_div]

lemma ψhat_norm_le (γ t : ℝ) (hγ : 0 ≤ γ) : ‖ψhat γ t‖ ≤ Real.exp γ - 1 := by
  rw [ψhat_eq_integral]
  have h1 : ‖∫ s in (0 : ℝ)..γ, Complex.exp ((1 + I * t) * s)‖ ≤
      ∫ s in (0 : ℝ)..γ, ‖Complex.exp ((1 + I * t) * s)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hγ
  have he : ∀ s : ℝ, ‖Complex.exp ((1 + I * t) * s)‖ = Real.exp s := by
    intro s; rw [Complex.norm_exp]
    congr 1; simp [Complex.mul_re, Complex.add_re, Complex.mul_im]
  simp_rw [he] at h1
  rw [integral_exp, Real.exp_zero] at h1
  exact h1

lemma exp_I_sub_one_norm_le (θ : ℝ) : ‖Complex.exp (↑θ * I) - 1‖ ≤ |θ| := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * I)) (Complex.exp ((s : ℂ) * I) * I) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I s := by simpa using h1.mul_const I
    exact h2.cexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 θ)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  rcases le_or_gt 0 θ with hθ | hθ
  · rw [abs_of_nonneg hθ]
    refine (intervalIntegral.norm_integral_le_integral_norm hθ).trans ?_
    simp_rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
    simp
  · rw [abs_of_neg hθ, intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm hθ.le).trans ?_
    simp_rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
    simp

lemma ψhat_low_err (γ t : ℝ) (hγ : 0 ≤ γ) :
    ‖ψhat γ t - ((Real.exp γ - 1 : ℝ) : ℂ)‖ ≤ γ * |t| * (Real.exp γ - 1) := by
  have h0 : ((Real.exp γ - 1 : ℝ) : ℂ) = ∫ s in (0 : ℝ)..γ, ((Real.exp s : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, integral_exp, Real.exp_zero]
  rw [ψhat_eq_integral, h0, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable 0 γ)
    ((by fun_prop : Continuous _).intervalIntegrable 0 γ)]
  refine (intervalIntegral.norm_integral_le_integral_norm hγ).trans ?_
  calc ∫ s in (0 : ℝ)..γ, ‖Complex.exp ((1 + I * t) * s) - ((Real.exp s : ℝ) : ℂ)‖
      ≤ ∫ s in (0 : ℝ)..γ, (γ * |t|) * Real.exp s := by
        refine intervalIntegral.integral_mono_on hγ
          ((by fun_prop : Continuous _).intervalIntegrable 0 γ)
          ((by fun_prop : Continuous _).intervalIntegrable 0 γ) fun s hs => ?_
        have hfac : Complex.exp ((1 + I * t) * s) - ((Real.exp s : ℝ) : ℂ) =
            ((Real.exp s : ℝ) : ℂ) * (Complex.exp (↑(t * s) * I) - 1) := by
          have : (1 + I * (t : ℂ)) * (s : ℂ) = (s : ℂ) + ↑(t * s) * I := by push_cast; ring
          rw [this, Complex.exp_add, Complex.ofReal_exp]; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1 := exp_I_sub_one_norm_le (t * s)
        rw [abs_mul, abs_of_nonneg hs.1] at h1
        have hsγ : |t| * s ≤ γ * |t| := by nlinarith [hs.2, abs_nonneg t]
        have h2 : ‖Complex.exp (↑(t * s) * I) - 1‖ ≤ γ * |t| := h1.trans hsγ
        nlinarith [Real.exp_pos s]
    _ = γ * |t| * (Real.exp γ - 1) := by
        rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]

lemma ψhat_high_le (γ t : ℝ) (ht : t ≠ 0) :
    ‖ψhat γ t‖ ≤ (Real.exp γ + 1) / |t| := by
  unfold ψhat
  rw [norm_div]
  have hnum : ‖Complex.exp ((1 + I * t) * γ) - 1‖ ≤ Real.exp γ + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
    have : ((1 + I * (t : ℂ)) * (γ : ℂ)).re = γ := by
      simp [Complex.mul_re, Complex.add_re, Complex.mul_im]
    rw [this]
  have hden : |t| ≤ ‖(1 : ℂ) + I * t‖ := by
    have := Complex.abs_im_le_norm ((1 : ℂ) + I * t)
    simpa [Complex.add_im, Complex.mul_im] using this
  have ht0 : 0 < |t| := abs_pos.2 ht
  calc ‖Complex.exp ((1 + I * t) * γ) - 1‖ / ‖(1 : ℂ) + I * t‖
      ≤ (Real.exp γ + 1) / |t| := div_le_div₀ (by positivity) hnum ht0 hden

lemma ψhat_re_lower (δ₀ t : ℝ) (hδ₀ : 0 < δ₀) (ht : |t| * δ₀ ≤ 1 / 2) :
    δ₀ / 2 ≤ ‖ψhat δ₀ t‖ := by
  have hre : (ψhat δ₀ t).re = ∫ s in (0 : ℝ)..δ₀, Real.exp s * Real.cos (t * s) := by
    rw [ψhat_eq_integral]
    have hcont : Continuous fun s : ℝ => Complex.exp ((1 + I * t) * s) := by fun_prop
    have hi : IntervalIntegrable (fun s : ℝ => Complex.exp ((1 + I * t) * s)) volume 0 δ₀ :=
      hcont.intervalIntegrable 0 δ₀
    have := Complex.reCLM.intervalIntegral_comp_comm hi
    rw [show (Complex.reCLM (∫ s in (0 : ℝ)..δ₀, Complex.exp ((1 + I * t) * s))) =
      (∫ s in (0 : ℝ)..δ₀, Complex.exp ((1 + I * t) * s)).re from rfl] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have : (1 + I * (t : ℂ)) * (s : ℂ) = (s : ℂ) + ↑(t * s) * I := by push_cast; ring
    rw [this, Complex.exp_add]
    change (Complex.exp (s : ℂ) * Complex.exp (↑(t * s) * I)).re = Real.exp s * Real.cos (t * s)
    rw [← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  have hlb : δ₀ / 2 ≤ (ψhat δ₀ t).re := by
    rw [hre]
    calc δ₀ / 2 = ∫ s in (0 : ℝ)..δ₀, (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∫ s in (0 : ℝ)..δ₀, Real.exp s * Real.cos (t * s) := by
        refine intervalIntegral.integral_mono_on hδ₀.le intervalIntegrable_const
          ((by fun_prop : Continuous _).intervalIntegrable 0 δ₀) fun s hs => ?_
        have hts : |t * s| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg hs.1]
          exact (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg t)).trans ht
        have hcos : (1 / 2 : ℝ) ≤ Real.cos (t * s) := by
          have hc := Real.one_sub_sq_div_two_le_cos (x := t * s)
          have hsq : (t * s) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            rw [← sq_abs (t * s)]; exact pow_le_pow_left₀ (abs_nonneg _) hts 2
          linarith
        have hexp : 1 ≤ Real.exp s := Real.one_le_exp hs.1
        nlinarith
  exact hlb.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

lemma exp_sub_one_le_two_mul (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.exp x - 1 ≤ 2 * x := by
  have := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  have h1 := (abs_le.1 this).2
  nlinarith

/-- Weight function `wt2 T₀ H t = if |t| ≤ H then 1 else H² / t²`. -/
noncomputable def wt2 (H t : ℝ) : ℝ := if t ^ 2 ≤ H ^ 2 then 1 else H ^ 2 / t ^ 2

lemma wt2_nonneg (H t : ℝ) : 0 ≤ wt2 H t := by unfold wt2; split_ifs <;> positivity

lemma wt2_le_one (H t : ℝ) : wt2 H t ≤ 1 := by
  unfold wt2; split_ifs with h
  · exact le_rfl
  · push Not at h; rw [div_le_one (lt_of_le_of_lt (sq_nonneg H) h)]; exact h.le

lemma wt2_neg (H t : ℝ) : wt2 H (-t) = wt2 H t := by simp [wt2]

lemma wt2_meas (H : ℝ) : Measurable (wt2 H) :=
  Measurable.ite (measurableSet_le (measurable_id.pow_const 2) measurable_const) measurable_const
    (measurable_const.div (measurable_id.pow_const 2))

lemma wt2_int (H : ℝ) (hH : 1 ≤ H) : Integrable (wt2 H) := by
  refine (integrable_inv_one_add_sq.const_mul (2 * H ^ 2)).mono' (wt2_meas H).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (wt2_nonneg H t)]
  have hd : 0 < 1 + t ^ 2 := by positivity
  unfold wt2; split_ifs with ht
  · rw [← div_eq_mul_inv, le_div_iff₀ hd]; nlinarith
  · push Not at ht
    have ht0 : 0 < t ^ 2 := by nlinarith
    rw [← div_eq_mul_inv, div_le_div_iff₀ ht0 hd]
    nlinarith [mul_nonneg (sq_nonneg H) (by nlinarith : (0 : ℝ) ≤ t ^ 2 - 1)]

/-- Pointwise bound on `|ψ̂_δ(t) - (u/u_Δ) ψ̂_Δ(t)|²` in the three frequency regimes. -/
lemma diff_wt_bound (u U Δ T₀ H t : ℝ)
    (hu : 0 < u) (huU : u ≤ U) (hUΔ : U ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hT₀ : 0 < T₀) (hT₀H : T₀ ≤ H) (hUH : 1 ≤ U * H) :
    let δ := Real.log (1 + u)
    let uΔ := Real.exp Δ - 1
    ‖ψhat δ t - ((u / uΔ : ℝ) : ℂ) * ψhat Δ t‖ ^ 2 ≤
      if |t| ≤ T₀ then 4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2
      else if |t| ≤ H then 4 * U ^ 2
      else 64 * U ^ 2 * (H ^ 2 / t ^ 2) := by
  intro δ uΔ
  have hU0 : 0 < U := lt_of_lt_of_le hu huU
  have hΔ0 : 0 < Δ := lt_of_lt_of_le hU0 hUΔ
  have hδ0 : 0 ≤ δ := Real.log_nonneg (by linarith)
  have hδu : δ ≤ u := by have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u); linarith
  have hδΔ : δ ≤ Δ := hδu.trans (huU.trans hUΔ)
  have heδ : Real.exp δ - 1 = u := by rw [Real.exp_log (by linarith)]; ring
  have huΔ_lb : Δ ≤ uΔ := by linarith [Real.add_one_le_exp Δ]
  have huΔ_pos : 0 < uΔ := lt_of_lt_of_le hΔ0 huΔ_lb
  have hlam0 : 0 ≤ u / uΔ := by positivity
  have hlam1 : u / uΔ ≤ 1 := (div_le_one huΔ_pos).2 (huU.trans (hUΔ.trans huΔ_lb))
  have heδ_le : Real.exp δ ≤ 3 := by
    have : Real.exp δ ≤ Real.exp 1 := Real.exp_le_exp.2 (hδΔ.trans hΔ1)
    linarith [Real.exp_one_lt_d9]
  have heΔ_le : Real.exp Δ ≤ 3 := by
    have : Real.exp Δ ≤ Real.exp 1 := Real.exp_le_exp.2 hΔ1
    linarith [Real.exp_one_lt_d9]
  split_ifs with ht1 ht2
  · -- Low frequency: `|t| ≤ T₀`
    have hcancel : ψhat δ t - ((u / uΔ : ℝ) : ℂ) * ψhat Δ t =
        (ψhat δ t - (u : ℂ)) - ((u / uΔ : ℝ) : ℂ) * (ψhat Δ t - (uΔ : ℂ)) := by
      have hmul : ((u / uΔ : ℝ) : ℂ) * (uΔ : ℂ) = (u : ℂ) := by
        push_cast; field_simp [show (uΔ : ℂ) ≠ 0 by exact_mod_cast huΔ_pos.ne']
      rw [mul_sub, hmul]; ring
    rw [hcancel]
    have e1 : ‖ψhat δ t - (u : ℂ)‖ ≤ Δ * T₀ * U := by
      have := ψhat_low_err δ t hδ0
      rw [heδ] at this
      have h1 : δ * |t| ≤ Δ * T₀ := mul_le_mul hδΔ ht1 (abs_nonneg t) hΔ0.le
      calc ‖ψhat δ t - (u : ℂ)‖ ≤ δ * |t| * u := this
        _ ≤ Δ * T₀ * U := mul_le_mul h1 huU hu.le (by positivity)
    have e2 : ‖((u / uΔ : ℝ) : ℂ) * (ψhat Δ t - (uΔ : ℂ))‖ ≤ Δ * T₀ * U := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0]
      have := ψhat_low_err Δ t hΔ0.le
      calc (u / uΔ) * ‖ψhat Δ t - (uΔ : ℂ)‖ ≤ (u / uΔ) * (Δ * |t| * uΔ) :=
            mul_le_mul_of_nonneg_left this hlam0
        _ = Δ * |t| * u := by field_simp [huΔ_pos.ne']
        _ ≤ Δ * T₀ * U := mul_le_mul (mul_le_mul_of_nonneg_left ht1 hΔ0.le) huU hu.le (by positivity)
    have hsum : ‖(ψhat δ t - (u : ℂ)) - ((u / uΔ : ℝ) : ℂ) * (ψhat Δ t - (uΔ : ℂ))‖ ≤ 2 * (Δ * T₀ * U) :=
      (norm_sub_le _ _).trans (by linarith)
    calc ‖_‖ ^ 2 ≤ (2 * (Δ * T₀ * U)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ = 4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2 := by ring
  · -- Mid frequency: `T₀ < |t| ≤ H`
    have b1 : ‖ψhat δ t‖ ≤ U := by
      have := ψhat_norm_le δ t hδ0; rw [heδ] at this; exact this.trans huU
    have b2 : ‖((u / uΔ : ℝ) : ℂ) * ψhat Δ t‖ ≤ U := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0]
      have := ψhat_norm_le Δ t hΔ0.le
      calc (u / uΔ) * ‖ψhat Δ t‖ ≤ (u / uΔ) * uΔ := mul_le_mul_of_nonneg_left this hlam0
        _ = u := by field_simp [huΔ_pos.ne']
        _ ≤ U := huU
    have hsum : ‖ψhat δ t - ((u / uΔ : ℝ) : ℂ) * ψhat Δ t‖ ≤ 2 * U :=
      (norm_sub_le _ _).trans (by linarith)
    calc ‖_‖ ^ 2 ≤ (2 * U) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ = 4 * U ^ 2 := by ring
  · -- High frequency: `H < |t|`
    push Not at ht2
    have hH0 : 0 < H := lt_of_lt_of_le hT₀ hT₀H
    have ht_pos : 0 < |t| := lt_trans hH0 ht2
    have ht_ne : t ≠ 0 := abs_pos.1 ht_pos
    have b1 : ‖ψhat δ t‖ ≤ 4 / |t| :=
      (ψhat_high_le δ t ht_ne).trans (div_le_div_of_nonneg_right (by linarith) ht_pos.le)
    have b2 : ‖((u / uΔ : ℝ) : ℂ) * ψhat Δ t‖ ≤ 4 / |t| := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0]
      have hhi := (ψhat_high_le Δ t ht_ne).trans
        (div_le_div_of_nonneg_right (show Real.exp Δ + 1 ≤ 4 by linarith) ht_pos.le)
      calc (u / uΔ) * ‖ψhat Δ t‖ ≤ 1 * (4 / |t|) := mul_le_mul hlam1 hhi (norm_nonneg _) zero_le_one
        _ = 4 / |t| := one_mul _
    have hsum : ‖ψhat δ t - ((u / uΔ : ℝ) : ℂ) * ψhat Δ t‖ ≤ 8 / |t| :=
      (norm_sub_le _ _).trans (by rw [show (8 : ℝ) / |t| = 4 / |t| + 4 / |t| by ring]; exact add_le_add b1 b2)
    have hsq : ‖ψhat δ t - ((u / uΔ : ℝ) : ℂ) * ψhat Δ t‖ ^ 2 ≤ 64 / t ^ 2 := by
      calc ‖_‖ ^ 2 ≤ (8 / |t|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
        _ = 64 / t ^ 2 := by rw [div_pow, sq_abs]; norm_num
    have hUH2 : 1 ≤ U ^ 2 * H ^ 2 := by nlinarith
    calc ‖_‖ ^ 2 ≤ 64 / t ^ 2 := hsq
      _ ≤ 64 * (U ^ 2 * H ^ 2) / t ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg t)
      _ = 64 * U ^ 2 * (H ^ 2 / t ^ 2) := by ring

/- Section 3: Low-frequency bound, symmetry, dyadic tail, and window difference mean square -/

lemma cpow_conv (m : ℕ) (hm : 0 < m) (t : ℝ) :
    (m : ℂ) ^ (-(1 + Complex.I * t)) = 1 / (m : ℂ) * Complex.exp (↑(-(t * Real.log m)) * I) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hlog : Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_log (Nat.cast_nonneg m)]
  rw [Complex.cpow_def_of_ne_zero hm0, hlog]
  have : ((Real.log m : ℝ) : ℂ) * -(1 + Complex.I * t) =
      -((Real.log m : ℝ) : ℂ) + ↑(-(t * Real.log m)) * I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp,
    Real.exp_log (by exact_mod_cast hm)]
  push_cast; ring

lemma Dfun_cont (M : Finset ℕ) (a : ℕ → ℝ) :
    Continuous fun t : ℝ =>
      ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 := by
  fun_prop

lemma Dfun_bound (M : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤
      (∑ m ∈ M, ‖(a m : ℂ) / (m : ℂ)‖) ^ 2 := by
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma Dfun_even (M : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-((-t) * Real.log m)) * I)‖ ^ 2 =
      ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 := by
  have : (starRingEnd ℂ) (∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)) =
      ∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-((-t) * Real.log m)) * I) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_natCast, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  rw [← this, Complex.norm_conj]

lemma nat_card_Icc_real_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℕ) : ℝ) ≤ b - a + 1 := by
  rw [Nat.card_Icc]
  by_cases h : ⌈a⌉₊ ≤ ⌊b⌋₊
  · have h1 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
    have h2 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
    have h3 : (((⌊b⌋₊ + 1 - ⌈a⌉₊ : ℕ)) : ℝ) = (⌊b⌋₊ : ℝ) + 1 - (⌈a⌉₊ : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h3]; linarith
  · have : ⌊b⌋₊ + 1 - ⌈a⌉₊ = 0 := by omega
    rw [this, Nat.cast_zero]; linarith

/-- Low-frequency `L²` bound: `∫_{-T₀}^{T₀} |A(1 + it)|² dt ≤ 216 π` when `1 ≤ T₀ ≤ X / 4`. -/
lemma low_freq_dirpoly_bound (X T₀ : ℝ) (hX : 4 ≤ X) (hT₀ : 1 ≤ T₀) (hT₀X : 4 * T₀ ≤ X)
    (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1) :
    let M := Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊
    ∫ t in (-T₀)..T₀,
      ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤
        216 * Real.pi := by
  intro M
  have hX0 : 0 < X := by linarith
  have hT₀0 : 0 < T₀ := by linarith
  have hM : ∀ m ∈ M, 0 < m := fun m hm =>
    lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1
  set δ₀ := 1 / (2 * T₀) with hδ₀def
  have hδ₀0 : 0 < δ₀ := by positivity
  have hδ₀1 : δ₀ ≤ 1 / 2 := by rw [hδ₀def, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set b : ℕ → ℂ := fun m => (a m : ℂ) / (m : ℂ)
  set F : ℝ → ℂ := fun v => ∑ m ∈ M, b m * (ψ δ₀ (Real.log m - v) : ℂ)
  set f : ℝ → ℝ := fun t => ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2
  have hplanch := herm_single δ₀ hδ₀0 M (fun m => Real.log m) b
  -- Integrability on Fourier side
  have hF0 : ∀ t, f t ≤ (∑ m ∈ M, ‖b m‖) ^ 2 := Dfun_bound M a
  have hRint : Integrable fun t : ℝ => f t * ‖ψhat δ₀ t‖ ^ 2 := by
    have hψb : ∀ t : ℝ, ‖ψhat δ₀ t‖ ^ 2 ≤ (Real.exp δ₀ + 1) ^ 2 * (1 + t ^ 2)⁻¹ := by
      intro t
      have := ψhat_mul_conj_eq δ₀ δ₀ t
      have hsq : ((‖ψhat δ₀ t‖ ^ 2 : ℝ) : ℂ) = ψhat δ₀ t * (starRingEnd ℂ) (ψhat δ₀ t) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hsq] at this
      have hn := congrArg norm this
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
      rw [hn]
      have hb1 : ‖(Real.exp δ₀ : ℂ) * Complex.exp (↑(t * δ₀) * I) - 1‖ ≤ Real.exp δ₀ + 1 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]
      have hb2 : ‖(Real.exp δ₀ : ℂ) * Complex.exp (↑(-(t * δ₀)) * I) - 1‖ ≤ Real.exp δ₀ + 1 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]
      have hmul : ‖(Real.exp δ₀ : ℂ) * Complex.exp (↑(t * δ₀) * I) - 1‖ *
          ‖(Real.exp δ₀ : ℂ) * Complex.exp (↑(-(t * δ₀)) * I) - 1‖ ≤ (Real.exp δ₀ + 1) ^ 2 := by
        rw [sq]; exact mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right hmul (inv_nonneg.2 (by positivity))
    have hψc : Continuous fun t : ℝ => ‖ψhat δ₀ t‖ ^ 2 :=
      (Continuous.norm (by unfold ψhat; exact Continuous.div (by fun_prop) (by fun_prop) one_add_I_mul_ne)).pow 2
    refine (integrable_inv_one_add_sq.const_mul ((∑ m ∈ M, ‖b m‖) ^ 2 * (Real.exp δ₀ + 1) ^ 2)).mono'
      ((Dfun_cont M a).aestronglyMeasurable.mul hψc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc f t * ‖ψhat δ₀ t‖ ^ 2
        ≤ (∑ m ∈ M, ‖b m‖) ^ 2 * ((Real.exp δ₀ + 1) ^ 2 * (1 + t ^ 2)⁻¹) :=
          mul_le_mul (hF0 t) (hψb t) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  -- Lower bound on Fourier side
  have hFlow : (δ₀ ^ 2 / 4) * ∫ t in (-T₀)..T₀, f t ≤ ∫ t : ℝ, f t * ‖ψhat δ₀ t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    calc ∫ t in Ioc (-T₀) T₀, δ₀ ^ 2 / 4 * f t
        ≤ ∫ t in Ioc (-T₀) T₀, f t * ‖ψhat δ₀ t‖ ^ 2 := by
          refine setIntegral_mono_on
            (((Dfun_cont M a).const_mul _).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            hRint.integrableOn measurableSet_Ioc fun t ht => ?_
          have ht' : |t| ≤ T₀ := abs_le.2 ⟨ht.1.le, ht.2⟩
          have hre := ψhat_re_lower δ₀ t hδ₀0 (by rw [hδ₀def]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
          have hsq' : δ₀ ^ 2 / 4 ≤ ‖ψhat δ₀ t‖ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hre 2; linarith
          nlinarith [sq_nonneg (‖∑ m ∈ M, b m * Complex.exp (↑(-(t * Real.log m)) * I)‖)]
      _ ≤ ∫ t : ℝ, f t * ‖ψhat δ₀ t‖ ^ 2 :=
          setIntegral_le_integral hRint (Filter.Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  -- Spatial support and pointwise bound
  set v₁ := Real.log X - δ₀
  set v₂ := Real.log (4 * X)
  have hv12 : v₁ ≤ v₂ := by
    have : Real.log X ≤ Real.log (4 * X) := Real.log_le_log hX0 (by linarith)
    linarith
  have hvlen : v₂ - v₁ ≤ 3 := by
    have hlog4 : Real.log 4 ≤ 2 := by
      have h2 := Real.log_two_lt_d9
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      linarith
    have : v₂ - v₁ = Real.log 4 + δ₀ := by
      simp only [v₁, v₂]; rw [Real.log_mul (by norm_num) hX0.ne']; ring
    linarith
  have hFsupp : ∀ v : ℝ, v ∉ Icc v₁ v₂ → F v = 0 := by
    intro v hv
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hM m hm
    have hmX : X ≤ (m : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1
    have hm4X : (m : ℝ) ≤ 4 * X := (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hm).2
    have hlogm1 : Real.log X ≤ Real.log m := Real.log_le_log hX0 hmX
    have hlogm2 : Real.log m ≤ Real.log (4 * X) := Real.log_le_log hm0 hm4X
    have hnot : ¬ (0 ≤ Real.log m - v ∧ Real.log m - v ≤ δ₀) := by
      rintro ⟨h1, h2⟩; apply hv; exact ⟨by linarith, by linarith⟩
    have hψ0 : ψ δ₀ (Real.log m - v) = 0 := by
      unfold ψ; rw [Set.indicator_apply, if_neg]; exact hnot
    rw [hψ0, Complex.ofReal_zero, mul_zero]
  have hFpt : ∀ v : ℝ, ‖F v‖ ≤ 3 * δ₀ := by
    intro v
    by_cases hv : v ∈ Icc v₁ v₂
    · have hev_pos : 0 < Real.exp v := Real.exp_pos v
      have hterm : ∀ m ∈ M, ‖b m * (ψ δ₀ (Real.log m - v) : ℂ)‖ ≤
          (1 / Real.exp v) * (if Real.exp v ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp v * Real.exp δ₀ then 1 else 0) := by
        intro m hm
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hM m hm
        have hiff : (0 ≤ Real.log m - v ∧ Real.log m - v ≤ δ₀) ↔
            (Real.exp v ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp v * Real.exp δ₀) := by
          rw [← Real.exp_add]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by rw [← Real.exp_log hm0]; exact Real.exp_le_exp.2 (by linarith),
                   by rw [← Real.exp_log hm0]; exact Real.exp_le_exp.2 (by linarith)⟩
          · rintro ⟨h1, h2⟩
            exact ⟨by have := Real.log_le_log hev_pos h1; rw [Real.log_exp] at this; linarith,
                   by have := Real.log_le_log hm0 h2; rw [Real.log_exp] at this; linarith⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ψ_nonneg _ _)]
        unfold ψ; rw [Set.indicator_apply]; simp only [Set.mem_Icc]
        by_cases hc : 0 ≤ Real.log m - v ∧ Real.log m - v ≤ δ₀
        · rw [if_pos hc, if_pos (hiff.1 hc), Real.exp_sub, Real.exp_log hm0, mul_one]
          simp only [b, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
          have : |a m| / (m : ℝ) * ((m : ℝ) / Real.exp v) = |a m| / Real.exp v := by field_simp
          rw [this]; exact div_le_div_of_nonneg_right (ha m) hev_pos.le
        · rw [if_neg hc, mul_zero, if_neg (fun h' => hc (hiff.2 h')), mul_zero]
      have hcard : (((M.filter (fun m : ℕ => Real.exp v ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp v * Real.exp δ₀)).card : ℕ) : ℝ) ≤
          Real.exp v * (Real.exp δ₀ - 1) + 1 := by
        have hsub : M.filter (fun m : ℕ => Real.exp v ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp v * Real.exp δ₀) ⊆
            Finset.Icc ⌈Real.exp v⌉₊ ⌊Real.exp v * Real.exp δ₀⌋₊ := by
          intro m hm
          rcases (Finset.mem_filter.1 hm).2 with ⟨h1, h2⟩
          exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h1, (Nat.le_floor_iff (by positivity)).2 h2⟩
        have hc1 : ((M.filter (fun m : ℕ => Real.exp v ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp v * Real.exp δ₀)).card : ℝ) ≤
            ((Finset.Icc ⌈Real.exp v⌉₊ ⌊Real.exp v * Real.exp δ₀⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hc2 := nat_card_Icc_real_le (Real.exp v) (Real.exp v * Real.exp δ₀) hev_pos.le
          (by nlinarith [Real.add_one_le_exp δ₀])
        linarith
      have hsum_le : ‖F v‖ ≤ (1 / Real.exp v) * (Real.exp v * (Real.exp δ₀ - 1) + 1) := by
        calc ‖F v‖ ≤ ∑ m ∈ M, ‖b m * (ψ δ₀ (Real.log m - v) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ M, (1 / Real.exp v) * (if Real.exp v ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp v * Real.exp δ₀ then (1 : ℝ) else 0) :=
              Finset.sum_le_sum hterm
          _ = (1 / Real.exp v) * ∑ m ∈ M, (if Real.exp v ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp v * Real.exp δ₀ then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
          _ = (1 / Real.exp v) * ((M.filter (fun m : ℕ => Real.exp v ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp v * Real.exp δ₀)).card : ℝ) := by
              simp [Finset.sum_boole]
          _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)
      have heδ0 : Real.exp δ₀ - 1 ≤ 2 * δ₀ := exp_sub_one_le_two_mul δ₀ hδ₀0.le (by linarith)
      have hev_lb : X / Real.exp δ₀ ≤ Real.exp v := by
        have : Real.exp v₁ ≤ Real.exp v := Real.exp_le_exp.2 hv.1
        have h1 : Real.exp v₁ = X / Real.exp δ₀ := by simp only [v₁, Real.exp_sub, Real.exp_log hX0]
        linarith
      have hinv_le : 1 / Real.exp v ≤ δ₀ := by
        have heδ_le2 : Real.exp δ₀ ≤ 2 := by linarith
        have : 1 / δ₀ ≤ X / Real.exp δ₀ := by
          rw [hδ₀def, one_div_one_div, le_div_iff₀ (Real.exp_pos δ₀)]
          nlinarith
        rw [div_le_iff₀ hev_pos]
        have := this.trans hev_lb
        rw [div_le_iff₀ hδ₀0] at this
        nlinarith
      calc ‖F v‖ ≤ (1 / Real.exp v) * (Real.exp v * (Real.exp δ₀ - 1) + 1) := hsum_le
        _ = (Real.exp δ₀ - 1) + 1 / Real.exp v := by field_simp
        _ ≤ 2 * δ₀ + δ₀ := add_le_add heδ0 hinv_le
        _ = 3 * δ₀ := by ring
    · rw [hFsupp v hv, norm_zero]; positivity
  -- Spatial integral bound
  have hFmeas : Measurable F := Finset.measurable_sum M fun m _ => measurable_const.mul
    (Complex.measurable_ofReal.comp ((ψ_meas δ₀).comp (measurable_const.sub measurable_id)))
  have hSp : ∫ v : ℝ, ‖F v‖ ^ 2 ≤ 27 * δ₀ ^ 2 := by
    have heq : (fun v : ℝ => ‖F v‖ ^ 2) = Set.indicator (Icc v₁ v₂) (fun v => ‖F v‖ ^ 2) := by
      funext v; rw [Set.indicator_apply]; split_ifs with hv
      · rfl
      · simp [hFsupp v hv]
    rw [heq, integral_indicator measurableSet_Icc]
    have hFI : IntegrableOn (fun v : ℝ => ‖F v‖ ^ 2) (Icc v₁ v₂) := by
      have : IsFiniteMeasure (volume.restrict (Icc v₁ v₂)) := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
      exact Integrable.of_bound (hFmeas.norm.pow_const 2).aestronglyMeasurable ((3 * δ₀) ^ 2)
        (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hFpt v) 2)
    calc ∫ v in Icc v₁ v₂, ‖F v‖ ^ 2
        ≤ ∫ _v in Icc v₁ v₂, (3 * δ₀) ^ 2 :=
          setIntegral_mono_on hFI (integrableOn_const (by simp)) measurableSet_Icc
            fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hFpt v) 2
      _ = (v₂ - v₁) * (3 * δ₀) ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le hv12, smul_eq_mul]
      _ ≤ 3 * (3 * δ₀) ^ 2 := mul_le_mul_of_nonneg_right hvlen (by positivity)
      _ = 27 * δ₀ ^ 2 := by ring
  -- Combine
  have hcomb : (δ₀ ^ 2 / 4) * ∫ t in (-T₀)..T₀, f t ≤ 2 * Real.pi * (27 * δ₀ ^ 2) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h2 : ∫ t : ℝ, f t * ‖ψhat δ₀ t‖ ^ 2 = (2 * Real.pi) * ∫ v : ℝ, ‖F v‖ ^ 2 := by
      have hp' := hplanch; field_simp at hp'; linarith
    have h3 : (2 * Real.pi) * ∫ v : ℝ, ‖F v‖ ^ 2 ≤ 2 * Real.pi * (27 * δ₀ ^ 2) :=
      mul_le_mul_of_nonneg_left hSp h2pi.le
    linarith [hFlow, h2, h3]
  have hδ2 : 0 < δ₀ ^ 2 := sq_pos_of_pos hδ₀0
  nlinarith

lemma one_sided_tail (g : ℝ → ℝ) (hg0 : ∀ t, 0 ≤ g t) (hgc : Continuous g) (G0 : ℝ)
    (hgb : ∀ t, g t ≤ G0) (H B : ℝ) (hH : 0 < H)
    (hB : ∀ T : ℝ, H ≤ T → ∫ t in T..(2 * T), g t ≤ B * (T / H)) :
    ∫ t in Ioi H, g t * (H ^ 2 / t ^ 2) ≤ 2 * B := by
  have hint : IntegrableOn (fun t => g t * (H ^ 2 / t ^ 2)) (Ioi H) := by
    have h2 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi H) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hH
    refine (h2.const_mul (G0 * H ^ 2)).mono' ?_ ?_
    · exact (hgc.measurable.mul (measurable_const.div (measurable_id.pow_const 2))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := lt_trans hH ht
      rw [Real.norm_of_nonneg (mul_nonneg (hg0 t) (by positivity)), Real.rpow_neg ht0.le,
        Real.rpow_two, div_eq_mul_inv]
      have := hgb t
      have hp : 0 ≤ H ^ 2 * (t ^ 2)⁻¹ := by positivity
      nlinarith
  have hB0 : 0 ≤ B := by
    have := hB H le_rfl
    have hnn : 0 ≤ ∫ t in H..(2 * H), g t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => hg0 t)
    have : 0 ≤ B * (H / H) := le_trans hnn this
    rwa [div_self hH.ne', mul_one] at this
  set a : ℕ → ℝ := fun k => 2 ^ k * H with ha
  have hlim := intervalIntegral_tendsto_integral_Ioi H hint
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2) |>.atTop_mul_const hH)
  refine le_of_tendsto' hlim fun K => ?_
  have hblock : ∀ k : ℕ, ∫ t in a k..a (k + 1), g t * (H ^ 2 / t ^ 2) ≤ B * (1 / 2) ^ k := by
    intro k
    have hak : H ≤ a k := by
      simp only [ha]; have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); nlinarith
    have hak0 : 0 < a k := lt_of_lt_of_le hH hak
    have hsucc : a (k + 1) = 2 * a k := by simp only [ha]; ring
    rw [hsucc]
    calc ∫ t in a k..(2 * a k), g t * (H ^ 2 / t ^ 2)
        ≤ ∫ t in a k..(2 * a k), g t * (H ^ 2 / a k ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun t ht => ?_
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
            exact hint.mono_set (fun t ht => lt_of_le_of_lt hak ht.1)
          · exact (hgc.mul continuous_const).intervalIntegrable _ _
          · apply mul_le_mul_of_nonneg_left _ (hg0 t)
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact pow_le_pow_left₀ hak0.le ht.1 2
      _ = (H ^ 2 / a k ^ 2) * ∫ t in a k..(2 * a k), g t := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
      _ ≤ (H ^ 2 / a k ^ 2) * (B * (a k / H)) := by gcongr; exact hB (a k) hak
      _ = B * (1 / 2) ^ k := by
          simp only [ha]; field_simp
          have : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
          linear_combination (-B) * this
  have hII : ∀ k < K, IntervalIntegrable (fun t => g t * (H ^ 2 / t ^ 2)) volume (a k) (a (k + 1)) := by
    intro k _
    have hak : H ≤ a k := by
      simp only [ha]; have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); nlinarith
    have hle : a k ≤ a (k + 1) := by
      simp only [ha]; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hint.mono_set (fun t ht => lt_of_le_of_lt hak ht.1)
  have h0 : a 0 = H := by simp [ha]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hII
  rw [h0] at hsum
  have hK : a K = 2 ^ K * H := rfl
  rw [← hK, ← hsum]
  calc ∑ k ∈ Finset.range K, ∫ t in a k..a (k + 1), g t * (H ^ 2 / t ^ 2)
      ≤ ∑ k ∈ Finset.range K, B * (1 / 2) ^ k := Finset.sum_le_sum fun k _ => hblock k
    _ = B * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ B * 2 := by gcongr; simpa using sum_geometric_two_le K
    _ = 2 * B := by ring

/-- Weighted integral bound for an even function using the low-frequency bound and dyadic tail. -/
lemma even_freq_integral_bound (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hfc : Continuous f)
    (F0 : ℝ) (hfb : ∀ t, f t ≤ F0) (heven : ∀ t, f (-t) = f t)
    (T₀ H U Δ B : ℝ) (hT₀ : 0 < T₀) (hT₀H : T₀ ≤ H) (hH : 1 ≤ H)
    (hB : ∀ T : ℝ, H ≤ T → H / T * ∫ t in T..(2 * T), f t ≤ B)
    (hlow : ∫ t in (-T₀)..T₀, f t ≤ 216 * Real.pi) :
    ∫ t : ℝ, f t *
        (if |t| ≤ T₀ then 4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2
         else if |t| ≤ H then 4 * U ^ 2
         else 64 * U ^ 2 * (H ^ 2 / t ^ 2)) ≤
      U ^ 2 * (4 * (216 * Real.pi) * (Δ ^ 2 * T₀ ^ 2) + 8 * (∫ t in T₀..H, f t) + 256 * B) := by
  set W : ℝ → ℝ := fun t =>
    if |t| ≤ T₀ then 4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2
    else if |t| ≤ H then 4 * U ^ 2
    else 64 * U ^ 2 * (H ^ 2 / t ^ 2)
  have hW_meas : Measurable W :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
      (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
        (measurable_const.mul (measurable_const.div (measurable_id.pow_const 2))))
  have hW_nn : ∀ t, 0 ≤ W t := fun t => by unfold W; split_ifs <;> positivity
  have hW_le : ∀ t, W t ≤ (4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2 + 64 * U ^ 2) * wt2 H t := by
    intro t
    have hw1 : ∀ ht : t ^ 2 ≤ H ^ 2, wt2 H t = 1 := fun ht => by unfold wt2; simp [ht]
    have hw2 : ∀ ht : ¬ t ^ 2 ≤ H ^ 2, wt2 H t = H ^ 2 / t ^ 2 := fun ht => by unfold wt2; simp [ht]
    simp only [W]
    have hnn1 : 0 ≤ 4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2 := by positivity
    have hnn2 : 0 ≤ 64 * U ^ 2 := by positivity
    split_ifs with h1 h2
    · rw [hw1 (by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) (h1.trans hT₀H) 2), mul_one]
      linarith
    · rw [hw1 (by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) h2 2), mul_one]
      have : 4 * U ^ 2 ≤ 64 * U ^ 2 := by linarith [sq_nonneg U]
      linarith
    · have hgt : ¬ t ^ 2 ≤ H ^ 2 := by
        push Not at h2 ⊢; rw [← sq_abs t]; nlinarith [abs_nonneg t]
      rw [hw2 hgt]
      have hnn3 : 0 ≤ H ^ 2 / t ^ 2 := by positivity
      nlinarith
  have hint : Integrable fun t => f t * W t := by
    refine ((wt2_int H hH).const_mul (F0 * (4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2 + 64 * U ^ 2))).mono'
      (hfc.measurable.mul hW_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 t) (hW_nn t))]
    have := mul_le_mul (hfb t) (hW_le t) (hW_nn t) (le_trans (hf0 t) (hfb t))
    linarith
  have hWeven : ∀ t, W (-t) = W t := fun t => by simp [W, abs_neg]
  have hsplit : ∫ t : ℝ, f t * W t =
      (∫ t in Iic (-H), f t * W t) + (∫ t in Ioc (-H) (-T₀), f t * W t) +
      (∫ t in Ioc (-T₀) T₀, f t * W t) + (∫ t in Ioc T₀ H, f t * W t) +
      (∫ t in Ioi H, f t * W t) := by
    have h1 : (∫ t in Iic (-H), f t * W t) + (∫ t in Ioc (-H) (-T₀), f t * W t) =
        ∫ t in Iic (-T₀), f t * W t := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn hint.integrableOn,
        Iic_union_Ioc_eq_Iic (by linarith)]
    have h2 : (∫ t in Iic (-T₀), f t * W t) + (∫ t in Ioc (-T₀) T₀, f t * W t) =
        ∫ t in Iic T₀, f t * W t := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn hint.integrableOn,
        Iic_union_Ioc_eq_Iic (by linarith)]
    have h3 : (∫ t in Iic T₀, f t * W t) + (∫ t in Ioc T₀ H, f t * W t) =
        ∫ t in Iic H, f t * W t := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn hint.integrableOn,
        Iic_union_Ioc_eq_Iic (by linarith)]
    have h4 : (∫ t in Iic H, f t * W t) + (∫ t in Ioi H, f t * W t) =
        ∫ t : ℝ, f t * W t := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
        Iic_union_Ioi, Measure.restrict_univ]
    linarith [h1, h2, h3, h4]
  have hmid1 : ∫ t in Ioc (-T₀) T₀, f t * W t ≤ (4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2) * (216 * Real.pi) := by
    have eq1 : ∫ t in Ioc (-T₀) T₀, f t * W t =
        (4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2) * ∫ t in (-T₀)..T₀, f t := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have : |t| ≤ T₀ := abs_le.2 ⟨ht.1.le, ht.2⟩
      simp only [W, if_pos this]; ring
    rw [eq1]; exact mul_le_mul_of_nonneg_left hlow (by positivity)
  have hmid2_r : ∫ t in Ioc T₀ H, f t * W t = (4 * U ^ 2) * ∫ t in T₀..H, f t := by
    rw [intervalIntegral.integral_of_le hT₀H, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have h1 : ¬ |t| ≤ T₀ := not_le.2 (lt_of_lt_of_le ht.1 (le_abs_self t))
    have h2 : |t| ≤ H := by rw [abs_of_pos (lt_trans hT₀ ht.1)]; exact ht.2
    simp only [W, if_neg h1, if_pos h2]; ring
  have hmid2_l : ∫ t in Ioc (-H) (-T₀), f t * W t = (4 * U ^ 2) * ∫ t in T₀..H, f t := by
    rw [← intervalIntegral.integral_of_le (by linarith : -H ≤ -T₀),
      ← intervalIntegral.integral_comp_neg (fun t => f t * W t)]
    simp only [heven, hWeven]
    rw [intervalIntegral.integral_of_le hT₀H]
    exact hmid2_r
  have hblock : ∀ T : ℝ, H ≤ T → ∫ t in T..(2 * T), f t ≤ B * (T / H) := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have h1 := hB T hT
    rw [div_mul_eq_mul_div, div_le_iff₀ hT0] at h1
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]; linarith
  have htail_r : ∫ t in Ioi H, f t * W t ≤ 128 * U ^ 2 * B := by
    have eq1 : ∫ t in Ioi H, f t * W t = (64 * U ^ 2) * ∫ t in Ioi H, f t * (H ^ 2 / t ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht' : H < t := ht
      have h1 : ¬ |t| ≤ T₀ := not_le.2 (by rw [abs_of_pos (by linarith)]; linarith)
      have h2 : ¬ |t| ≤ H := not_le.2 (by rw [abs_of_pos (by linarith)]; linarith)
      simp only [W, if_neg h1, if_neg h2]; ring
    rw [eq1]
    have := one_sided_tail f hf0 hfc F0 hfb H B (by linarith) hblock
    nlinarith [sq_nonneg U]
  have htail_l : ∫ t in Iic (-H), f t * W t ≤ 128 * U ^ 2 * B := by
    have e : ∫ t in Iic (-H), f t * W t = ∫ t in Ioi H, f t * W t := by
      rw [← integral_comp_neg_Ioi H (fun x => f x * W x)]; simp only [heven, hWeven]
    rw [e]; exact htail_r
  rw [hsplit]
  linarith

/-- Multiplicative window sum `Wsum M a γ y = ∑_{m ∈ M, y ≤ m ≤ y e^γ} a m`. -/
noncomputable def Wsum (M : Finset ℕ) (a : ℕ → ℝ) (γ y : ℝ) : ℂ :=
  ∑ m ∈ M, (a m : ℂ) * (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp γ then 1 else 0)

lemma Wsum_eq (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (a : ℕ → ℝ) (γ y : ℝ) (hy : 0 < y) :
    Wsum M a γ y = (y : ℂ) * ∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * (ψ γ (Real.log m - Real.log y) : ℂ) := by
  unfold Wsum; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hM m hm
  have hiff : (y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp γ) ↔
      (0 ≤ Real.log m - Real.log y ∧ Real.log m - Real.log y ≤ γ) := by
    have hl : Real.log (y * Real.exp γ) = Real.log y + γ := by
      rw [Real.log_mul hy.ne' (Real.exp_pos γ).ne', Real.log_exp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨sub_nonneg.2 (Real.log_le_log hy h1), by have := Real.log_le_log hm0 h2; linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(Real.log_le_log_iff hy hm0).1 (by linarith),
             (Real.log_le_log_iff hm0 (by positivity)).1 (by linarith)⟩
  unfold ψ; rw [Set.indicator_apply]; simp only [Set.mem_Icc]
  by_cases h : y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp γ
  · rw [if_pos h, if_pos (hiff.1 h), Real.exp_sub, Real.exp_log hm0, Real.exp_log hy]
    have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    push_cast; field_simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]; simp

/-- Reference multiplicative average `L(x) = (1 / (u_Δ x)) ∑_{m ∈ M, x ≤ m ≤ e^Δ x} a_m`. -/
noncomputable def Lfun (M : Finset ℕ) (a : ℕ → ℝ) (Δ x : ℝ) : ℂ :=
  (1 / (((Real.exp Δ - 1) * x : ℝ) : ℂ)) * Wsum M a Δ x

noncomputable def Vc (M : Finset ℕ) (a : ℕ → ℝ) (x u : ℝ) : ℂ :=
  ∑ m ∈ M, (a m : ℂ) * (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u) then 1 else 0)

noncomputable def Vo (M : Finset ℕ) (a : ℕ → ℝ) (x u : ℝ) : ℂ :=
  ∑ m ∈ M, (a m : ℂ) * (if x < (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u) then 1 else 0)

noncomputable def Dc (M : Finset ℕ) (a : ℕ → ℝ) (Δ x u : ℝ) : ℂ :=
  Vc M a x u - ((x * u : ℝ) : ℂ) * Lfun M a Δ x

noncomputable def Do (M : Finset ℕ) (a : ℕ → ℝ) (Δ x u : ℝ) : ℂ :=
  Vo M a x u - ((x * u : ℝ) : ℂ) * Lfun M a Δ x

lemma Dc_eq_lincomb (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (a : ℕ → ℝ) (Δ x u : ℝ)
    (hΔ : 0 < Δ) (hx : 0 < x) (hu : -1 < u) :
    Dc M a Δ x u = (x : ℂ) * ∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) *
      ((ψ (Real.log (1 + u)) (Real.log m - Real.log x) -
        (u / (Real.exp Δ - 1)) * ψ Δ (Real.log m - Real.log x)) : ℂ) := by
  have huΔ : (Real.exp Δ - 1 : ℝ) ≠ 0 := by linarith [Real.add_one_le_exp Δ]
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have huΔ' : ((Real.exp Δ - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast huΔ
  have hVc : Vc M a x u = Wsum M a (Real.log (1 + u)) x := by
    unfold Vc Wsum; rw [Real.exp_log (by linarith)]
  unfold Dc Lfun
  rw [hVc, Wsum_eq M hM a (Real.log (1 + u)) x hx, Wsum_eq M hM a Δ x hx]
  have hfac : ((x * u : ℝ) : ℂ) * (1 / (((Real.exp Δ - 1) * x : ℝ) : ℂ)) * (x : ℂ) =
      (x : ℂ) * ((u / (Real.exp Δ - 1) : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [show ((x * u : ℝ) : ℂ) * (1 / (((Real.exp Δ - 1) * x : ℝ) : ℂ) *
      ((x : ℂ) * ∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * (ψ Δ (Real.log m - Real.log x) : ℂ))) =
      (((x * u : ℝ) : ℂ) * (1 / (((Real.exp Δ - 1) * x : ℝ) : ℂ)) * (x : ℂ)) *
        ∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * (ψ Δ (Real.log m - Real.log x) : ℂ) by ring,
    hfac, mul_assoc (x : ℂ), ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun m _ => ?_; push_cast; ring

lemma Do_ae_Dc (M : Finset ℕ) (a : ℕ → ℝ) (Δ u : ℝ) :
    (fun x => ‖Do M a Δ x u‖ ^ 2) =ᵐ[volume] fun x => ‖Dc M a Δ x u‖ ^ 2 := by
  have hfin : ((M.image (fun m : ℕ => (m : ℝ))) : Set ℝ).Finite := Finset.finite_toSet _
  refine Filter.eventually_of_mem (compl_mem_ae_iff.2 (hfin.measure_zero volume)) fun x hx => ?_
  simp only [Set.mem_compl_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe, not_exists, not_and] at hx
  have : Vo M a x u = Vc M a x u := by
    unfold Vo Vc; refine Finset.sum_congr rfl fun m hm => ?_
    have hne : x ≠ (m : ℝ) := fun h => hx m hm h.symm
    congr 1
    by_cases h : x ≤ (m : ℝ)
    · simp [h, lt_of_le_of_ne h hne]
    · simp [h, show ¬ x < (m : ℝ) from fun h'' => h h''.le]
  simp only [Do, Dc, this]

set_option maxHeartbeats 1200000 in
/-- Mean-square bound on `Dc M a Δ y u` for fixed `u ∈ (0, U]`. -/
theorem window_diff_ms (X T₀ H U Δ B u : ℝ) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1)
    (hX : 4 ≤ X) (hT₀ : 1 ≤ T₀) (hT₀X : 4 * T₀ ≤ X) (hT₀H : T₀ ≤ H)
    (hu : 0 < u) (huU : u ≤ U) (hUΔ : U ≤ Δ) (hΔ1 : Δ ≤ 1) (hUH : 1 ≤ U * H)
    (hB : ∀ T : ℝ, H ≤ T → H / T * ∫ t in T..(2 * T),
      ‖∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤ B) :
    let M := Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊
    ∫ y in X..(3 * X), ‖Dc M a Δ y u‖ ^ 2 ≤
      (3 * X) ^ 3 * (1 / (2 * Real.pi)) * U ^ 2 *
        (4 * (216 * Real.pi) * (Δ ^ 2 * T₀ ^ 2) +
          8 * (∫ t in T₀..H,
            ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2) +
          256 * B) := by
  intro M
  have hX0 : 0 < X := by linarith
  have hU0 : 0 < U := lt_of_lt_of_le hu huU
  have hΔ0 : 0 < Δ := lt_of_lt_of_le hU0 hUΔ
  have hδ0 : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  have hM : ∀ m ∈ M, 0 < m := fun m hm =>
    lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1
  set δ := Real.log (1 + u)
  set lam := u / (Real.exp Δ - 1)
  set b : ℕ → ℂ := fun m => (a m : ℂ) / (m : ℂ)
  set F : ℝ → ℂ := fun v => ∑ m ∈ M, b m * ((ψ δ (Real.log m - v) - lam * ψ Δ (Real.log m - v)) : ℂ)
  set f : ℝ → ℝ := fun t => ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2
  -- Integrability of `‖F‖²`
  have hφ_int : ∀ m, Integrable fun v => |ψ δ (Real.log m - v) - lam * ψ Δ (Real.log m - v)| := fun m => by
    have h1 := ψ_int δ (Real.log m)
    have h2 := (ψ_int Δ (Real.log m)).const_mul |lam|
    refine (h1.add h2).mono'
      ((((ψ_meas δ).comp (measurable_const.sub measurable_id)).sub
        (measurable_const.mul ((ψ_meas Δ).comp (measurable_const.sub measurable_id)))).abs).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    change |ψ δ (Real.log m - v) - lam * ψ Δ (Real.log m - v)| ≤ ψ δ (Real.log m - v) + |lam| * ψ Δ (Real.log m - v)
    calc |ψ δ (Real.log m - v) - lam * ψ Δ (Real.log m - v)|
        ≤ |ψ δ (Real.log m - v)| + |lam * ψ Δ (Real.log m - v)| := abs_sub _ _
      _ = ψ δ (Real.log m - v) + |lam| * ψ Δ (Real.log m - v) := by
          rw [abs_of_nonneg (ψ_nonneg _ _), abs_mul, abs_of_nonneg (ψ_nonneg _ _)]
  have hFm : Measurable F := by
    refine Finset.measurable_sum M fun m _ => measurable_const.mul ?_
    have hm1 : Measurable fun v : ℝ => ((ψ δ (Real.log m - v) : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp ((ψ_meas δ).comp (measurable_const.sub measurable_id))
    have hm2 : Measurable fun v : ℝ => (lam : ℂ) * ((ψ Δ (Real.log m - v) : ℝ) : ℂ) :=
      measurable_const.mul (Complex.measurable_ofReal.comp ((ψ_meas Δ).comp (measurable_const.sub measurable_id)))
    exact hm1.sub hm2
  set B0 := ∑ m ∈ M, ‖b m‖ * (Real.exp δ + |lam| * Real.exp Δ)
  have hF2int : Integrable fun v => ‖F v‖ ^ 2 := by
    have hG : Integrable fun v => ∑ m ∈ M, ‖b m‖ * |ψ δ (Real.log m - v) - lam * ψ Δ (Real.log m - v)| :=
      integrable_finsetSum _ fun m _ => (hφ_int m).const_mul _
    refine (hG.const_mul B0).mono' (hFm.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖F v‖ ≤ ∑ m ∈ M, ‖b m‖ * |ψ δ (Real.log m - v) - lam * ψ Δ (Real.log m - v)| :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => by
        rw [norm_mul, show ((ψ δ (Real.log m - v) : ℂ) - (lam : ℂ) * (ψ Δ (Real.log m - v) : ℂ)) =
          ((ψ δ (Real.log m - v) - lam * ψ Δ (Real.log m - v) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]))
    have h2 : ∑ m ∈ M, ‖b m‖ * |ψ δ (Real.log m - v) - lam * ψ Δ (Real.log m - v)| ≤ B0 :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (by
        calc |ψ δ (Real.log m - v) - lam * ψ Δ (Real.log m - v)|
            ≤ |ψ δ (Real.log m - v)| + |lam * ψ Δ (Real.log m - v)| := abs_sub _ _
          _ = ψ δ (Real.log m - v) + |lam| * ψ Δ (Real.log m - v) := by
              rw [abs_of_nonneg (ψ_nonneg _ _), abs_mul, abs_of_nonneg (ψ_nonneg _ _)]
          _ ≤ Real.exp δ + |lam| * Real.exp Δ := by
              gcongr; exact ψ_le _ _; exact ψ_le _ _) (norm_nonneg _)
    nlinarith [norm_nonneg (F v)]
  -- Substitution `y = e^x`
  have hstep1 : ∫ y in X..(3 * X), ‖Dc M a Δ y u‖ ^ 2 =
      ∫ y in Ioi X, (Iic (3 * X)).indicator (fun y => ‖Dc M a Δ y u‖ ^ 2) y := by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  have hsub : ∫ y in X..(3 * X), ‖Dc M a Δ y u‖ ^ 2 ≤ (3 * X) ^ 3 * ∫ v : ℝ, ‖F v‖ ^ 2 := by
    rw [hstep1]
    nth_rw 1 [← Real.exp_log hX0]
    rw [← integral_comp_exp_Ioi]
    calc ∫ x in Ioi (Real.log X),
            Real.exp x • (Iic (3 * X)).indicator (fun y => ‖Dc M a Δ y u‖ ^ 2) (Real.exp x)
        ≤ ∫ x in Ioi (Real.log X), (3 * X) ^ 3 * ‖F x‖ ^ 2 := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
            (hF2int.const_mul _).integrableOn (Filter.Eventually.of_forall fun x => ?_)
          · simp only [Pi.zero_apply, smul_eq_mul]
            exact mul_nonneg (Real.exp_pos x).le (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
          · change Real.exp x * (Iic (3 * X)).indicator (fun y => ‖Dc M a Δ y u‖ ^ 2) (Real.exp x) ≤
              (3 * X) ^ 3 * ‖F x‖ ^ 2
            rw [Set.indicator_apply]
            split_ifs with hx
            · rw [Dc_eq_lincomb M hM a Δ _ u hΔ0 (Real.exp_pos x) (by linarith), Real.log_exp,
                norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos x).le]
              have hFeq : ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) *
                  ((ψ (Real.log (1 + u)) (Real.log m - x) : ℂ) -
                    ((u : ℂ) / ((Real.exp Δ : ℂ) - 1)) * (ψ Δ (Real.log m - x) : ℂ))‖ = ‖F x‖ := by
                congr 1; refine Finset.sum_congr rfl fun m _ => ?_
                simp only [b, δ, lam]; push_cast; ring
              have he := Real.exp_pos x
              have hxle : Real.exp x ≤ 3 * X := hx
              rw [show ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) *
                  ((ψ (Real.log (1 + u)) (Real.log m - x) : ℂ) -
                    ((u : ℂ) / ((Real.exp Δ : ℂ) - 1)) * (ψ Δ (Real.log m - x) : ℂ))‖ = ‖F x‖ from hFeq]
              calc Real.exp x * (Real.exp x * ‖F x‖) ^ 2
                  = Real.exp x ^ 3 * ‖F x‖ ^ 2 := by ring
                _ ≤ (3 * X) ^ 3 * ‖F x‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le hxle 3) (sq_nonneg _)
            · rw [mul_zero]; exact mul_nonneg (pow_nonneg (by linarith) 3) (sq_nonneg _)
      _ ≤ ∫ x : ℝ, (3 * X) ^ 3 * ‖F x‖ ^ 2 :=
          setIntegral_le_integral (hF2int.const_mul _) (Filter.Eventually.of_forall fun x => by positivity)
      _ = (3 * X) ^ 3 * ∫ x : ℝ, ‖F x‖ ^ 2 := integral_const_mul _ _
  -- Apply Plancherel + pointwise weight bound + even frequency integral bound
  set W : ℝ → ℝ := fun t =>
    if |t| ≤ T₀ then 4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2
    else if |t| ≤ H then 4 * U ^ 2
    else 64 * U ^ 2 * (H ^ 2 / t ^ 2)
  have hW_meas : Measurable W :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
      (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
        (measurable_const.mul (measurable_const.div (measurable_id.pow_const 2))))
  have hW_nn : ∀ t, 0 ≤ W t := fun t => by unfold W; split_ifs <;> positivity
  have hW_int : Integrable fun t => f t * W t := by
    have hW_le : ∀ t, W t ≤ (4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2 + 64 * U ^ 2) * wt2 H t := by
      intro t; simp only [W]
      have hnn1 : 0 ≤ 4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2 := by positivity
      have hnn2 : 0 ≤ 64 * U ^ 2 := by positivity
      split_ifs with h1 h2
      · rw [show wt2 H t = 1 by unfold wt2; simp [show t ^ 2 ≤ H ^ 2 by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) (h1.trans hT₀H) 2], mul_one]
        linarith
      · rw [show wt2 H t = 1 by unfold wt2; simp [show t ^ 2 ≤ H ^ 2 by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) h2 2], mul_one]
        have : 4 * U ^ 2 ≤ 64 * U ^ 2 := by linarith [sq_nonneg U]
        linarith
      · have hgt : ¬ t ^ 2 ≤ H ^ 2 := by push Not at h2 ⊢; rw [← sq_abs t]; nlinarith [abs_nonneg t]
        rw [show wt2 H t = H ^ 2 / t ^ 2 by unfold wt2; simp [hgt]]
        have hpos : 0 ≤ H ^ 2 / t ^ 2 := by positivity
        nlinarith
    refine ((wt2_int H (by linarith)).const_mul
      ((∑ m ∈ M, ‖b m‖) ^ 2 * (4 * U ^ 2 * Δ ^ 2 * T₀ ^ 2 + 64 * U ^ 2))).mono'
      ((Dfun_cont M a).measurable.mul hW_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hW_nn t))]
    have := mul_le_mul (Dfun_bound M a t) (hW_le t) (hW_nn t) (sq_nonneg _)
    linarith
  have hfψ_int : Integrable fun t : ℝ => f t * ‖ψhat δ t - (lam : ℂ) * ψhat Δ t‖ ^ 2 :=
    hW_int.mono'
      ((Dfun_cont M a).aestronglyMeasurable.mul
        (((ψhat_cont δ).sub (continuous_const.mul (ψhat_cont Δ))).norm.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (diff_wt_bound u U Δ T₀ H t hu huU hUΔ hΔ1 (by linarith) hT₀H hUH) (sq_nonneg _))
  have hfreq : ∫ v : ℝ, ‖F v‖ ^ 2 ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, f t * W t := by
    rw [herm_lincomb δ Δ lam hδ0 hΔ0 M (fun m => Real.log m) b]
    refine mul_le_mul_of_nonneg_left (integral_mono hfψ_int hW_int fun t =>
      mul_le_mul_of_nonneg_left (diff_wt_bound u U Δ T₀ H t hu huU hUΔ hΔ1 (by linarith) hT₀H hUH) (sq_nonneg _))
      (by positivity)
  have hlow := low_freq_dirpoly_bound X T₀ hX hT₀ hT₀X a ha
  have hbound := even_freq_integral_bound f (fun _ => sq_nonneg _) (Dfun_cont M a)
    ((∑ m ∈ M, ‖b m‖) ^ 2) (Dfun_bound M a) (Dfun_even M a)
    T₀ H U Δ B (by linarith) hT₀H (by linarith) hB hlow
  calc ∫ y in X..(3 * X), ‖Dc M a Δ y u‖ ^ 2
      ≤ (3 * X) ^ 3 * ∫ v : ℝ, ‖F v‖ ^ 2 := hsub
    _ ≤ (3 * X) ^ 3 * ((1 / (2 * Real.pi)) * ∫ t : ℝ, f t * W t) :=
        mul_le_mul_of_nonneg_left hfreq (by positivity)
    _ ≤ (3 * X) ^ 3 * ((1 / (2 * Real.pi)) *
          (U ^ 2 * (4 * (216 * Real.pi) * (Δ ^ 2 * T₀ ^ 2) + 8 * (∫ t in T₀..H, f t) + 256 * B))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (by positivity)) (by positivity)
    _ = _ := by ring

/- Section 4: Smoothness of `Lfun`, Saffari–Vaughan averaging, and main theorem -/

lemma Lfun_meas (M : Finset ℕ) (a : ℕ → ℝ) (Δ : ℝ) : Measurable (Lfun M a Δ) := by
  unfold Lfun Wsum
  refine (measurable_const.div (Complex.measurable_ofReal.comp (measurable_const.mul measurable_id))).mul ?_
  refine Finset.measurable_sum M fun m _ => measurable_const.mul (Measurable.ite ?_ measurable_const measurable_const)
  exact (measurableSet_le measurable_id measurable_const).inter
    (measurableSet_le measurable_const (measurable_id.mul measurable_const))

lemma Dc_meas (M : Finset ℕ) (a : ℕ → ℝ) (Δ : ℝ) : Measurable (Function.uncurry (Dc M a Δ)) := by
  have h1 : Measurable fun p : ℝ × ℝ => Vc M a p.1 p.2 :=
    Finset.measurable_sum M fun m _ => measurable_const.mul (Measurable.ite
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le measurable_const (measurable_fst.mul (measurable_const.add measurable_snd))))
      measurable_const measurable_const)
  have h2 : Measurable fun p : ℝ × ℝ => ((p.1 * p.2 : ℝ) : ℂ) * Lfun M a Δ p.1 :=
    (Complex.measurable_ofReal.comp (measurable_fst.mul measurable_snd)).mul
      ((Lfun_meas M a Δ).comp measurable_fst)
  exact h1.sub h2

lemma Do_meas (M : Finset ℕ) (a : ℕ → ℝ) (Δ : ℝ) : Measurable (Function.uncurry (Do M a Δ)) := by
  have h1 : Measurable fun p : ℝ × ℝ => Vo M a p.1 p.2 :=
    Finset.measurable_sum M fun m _ => measurable_const.mul (Measurable.ite
      ((measurableSet_lt measurable_fst measurable_const).inter
        (measurableSet_le measurable_const (measurable_fst.mul (measurable_const.add measurable_snd))))
      measurable_const measurable_const)
  have h2 : Measurable fun p : ℝ × ℝ => ((p.1 * p.2 : ℝ) : ℂ) * Lfun M a Δ p.1 :=
    (Complex.measurable_ofReal.comp (measurable_fst.mul measurable_snd)).mul
      ((Lfun_meas M a Δ).comp measurable_fst)
  exact h1.sub h2

lemma ite_norm_le_one (p : Prop) [Decidable p] : ‖(if p then (1 : ℂ) else 0)‖ ≤ 1 := by
  split_ifs <;> simp

lemma Lfun_bound_rect (M : Finset ℕ) (a : ℕ → ℝ) (Δ X : ℝ) (hΔ : 0 < Δ) (hX : 0 < X)
    (x : ℝ) (hx : X ≤ x) : ‖Lfun M a Δ x‖ ≤ (∑ m ∈ M, |a m|) / ((Real.exp Δ - 1) * X) := by
  have huΔ : 0 < Real.exp Δ - 1 := by linarith [Real.add_one_le_exp Δ]
  have hx0 : 0 < x := lt_of_lt_of_le hX hx
  have hden0 : 0 < (Real.exp Δ - 1) * x := mul_pos huΔ hx0
  unfold Lfun
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hden0.le]
  have hw : ‖Wsum M a Δ x‖ ≤ ∑ m ∈ M, |a m| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (ite_norm_le_one _))
  calc 1 / ((Real.exp Δ - 1) * x) * ‖Wsum M a Δ x‖
      ≤ 1 / ((Real.exp Δ - 1) * X) * ∑ m ∈ M, |a m| :=
        mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
          hw (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma Dc_bound_rect (M : Finset ℕ) (a : ℕ → ℝ) (Δ X : ℝ) (hΔ : 0 < Δ) (hX : 0 < X)
    (x u : ℝ) (hx1 : X ≤ x) (hx2 : x ≤ 3 * X) (hu1 : 0 ≤ u) (hu2 : u ≤ 1) :
    ‖Dc M a Δ x u‖ ≤ (∑ m ∈ M, |a m|) * (1 + 3 / (Real.exp Δ - 1)) := by
  have huΔ : 0 < Real.exp Δ - 1 := by linarith [Real.add_one_le_exp Δ]
  have hxu0 : 0 ≤ x * u := mul_nonneg (by linarith) hu1
  have hV : ‖Vc M a x u‖ ≤ ∑ m ∈ M, |a m| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (ite_norm_le_one _))
  have hL := Lfun_bound_rect M a Δ X hΔ hX x hx1
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hxu0]
  have hxu : x * u ≤ 3 * X := by nlinarith
  calc ‖Vc M a x u‖ + x * u * ‖Lfun M a Δ x‖
      ≤ (∑ m ∈ M, |a m|) + (3 * X) * ((∑ m ∈ M, |a m|) / ((Real.exp Δ - 1) * X)) :=
        add_le_add hV (mul_le_mul hxu hL (norm_nonneg _) (by positivity))
    _ = (∑ m ∈ M, |a m|) * (1 + 3 / (Real.exp Δ - 1)) := by field_simp

lemma Do_bound_rect (M : Finset ℕ) (a : ℕ → ℝ) (Δ X : ℝ) (hΔ : 0 < Δ) (hX : 0 < X)
    (x u : ℝ) (hx1 : X ≤ x) (hx2 : x ≤ 3 * X) (hu1 : 0 ≤ u) (hu2 : u ≤ 1) :
    ‖Do M a Δ x u‖ ≤ (∑ m ∈ M, |a m|) * (1 + 3 / (Real.exp Δ - 1)) := by
  have huΔ : 0 < Real.exp Δ - 1 := by linarith [Real.add_one_le_exp Δ]
  have hxu0 : 0 ≤ x * u := mul_nonneg (by linarith) hu1
  have hV : ‖Vo M a x u‖ ≤ ∑ m ∈ M, |a m| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (ite_norm_le_one _))
  have hL := Lfun_bound_rect M a Δ X hΔ hX x hx1
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hxu0]
  have hxu : x * u ≤ 3 * X := by nlinarith
  calc ‖Vo M a x u‖ + x * u * ‖Lfun M a Δ x‖
      ≤ (∑ m ∈ M, |a m|) + (3 * X) * ((∑ m ∈ M, |a m|) / ((Real.exp Δ - 1) * X)) :=
        add_le_add hV (mul_le_mul hxu hL (norm_nonneg _) (by positivity))
    _ = (∑ m ∈ M, |a m|) * (1 + 3 / (Real.exp Δ - 1)) := by field_simp

/-- Lipschitz smoothness of the reference average `Lfun`:
`‖Lfun(x + h) - Lfun(x)‖ ≤ 7 * h / (Δ * X)`. -/
lemma Lfun_lipschitz (M : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1)
    (X Δ h x : ℝ) (hX : 0 < X) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (hΔX : 1 ≤ Δ * X)
    (hh1 : 1 ≤ h) (hx1 : X ≤ x) (_hx2 : x ≤ 2 * X)
    (_hwin1 : ∀ m : ℕ, x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp Δ → m ∈ M)
    (_hwin2 : ∀ m : ℕ, x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * Real.exp Δ → m ∈ M) :
    ‖Lfun M a Δ (x + h) - Lfun M a Δ x‖ ≤ 8 * h / (Δ * X) := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hxh0 : 0 < x + h := by linarith
  set uΔ := Real.exp Δ - 1
  have huΔ_lb : Δ ≤ uΔ := by linarith [Real.add_one_le_exp Δ]
  have huΔ_pos : 0 < uΔ := lt_of_lt_of_le hΔ0 huΔ_lb
  have heΔ_le : Real.exp Δ ≤ 3 := by
    have : Real.exp Δ ≤ Real.exp 1 := Real.exp_le_exp.2 hΔ1
    linarith [Real.exp_one_lt_d9]
  -- Split `Lfun (x + h) - Lfun x`
  have hsplit : Lfun M a Δ (x + h) - Lfun M a Δ x =
      (Wsum M a Δ (x + h) - Wsum M a Δ x) / ((uΔ * (x + h) : ℝ) : ℂ) -
        ((h / (uΔ * x * (x + h)) : ℝ) : ℂ) * Wsum M a Δ x := by
    unfold Lfun
    have huΔc : (uΔ : ℂ) ≠ 0 := by exact_mod_cast huΔ_pos.ne'
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hxhc : (x : ℂ) + (h : ℂ) ≠ 0 := by exact_mod_cast hxh0.ne'
    have h1 : (1 / ((uΔ * (x + h) : ℝ) : ℂ)) * Wsum M a Δ (x + h) -
        (1 / ((uΔ * x : ℝ) : ℂ)) * Wsum M a Δ x =
        (Wsum M a Δ (x + h) - Wsum M a Δ x) / ((uΔ * (x + h) : ℝ) : ℂ) -
        ((h / (uΔ * x * (x + h)) : ℝ) : ℂ) * Wsum M a Δ x := by
      have hcoef : (1 / ((uΔ * (x + h) : ℝ) : ℂ)) - (1 / ((uΔ * x : ℝ) : ℂ)) =
          -((h / (uΔ * x * (x + h)) : ℝ) : ℂ) := by
        push_cast; field_simp [huΔc, hxc, hxhc]; ring
      linear_combination Wsum M a Δ x * hcoef
    exact h1
  -- Bound `‖Wsum (x + h) - Wsum x‖ ≤ 5 * h`
  have hWdiff : ‖Wsum M a Δ (x + h) - Wsum M a Δ x‖ ≤ 6 * h := by
    have hpt : ∀ m ∈ M,
        ‖(a m : ℂ) * ((if x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * Real.exp Δ then (1 : ℂ) else 0) -
          (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp Δ then (1 : ℂ) else 0))‖ ≤
          (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h then (1 : ℝ) else 0) +
          (if x * Real.exp Δ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * Real.exp Δ then (1 : ℝ) else 0) := by
      intro m _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ham : |a m| ≤ 1 := ha m
      by_cases p1 : x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * Real.exp Δ <;>
        by_cases p2 : x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp Δ
      · simp only [if_pos p1, if_pos p2, sub_self, norm_zero, mul_zero]; positivity
      · have hhi : x * Real.exp Δ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * Real.exp Δ := by
          refine ⟨?_, p1.2⟩; by_contra hlt; push Not at hlt; exact p2 ⟨by linarith [p1.1], hlt.le⟩
        simp only [if_pos p1, if_neg p2, sub_zero, norm_one, mul_one, if_pos hhi]
        have : 0 ≤ if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · have hlo : x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h := by
          refine ⟨p2.1, ?_⟩; by_contra hlt; push Not at hlt
          exact p1 ⟨hlt.le, p2.2.trans (by nlinarith [Real.exp_pos Δ])⟩
        simp only [if_neg p1, if_pos p2, zero_sub, norm_neg, norm_one, mul_one, if_pos hlo]
        have : 0 ≤ if x * Real.exp Δ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * Real.exp Δ then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        linarith
      · simp only [if_neg p1, if_neg p2, sub_self, norm_zero, mul_zero]; positivity
    have hcard_le : ∀ (A B : ℝ), 0 ≤ A → A ≤ B →
        ∑ m ∈ M, (if A ≤ (m : ℝ) ∧ (m : ℝ) ≤ B then (1 : ℝ) else 0) ≤ B - A + 1 := by
      intro A B hA hAB
      rw [Finset.sum_boole]
      have hsub : M.filter (fun m : ℕ => A ≤ (m : ℝ) ∧ (m : ℝ) ≤ B) ⊆ Finset.Icc ⌈A⌉₊ ⌊B⌋₊ := by
        intro m hm
        rcases (Finset.mem_filter.1 hm).2 with ⟨h1, h2⟩
        exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h1, (Nat.le_floor_iff (by linarith)).2 h2⟩
      exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (nat_card_Icc_real_le A B hA hAB)
    calc ‖Wsum M a Δ (x + h) - Wsum M a Δ x‖
        = ‖∑ m ∈ M, (a m : ℂ) * ((if x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * Real.exp Δ then (1 : ℂ) else 0) -
            (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp Δ then (1 : ℂ) else 0))‖ := by
          unfold Wsum; rw [← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ∑ m ∈ M, ‖(a m : ℂ) * ((if x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * Real.exp Δ then (1 : ℂ) else 0) -
            (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp Δ then (1 : ℂ) else 0))‖ := norm_sum_le _ _
      _ ≤ (∑ m ∈ M, if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h then (1 : ℝ) else 0) +
          (∑ m ∈ M, if x * Real.exp Δ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * Real.exp Δ then (1 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpt
      _ ≤ ((x + h) - x + 1) + ((x + h) * Real.exp Δ - x * Real.exp Δ + 1) :=
          add_le_add (hcard_le x (x + h) hx0.le (by linarith))
            (hcard_le (x * Real.exp Δ) ((x + h) * Real.exp Δ) (by positivity) (by nlinarith [Real.exp_pos Δ]))
      _ = h + h * Real.exp Δ + 2 := by ring
      _ ≤ 6 * h := by nlinarith
  -- Bound `‖Wsum x‖ ≤ 2 * uΔ * x`
  have hWx : ‖Wsum M a Δ x‖ ≤ 2 * uΔ * x := by
    have hcard : ∑ m ∈ M, (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp Δ then (1 : ℝ) else 0) ≤
        uΔ * x + 1 := by
      rw [Finset.sum_boole]
      have hsub : M.filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp Δ) ⊆
          Finset.Icc ⌈x⌉₊ ⌊x * Real.exp Δ⌋₊ := by
        intro m hm
        rcases (Finset.mem_filter.1 hm).2 with ⟨h1, h2⟩
        exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h1, (Nat.le_floor_iff (by positivity)).2 h2⟩
      have := (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
        (nat_card_Icc_real_le x (x * Real.exp Δ) hx0.le (by nlinarith [Real.add_one_le_exp Δ]))
      have : x * Real.exp Δ - x = uΔ * x := by simp only [uΔ]; ring
      linarith
    have h1 : ‖Wsum M a Δ x‖ ≤ uΔ * x + 1 := by
      calc ‖Wsum M a Δ x‖ ≤ ∑ m ∈ M, ‖(a m : ℂ) * (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp Δ then 1 else 0)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ M, if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp Δ then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            split_ifs
            · simp [ha m]
            · simp
        _ ≤ uΔ * x + 1 := hcard
    have : 1 ≤ uΔ * x := hΔX.trans (mul_le_mul huΔ_lb hx1 hX.le huΔ_pos.le)
    linarith
  -- Combine
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have t1 : ‖Wsum M a Δ (x + h) - Wsum M a Δ x‖ / (uΔ * (x + h)) ≤ 6 * h / (Δ * X) :=
    div_le_div₀ (by positivity) hWdiff (by positivity) (by nlinarith)
  have t2 : h / (uΔ * x * (x + h)) * ‖Wsum M a Δ x‖ ≤ 2 * h / (Δ * X) := by
    calc h / (uΔ * x * (x + h)) * ‖Wsum M a Δ x‖
        ≤ h / (uΔ * x * (x + h)) * (2 * uΔ * x) := mul_le_mul_of_nonneg_left hWx (by positivity)
      _ = 2 * h / (x + h) := by field_simp [huΔ_pos.ne', hx0.ne', hxh0.ne']
      _ ≤ 2 * h / (Δ * X) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          nlinarith
  rw [show 8 * h / (Δ * X) = 6 * h / (Δ * X) + 2 * h / (Δ * X) by ring]
  exact add_le_add t1 t2

lemma sq_sub_three_le (a b c : ℂ) : ‖a - b - c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_sub_le _ _).trans (by linarith [norm_sub_le a b])
  nlinarith [norm_nonneg (a - b - c), norm_nonneg a, norm_nonneg b, norm_nonneg c,
    sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

lemma ii_Dc_le (D : ℝ → ℝ → ℂ) (hDm : Measurable (Function.uncurry D)) (X N : ℝ)
    (hDb : ∀ x u, X ≤ x → x ≤ 3 * X → 0 ≤ u → u ≤ 1 → ‖D x u‖ ≤ N)
    (g : ℝ → ℝ × ℝ) (hg : Measurable g) (a b : ℝ) (hab : a ≤ b)
    (hgr : ∀ w ∈ Set.Ioc a b, X ≤ (g w).1 ∧ (g w).1 ≤ 3 * X ∧ 0 ≤ (g w).2 ∧ (g w).2 ≤ 1) :
    IntervalIntegrable (fun w => ‖D (g w).1 (g w).2‖ ^ 2) volume a b := by
  have hm : Measurable fun w => ‖D (g w).1 (g w).2‖ ^ 2 := by
    have : (fun w => ‖D (g w).1 (g w).2‖ ^ 2) = (fun p : ℝ × ℝ => ‖Function.uncurry D p‖ ^ 2) ∘ g := by
      funext w; rfl
    rw [this]; exact (hDm.norm.pow_const 2).comp hg
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  refine Integrable.of_bound hm.aestronglyMeasurable (N ^ 2) ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun w hw => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases hgr w hw with ⟨h1, h2, h3, h4⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hDb _ _ h1 h2 h3 h4) 2)

lemma I_ii_rect (D : ℝ → ℝ → ℂ) (hDm : Measurable (Function.uncurry D)) (X N : ℝ)
    (hDb : ∀ x u, X ≤ x → x ≤ 3 * X → 0 ≤ u → u ≤ 1 → ‖D x u‖ ≤ N)
    (U Y₁ Y₂ : ℝ) (hU0 : 0 ≤ U) (hU1 : U ≤ 1) (hY1 : X ≤ Y₁) (hY : Y₁ ≤ Y₂) (hY2 : Y₂ ≤ 3 * X) :
    IntervalIntegrable (fun x => ∫ u in (0 : ℝ)..U, ‖D x u‖ ^ 2) volume Y₁ Y₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
  have : IsFiniteMeasure (volume.restrict (Ioc Y₁ Y₂)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) U)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hG : Integrable (Function.uncurry fun x u => ‖D x u‖ ^ 2)
      ((volume.restrict (Ioc Y₁ Y₂)).prod (volume.restrict (Ioc (0 : ℝ) U))) := by
    refine Integrable.of_bound (hDm.norm.pow_const 2).aestronglyMeasurable (N ^ 2) ?_
    have hmem : ∀ᵐ p ∂((volume.restrict (Ioc Y₁ Y₂)).prod (volume.restrict (Ioc (0 : ℝ) U))),
        p ∈ Ioc Y₁ Y₂ ×ˢ Ioc (0 : ℝ) U := by
      rw [Measure.prod_restrict]
      exact (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2
        (Filter.Eventually.of_forall fun _ h => h)
    exact hmem.mono fun p ⟨hx, hu⟩ => by
      simp only [Function.uncurry]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hDb p.1 p.2 (hY1.trans hx.1.le) (hx.2.trans hY2) hu.1.le (hu.2.trans hU1)) 2
  refine hG.integral_prod_left.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.uncurry]; rw [intervalIntegral.integral_of_le hU0]

/-- Pointwise Saffari–Vaughan bound comparing `(1/h) ∑_{m ∈ [x, x+h]} a_m` to `Lfun M a Δ x`. -/
lemma sv_diff_point (M : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1)
    (X Δ h x : ℝ) (hX : 0 < X) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (hΔX : 1 ≤ Δ * X)
    (hh1 : 1 ≤ h) (hhX : h ≤ X / 3) (hx1 : X ≤ x) (hx2 : x ≤ 2 * X)
    (hwin : Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ ⊆ M)
    (hwinL1 : ∀ m : ℕ, x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp Δ → m ∈ M)
    (hwinL2 : ∀ m : ℕ, x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * Real.exp Δ → m ∈ M) :
    ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ) - Lfun M a Δ x‖ ^ 2 ≤
      (1 / h ^ 3) * (3 * X * (∫ u in (0 : ℝ)..(3 * h / X), ‖Dc M a Δ x u‖ ^ 2) +
        (9 / 2) * X * (∫ u in (0 : ℝ)..(3 * h / X), ‖Do M a Δ (x + h) u‖ ^ 2)) +
      12 * (8 * h / (Δ * X)) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hxh0 : 0 < x + h := by linarith
  set U := 3 * h / X with hUdef
  have hU0 : 0 < U := by positivity
  have hU1 : U ≤ 1 := by rw [hUdef, div_le_one hX]; linarith
  set N := (∑ m ∈ M, |a m|) * (1 + 3 / (Real.exp Δ - 1))
  set S : ℂ := ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ)
  have hSM : S = ∑ m ∈ M, (a m : ℂ) * (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h then 1 else 0) := by
    have hfil : Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ = M.filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hm; exact ⟨hwin (Finset.mem_Icc.2 hm), Nat.ceil_le.1 hm.1, (Nat.le_floor_iff (by linarith)).1 hm.2⟩
      · rintro ⟨_, h1, h2⟩; exact ⟨Nat.ceil_le.2 h1, (Nat.le_floor_iff (by linarith)).2 h2⟩
    have hfil : Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ = M.filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hm; exact ⟨hwin (Finset.mem_Icc.2 hm), Nat.ceil_le.1 hm.1, (Nat.le_floor_iff (by linarith)).1 hm.2⟩
      · rintro ⟨_, h1, h2⟩; exact ⟨Nat.ceil_le.2 h1, (Nat.le_floor_iff (by linarith)).2 h2⟩
    show ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ) = _
    rw [hfil, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
  have hS : ∀ w : ℝ, h ≤ w → S = Vc M a x (w / x) - Vo M a (x + h) ((w - h) / (x + h)) := by
    intro w hw
    rw [hSM, Vc, Vo, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e1 : x * (1 + w / x) = x + w := by field_simp
    have e2 : (x + h) * (1 + (w - h) / (x + h)) = x + w := by field_simp; ring
    rw [e1, e2, ← mul_sub]; congr 1
    rcases le_or_gt (m : ℝ) (x + h) with h2 | h2
    · have h3 : (m : ℝ) ≤ x + w := by linarith
      have h4 : ¬ (x + h < (m : ℝ)) := not_lt.2 h2
      by_cases h1 : x ≤ (m : ℝ)
      · simp [h1, h2, h3, h4]
      · simp [h1, h4]
    · have h1 : x ≤ (m : ℝ) := by linarith
      have h2' : ¬ (m : ℝ) ≤ x + h := not_le.2 h2
      by_cases h3 : (m : ℝ) ≤ x + w
      · simp [h1, h2', h2, h3]
      · simp [h2', h3]
  have hLip : ‖Lfun M a Δ (x + h) - Lfun M a Δ x‖ ≤ 8 * h / (Δ * X) :=
    Lfun_lipschitz M a ha X Δ h x hX hΔ0 hΔ1 hΔX hh1 hx1 hx2 hwinL1 hwinL2
  have hbd : ∀ w : ℝ, h ≤ w → w ≤ 3 * h →
      ‖(1 / (h : ℂ)) * S - Lfun M a Δ x‖ ^ 2 ≤
        (3 / h ^ 2) * ‖Dc M a Δ x (w / x)‖ ^ 2 +
        (3 / h ^ 2) * ‖Do M a Δ (x + h) ((w - h) / (x + h))‖ ^ 2 +
        12 * (8 * h / (Δ * X)) ^ 2 := by
    intro w hw1 hw2
    have hid : (1 / (h : ℂ)) * S - Lfun M a Δ x =
        (1 / (h : ℂ)) * Dc M a Δ x (w / x) -
        (1 / (h : ℂ)) * Do M a Δ (x + h) ((w - h) / (x + h)) -
        (((w - h) / h : ℝ) : ℂ) * (Lfun M a Δ (x + h) - Lfun M a Δ x) := by
      rw [hS w hw1]; unfold Dc Do
      have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
      have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
      have hxh' : ((x + h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxh0.ne'
      have h1 : (1 / (h : ℂ)) * ((x * (w / x) : ℝ) : ℂ) = (1 : ℂ) + (((w - h) / h : ℝ) : ℂ) := by
        push_cast; field_simp; ring
      have h2 : (1 / (h : ℂ)) * (((x + h) * ((w - h) / (x + h)) : ℝ) : ℂ) = (((w - h) / h : ℝ) : ℂ) := by
        push_cast; field_simp [show (h : ℂ) ≠ 0 from hh', show (x : ℂ) + (h : ℂ) ≠ 0 by exact_mod_cast hxh0.ne']
      linear_combination (Lfun M a Δ x) * h1 - (Lfun M a Δ (x + h)) * h2
    rw [hid]
    have h3 := sq_sub_three_le
      ((1 / (h : ℂ)) * Dc M a Δ x (w / x))
      ((1 / (h : ℂ)) * Do M a Δ (x + h) ((w - h) / (x + h)))
      ((((w - h) / h : ℝ) : ℂ) * (Lfun M a Δ (x + h) - Lfun M a Δ x))
    have hwh : |(w - h) / h| ≤ 2 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) hh0.le), div_le_iff₀ hh0]; linarith
    calc ‖_‖ ^ 2
        ≤ 3 * ‖(1 / (h : ℂ)) * Dc M a Δ x (w / x)‖ ^ 2 +
          3 * ‖(1 / (h : ℂ)) * Do M a Δ (x + h) ((w - h) / (x + h))‖ ^ 2 +
          3 * ‖(((w - h) / h : ℝ) : ℂ) * (Lfun M a Δ (x + h) - Lfun M a Δ x)‖ ^ 2 := h3
      _ = (3 / h ^ 2) * ‖Dc M a Δ x (w / x)‖ ^ 2 +
          (3 / h ^ 2) * ‖Do M a Δ (x + h) ((w - h) / (x + h))‖ ^ 2 +
          3 * |(w - h) / h| ^ 2 * ‖Lfun M a Δ (x + h) - Lfun M a Δ x‖ ^ 2 := by
          simp only [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_real]
          rw [Real.norm_of_nonneg hh0.le, Real.norm_eq_abs, abs_div, abs_of_nonneg hh0.le]; ring
      _ ≤ (3 / h ^ 2) * ‖Dc M a Δ x (w / x)‖ ^ 2 +
          (3 / h ^ 2) * ‖Do M a Δ (x + h) ((w - h) / (x + h))‖ ^ 2 +
          3 * 2 ^ 2 * (8 * h / (Δ * X)) ^ 2 := by
          gcongr
      _ = _ := by ring
  have hint1 : IntervalIntegrable (fun w => ‖Dc M a Δ x (w / x)‖ ^ 2) volume h (3 * h) :=
    ii_Dc_le (Dc M a Δ) (Dc_meas M a Δ) X N (Dc_bound_rect M a Δ X hΔ0 hX)
      (fun w => (x, w / x)) (measurable_const.prodMk (measurable_id.div_const x)) h (3 * h) (by linarith)
      (fun w hw => ⟨hx1, by linarith, div_nonneg (by linarith [hw.1]) hx0.le,
        by rw [div_le_one hx0]; linarith [hw.2]⟩)
  have hint2 : IntervalIntegrable (fun w => ‖Do M a Δ (x + h) ((w - h) / (x + h))‖ ^ 2) volume h (3 * h) :=
    ii_Dc_le (Do M a Δ) (Do_meas M a Δ) X N (Do_bound_rect M a Δ X hΔ0 hX)
      (fun w => (x + h, (w - h) / (x + h)))
      (measurable_const.prodMk ((measurable_id.sub_const h).div_const (x + h))) h (3 * h) (by linarith)
      (fun w hw => ⟨by linarith, by linarith, div_nonneg (by linarith [hw.1]) hxh0.le,
        by rw [div_le_one hxh0]; linarith [hw.2]⟩)
  have hconst : ‖(1 / (h : ℂ)) * S - Lfun M a Δ x‖ ^ 2 =
      (1 / (2 * h)) * ∫ w in h..(3 * h), ‖(1 / (h : ℂ)) * S - Lfun M a Δ x‖ ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
  have hmono : ∫ w in h..(3 * h), ‖(1 / (h : ℂ)) * S - Lfun M a Δ x‖ ^ 2 ≤
      (3 / h ^ 2) * (∫ w in h..(3 * h), ‖Dc M a Δ x (w / x)‖ ^ 2) +
      (3 / h ^ 2) * (∫ w in h..(3 * h), ‖Do M a Δ (x + h) ((w - h) / (x + h))‖ ^ 2) +
      (2 * h) * (12 * (8 * h / (Δ * X)) ^ 2) := by
    have hm := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (((hint1.const_mul (3 / h ^ 2)).add (hint2.const_mul (3 / h ^ 2))).add intervalIntegrable_const)
      fun w hw => hbd w hw.1 hw.2
    rw [intervalIntegral.integral_add ((hint1.const_mul _).add (hint2.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    have hc_r : ∫ _w in h..(3 * h), (12 * (8 * h / (Δ * X)) ^ 2) = (2 * h) * (12 * (8 * h / (Δ * X)) ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hc_r] at hm
    exact hm
  have hU1_bd : ∫ w in h..(3 * h), ‖Dc M a Δ x (w / x)‖ ^ 2 ≤
      2 * X * ∫ u in (0 : ℝ)..U, ‖Dc M a Δ x u‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_div (fun u => ‖Dc M a Δ x u‖ ^ 2) hx0.ne', smul_eq_mul]
    have hi : IntervalIntegrable (fun u => ‖Dc M a Δ x u‖ ^ 2) volume 0 U :=
      ii_Dc_le (Dc M a Δ) (Dc_meas M a Δ) X N (Dc_bound_rect M a Δ X hΔ0 hX)
        (fun u => (x, u)) (measurable_const.prodMk measurable_id) 0 U hU0.le
        (fun u hu => ⟨hx1, by linarith, hu.1.le, hu.2.trans hU1⟩)
    have hle : ∫ u in (h / x)..(3 * h / x), ‖Dc M a Δ x u‖ ^ 2 ≤ ∫ u in (0 : ℝ)..U, ‖Dc M a Δ x u‖ ^ 2 :=
      intervalIntegral.integral_mono_interval (by positivity)
        (div_le_div_of_nonneg_right (by linarith) hx0.le)
        (by rw [hUdef, div_le_div_iff₀ hx0 hX]; nlinarith)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..U, ‖Dc M a Δ x u‖ ^ 2 :=
      intervalIntegral.integral_nonneg hU0.le fun _ _ => sq_nonneg _
    exact (mul_le_mul_of_nonneg_left hle hx0.le).trans (mul_le_mul_of_nonneg_right hx2 hnn)
  have hU2_bd : ∫ w in h..(3 * h), ‖Do M a Δ (x + h) ((w - h) / (x + h))‖ ^ 2 ≤
      3 * X * ∫ u in (0 : ℝ)..U, ‖Do M a Δ (x + h) u‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun v => ‖Do M a Δ (x + h) (v / (x + h))‖ ^ 2) h,
      intervalIntegral.integral_comp_div (fun u => ‖Do M a Δ (x + h) u‖ ^ 2) hxh0.ne', smul_eq_mul]
    have hi : IntervalIntegrable (fun u => ‖Do M a Δ (x + h) u‖ ^ 2) volume 0 U :=
      ii_Dc_le (Do M a Δ) (Do_meas M a Δ) X N (Do_bound_rect M a Δ X hΔ0 hX)
        (fun u => (x + h, u)) (measurable_const.prodMk measurable_id) 0 U hU0.le
        (fun u hu => ⟨by linarith, by linarith, hu.1.le, hu.2.trans hU1⟩)
    have hle : ∫ u in ((h - h) / (x + h))..((3 * h - h) / (x + h)), ‖Do M a Δ (x + h) u‖ ^ 2 ≤
        ∫ u in (0 : ℝ)..U, ‖Do M a Δ (x + h) u‖ ^ 2 := by
      rw [sub_self, zero_div]
      refine intervalIntegral.integral_mono_interval le_rfl (div_nonneg (by linarith) hxh0.le)
        (by rw [hUdef, div_le_div_iff₀ hxh0 hX]; nlinarith)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..U, ‖Do M a Δ (x + h) u‖ ^ 2 :=
      intervalIntegral.integral_nonneg hU0.le fun _ _ => sq_nonneg _
    exact (mul_le_mul_of_nonneg_left hle hxh0.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) hnn)
  rw [hconst]
  have h2h : 0 < 1 / (2 * h) := by positivity
  calc (1 / (2 * h)) * ∫ w in h..(3 * h), ‖(1 / (h : ℂ)) * S - Lfun M a Δ x‖ ^ 2
      ≤ (1 / (2 * h)) * ((3 / h ^ 2) * (2 * X * ∫ u in (0 : ℝ)..U, ‖Dc M a Δ x u‖ ^ 2) +
          (3 / h ^ 2) * (3 * X * ∫ u in (0 : ℝ)..U, ‖Do M a Δ (x + h) u‖ ^ 2) +
          (2 * h) * (12 * (8 * h / (Δ * X)) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hmono.trans ?_) h2h.le
        have := mul_le_mul_of_nonneg_left hU1_bd (by positivity : (0 : ℝ) ≤ 3 / h ^ 2)
        have := mul_le_mul_of_nonneg_left hU2_bd (by positivity : (0 : ℝ) ≤ 3 / h ^ 2)
        linarith
    _ = _ := by field_simp; ring

/-- Fubini bound for `Dc` or `Do` on `[Y₁, Y₂] × [0, U]`. -/
lemma rect_diff_bound (M : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1)
    (D : ℝ → ℝ → ℂ) (hDm : Measurable (Function.uncurry D))
    (X T₀ H U Δ B Y₁ Y₂ : ℝ)
    (hX : 4 ≤ X) (hT₀ : 1 ≤ T₀) (hT₀X : 4 * T₀ ≤ X) (hT₀H : T₀ ≤ H)
    (hU0 : 0 < U) (hUΔ : U ≤ Δ) (hΔ1 : Δ ≤ 1) (hUH : 1 ≤ U * H)
    (hY1 : X ≤ Y₁) (hY : Y₁ ≤ Y₂) (hY2 : Y₂ ≤ 3 * X)
    (hDb : ∀ x u, X ≤ x → x ≤ 3 * X → 0 ≤ u → u ≤ 1 →
      ‖D x u‖ ≤ (∑ m ∈ M, |a m|) * (1 + 3 / (Real.exp Δ - 1)))
    (hDae : ∀ u, 0 < u → (fun x => ‖D x u‖ ^ 2) =ᵐ[volume] fun x => ‖Dc M a Δ x u‖ ^ 2)
    (hMdef : M = Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊)
    (hB : ∀ T : ℝ, H ≤ T → H / T * ∫ t in T..(2 * T),
      ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤ B) :
    ∫ x in Y₁..Y₂, ∫ u in (0 : ℝ)..U, ‖D x u‖ ^ 2 ≤
      U * ((3 * X) ^ 3 * (1 / (2 * Real.pi)) * U ^ 2 *
        (4 * (216 * Real.pi) * (Δ ^ 2 * T₀ ^ 2) +
          8 * (∫ t in T₀..H,
            ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2) +
          256 * B)) := by
  have hX0 : 0 < X := by linarith
  have hU1 : U ≤ 1 := hUΔ.trans hΔ1
  set N := (∑ m ∈ M, |a m|) * (1 + 3 / (Real.exp Δ - 1))
  set μ := volume.restrict (Ioc Y₁ Y₂)
  set ν := volume.restrict (Ioc (0 : ℝ) U)
  have hG : Integrable (Function.uncurry fun x u => ‖D x u‖ ^ 2) (μ.prod ν) := by
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    refine Integrable.of_bound (hDm.norm.pow_const 2).aestronglyMeasurable (N ^ 2) ?_
    have hmem : ∀ᵐ p ∂(μ.prod ν), p ∈ Ioc Y₁ Y₂ ×ˢ Ioc (0 : ℝ) U := by
      rw [Measure.prod_restrict]
      exact (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2
        (Filter.Eventually.of_forall fun _ h => h)
    exact hmem.mono fun p ⟨hx, hu⟩ => by
      simp only [Function.uncurry]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hDb p.1 p.2 (hY1.trans hx.1.le) (hx.2.trans hY2) hu.1.le (hu.2.trans hU1)) 2
  rw [intervalIntegral.integral_of_le hY]
  have hin : ∀ x, ∫ u in (0 : ℝ)..U, ‖D x u‖ ^ 2 = ∫ u, ‖D x u‖ ^ 2 ∂ν := fun _ =>
    intervalIntegral.integral_of_le hU0.le
  simp_rw [hin]
  rw [integral_integral_swap hG]
  set K := (3 * X) ^ 3 * (1 / (2 * Real.pi)) * U ^ 2 *
    (4 * (216 * Real.pi) * (Δ ^ 2 * T₀ ^ 2) +
      8 * (∫ t in T₀..H,
        ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2) +
      256 * B)
  have hinner : ∀ u ∈ Ioc (0 : ℝ) U, ∫ x, ‖D x u‖ ^ 2 ∂μ ≤ K := by
    intro u hu
    rw [integral_congr_ae (ae_restrict_of_ae (hDae u hu.1)), ← intervalIntegral.integral_of_le hY]
    have hDc_ii : IntervalIntegrable (fun x => ‖Dc M a Δ x u‖ ^ 2) volume X (3 * X) :=
      ii_Dc_le (Dc M a Δ) (Dc_meas M a Δ) X N
        (Dc_bound_rect M a Δ X (lt_of_lt_of_le hU0 hUΔ) hX0)
        (fun x => (x, u)) (measurable_id.prodMk measurable_const) X (3 * X) (by linarith)
        (fun x hx => ⟨hx.1.le, hx.2, hu.1.le, hu.2.trans hU1⟩)
    refine (intervalIntegral.integral_mono_interval hY1 hY hY2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hDc_ii).trans ?_
    subst hMdef
    exact window_diff_ms X T₀ H U Δ B u a ha hX hT₀ hT₀X hT₀H hu.1 hu.2 hUΔ hΔ1 hUH hB
  calc ∫ u, ∫ x, ‖D x u‖ ^ 2 ∂μ ∂ν
      ≤ ∫ _u, K ∂ν := setIntegral_mono_on hG.integral_prod_right (integrable_const K) measurableSet_Ioc hinner
    _ = U * K := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hU0.le, sub_zero, smul_eq_mul]

/-- Integrated single-`h` bound comparing `(1/h) ∑_{m ∈ [x, x+h]} a_m` to `Lfun M a Δ x`. -/
lemma single_h_bound (M : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1)
    (X T₀ H Δ h B : ℝ)
    (hX : 4 ≤ X) (hT₀ : 1 ≤ T₀) (hT₀X : 4 * T₀ ≤ X) (hT₀H : T₀ ≤ H)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 9) (hΔX : 1 ≤ Δ * X)
    (hh1 : 1 ≤ h) (hhX : h ≤ X / 3) (hUΔ : 3 * h / X ≤ Δ) (hUH : 1 ≤ (3 * h / X) * H)
    (hMdef : M = Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊)
    (hB : ∀ T : ℝ, H ≤ T → H / T * ∫ t in T..(2 * T),
      ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤ B) :
    (1 / X) * ∫ x in X..(2 * X),
      ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ) - Lfun M a Δ x‖ ^ 2 ≤
      3000000 * ((Δ ^ 2 * T₀ ^ 2) + (h / (Δ * X)) ^ 2 +
        (∫ t in T₀..H,
          ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2) + B) := by
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  set U := 3 * h / X with hUdef
  have hU0 : 0 < U := by positivity
  have hU1 : U ≤ 1 := hUΔ.trans (by linarith)
  set N := (∑ m ∈ M, |a m|) * (1 + 3 / (Real.exp Δ - 1))
  have heΔ_le : Real.exp Δ ≤ 1 + 2 * Δ := by linarith [exp_sub_one_le_two_mul Δ hΔ0.le (by linarith)]
  have hwin : ∀ x, X ≤ x → x ≤ 2 * X → Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ ⊆ M := by
    intro x hx1 hx2 m hm; rw [hMdef]; rw [Finset.mem_Icc] at hm ⊢
    exact ⟨(Nat.ceil_mono hx1).trans hm.1, hm.2.trans (Nat.floor_mono (by linarith))⟩
  have hwinL1 : ∀ x, X ≤ x → x ≤ 2 * X → ∀ m : ℕ, x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp Δ → m ∈ M := by
    intro x hx1 hx2 m ⟨h1, h2⟩; rw [hMdef, Finset.mem_Icc]
    exact ⟨Nat.ceil_le.2 (hx1.trans h1), (Nat.le_floor_iff (by linarith)).2 (by nlinarith)⟩
  have hwinL2 : ∀ x, X ≤ x → x ≤ 2 * X → ∀ m : ℕ, x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * Real.exp Δ → m ∈ M := by
    intro x hx1 hx2 m ⟨h1, h2⟩; rw [hMdef, Finset.mem_Icc]
    have hxhe : (x + h) * Real.exp Δ ≤ 4 * X := by nlinarith
    exact ⟨Nat.ceil_le.2 (by linarith), (Nat.le_floor_iff (by linarith)).2 (h2.trans hxhe)⟩
  set I1 : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..U, ‖Dc M a Δ x u‖ ^ 2
  set I2 : ℝ → ℝ := fun y => ∫ u in (0 : ℝ)..U, ‖Do M a Δ y u‖ ^ 2
  have hI1i : IntervalIntegrable I1 volume X (2 * X) :=
    I_ii_rect (Dc M a Δ) (Dc_meas M a Δ) X N (Dc_bound_rect M a Δ X hΔ0 hX0) U X (2 * X)
      hU0.le hU1 le_rfl (by linarith) (by linarith)
  have hI2i : IntervalIntegrable I2 volume X (3 * X) :=
    I_ii_rect (Do M a Δ) (Do_meas M a Δ) X N (Do_bound_rect M a Δ X hΔ0 hX0) U X (3 * X)
      hU0.le hU1 le_rfl (by linarith) (by linarith)
  have hI2s : IntervalIntegrable (fun x => I2 (x + h)) volume X (2 * X) := by
    have := (I_ii_rect (Do M a Δ) (Do_meas M a Δ) X N (Do_bound_rect M a Δ X hΔ0 hX0)
      U (X + h) (2 * X + h) hU0.le hU1 (by linarith) (by linarith) (by linarith)).comp_add_right h
    simpa using this
  have hRi : IntervalIntegrable (fun x =>
      (1 / h ^ 3) * (3 * X * I1 x + (9 / 2) * X * I2 (x + h)) + 12 * (8 * h / (Δ * X)) ^ 2) volume X (2 * X) :=
    (((hI1i.const_mul (3 * X)).add (hI2s.const_mul ((9 / 2) * X))).const_mul _).add intervalIntegrable_const
  have hstep : ∫ x in X..(2 * X),
      ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ) - Lfun M a Δ x‖ ^ 2 ≤
      (1 / h ^ 3) * (3 * X * (∫ x in X..(2 * X), I1 x) + (9 / 2) * X * (∫ x in X..(2 * X), I2 (x + h))) +
      X * (12 * (8 * h / (Δ * X)) ^ 2) := by
    have hmono : ∫ x in X..(2 * X),
        ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ) - Lfun M a Δ x‖ ^ 2 ≤
        ∫ x in X..(2 * X),
          ((1 / h ^ 3) * (3 * X * I1 x + (9 / 2) * X * I2 (x + h)) + 12 * (8 * h / (Δ * X)) ^ 2) := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hRi)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx =>
          sv_diff_point M a ha X Δ h x hX0 hΔ0 (by linarith) hΔX hh1 hhX hx.1.le hx.2
            (hwin x hx.1.le hx.2) (hwinL1 x hx.1.le hx.2) (hwinL2 x hx.1.le hx.2)))
    rw [intervalIntegral.integral_add
        (((hI1i.const_mul _).add (hI2s.const_mul _)).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hI1i.const_mul _) (hI2s.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  set J : ℝ := ∫ t in T₀..H,
    ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 with hJdef
  set K := (3 * X) ^ 3 * (1 / (2 * Real.pi)) * U ^ 2 *
    (4 * (216 * Real.pi) * (Δ ^ 2 * T₀ ^ 2) + 8 * J + 256 * B)
  have hR1 : ∫ x in X..(2 * X), I1 x ≤ U * K :=
    rect_diff_bound M a ha (Dc M a Δ) (Dc_meas M a Δ) X T₀ H U Δ B X (2 * X)
      hX hT₀ hT₀X hT₀H hU0 hUΔ (by linarith) hUH le_rfl (by linarith) (by linarith)
      (Dc_bound_rect M a Δ X hΔ0 hX0) (fun _ _ => Filter.Eventually.of_forall fun _ => rfl) hMdef hB
  have hR2 : ∫ x in X..(2 * X), I2 (x + h) ≤ U * K := by
    rw [intervalIntegral.integral_comp_add_right I2 h]
    exact (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => intervalIntegral.integral_nonneg hU0.le fun _ _ => sq_nonneg _)
      hI2i).trans
      (rect_diff_bound M a ha (Do M a Δ) (Do_meas M a Δ) X T₀ H U Δ B X (3 * X)
        hX hT₀ hT₀X hT₀H hU0 hUΔ (by linarith) hUH le_rfl (by linarith) (by linarith)
        (Do_bound_rect M a Δ X hΔ0 hX0) (fun u _ => Do_ae_Dc M a Δ u) hMdef hB)
  have hB0 : 0 ≤ B := by
    have h1 := hB H le_rfl
    have h2 : 0 ≤ ∫ t in H..(2 * H),
        ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    rw [div_self (by linarith)] at h1; linarith
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hT₀H fun _ _ => sq_nonneg _
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hfinal : (1 / X) * ((1 / h ^ 3) * (3 * X * (U * K) + (9 / 2) * X * (U * K))) =
      (15 / 2) * 27 * 27 * (1 / (2 * Real.pi)) *
        (4 * (216 * Real.pi) * (Δ ^ 2 * T₀ ^ 2) + 8 * J + 256 * B) := by
    simp only [K, hUdef]; field_simp [hX0.ne', hh0.ne', Real.pi_ne_zero]; ring
  have hcalc : (1 / X) * ∫ x in X..(2 * X),
      ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ) - Lfun M a Δ x‖ ^ 2 ≤
      (15 / 2) * 27 * 27 * (1 / (2 * Real.pi)) *
        (4 * (216 * Real.pi) * (Δ ^ 2 * T₀ ^ 2) + 8 * J + 256 * B) + 12 * 64 * (h / (Δ * X)) ^ 2 := by
    calc _ ≤ (1 / X) * ((1 / h ^ 3) * (3 * X * (U * K) + (9 / 2) * X * (U * K)) +
            X * (12 * (8 * h / (Δ * X)) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (hstep.trans ?_) (by positivity)
          have := mul_le_mul_of_nonneg_left hR1 (by positivity : (0 : ℝ) ≤ 3 * X)
          have := mul_le_mul_of_nonneg_left hR2 (by positivity : (0 : ℝ) ≤ (9 / 2) * X)
          have := mul_le_mul_of_nonneg_left (show 3 * X * (∫ x in X..(2 * X), I1 x) +
              (9 / 2) * X * (∫ x in X..(2 * X), I2 (x + h)) ≤
              3 * X * (U * K) + (9 / 2) * X * (U * K) by linarith) (by positivity : (0 : ℝ) ≤ 1 / h ^ 3)
          linarith
      _ = (1 / X) * ((1 / h ^ 3) * (3 * X * (U * K) + (9 / 2) * X * (U * K))) +
            12 * 64 * (h / (Δ * X)) ^ 2 := by field_simp; ring
      _ = _ := by rw [hfinal]
  have hK1 : 0 ≤ Δ ^ 2 * T₀ ^ 2 := by positivity
  have hK2 : 0 ≤ (h / (Δ * X)) ^ 2 := by positivity
  have hpi_inv : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hc1 : (15 / 2 : ℝ) * 27 * 27 * (1 / (2 * Real.pi)) * (4 * (216 * Real.pi)) =
      (15 / 2 : ℝ) * 27 * 27 * 432 := by field_simp; ring
  have hc2 : (15 / 2 : ℝ) * 27 * 27 * (1 / (2 * Real.pi)) * 8 ≤ 3000000 := by nlinarith
  have hc3 : (15 / 2 : ℝ) * 27 * 27 * (1 / (2 * Real.pi)) * 256 ≤ 3000000 := by nlinarith
  have hc1' : (15 / 2 : ℝ) * 27 * 27 * (1 / (2 * Real.pi)) * (4 * (216 * Real.pi)) ≤ 3000000 := by
    rw [hc1]; norm_num
  calc _ ≤ (15 / 2) * 27 * 27 * (1 / (2 * Real.pi)) *
        (4 * (216 * Real.pi) * (Δ ^ 2 * T₀ ^ 2) + 8 * J + 256 * B) + 12 * 64 * (h / (Δ * X)) ^ 2 := hcalc
    _ = ((15 / 2) * 27 * 27 * (1 / (2 * Real.pi)) * (4 * (216 * Real.pi))) * (Δ ^ 2 * T₀ ^ 2) +
        ((15 / 2) * 27 * 27 * (1 / (2 * Real.pi)) * 8) * J +
        ((15 / 2) * 27 * 27 * (1 / (2 * Real.pi)) * 256) * B +
        12 * 64 * (h / (Δ * X)) ^ 2 := by ring
    _ ≤ 3000000 * (Δ ^ 2 * T₀ ^ 2) + 3000000 * J + 3000000 * B + 3000000 * (h / (Δ * X)) ^ 2 := by
      gcongr
      norm_num
    _ = _ := by ring

set_option maxHeartbeats 400000 in
theorem lemma14 :
    OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨24000000, Real.exp (3 ^ 15), by norm_num, ?_⟩
  intro X h₁ hX hh1 hh12 a ha B hB
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  set Llog := Real.log X with hLlog
  have hL15 : (3 : ℝ) ^ 15 ≤ Llog := by
    rw [hLlog, ← Real.log_exp ((3 : ℝ) ^ 15)]; exact Real.log_le_log (Real.exp_pos _) hX
  have hLpos : 0 < Llog := by linarith
  set r := Llog ^ (1 / 15 : ℝ) with hrdef
  have hr3 : 3 ≤ r := by
    have h1 : ((3 : ℝ) ^ 15) ^ (1 / 15 : ℝ) ≤ Llog ^ (1 / 15 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hL15 (by norm_num)
    have h2 : ((3 : ℝ) ^ 15) ^ (1 / 15 : ℝ) = 3 := by
      rw [← Real.rpow_natCast 3 15, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hrpos : 0 < r := by linarith
  have hr2 : Llog ^ (2 / 15 : ℝ) = r ^ 2 := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
  have hr3p : Llog ^ (1 / 5 : ℝ) = r ^ 3 := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
  have hr15 : r ^ 15 = Llog := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
  have hLleX : Llog ≤ X := by linarith [Real.add_one_le_exp Llog, Real.exp_log hX0]
  have h4rX : 4 * r ≤ X := by
    have : r ^ 15 ≥ 4 * r := by
      have : r ^ 14 ≥ 3 ^ 14 := pow_le_pow_left₀ (by norm_num) hr3 14
      nlinarith
    linarith
  have hX4 : 4 ≤ X := by linarith
  set T₀ := r
  set Δ := 1 / r ^ 2
  set h₂ := X / r ^ 3
  set H := X / h₁
  set M := Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊
  have hM : ∀ m ∈ M, 0 < m := fun m hm =>
    lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1
  have hDf : ∀ t : ℝ,
      ‖∑ m ∈ M, (a m : ℂ) * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 =
      ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 := by
    intro t; congr 2; refine Finset.sum_congr rfl fun m hm => ?_
    rw [cpow_conv m (hM m hm) t]; ring
  simp_rw [hDf] at hB ⊢
  rw [hr3p] at hh12 ⊢
  rw [hr2]
  have hΔ0 : 0 < Δ := by positivity
  have hΔ_le : Δ ≤ 1 / 9 := by
    simp only [Δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hΔ1 : Δ ≤ 1 := by linarith
  have hΔX : 1 ≤ Δ * X := by
    simp only [Δ]; rw [one_div_mul_eq_div, one_le_div (by positivity)]
    have : r ^ 2 ≤ r ^ 15 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hh2_1 : 1 ≤ h₂ := by
    simp only [h₂]; rw [one_le_div (by positivity)]
    have : r ^ 3 ≤ r ^ 15 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hh2X : h₂ ≤ X / 3 := by
    simp only [h₂]; refine div_le_div_of_nonneg_left hX0.le (by norm_num) ?_
    nlinarith [sq_nonneg r]
  have hh1X : h₁ ≤ X / 3 := hh12.trans hh2X
  have hU2Δ : 3 * h₂ / X ≤ Δ := by
    simp only [h₂, Δ]
    rw [show 3 * (X / r ^ 3) / X = 3 / r ^ 3 by field_simp [hX0.ne'],
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hr3, sq_nonneg r]
  have hU1Δ : 3 * h₁ / X ≤ Δ := (div_le_div_of_nonneg_right (by linarith) hX0.le).trans hU2Δ
  have hT₀H : T₀ ≤ H := by
    have : r ^ 3 ≤ H := by
      simp only [H]; rw [le_div_iff₀ (by linarith)]
      have : h₁ * r ^ 3 ≤ X := by rwa [le_div_iff₀ (by positivity)] at hh12
      linarith
    nlinarith [sq_nonneg r]
  have hUH1 : 1 ≤ (3 * h₁ / X) * H := by
    have : (3 * h₁ / X) * H = 3 := by simp only [H]; field_simp
    linarith
  have hUH2 : 1 ≤ (3 * h₂ / X) * H :=
    hUH1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hX0.le) (by positivity))
  -- Apply `single_h_bound` for `h₁` and `h₂`
  have hb1 := single_h_bound M a ha X T₀ H Δ h₁ B hX4 (by linarith) h4rX hT₀H
    hΔ0 hΔ_le hΔX hh1 hh1X hU1Δ hUH1 rfl hB
  have hb2 := single_h_bound M a ha X T₀ H Δ h₂ B hX4 (by linarith) h4rX hT₀H
    hΔ0 hΔ_le hΔX hh2_1 hh2X hU2Δ hUH2 rfl hB
  have heq_dt : Δ ^ 2 * T₀ ^ 2 = 1 / r ^ 2 := by simp only [Δ, T₀]; field_simp
  have heq_h2 : (h₂ / (Δ * X)) ^ 2 = 1 / r ^ 2 := by simp only [h₂, Δ]; field_simp
  have hle_h1 : (h₁ / (Δ * X)) ^ 2 ≤ 1 / r ^ 2 := by
    rw [← heq_h2]; exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hh12 (by positivity)) 2
  -- Combine `h₁` and `h₂` via `|S₁ - S₂|² ≤ 2‖S₁ - L‖² + 2‖S₂ - L‖²`
  set S1 : ℝ → ℂ := fun x => (1 / (h₁ : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, (a m : ℂ)
  set S2 : ℝ → ℂ := fun x => (1 / (h₂ : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, (a m : ℂ)
  have hS_meas : ∀ h : ℝ, Measurable fun x : ℝ =>
      (1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ) := fun h => by
    have h1 : Measurable fun x : ℝ => (⌈x⌉₊, ⌊x + h⌋₊) :=
      Nat.measurable_ceil.prodMk (Nat.measurable_floor.comp (measurable_id.add_const h))
    exact measurable_const.mul ((measurable_of_countable
      (fun p : ℕ × ℕ => ∑ m ∈ Finset.Icc p.1 p.2, (a m : ℂ))).comp h1)
  have hS_bd : ∀ h : ℝ, 0 < h → h ≤ X / 3 → ∀ x ∈ Ioc X (2 * X),
      ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ) - Lfun M a Δ x‖ ^ 2 ≤
        ((1 / h) * (h + 1) + (∑ m ∈ M, |a m|) / ((Real.exp Δ - 1) * X)) ^ 2 := by
    intro h hh0 hhX x hx
    have h1 : ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ)‖ ≤ (1 / h) * (h + 1) := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ)‖
          ≤ ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, ‖(a m : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha m
        _ = ((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℝ) := by simp
        _ ≤ (x + h) - x + 1 := nat_card_Icc_real_le x (x + h) (by linarith [hx.1]) (by linarith)
        _ = h + 1 := by ring
    have h2 := Lfun_bound_rect M a Δ X hΔ0 hX0 x hx.1.le
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1 h2)) 2
  have hS1_ii : IntervalIntegrable (fun x => ‖S1 x - Lfun M a Δ x‖ ^ 2) volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have : IsFiniteMeasure (volume.restrict (Ioc X (2 * X))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact Integrable.of_bound (((hS_meas h₁).sub (Lfun_meas M a Δ)).norm.pow_const 2).aestronglyMeasurable
      ((1 / h₁ * (h₁ + 1) + (∑ m ∈ M, |a m|) / ((Real.exp Δ - 1) * X)) ^ 2)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hS_bd h₁ (by linarith) hh1X x hx))
  have hS2_ii : IntervalIntegrable (fun x => ‖S2 x - Lfun M a Δ x‖ ^ 2) volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have : IsFiniteMeasure (volume.restrict (Ioc X (2 * X))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact Integrable.of_bound (((hS_meas h₂).sub (Lfun_meas M a Δ)).norm.pow_const 2).aestronglyMeasurable
      ((1 / h₂ * (h₂ + 1) + (∑ m ∈ M, |a m|) / ((Real.exp Δ - 1) * X)) ^ 2)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hS_bd h₂ (by linarith) hh2X x hx))
  have hsplit : ∫ x in X..(2 * X),
      |(1 / h₁) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m -
        (1 / h₂) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m| ^ 2 ≤
      2 * (∫ x in X..(2 * X), ‖S1 x - Lfun M a Δ x‖ ^ 2) +
      2 * (∫ x in X..(2 * X), ‖S2 x - Lfun M a Δ x‖ ^ 2) := by
    have hpt : ∀ x : ℝ,
        |(1 / h₁) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m -
          (1 / h₂) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m| ^ 2 ≤
        2 * ‖S1 x - Lfun M a Δ x‖ ^ 2 + 2 * ‖S2 x - Lfun M a Δ x‖ ^ 2 := by
      intro x
      have hc : (|(1 / h₁) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m -
          (1 / h₂) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m|) = ‖S1 x - S2 x‖ := by
        have : S1 x - S2 x = (((1 / h₁) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m -
            (1 / h₂) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m : ℝ) : ℂ) := by
          simp only [S1, S2]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      rw [hc]
      have htri : ‖S1 x - S2 x‖ ≤ ‖S1 x - Lfun M a Δ x‖ + ‖S2 x - Lfun M a Δ x‖ := by
        have : S1 x - S2 x = (S1 x - Lfun M a Δ x) - (S2 x - Lfun M a Δ x) := by ring
        rw [this]; exact norm_sub_le _ _
      nlinarith [norm_nonneg (S1 x - S2 x), norm_nonneg (S1 x - Lfun M a Δ x),
        norm_nonneg (S2 x - Lfun M a Δ x), sq_nonneg (‖S1 x - Lfun M a Δ x‖ - ‖S2 x - Lfun M a Δ x‖)]
    have hmono : ∫ x in X..(2 * X),
        |(1 / h₁) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m -
          (1 / h₂) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m| ^ 2 ≤
        ∫ x in X..(2 * X), (2 * ‖S1 x - Lfun M a Δ x‖ ^ 2 + 2 * ‖S2 x - Lfun M a Δ x‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
          ((hS1_ii.const_mul 2).add (hS2_ii.const_mul 2)))
        (Filter.Eventually.of_forall hpt)
    rw [intervalIntegral.integral_add (hS1_ii.const_mul 2) (hS2_ii.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have h1 := mul_le_mul_of_nonneg_left hsplit (by positivity : (0 : ℝ) ≤ 1 / X)
  set J : ℝ := ∫ t in T₀..H,
    ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2
  set I1 : ℝ := ∫ x in X..(2 * X), ‖S1 x - Lfun M a Δ x‖ ^ 2
  set I2 : ℝ := ∫ x in X..(2 * X), ‖S2 x - Lfun M a Δ x‖ ^ 2
  have h1' : (1 / X) * ∫ x in X..(2 * X),
      |(1 / h₁) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m -
        (1 / h₂) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m| ^ 2 ≤
      (1 / X) * (2 * I1 + 2 * I2) := h1
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hT₀H fun _ _ => sq_nonneg _
  have hHpos : 0 < H := lt_of_lt_of_le (by linarith) hT₀H
  have hB0 : 0 ≤ B := by
    have h1'' := hB H le_rfl
    have hle : H ≤ 2 * H := by linarith [hHpos]
    have h2' : 0 ≤ ∫ t in H..(2 * H),
        ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 :=
      intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
    rw [div_self hHpos.ne', one_mul] at h1''
    exact h2'.trans h1''
  have hr20 : 0 ≤ 1 / r ^ 2 := by positivity
  have hsum_bd : ∀ (h_val : ℝ) (Ih : ℝ),
      (1 / X) * Ih ≤ 3000000 * (Δ ^ 2 * T₀ ^ 2 + (h_val / (Δ * X)) ^ 2 + J + B) →
      (h_val / (Δ * X)) ^ 2 ≤ 1 / r ^ 2 →
      (1 / X) * Ih ≤ 3000000 * (2 / r ^ 2 + J + B) := by
    intro _ _ h_in h_le
    rw [heq_dt] at h_in
    rw [show (2 : ℝ) / r ^ 2 = 1 / r ^ 2 + 1 / r ^ 2 by ring]
    linarith [h_in, h_le]
  have hb1_clean : (1 / X) * I1 ≤ 3000000 * (2 / r ^ 2 + J + B) :=
    hsum_bd h₁ I1 hb1 hle_h1
  have hb2_clean : (1 / X) * I2 ≤ 3000000 * (2 / r ^ 2 + J + B) :=
    hsum_bd h₂ I2 hb2 (le_of_eq heq_h2)
  have h1_scaled : (1 / X) * (2 * I1 + 2 * I2) = 2 * ((1 / X) * I1) + 2 * ((1 / X) * I2) := by ring
  have hfinal_alg : 2 * (3000000 * (2 / r ^ 2 + J + B)) + 2 * (3000000 * (2 / r ^ 2 + J + B)) ≤
      24000000 * (1 / r ^ 2 + J + B) := by
    rw [show (2 : ℝ) / r ^ 2 = 2 * (1 / r ^ 2) by ring]
    linarith [hJ0, hB0, hr20]
  calc (1 / X) * ∫ x in X..(2 * X),
        |(1 / h₁) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m -
          (1 / h₂) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m| ^ 2
      ≤ (1 / X) * (2 * I1 + 2 * I2) := h1'
    _ = 2 * ((1 / X) * I1) + 2 * ((1 / X) * I2) := h1_scaled
    _ ≤ 2 * (3000000 * (2 / r ^ 2 + J + B)) + 2 * (3000000 * (2 / r ^ 2 + J + B)) := by
        linarith [hb1_clean, hb2_clean]
    _ ≤ 24000000 * (1 / r ^ 2 + J + B) := hfinal_alg

end MRLemma14

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  MRLemma14.lemma14
