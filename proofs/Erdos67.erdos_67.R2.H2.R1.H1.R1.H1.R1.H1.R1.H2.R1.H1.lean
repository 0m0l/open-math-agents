import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open MeasureTheory Set Complex
open scoped FourierTransform

/-!
# Proof of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1` (Matomäki–Radziwiłł Lemma 14)

Comparing `(1/h₁) ∑_{x ≤ m ≤ x+h₁} a_m` and `(1/h₂) ∑_{x ≤ m ≤ x+h₂} a_m` (with
`h₂ = X / (log X)^{1/5}`) against a fixed multiplicative reference window `A_c(x, δ₃)` with
`δ₃ = (log X)^{-2/15}`:
1. Saffari–Vaughan averaging with `θ ∈ [2, 3]` converts `(1/h) S(x, h) - A_c(x, δ₃)` into
   multiplicative window differences `A_c(y, δ) - A_c(y, δ₃)` plus a shift error
   `A_c(x + h, δ₃) - A_c(x, δ₃) = O(h₂ / (X δ₃)) = O((log X)^{-1/15})`.
2. Bilinear Plancherel for finite Mellin sums relates the L² norm of `A_c(y, δ) - A_c(y, δ₃)`
   to `∫ |D(t)|² |Φ(δ, δ₃; t)|² dt`.
3. For `|t| ≤ T₀ = (log X)^{1/15}`, `|Φ(δ, δ₃; t)| ≤ O(|t| δ₃) = O((log X)^{-1/15})` and
   `∫_{-T₀}^{T₀} |D(t)|² dt = O(1)` (also via Plancherel at `δ₀ = 1/T₀`).
4. For `T₀ ≤ |t| ≤ X/h₁`, `|Φ|² = O(1)`, and for `|t| ≥ X/h₁`, `|Φ|² = O((X/h₁)² / t²)`
   is summed dyadically using the hypothesis on `B` and evenness of `|D(t)|²` for real `a`.
-/

namespace MR14

/-! ## Part A: `∫ e^{itx} / (1 + t²) dt = π e^{-|x|}` via Fourier inversion of `e^{-|x|}` -/

noncomputable def f0 : ℝ → ℂ := fun x => ((Real.exp (-|x|) : ℝ) : ℂ)

lemma f0_cont : Continuous f0 := by unfold f0; fun_prop

lemma f0_Ioi (x : ℝ) (hx : 0 < x) : f0 x = Complex.exp ((-1 : ℂ) * x) := by
  simp [f0, abs_of_pos hx, Complex.ofReal_exp]

lemma f0_Iic (x : ℝ) (hx : x ≤ 0) : f0 x = Complex.exp ((1 : ℂ) * x) := by
  simp [f0, abs_of_nonpos hx, Complex.ofReal_exp]

lemma f0_integrable : Integrable f0 := by
  have h1 : IntegrableOn f0 (Ioi 0) := by
    have := integrableOn_exp_mul_complex_Ioi (a := -1) (by simp) 0
    exact this.congr_fun (fun x hx => (f0_Ioi x hx).symm) measurableSet_Ioi
  have h2 : IntegrableOn f0 (Iic 0) := by
    have := integrableOn_exp_mul_complex_Iic (a := 1) (by simp) 0
    exact this.congr_fun (fun x hx => (f0_Iic x hx).symm) measurableSet_Iic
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
    · exact (Continuous.smul (by fun_prop : Continuous fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I)) f0_cont).aestronglyMeasurable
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
  have h3 : (-1 : ℂ) - c * I ≠ 0 := by
    intro h; apply h1; linear_combination -h
  have hden : ((1 + c ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + c ^ 2 : ℝ) ≠ 0)
  have hden' : (1 : ℂ) + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
  have hcc : ((2 / (1 + c ^ 2) : ℝ) : ℂ) = 2 / (1 + (c : ℂ) ^ 2) := by push_cast; ring
  rw [hcc]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  linear_combination (-2 * (c : ℂ) ^ 2) * Complex.I_sq

lemma f0_fourier_integrable : Integrable (𝓕 f0) := by
  have h : Integrable fun ξ : ℝ => ((2 * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    have := (integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0))
    exact (this.const_mul 2).ofReal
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
  rw [abs_of_pos (inv_pos.2 (by positivity : (0:ℝ) < 2 * Real.pi))] at hinv
  have hf0 : f0 x = ((Real.exp (-|x|) : ℝ) : ℂ) := rfl
  rw [hf0, Complex.real_smul] at hinv
  have : (2 : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = ((Real.pi : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp
  calc ∫ t, G t = (Real.pi : ℂ) * (2 * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t, G t)) := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc (Real.pi : ℂ), this, mul_inv_cancel₀ (by exact_mod_cast hpi.ne'), one_mul]
    _ = _ := by rw [hinv]

lemma cauchy_int (x : ℝ) :
    Integrable fun t : ℝ => Complex.exp (↑(t * x) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ := by
  refine integrable_inv_one_add_sq.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop)
      (fun t => by exact_mod_cast (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]

/-! ## Part B: Cross-correlation of `ψ δ₁` and `ψ δ₂` and bilinear Plancherel -/

noncomputable def ψ (δ : ℝ) : ℝ → ℝ := Set.indicator (Icc 0 δ) Real.exp

lemma ψ_nonneg (δ z : ℝ) : 0 ≤ ψ δ z := by
  unfold ψ; exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z

lemma ψ_le (δ z : ℝ) : ψ δ z ≤ Real.exp δ := by
  unfold ψ; rw [Set.indicator_apply]
  split_ifs with h
  · exact Real.exp_le_exp.2 h.2
  · exact (Real.exp_pos δ).le

lemma ψ_meas (δ : ℝ) : Measurable (ψ δ) :=
  Real.measurable_exp.indicator measurableSet_Icc

lemma ψ_int (δ a : ℝ) : Integrable fun v => ψ δ (a - v) := by
  have h : Integrable (ψ δ) :=
    (Real.continuous_exp.integrableOn_Icc).integrable_indicator measurableSet_Icc
  exact h.comp_sub_left a

noncomputable def Kcross (δ₁ δ₂ c : ℝ) : ℝ :=
  (Real.exp (δ₁ + δ₂ - |δ₁ - δ₂ - c|) - Real.exp (δ₁ - |δ₁ - c|) -
    Real.exp (δ₂ - |-δ₂ - c|) + Real.exp (-|c|)) / 2

lemma integral_exp_two (c a b : ℝ) (hab : a ≤ b) :
    ∫ z in Icc a b, Real.exp (2 * z + c) = (Real.exp (2 * b + c) - Real.exp (2 * a + c)) / 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun z => Real.exp (2 * z + c) / 2) (Real.exp (2 * x + c)) x := by
    intro x _
    have h1 : HasDerivAt (fun z : ℝ => 2 * z + c) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2 |>.add_const c
    simpa using (h1.exp.div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun z => Real.exp (2 * z + c)).intervalIntegrable a b)]
  ring

lemma cross_kernel_eq (δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (c : ℝ) :
    ∫ z, ψ δ₁ (z + c) * ψ δ₂ z = Kcross δ₁ δ₂ c := by
  set a : ℝ := max 0 (-c) with ha
  set b : ℝ := min δ₂ (δ₁ - c) with hb
  have hprod : ∀ z : ℝ, ψ δ₁ (z + c) * ψ δ₂ z =
      Set.indicator (Icc a b) (fun z => Real.exp (2 * z + c)) z := by
    intro z
    unfold ψ
    simp only [Set.indicator_apply, Set.mem_Icc, ha, hb, max_le_iff, le_min_iff]
    by_cases h1 : 0 ≤ z + c ∧ z + c ≤ δ₁ <;> by_cases h2 : 0 ≤ z ∧ z ≤ δ₂
    · have h3 : (0 ≤ z ∧ -c ≤ z) ∧ z ≤ δ₂ ∧ z ≤ δ₁ - c := ⟨⟨h2.1, by linarith⟩, h2.2, by linarith⟩
      rw [if_pos h1, if_pos h2, if_pos h3, ← Real.exp_add]; congr 1; ring
    · have h3 : ¬ ((0 ≤ z ∧ -c ≤ z) ∧ z ≤ δ₂ ∧ z ≤ δ₁ - c) := fun h => h2 ⟨h.1.1, h.2.1⟩
      rw [if_pos h1, if_neg h2, if_neg h3, mul_zero]
    · have h3 : ¬ ((0 ≤ z ∧ -c ≤ z) ∧ z ≤ δ₂ ∧ z ≤ δ₁ - c) := fun h => h1 ⟨by linarith [h.1.2], by linarith [h.2.2]⟩
      rw [if_neg h1, if_pos h2, if_neg h3, zero_mul]
    · have h3 : ¬ ((0 ≤ z ∧ -c ≤ z) ∧ z ≤ δ₂ ∧ z ≤ δ₁ - c) := fun h => h2 ⟨h.1.1, h.2.1⟩
      rw [if_neg h1, if_neg h2, if_neg h3, zero_mul]
  simp_rw [hprod]
  rw [integral_indicator measurableSet_Icc]
  unfold Kcross
  by_cases hab : a ≤ b
  · rw [integral_exp_two c a b hab]
    have h1 : 0 ≤ b := le_trans (le_max_left _ _) hab
    have h2 : -c ≤ b := le_trans (le_max_right _ _) hab
    have h3 : a ≤ δ₂ := le_trans hab (min_le_left _ _)
    have h4 : a ≤ δ₁ - c := le_trans hab (min_le_right _ _)
    have h1' : 0 ≤ δ₂ := hδ₂.le
    have h2' : 0 ≤ δ₁ - c := le_trans h1 (min_le_right _ _)
    have h3' : -c ≤ δ₂ := le_trans h2 (min_le_left _ _)
    -- Resolve the 4 absolute values based on the 4 cases of (a = 0 vs -c) × (b = δ₂ vs δ₁ - c)
    rcases le_total 0 (-c) with hc0 | hc0 <;> rcases le_total δ₂ (δ₁ - c) with hd | hd
    · have ha' : a = -c := max_eq_right hc0
      have hb' : b = δ₂ := min_eq_left hd
      rw [ha', hb', abs_of_nonneg (by linarith : 0 ≤ δ₁ - δ₂ - c),
        abs_of_nonneg (by linarith : 0 ≤ δ₁ - c),
        abs_of_nonpos (by linarith : -δ₂ - c ≤ 0),
        abs_of_nonpos (by linarith : c ≤ 0)]
      have e1 : δ₁ + δ₂ - (δ₁ - δ₂ - c) = 2 * δ₂ + c := by ring
      have e2 : δ₁ - (δ₁ - c) = c := by ring
      have e3 : δ₂ - -(-δ₂ - c) = -c := by ring
      have e4 : - -c = c := by ring
      have e5 : 2 * -c + c = -c := by ring
      rw [e1, e2, e3, e4, e5]; ring
    · have ha' : a = -c := max_eq_right hc0
      have hb' : b = δ₁ - c := min_eq_right hd
      rw [ha', hb', abs_of_nonpos (by linarith : δ₁ - δ₂ - c ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ δ₁ - c),
        abs_of_nonpos (by linarith : -δ₂ - c ≤ 0),
        abs_of_nonpos (by linarith : c ≤ 0)]
      have e1 : δ₁ + δ₂ - -(δ₁ - δ₂ - c) = 2 * (δ₁ - c) + c := by ring
      have e2 : δ₁ - (δ₁ - c) = c := by ring
      have e3 : δ₂ - -(-δ₂ - c) = -c := by ring
      have e4 : - -c = c := by ring
      have e5 : 2 * -c + c = -c := by ring
      rw [e1, e2, e3, e4, e5]; ring
    · have ha' : a = 0 := max_eq_left hc0
      have hb' : b = δ₂ := min_eq_left hd
      rw [ha', hb', abs_of_nonneg (by linarith : 0 ≤ δ₁ - δ₂ - c),
        abs_of_nonneg (by linarith : 0 ≤ δ₁ - c),
        abs_of_nonpos (by linarith : -δ₂ - c ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ c)]
      have e1 : δ₁ + δ₂ - (δ₁ - δ₂ - c) = 2 * δ₂ + c := by ring
      have e2 : δ₁ - (δ₁ - c) = c := by ring
      have e3 : δ₂ - -(-δ₂ - c) = -c := by ring
      have e5 : 2 * 0 + c = c := by ring
      rw [e1, e2, e3, e5]; ring
    · have ha' : a = 0 := max_eq_left hc0
      have hb' : b = δ₁ - c := min_eq_right hd
      rw [ha', hb', abs_of_nonpos (by linarith : δ₁ - δ₂ - c ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ δ₁ - c),
        abs_of_nonpos (by linarith : -δ₂ - c ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ c)]
      have e1 : δ₁ + δ₂ - -(δ₁ - δ₂ - c) = 2 * (δ₁ - c) + c := by ring
      have e2 : δ₁ - (δ₁ - c) = c := by ring
      have e3 : δ₂ - -(-δ₂ - c) = -c := by ring
      have e5 : 2 * 0 + c = c := by ring
      rw [e1, e2, e3, e5]; ring
  · push_neg at hab
    rw [Set.Icc_eq_empty_of_lt hab, setIntegral_empty]
    -- Either c > δ₁ or c < -δ₂
    have hdisj : δ₁ < c ∨ c < -δ₂ := by
      simp only [ha, hb, min_lt_iff, lt_max_iff] at hab
      rcases hab with (h | h) | (h | h)
      · linarith
      · left; linarith
      · right; linarith
      · linarith
    rcases hdisj with hc | hc
    · rw [abs_of_nonpos (by linarith : δ₁ - δ₂ - c ≤ 0),
        abs_of_nonpos (by linarith : δ₁ - c ≤ 0),
        abs_of_nonpos (by linarith : -δ₂ - c ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ c)]
      have e1 : δ₁ + δ₂ - -(δ₁ - δ₂ - c) = 2 * δ₁ - c := by ring
      have e2 : δ₁ - -(δ₁ - c) = 2 * δ₁ - c := by ring
      have e3 : δ₂ - -(-δ₂ - c) = -c := by ring
      rw [e1, e2, e3]; ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ δ₁ - δ₂ - c),
        abs_of_nonneg (by linarith : 0 ≤ δ₁ - c),
        abs_of_nonneg (by linarith : 0 ≤ -δ₂ - c),
        abs_of_nonpos (by linarith : c ≤ 0)]
      have e1 : δ₁ + δ₂ - (δ₁ - δ₂ - c) = 2 * δ₂ + c := by ring
      have e2 : δ₁ - (δ₁ - c) = c := by ring
      have e3 : δ₂ - (-δ₂ - c) = 2 * δ₂ + c := by ring
      have e4 : - -c = c := by ring
      rw [e1, e2, e3, e4]; ring

noncomputable def ψhat (δ t : ℝ) : ℂ :=
  (Complex.exp ((δ : ℂ) * (1 + Complex.I * (t : ℂ))) - 1) / (1 + Complex.I * (t : ℂ))

lemma one_add_It_ne (t : ℝ) : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma one_sub_It_ne (t : ℝ) : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma ψhat_conj (δ t : ℝ) :
    (starRingEnd ℂ) (ψhat δ t) =
      (Complex.exp ((δ : ℂ) * (1 - Complex.I * (t : ℂ))) - 1) / (1 - Complex.I * (t : ℂ)) := by
  unfold ψhat
  rw [map_div₀, map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

lemma ψhat_mul_conj (δ₁ δ₂ t : ℝ) :
    ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t) =
      (Complex.exp ((δ₁ : ℂ) * (1 + Complex.I * t)) - 1) *
        (Complex.exp ((δ₂ : ℂ) * (1 - Complex.I * t)) - 1) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ := by
  rw [ψhat_conj]; unfold ψhat
  have h1 := one_add_It_ne t
  have h2 := one_sub_It_ne t
  have h3 : (1 + Complex.I * (t : ℂ)) * (1 - Complex.I * (t : ℂ)) = ((1 + t ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -((t : ℂ) ^ 2) * Complex.I_sq
  rw [div_mul_div_comm, h3, div_eq_mul_inv]

lemma ψhat_norm_le (δ t : ℝ) (hδ : 0 ≤ δ) :
    ‖ψhat δ t‖ ≤ (Real.exp δ + 1) / Real.sqrt (1 + t ^ 2) := by
  unfold ψhat
  rw [norm_div]
  have hden : ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ = Real.sqrt (1 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  rw [hden]
  gcongr
  calc ‖Complex.exp ((δ : ℂ) * (1 + Complex.I * (t : ℂ))) - 1‖
      ≤ ‖Complex.exp ((δ : ℂ) * (1 + Complex.I * (t : ℂ)))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = Real.exp δ + 1 := by
        rw [Complex.norm_exp, norm_one]
        congr 1
        simp [mul_add]

lemma ψhat_cross_int (δ₁ δ₂ c : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    Integrable fun t : ℝ => Complex.exp (↑(-(t * c)) * I) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) := by
  refine (integrable_inv_one_add_sq.const_mul ((Real.exp δ₁ + 1) * (Real.exp δ₂ + 1))).mono' ?_
    (Filter.Eventually.of_forall fun t => ?_)
  · have hc1 : Continuous (fun t : ℝ => ψhat δ₁ t) := by
      unfold ψhat; exact Continuous.div (by fun_prop) (by fun_prop) one_add_It_ne
    have hc2 : Continuous (fun t : ℝ => (starRingEnd ℂ) (ψhat δ₂ t)) :=
      Complex.continuous_conj.comp (by unfold ψhat; exact Continuous.div (by fun_prop) (by fun_prop) one_add_It_ne)
    exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (↑(-(t * c)) * I)).mul (hc1.mul hc2)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_conj]
    have h1 := ψhat_norm_le δ₁ t hδ₁
    have h2 := ψhat_norm_le δ₂ t hδ₂
    have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc ‖ψhat δ₁ t‖ * ‖ψhat δ₂ t‖
        ≤ ((Real.exp δ₁ + 1) / Real.sqrt (1 + t ^ 2)) * ((Real.exp δ₂ + 1) / Real.sqrt (1 + t ^ 2)) := by
          gcongr
      _ = (Real.exp δ₁ + 1) * (Real.exp δ₂ + 1) * (1 + t ^ 2)⁻¹ := by
          rw [div_mul_div_comm, hsq, div_eq_mul_inv]

lemma fourier_cross (δ₁ δ₂ c : ℝ) :
    ∫ t : ℝ, Complex.exp (↑(-(t * c)) * I) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) =
      (2 * Real.pi * Kcross δ₁ δ₂ c : ℝ) := by
  have hexp : ∀ t : ℝ, Complex.exp (↑(-(t * c)) * I) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) =
      (Real.exp (δ₁ + δ₂) : ℂ) * (Complex.exp (↑(t * (δ₁ - δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
      (Real.exp δ₁ : ℂ) * (Complex.exp (↑(t * (δ₁ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
      (Real.exp δ₂ : ℂ) * (Complex.exp (↑(t * (-δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) +
      (Complex.exp (↑(t * (-c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) := by
    intro t
    rw [ψhat_mul_conj]
    have e1 : Complex.exp ((δ₁ : ℂ) * (1 + Complex.I * t)) = (Real.exp δ₁ : ℂ) * Complex.exp (↑(t * δ₁) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp ((δ₂ : ℂ) * (1 - Complex.I * t)) = (Real.exp δ₂ : ℂ) * Complex.exp (↑(t * (-δ₂)) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have e12 : (Real.exp (δ₁ + δ₂) : ℂ) = (Real.exp δ₁ : ℂ) * (Real.exp δ₂ : ℂ) := by
      rw [Real.exp_add]; push_cast; rfl
    have f1 : Complex.exp (↑(t * (δ₁ - δ₂ - c)) * I) =
        Complex.exp (↑(-(t * c)) * I) * Complex.exp (↑(t * δ₁) * I) * Complex.exp (↑(t * (-δ₂)) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have f2 : Complex.exp (↑(t * (δ₁ - c)) * I) =
        Complex.exp (↑(-(t * c)) * I) * Complex.exp (↑(t * δ₁) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have f3 : Complex.exp (↑(t * (-δ₂ - c)) * I) =
        Complex.exp (↑(-(t * c)) * I) * Complex.exp (↑(t * (-δ₂)) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have f4 : Complex.exp (↑(t * (-c)) * I) = Complex.exp (↑(-(t * c)) * I) := by
      congr 1; push_cast; ring
    rw [e1, e2, e12, f1, f2, f3, f4]; ring
  simp_rw [hexp]
  have i1 : Integrable fun t : ℝ => (Real.exp (δ₁ + δ₂) : ℂ) * (Complex.exp (↑(t * (δ₁ - δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) :=
    (cauchy_int (δ₁ - δ₂ - c)).const_mul _
  have i2 : Integrable fun t : ℝ => (Real.exp δ₁ : ℂ) * (Complex.exp (↑(t * (δ₁ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) :=
    (cauchy_int (δ₁ - c)).const_mul _
  have i3 : Integrable fun t : ℝ => (Real.exp δ₂ : ℂ) * (Complex.exp (↑(t * (-δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) :=
    (cauchy_int (-δ₂ - c)).const_mul _
  have i4 : Integrable fun t : ℝ => Complex.exp (↑(t * (-c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ :=
    cauchy_int (-c)
  have i12 : Integrable fun t : ℝ =>
      (Real.exp (δ₁ + δ₂) : ℂ) * (Complex.exp (↑(t * (δ₁ - δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
      (Real.exp δ₁ : ℂ) * (Complex.exp (↑(t * (δ₁ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) := i1.sub i2
  have i123 : Integrable fun t : ℝ =>
      (Real.exp (δ₁ + δ₂) : ℂ) * (Complex.exp (↑(t * (δ₁ - δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
      (Real.exp δ₁ : ℂ) * (Complex.exp (↑(t * (δ₁ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
      (Real.exp δ₂ : ℂ) * (Complex.exp (↑(t * (-δ₂ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) := i12.sub i3
  rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    cauchy_integral, cauchy_integral, cauchy_integral, cauchy_integral, abs_neg]
  unfold Kcross
  have h1 : (Real.exp (δ₁ + δ₂) : ℂ) * (↑Real.pi * ↑(Real.exp (-|δ₁ - δ₂ - c|))) =
      ↑Real.pi * ↑(Real.exp (δ₁ + δ₂ - |δ₁ - δ₂ - c|)) := by
    rw [Real.exp_sub, Real.exp_neg]; push_cast; ring
  have h2 : (Real.exp δ₁ : ℂ) * (↑Real.pi * ↑(Real.exp (-|δ₁ - c|))) =
      ↑Real.pi * ↑(Real.exp (δ₁ - |δ₁ - c|)) := by
    rw [Real.exp_sub, Real.exp_neg]; push_cast; ring
  have h3 : (Real.exp δ₂ : ℂ) * (↑Real.pi * ↑(Real.exp (-|-δ₂ - c|))) =
      ↑Real.pi * ↑(Real.exp (δ₂ - |-δ₂ - c|)) := by
    rw [Real.exp_sub, Real.exp_neg]; push_cast; ring
  rw [h1, h2, h3]
  push_cast; ring

/-- Bilinear Plancherel identity for finite Mellin-window sums. -/
theorem herm_bilinear (δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (M : Finset ℕ) (ℓ : ℕ → ℝ) (b : ℕ → ℂ) :
    ∫ v, (∑ m ∈ M, b m * (ψ δ₁ (ℓ m - v) : ℂ)) *
        (starRingEnd ℂ) (∑ n ∈ M, b n * (ψ δ₂ (ℓ n - v) : ℂ)) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t, ((‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 : ℝ) : ℂ) *
        (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) := by
  have hsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
    intro w; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hL : ∫ v, (∑ m ∈ M, b m * (ψ δ₁ (ℓ m - v) : ℂ)) *
        (starRingEnd ℂ) (∑ n ∈ M, b n * (ψ δ₂ (ℓ n - v) : ℂ)) =
      ∑ m ∈ M, ∑ n ∈ M, b m * (starRingEnd ℂ) (b n) * (Kcross δ₁ δ₂ (ℓ m - ℓ n) : ℂ) := by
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
        have h1 := ψ_le δ₁ (ℓ m - v)
        have h2 := ψ_nonneg δ₂ (ℓ n - v)
        have := norm_nonneg (b m); have := norm_nonneg (b n)
        calc ‖b m‖ * ψ δ₁ (ℓ m - v) * (‖b n‖ * ψ δ₂ (ℓ n - v))
            = ‖b m‖ * ‖b n‖ * ψ δ₁ (ℓ m - v) * ψ δ₂ (ℓ n - v) := by ring
          _ ≤ ‖b m‖ * ‖b n‖ * Real.exp δ₁ * ψ δ₂ (ℓ n - v) := by gcongr
    rw [integral_finset_sum _ (fun m _ => integrable_finset_sum _ (fun n _ => hterm m n))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finset_sum _ (fun n _ => hterm m n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : (fun v : ℝ => b m * (ψ δ₁ (ℓ m - v) : ℂ) * ((starRingEnd ℂ) (b n) * (ψ δ₂ (ℓ n - v) : ℂ))) =
        fun v => (b m * (starRingEnd ℂ) (b n)) * ((ψ δ₁ (ℓ m - v) * ψ δ₂ (ℓ n - v) : ℝ) : ℂ) := by
      funext v; push_cast; ring
    rw [e, integral_const_mul, integral_complex_ofReal]
    congr 2
    have := integral_sub_left_eq_self (fun z => ψ δ₁ (z + (ℓ m - ℓ n)) * ψ δ₂ z) (μ := volume) (ℓ n)
    rw [← cross_kernel_eq δ₁ δ₂ hδ₁ hδ₂ (ℓ m - ℓ n), ← this]
    congr 1; funext v; congr 2; ring
  have hR : (1 / (2 * Real.pi) : ℂ) * ∫ t, ((‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 : ℝ) : ℂ) *
        (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t)) =
      ∑ m ∈ M, ∑ n ∈ M, b m * (starRingEnd ℂ) (b n) * (Kcross δ₁ δ₂ (ℓ m - ℓ n) : ℂ) := by
    have hexpc : ∀ (t x : ℝ), (starRingEnd ℂ) (Complex.exp (↑(-(t * x)) * I)) = Complex.exp (↑(t * x) * I) := by
      intro t x; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf
    have hint : ∀ m n : ℕ, Integrable fun t : ℝ =>
        b m * (starRingEnd ℂ) (b n) *
          (Complex.exp (↑(-(t * (ℓ m - ℓ n))) * I) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t))) :=
      fun m n => (ψhat_cross_int δ₁ δ₂ (ℓ m - ℓ n) hδ₁.le hδ₂.le).const_mul _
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
    simp_rw [e]
    rw [integral_finset_sum _ (fun m _ => integrable_finset_sum _ (fun n _ => hint m n)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finset_sum _ (fun n _ => hint m n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, fourier_cross]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  rw [hL, hR]

/-- Linear combination Plancherel identity for difference of two windows. -/
theorem herm_comb (δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (c₁ c₂ : ℝ)
    (M : Finset ℕ) (ℓ : ℕ → ℝ) (b : ℕ → ℂ) :
    ∫ v, ‖(c₁ : ℂ) * (∑ m ∈ M, b m * (ψ δ₁ (ℓ m - v) : ℂ)) +
        (c₂ : ℂ) * (∑ m ∈ M, b m * (ψ δ₂ (ℓ m - v) : ℂ))‖ ^ 2 =
      (1 / (2 * Real.pi)) * ∫ t, ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 *
        ‖(c₁ : ℂ) * ψhat δ₁ t + (c₂ : ℂ) * ψhat δ₂ t‖ ^ 2 := by
  have hsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
    intro w; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set F1 : ℝ → ℂ := fun v => ∑ m ∈ M, b m * (ψ δ₁ (ℓ m - v) : ℂ)
  set F2 : ℝ → ℂ := fun v => ∑ m ∈ M, b m * (ψ δ₂ (ℓ m - v) : ℂ)
  set D : ℝ → ℂ := fun t => ∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)
  have hF_int : ∀ d₁ d₂ : ℝ, 0 < d₁ → 0 < d₂ →
      Integrable fun v => (∑ m ∈ M, b m * (ψ d₁ (ℓ m - v) : ℂ)) *
        (starRingEnd ℂ) (∑ n ∈ M, b n * (ψ d₂ (ℓ n - v) : ℂ)) := by
    intro d₁ d₂ hd₁ hd₂
    have : (fun v => (∑ m ∈ M, b m * (ψ d₁ (ℓ m - v) : ℂ)) *
        (starRingEnd ℂ) (∑ n ∈ M, b n * (ψ d₂ (ℓ n - v) : ℂ))) =
        fun v => ∑ m ∈ M, ∑ n ∈ M, b m * (ψ d₁ (ℓ m - v) : ℂ) *
          ((starRingEnd ℂ) (b n) * (ψ d₂ (ℓ n - v) : ℂ)) := by
      funext v; simp_rw [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
    rw [this]
    refine integrable_finset_sum _ fun m _ => integrable_finset_sum _ fun n _ => ?_
    refine ((ψ_int d₂ (ℓ n)).const_mul (‖b m‖ * ‖b n‖ * Real.exp d₁)).mono' ?_ ?_
    · exact (((by fun_prop : Continuous fun _ : ℝ => b m).aestronglyMeasurable.mul
        (Complex.measurable_ofReal.comp ((ψ_meas d₁).comp (measurable_const.sub measurable_id))).aestronglyMeasurable).mul
        ((by fun_prop : Continuous fun _ : ℝ => (starRingEnd ℂ) (b n)).aestronglyMeasurable.mul
        (Complex.measurable_ofReal.comp ((ψ_meas d₂).comp (measurable_const.sub measurable_id))).aestronglyMeasurable))
    · refine Filter.Eventually.of_forall fun v => ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_conj,
        Real.norm_of_nonneg (ψ_nonneg _ _), Real.norm_of_nonneg (ψ_nonneg _ _)]
      have h1 := ψ_le d₁ (ℓ m - v); have h2 := ψ_nonneg d₂ (ℓ n - v)
      have := norm_nonneg (b m); have := norm_nonneg (b n)
      calc ‖b m‖ * ψ d₁ (ℓ m - v) * (‖b n‖ * ψ d₂ (ℓ n - v))
          = ‖b m‖ * ‖b n‖ * ψ d₁ (ℓ m - v) * ψ d₂ (ℓ n - v) := by ring
        _ ≤ ‖b m‖ * ‖b n‖ * Real.exp d₁ * ψ d₂ (ℓ n - v) := by gcongr
  have hR_int : ∀ d₁ d₂ : ℝ, 0 < d₁ → 0 < d₂ →
      Integrable fun t : ℝ => ((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat d₁ t * (starRingEnd ℂ) (ψhat d₂ t)) := by
    intro d₁ d₂ hd₁ hd₂
    set B0 : ℝ := ∑ m ∈ M, ‖b m‖
    have hDbd : ∀ t, ‖D t‖ ≤ B0 := fun t => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
    refine (integrable_inv_one_add_sq.const_mul (B0 ^ 2 * ((Real.exp d₁ + 1) * (Real.exp d₂ + 1)))).mono' ?_
      (Filter.Eventually.of_forall fun t => ?_)
    · have hcD : Continuous D := continuous_finset_sum M fun m _ => by fun_prop
      have hc1 : Continuous (fun t : ℝ => ψhat d₁ t) := by
        unfold ψhat; exact Continuous.div (by fun_prop) (by fun_prop) one_add_It_ne
      have hc2 : Continuous (fun t : ℝ => (starRingEnd ℂ) (ψhat d₂ t)) :=
        Complex.continuous_conj.comp (by unfold ψhat; exact Continuous.div (by fun_prop) (by fun_prop) one_add_It_ne)
      exact ((Complex.continuous_ofReal.comp (hcD.norm.pow 2)).mul (hc1.mul hc2)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_conj]
      have h1 := ψhat_norm_le d₁ t hd₁.le; have h2 := ψhat_norm_le d₂ t hd₂.le
      have hsq' : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
      have h3 : ‖D t‖ ^ 2 ≤ B0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDbd t) 2
      have h4 : ‖ψhat d₁ t‖ * ‖ψhat d₂ t‖ ≤ (Real.exp d₁ + 1) * (Real.exp d₂ + 1) * (1 + t ^ 2)⁻¹ := by
        calc ‖ψhat d₁ t‖ * ‖ψhat d₂ t‖
            ≤ ((Real.exp d₁ + 1) / Real.sqrt (1 + t ^ 2)) * ((Real.exp d₂ + 1) / Real.sqrt (1 + t ^ 2)) := by gcongr
          _ = (Real.exp d₁ + 1) * (Real.exp d₂ + 1) * (1 + t ^ 2)⁻¹ := by rw [div_mul_div_comm, hsq', div_eq_mul_inv]
      calc ‖D t‖ ^ 2 * (‖ψhat d₁ t‖ * ‖ψhat d₂ t‖)
          ≤ B0 ^ 2 * ((Real.exp d₁ + 1) * (Real.exp d₂ + 1) * (1 + t ^ 2)⁻¹) := by gcongr
        _ = B0 ^ 2 * ((Real.exp d₁ + 1) * (Real.exp d₂ + 1)) * (1 + t ^ 2)⁻¹ := by ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, ← integral_complex_ofReal]
  have eL : (fun v => ((‖(c₁ : ℂ) * F1 v + (c₂ : ℂ) * F2 v‖ ^ 2 : ℝ) : ℂ)) =
      fun v => ((c₁ ^ 2 : ℝ) : ℂ) * (F1 v * (starRingEnd ℂ) (F1 v)) +
        ((c₁ * c₂ : ℝ) : ℂ) * (F1 v * (starRingEnd ℂ) (F2 v)) +
        ((c₂ * c₁ : ℝ) : ℂ) * (F2 v * (starRingEnd ℂ) (F1 v)) +
        ((c₂ ^ 2 : ℝ) : ℂ) * (F2 v * (starRingEnd ℂ) (F2 v)) := by
    funext v; rw [hsq, map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; ring
  have eR : (fun t => (((‖D t‖ ^ 2 * ‖(c₁ : ℂ) * ψhat δ₁ t + (c₂ : ℂ) * ψhat δ₂ t‖ ^ 2 : ℝ)) : ℂ)) =
      fun t => ((c₁ ^ 2 : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₁ t))) +
        ((c₁ * c₂ : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t))) +
        ((c₂ * c₁ : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₂ t * (starRingEnd ℂ) (ψhat δ₁ t))) +
        ((c₂ ^ 2 : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₂ t * (starRingEnd ℂ) (ψhat δ₂ t))) := by
    funext t; rw [Complex.ofReal_mul, hsq ((c₁ : ℂ) * ψhat δ₁ t + (c₂ : ℂ) * ψhat δ₂ t),
      map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; ring
  rw [eL, eR]
  have iL11 : Integrable fun v => ((c₁ ^ 2 : ℝ) : ℂ) * (F1 v * (starRingEnd ℂ) (F1 v)) := (hF_int δ₁ δ₁ hδ₁ hδ₁).const_mul _
  have iL12 : Integrable fun v => ((c₁ * c₂ : ℝ) : ℂ) * (F1 v * (starRingEnd ℂ) (F2 v)) := (hF_int δ₁ δ₂ hδ₁ hδ₂).const_mul _
  have iL21 : Integrable fun v => ((c₂ * c₁ : ℝ) : ℂ) * (F2 v * (starRingEnd ℂ) (F1 v)) := (hF_int δ₂ δ₁ hδ₂ hδ₁).const_mul _
  have iL22 : Integrable fun v => ((c₂ ^ 2 : ℝ) : ℂ) * (F2 v * (starRingEnd ℂ) (F2 v)) := (hF_int δ₂ δ₂ hδ₂ hδ₂).const_mul _
  have iL1112 : Integrable fun v => ((c₁ ^ 2 : ℝ) : ℂ) * (F1 v * (starRingEnd ℂ) (F1 v)) +
      ((c₁ * c₂ : ℝ) : ℂ) * (F1 v * (starRingEnd ℂ) (F2 v)) := iL11.add iL12
  have iL111221 : Integrable fun v => ((c₁ ^ 2 : ℝ) : ℂ) * (F1 v * (starRingEnd ℂ) (F1 v)) +
      ((c₁ * c₂ : ℝ) : ℂ) * (F1 v * (starRingEnd ℂ) (F2 v)) +
      ((c₂ * c₁ : ℝ) : ℂ) * (F2 v * (starRingEnd ℂ) (F1 v)) := iL1112.add iL21
  have iR11 : Integrable fun t => ((c₁ ^ 2 : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₁ t))) := (hR_int δ₁ δ₁ hδ₁ hδ₁).const_mul _
  have iR12 : Integrable fun t => ((c₁ * c₂ : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t))) := (hR_int δ₁ δ₂ hδ₁ hδ₂).const_mul _
  have iR21 : Integrable fun t => ((c₂ * c₁ : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₂ t * (starRingEnd ℂ) (ψhat δ₁ t))) := (hR_int δ₂ δ₁ hδ₂ hδ₁).const_mul _
  have iR22 : Integrable fun t => ((c₂ ^ 2 : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₂ t * (starRingEnd ℂ) (ψhat δ₂ t))) := (hR_int δ₂ δ₂ hδ₂ hδ₂).const_mul _
  have iR1112 : Integrable fun t => ((c₁ ^ 2 : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₁ t))) +
      ((c₁ * c₂ : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t))) := iR11.add iR12
  have iR111221 : Integrable fun t => ((c₁ ^ 2 : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₁ t))) +
      ((c₁ * c₂ : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₁ t * (starRingEnd ℂ) (ψhat δ₂ t))) +
      ((c₂ * c₁ : ℝ) : ℂ) * (((‖D t‖ ^ 2 : ℝ) : ℂ) * (ψhat δ₂ t * (starRingEnd ℂ) (ψhat δ₁ t))) := iR1112.add iR21
  rw [integral_add iL111221 iL22, integral_add iL1112 iL21,
    integral_add iL11 iL12,
    integral_add iR111221 iR22, integral_add iR1112 iR21,
    integral_add iR11 iR12,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [herm_bilinear δ₁ δ₁ hδ₁ hδ₁ M ℓ b, herm_bilinear δ₁ δ₂ hδ₁ hδ₂ M ℓ b,
    herm_bilinear δ₂ δ₁ hδ₂ hδ₁ M ℓ b, herm_bilinear δ₂ δ₂ hδ₂ hδ₂ M ℓ b]
  simp only [D]; push_cast; ring

/-! ## Part C: Bounds on `ψhat` and the difference kernel `Φ` -/

lemma norm_exp_I_sub_one_sub_I (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I‖ ≤ θ ^ 2 := by
  have hcos : |Real.cos θ - 1| ≤ θ ^ 2 / 2 := by
    have h1 := Real.cos_le_one θ
    have h2 := Real.one_sub_sq_div_two_le_cos (x := θ)
    rw [abs_le]; constructor <;> linarith
  have hsin : |Real.sin θ - θ| ≤ θ ^ 2 / 2 := by
    suffices h : ∀ u : ℝ, 0 ≤ u → |Real.sin u - u| ≤ u ^ 2 / 2 by
      rcases le_total 0 θ with h0 | h0
      · exact h θ h0
      · have := h (-θ) (by linarith)
        rw [Real.sin_neg, neg_sq] at this
        rwa [show -Real.sin θ - -θ = -(Real.sin θ - θ) by ring, abs_neg] at this
    intro u hu
    have hle : Real.sin u ≤ u := Real.sin_le hu
    rw [abs_of_nonpos (by linarith)]
    have hge : u - u ^ 2 / 2 ≤ Real.sin u := by
      have hf : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt (fun t => Real.sin t - t + t ^ 2 / 2) (Real.cos x - 1 + x) x := by
        intro x _
        have h1 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
        have h2 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
        have h3 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        exact (h1.sub h2).add h3
      have hmono : MonotoneOn (fun t => Real.sin t - t + t ^ 2 / 2) (Set.Icc 0 u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
        · exact (by fun_prop : Continuous fun t : ℝ => Real.sin t - t + t ^ 2 / 2).continuousOn
        · exact fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hf x (interior_subset hx)).deriv]
          have hx0 : 0 ≤ x := (interior_subset hx).1
          have h1 : 1 - Real.cos x ≤ x := by
            by_cases hx1 : x ≤ 2
            · have := Real.one_sub_sq_div_two_le_cos (x := x); nlinarith
            · have := Real.neg_one_le_cos x; linarith
          linarith
      have := hmono (Set.left_mem_Icc.2 hu) (Set.right_mem_Icc.2 hu) hu
      simp at this; linarith
    linarith
  have hre : (Complex.exp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I).re = Real.cos θ - 1 := by
    rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : (Complex.exp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I).im = Real.sin θ - θ := by
    rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.norm_def, Complex.normSq_apply, hre, him]
  have hsq1 : (Real.cos θ - 1) ^ 2 ≤ (θ ^ 2 / 2) ^ 2 := by
    rw [← sq_abs (Real.cos θ - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
  have hsq2 : (Real.sin θ - θ) ^ 2 ≤ (θ ^ 2 / 2) ^ 2 := by
    rw [← sq_abs (Real.sin θ - θ)]; exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  calc Real.sqrt ((Real.cos θ - 1) * (Real.cos θ - 1) + (Real.sin θ - θ) * (Real.sin θ - θ))
      ≤ Real.sqrt ((θ ^ 2) ^ 2) := by
        apply Real.sqrt_le_sqrt; nlinarith
    _ = θ ^ 2 := Real.sqrt_sq (sq_nonneg θ)

lemma ψhat_norm_sub_one (δ t : ℝ) (hδ : 0 < δ) :
    ‖ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ) - 1‖ ≤ 2 * Real.exp δ * δ * |t| := by
  have heδ : 0 < Real.exp δ - 1 := by linarith [Real.add_one_lt_exp hδ.ne']
  have heδ' : ((Real.exp δ - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast heδ.ne'
  have hden := one_add_It_ne t
  have hident : ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ) - 1 =
      ((Real.exp δ : ℂ) * (Complex.exp (((δ * t : ℝ) : ℂ) * I) - 1 - ((δ * t : ℝ) : ℂ) * I) +
        Complex.I * (t : ℂ) * (((Real.exp δ * δ - (Real.exp δ - 1) : ℝ) : ℂ))) /
      (((Real.exp δ - 1 : ℝ) : ℂ) * (1 + Complex.I * (t : ℂ))) := by
    unfold ψhat
    have hexp : Complex.exp ((δ : ℂ) * (1 + Complex.I * (t : ℂ))) =
        (Real.exp δ : ℂ) * Complex.exp (((δ * t : ℝ) : ℂ) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; field_simp; push_cast; ring
  rw [hident, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg heδ.le]
  have hden_norm : ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ = Real.sqrt (1 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  rw [hden_norm]
  have hnum : ‖(Real.exp δ : ℂ) * (Complex.exp (((δ * t : ℝ) : ℂ) * I) - 1 - ((δ * t : ℝ) : ℂ) * I) +
      Complex.I * (t : ℂ) * (((Real.exp δ * δ - (Real.exp δ - 1) : ℝ) : ℂ))‖ ≤
      Real.exp δ * (δ * t) ^ 2 + |t| * (Real.exp δ * δ ^ 2) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos δ).le]
      exact mul_le_mul_of_nonneg_left (norm_exp_I_sub_one_sub_I (δ * t)) (Real.exp_pos δ).le
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : 0 ≤ Real.exp δ * δ - (Real.exp δ - 1) := by
        have := Real.add_one_le_exp (-δ)
        have h2 : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos δ]
      have h2 : Real.exp δ * δ - (Real.exp δ - 1) ≤ Real.exp δ * δ ^ 2 := by
        have h3 : Real.exp δ - 1 ≥ δ := by linarith [Real.add_one_le_exp δ]
        have h4 : Real.exp δ - 1 ≤ δ * Real.exp δ := by linarith
        nlinarith [Real.exp_pos δ]
      rw [abs_of_nonneg h1]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
  have hge : δ ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
  have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1_le : 1 ≤ Real.sqrt (1 + t ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg t])
  have ht_le : |t| ≤ Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  have ht2_le : t ^ 2 ≤ |t| * Real.sqrt (1 + t ^ 2) := by
    calc t ^ 2 = |t| * |t| := by rw [← sq_abs t, sq]
      _ ≤ |t| * Real.sqrt (1 + t ^ 2) := mul_le_mul_of_nonneg_left ht_le (abs_nonneg t)
  rw [div_le_iff₀ (mul_pos heδ hsq_pos)]
  calc ‖(Real.exp δ : ℂ) * (Complex.exp (((δ * t : ℝ) : ℂ) * I) - 1 - ((δ * t : ℝ) : ℂ) * I) +
        Complex.I * (t : ℂ) * (((Real.exp δ * δ - (Real.exp δ - 1) : ℝ) : ℂ))‖
      ≤ Real.exp δ * (δ * t) ^ 2 + |t| * (Real.exp δ * δ ^ 2) := hnum
    _ = Real.exp δ * δ ^ 2 * (t ^ 2 + |t|) := by ring
    _ ≤ Real.exp δ * δ ^ 2 * (|t| * Real.sqrt (1 + t ^ 2) + |t| * Real.sqrt (1 + t ^ 2)) := by
        gcongr; nlinarith
    _ = 2 * Real.exp δ * δ * |t| * (δ * Real.sqrt (1 + t ^ 2)) := by ring
    _ ≤ 2 * Real.exp δ * δ * |t| * ((Real.exp δ - 1) * Real.sqrt (1 + t ^ 2)) := by gcongr

lemma ψhat_norm_sq_eq (δ t : ℝ) :
    ‖ψhat δ t‖ ^ 2 = ((Real.exp δ - 1) ^ 2 + 2 * Real.exp δ * (1 - Real.cos (δ * t))) / (1 + t ^ 2) := by
  unfold ψhat
  rw [norm_div, div_pow]
  have hden : ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 = 1 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [hden]
  congr 1
  have hexp : Complex.exp ((δ : ℂ) * (1 + Complex.I * (t : ℂ))) =
      (Real.exp δ : ℂ) * (Real.cos (δ * t) + Real.sin (δ * t) * I) := by
    have : (δ : ℂ) * (1 + Complex.I * (t : ℂ)) = (δ : ℂ) + ((δ * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp, Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, one_re, one_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
  have hcs := Real.cos_sq_add_sin_sq (δ * t)
  nlinarith [sq_nonneg (Real.exp δ), hcs]

lemma ψhat_div_norm_sq_le_one (δ t : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ)‖ ^ 2 ≤ 9 := by
  have heδ : 0 < Real.exp δ - 1 := by linarith [Real.add_one_lt_exp hδ.ne']
  have hge : δ ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
  have hE : Real.exp δ ≤ 3 := by
    have := Real.exp_le_exp.2 hδ1
    linarith [Real.exp_one_lt_d9]
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg heδ.le, ψhat_norm_sq_eq]
  have h1 : Real.exp δ - 1 ≤ δ * Real.exp δ := by
    have := Real.add_one_le_exp (-δ)
    have h2 : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos δ]
  have hc : 1 - Real.cos (δ * t) ≤ (δ * t) ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := δ * t); linarith
  have hnum : ((Real.exp δ - 1) ^ 2 + 2 * Real.exp δ * (1 - Real.cos (δ * t))) / (1 + t ^ 2) ≤
      Real.exp δ ^ 2 * δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hE1 : 1 ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have hsq : (Real.exp δ - 1) ^ 2 ≤ (δ * Real.exp δ) ^ 2 := pow_le_pow_left₀ heδ.le h1 2
    nlinarith [sq_nonneg (δ * t), sq_nonneg δ, Real.exp_pos δ]
  rw [div_le_iff₀ (sq_pos_of_pos heδ)]
  calc ((Real.exp δ - 1) ^ 2 + 2 * Real.exp δ * (1 - Real.cos (δ * t))) / (1 + t ^ 2)
      ≤ Real.exp δ ^ 2 * δ ^ 2 := hnum
    _ ≤ 3 ^ 2 * (Real.exp δ - 1) ^ 2 := by gcongr
    _ = 9 * (Real.exp δ - 1) ^ 2 := by ring

lemma ψhat_div_norm_sq_le_inv (δ t : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : t ≠ 0) :
    ‖ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ)‖ ^ 2 ≤ 16 / (δ ^ 2 * t ^ 2) := by
  have heδ : 0 < Real.exp δ - 1 := by linarith [Real.add_one_lt_exp hδ.ne']
  have hge : δ ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
  have hE : Real.exp δ ≤ 3 := by
    have := Real.exp_le_exp.2 hδ1
    linarith [Real.exp_one_lt_d9]
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg heδ.le]
  have h1 := ψhat_norm_le δ t hδ.le
  have h2 : ‖ψhat δ t‖ ^ 2 ≤ (Real.exp δ + 1) ^ 2 / (1 + t ^ 2) := by
    calc ‖ψhat δ t‖ ^ 2 ≤ ((Real.exp δ + 1) / Real.sqrt (1 + t ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (Real.exp δ + 1) ^ 2 / (1 + t ^ 2) := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have h3 : (Real.exp δ + 1) ^ 2 / (1 + t ^ 2) ≤ 16 / t ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) ht2]
    have hsq : (Real.exp δ + 1) ^ 2 ≤ 16 := by nlinarith [Real.exp_pos δ]
    nlinarith [ht2]
  have h4 : ‖ψhat δ t‖ ^ 2 ≤ 16 / t ^ 2 := le_trans h2 h3
  rw [div_le_div_iff₀ (sq_pos_of_pos heδ) (by positivity)]
  calc ‖ψhat δ t‖ ^ 2 * (δ ^ 2 * t ^ 2)
      ≤ (16 / t ^ 2) * (δ ^ 2 * t ^ 2) := by gcongr
    _ = 16 * δ ^ 2 := by field_simp
    _ ≤ 16 * (Real.exp δ - 1) ^ 2 := by gcongr

lemma ψhat_norm_sq_lower (δ t : ℝ) (hδ : 0 < δ) (ht : |δ * t| ≤ 1) :
    δ ^ 2 / 4 ≤ ‖ψhat δ t‖ ^ 2 := by
  rw [ψhat_norm_sq_eq]
  have hge : δ ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
  have hE1 : 1 ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have hcos : 1 - Real.cos (δ * t) ≥ (δ * t) ^ 2 / 8 := by
    have htrig : 1 - Real.cos (δ * t) = 2 * Real.sin (δ * t / 2) ^ 2 := by
      have := Real.cos_two_mul (δ * t / 2)
      have hcs := Real.cos_sq_add_sin_sq (δ * t / 2)
      rw [show 2 * (δ * t / 2) = δ * t by ring] at this
      linarith
    rw [htrig]
    set u := |δ * t| / 2
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 / 2 := by simp only [u]; linarith
    have hsin : u / 2 ≤ Real.sin u := by
      by_cases h0 : u = 0
      · simp [h0]
      · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
        have := Real.sin_gt_sub_cube hup
        nlinarith [sq_nonneg u]
    have hsq : Real.sin (δ * t / 2) ^ 2 = Real.sin u ^ 2 := by
      rcases le_total 0 (δ * t) with h | h
      · simp [u, abs_of_nonneg h]
      · simp [u, abs_of_nonpos h, neg_div, Real.sin_neg]
    rw [hsq]
    have hpow : (u / 2) ^ 2 ≤ Real.sin u ^ 2 := pow_le_pow_left₀ (by positivity) hsin 2
    have hu2 : (δ * t) ^ 2 = (2 * u) ^ 2 := by
      simp only [u]; rw [mul_div_cancel₀ _ (by norm_num), sq_abs]
    nlinarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have hsq : δ ^ 2 ≤ (Real.exp δ - 1) ^ 2 := pow_le_pow_left₀ hδ.le hge 2
  nlinarith [sq_nonneg (δ * t)]

/-! ## Part D: Small-`t` L² bound `∫_{-T₀}^{T₀} ‖D(t)‖² dt ≤ 384 π` -/

noncomputable def Wsum (M : Finset ℕ) (a : ℕ → ℂ) (δ y : ℝ) : ℂ :=
  ∑ m ∈ M, a m * (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp δ then 1 else 0)

lemma Wsum_eq (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (a : ℕ → ℂ) (δ y : ℝ) (hy : 0 < y) :
    Wsum M a δ y = (y : ℂ) * ∑ m ∈ M, (a m / (m : ℂ)) * (ψ δ (Real.log m - Real.log y) : ℂ) := by
  unfold Wsum; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hM m hm
  have hiff : (y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp δ) ↔
      (0 ≤ Real.log m - Real.log y ∧ Real.log m - Real.log y ≤ δ) := by
    have hl : Real.log (y * Real.exp δ) = Real.log y + δ := by
      rw [Real.log_mul hy.ne' (Real.exp_pos δ).ne', Real.log_exp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨sub_nonneg.2 (Real.log_le_log hy h1), ?_⟩
      have := Real.log_le_log hm0 h2; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨(Real.log_le_log_iff hy hm0).1 (by linarith), ?_⟩
      exact (Real.log_le_log_iff hm0 (by positivity)).1 (by linarith)
  unfold ψ; rw [Set.indicator_apply]; simp only [Set.mem_Icc]
  by_cases h : y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp δ
  · rw [if_pos h, if_pos (hiff.1 h), Real.exp_sub, Real.exp_log hm0, Real.exp_log hy]
    have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    push_cast; field_simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]; simp

lemma nat_card_Icc_real (A B : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) :
    ((Finset.Icc ⌈A⌉₊ ⌊B⌋₊).card : ℝ) ≤ B - A + 1 := by
  rw [Nat.card_Icc]
  by_cases h : ⌈A⌉₊ ≤ ⌊B⌋₊ + 1
  · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
    have h1 : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (le_trans hA hAB)
    have h2 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    linarith
  · push_neg at h
    have : ⌊B⌋₊ + 1 - ⌈A⌉₊ = 0 := Nat.sub_eq_zero_of_le h.le
    rw [this, Nat.cast_zero]; linarith

theorem small_t_L2_bound (X T₀ : ℝ) (hX : 10 ≤ X) (hT₀ : 1 ≤ T₀) (hT₀X : T₀ ≤ X / 4)
    (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) :
    let M := Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊
    ∫ t in (-T₀)..T₀, ‖∑ m ∈ M, (a m / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤
      384 * Real.pi := by
  intro M
  set δ := 1 / T₀ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; exact hT₀
  set b : ℕ → ℂ := fun m => a m / (m : ℂ)
  set F : ℝ → ℂ := fun v => ∑ m ∈ M, b m * (ψ δ (Real.log m - v) : ℂ)
  set D : ℝ → ℂ := fun t => ∑ m ∈ M, b m * Complex.exp (↑(-(t * Real.log m)) * I)
  have hMpos : ∀ m ∈ M, 0 < m := fun m hm => by
    have : (X : ℝ) ≤ m := le_trans (Nat.le_ceil X) (by exact_mod_cast (Finset.mem_Icc.1 hm).1)
    exact_mod_cast (by linarith : (0 : ℝ) < m)
  have hpl := herm_comb δ δ hδ0 hδ0 1 0 M (fun m => Real.log m) b
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hpl
  -- Upper bound on ∫ v, ‖F v‖²
  have hFsupp : ∀ v : ℝ, v ∉ Icc (Real.log X - δ) (Real.log (4 * X)) → F v = 0 := by
    intro v hv
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm1 : X ≤ (m : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast (Finset.mem_Icc.1 hm).1)
    have hm2 : (m : ℝ) ≤ 4 * X := le_trans (by exact_mod_cast (Finset.mem_Icc.1 hm).2) (Nat.floor_le (by linarith))
    have hl1 : Real.log X ≤ Real.log m := Real.log_le_log (by linarith) hm1
    have hl2 : Real.log m ≤ Real.log (4 * X) := Real.log_le_log (by exact_mod_cast hMpos m hm) hm2
    have hnot : Real.log m - v ∉ Icc 0 δ := by
      intro hmem; apply hv; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    simp [ψ, Set.indicator_of_notMem hnot]
  have hFbd : ∀ v ∈ Icc (Real.log X - δ) (Real.log (4 * X)), ‖F v‖ ≤ 4 * δ := by
    intro v hv
    set y := Real.exp v
    have hy : 0 < y := Real.exp_pos v
    have hW := Wsum_eq M hMpos a δ y hy
    rw [Real.log_exp] at hW
    have hFy : ‖F v‖ = ‖Wsum M a δ y‖ / y := by
      rw [hW, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_div_cancel_left₀ _ hy.ne']
    rw [hFy, div_le_iff₀ hy]
    have hWle : ‖Wsum M a δ y‖ ≤ ((Finset.Icc ⌈y⌉₊ ⌊y * Real.exp δ⌋₊).card : ℝ) := by
      unfold Wsum
      calc ‖∑ m ∈ M, a m * (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp δ then 1 else 0)‖
          ≤ ∑ m ∈ M, ‖a m * (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp δ then 1 else 0)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ M, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp δ then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun m _ => ?_
            split_ifs
            · rw [mul_one]; exact ha m
            · simp
        _ = ((M.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp δ)).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ ((Finset.Icc ⌈y⌉₊ ⌊y * Real.exp δ⌋₊).card : ℝ) := by
            exact_mod_cast Finset.card_le_card fun m hm => by
              rw [Finset.mem_filter] at hm
              exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hm.2.1, (Nat.le_floor_iff (by positivity)).2 hm.2.2⟩
    have hcard := nat_card_Icc_real y (y * Real.exp δ) hy.le (by nlinarith [Real.add_one_le_exp δ])
    have he1 : Real.exp δ - 1 ≤ 3 * δ := by
      have h1 : Real.exp δ - 1 ≤ δ * Real.exp δ := by
        have := Real.add_one_le_exp (-δ)
        have h2 : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos δ]
      have h2 : Real.exp δ ≤ 3 := le_trans (Real.exp_le_exp.2 hδ1) (by linarith [Real.exp_one_lt_d9])
      nlinarith
    have hyX : X / 3 ≤ y := by
      have : Real.exp (Real.log X - δ) ≤ y := Real.exp_le_exp.2 hv.1
      rw [Real.exp_sub, Real.exp_log (by linarith)] at this
      have h2 : Real.exp δ ≤ 3 := le_trans (Real.exp_le_exp.2 hδ1) (by linarith [Real.exp_one_lt_d9])
      calc X / 3 ≤ X / Real.exp δ := div_le_div_of_nonneg_left (by linarith) (Real.exp_pos δ) h2
        _ ≤ y := this
    have h1yδ : 1 ≤ y * δ := by
      rw [hδ]; rw [mul_one_div, one_le_div (by linarith)]; linarith
    nlinarith
  have hL_le : ∫ v, ‖F v‖ ^ 2 ≤ 48 * δ ^ 2 := by
    set I := Icc (Real.log X - δ) (Real.log (4 * X))
    have hIeq : (fun v => ‖F v‖ ^ 2) = I.indicator (fun v => ‖F v‖ ^ 2) := by
      funext v; rw [Set.indicator_apply]; split_ifs with h
      · rfl
      · simp [hFsupp v h]
    rw [hIeq, integral_indicator measurableSet_Icc]
    have hFmeas : Measurable F := Finset.measurable_sum M fun m _ =>
      measurable_const.mul (Complex.measurable_ofReal.comp ((ψ_meas δ).comp (measurable_const.sub measurable_id)))
    have hFint : IntegrableOn (fun v => ‖F v‖ ^ 2) I := by
      refine (integrableOn_const (C := (4 * δ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        (hFmeas.norm.pow_const 2).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun v hv => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hFbd v hv) 2
    have hle : ∫ v in I, ‖F v‖ ^ 2 ≤ ∫ _ in I, (4 * δ) ^ 2 :=
      setIntegral_mono_on hFint (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
        fun v hv => pow_le_pow_left₀ (norm_nonneg _) (hFbd v hv) 2
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc] at hle
    have hlen : Real.log (4 * X) - (Real.log X - δ) ≤ 3 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have hlog4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith
        exact (Real.log_le_iff_le_exp (by norm_num)).2 this
      linarith
    have hlen0 : 0 ≤ Real.log (4 * X) - (Real.log X - δ) := by
      have : Real.log X ≤ Real.log (4 * X) := Real.log_le_log (by linarith) (by linarith)
      linarith
    rw [ENNReal.toReal_ofReal hlen0] at hle
    nlinarith
  -- Lower bound on right-hand side of hpl
  have hRint : Integrable fun t => ‖D t‖ ^ 2 * ‖ψhat δ t‖ ^ 2 := by
    set B0 : ℝ := ∑ m ∈ M, ‖b m‖
    have hDbd : ∀ t, ‖D t‖ ≤ B0 := fun t => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
    refine (integrable_inv_one_add_sq.const_mul (B0 ^ 2 * (Real.exp δ + 1) ^ 2)).mono' ?_
      (Filter.Eventually.of_forall fun t => ?_)
    · have hcD : Continuous D := continuous_finset_sum M fun m _ => by fun_prop
      have hcψ : Continuous (fun t : ℝ => ψhat δ t) := by
        unfold ψhat; exact Continuous.div (by fun_prop) (by fun_prop) one_add_It_ne
      exact ((hcD.norm.pow 2).mul (hcψ.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have h1 : ‖D t‖ ^ 2 ≤ B0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDbd t) 2
      have h2 : ‖ψhat δ t‖ ^ 2 ≤ (Real.exp δ + 1) ^ 2 * (1 + t ^ 2)⁻¹ := by
        calc ‖ψhat δ t‖ ^ 2 ≤ ((Real.exp δ + 1) / Real.sqrt (1 + t ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (ψhat_norm_le δ t hδ0.le) 2
          _ = (Real.exp δ + 1) ^ 2 * (1 + t ^ 2)⁻¹ := by
              rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
      calc ‖D t‖ ^ 2 * ‖ψhat δ t‖ ^ 2 ≤ B0 ^ 2 * ((Real.exp δ + 1) ^ 2 * (1 + t ^ 2)⁻¹) := by gcongr
        _ = B0 ^ 2 * (Real.exp δ + 1) ^ 2 * (1 + t ^ 2)⁻¹ := by ring
  have hR_ge : (δ ^ 2 / 4) * ∫ t in (-T₀)..T₀, ‖D t‖ ^ 2 ≤ ∫ t, ‖D t‖ ^ 2 * ‖ψhat δ t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
    have hDcont : Continuous fun t => ‖D t‖ ^ 2 := (continuous_finset_sum M fun m _ => by fun_prop).norm.pow 2
    calc ∫ t in Ioc (-T₀) T₀, (δ ^ 2 / 4) * ‖D t‖ ^ 2
        ≤ ∫ t in Ioc (-T₀) T₀, ‖D t‖ ^ 2 * ‖ψhat δ t‖ ^ 2 := by
          refine setIntegral_mono_on ((hDcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
            hRint.integrableOn measurableSet_Ioc fun t ht => ?_
          have ht' : |δ * t| ≤ 1 := by
            rw [abs_mul, abs_of_pos hδ0, hδ, one_div, inv_mul_le_iff₀ (by linarith), mul_one, abs_le]
            exact ⟨ht.1.le, ht.2⟩
          have hlo := ψhat_norm_sq_lower δ t hδ0 ht'
          nlinarith [sq_nonneg ‖D t‖]
      _ ≤ ∫ t, ‖D t‖ ^ 2 * ‖ψhat δ t‖ ^ 2 :=
          setIntegral_le_integral hRint (Filter.Eventually.of_forall fun t => by positivity)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcomb : (1 / (2 * Real.pi)) * ((δ ^ 2 / 4) * ∫ t in (-T₀)..T₀, ‖D t‖ ^ 2) ≤ 48 * δ ^ 2 := by
    calc (1 / (2 * Real.pi)) * ((δ ^ 2 / 4) * ∫ t in (-T₀)..T₀, ‖D t‖ ^ 2)
        ≤ (1 / (2 * Real.pi)) * ∫ t, ‖D t‖ ^ 2 * ‖ψhat δ t‖ ^ 2 := by gcongr
      _ = ∫ v, ‖F v‖ ^ 2 := hpl.symm
      _ ≤ 48 * δ ^ 2 := hL_le
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  have hfin : δ ^ 2 * (∫ t in (-T₀)..T₀, ‖D t‖ ^ 2) ≤ δ ^ 2 * (384 * Real.pi) := by
    have := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 8 * Real.pi)
    have hL' : 8 * Real.pi * (1 / (2 * Real.pi) * (δ ^ 2 / 4 * ∫ t in (-T₀)..T₀, ‖D t‖ ^ 2)) =
        δ ^ 2 * ∫ t in (-T₀)..T₀, ‖D t‖ ^ 2 := by field_simp; ring
    have hR' : 8 * Real.pi * (48 * δ ^ 2) = δ ^ 2 * (384 * Real.pi) := by ring
    linarith
  exact le_of_mul_le_mul_left hfin hδ2

/-! ## Part E: Dyadic tail and integral bound for `|Φ(δ, δ₃; t)|²` -/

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
          · have ht0 : 0 < t := lt_of_lt_of_le hak0 ht.1
            apply mul_le_mul_of_nonneg_left _ (hg0 t)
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
    have hle : a k ≤ a (k + 1) := by simp only [ha]; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]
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

lemma cpow_conv (m : ℕ) (hm : 0 < m) (t : ℝ) :
    (m : ℂ) ^ (-(1 + Complex.I * t)) = 1 / (m : ℂ) * Complex.exp (↑(-(t * Real.log m)) * I) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hlog : Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_log (Nat.cast_nonneg m)]
  rw [Complex.cpow_def_of_ne_zero hm0, hlog]
  have : ((Real.log m : ℝ) : ℂ) * -(1 + Complex.I * t) = -((Real.log m : ℝ) : ℂ) + ↑(-(t * Real.log m)) * I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hm)]
  push_cast; ring

lemma Dfun_even (M : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-((-t) * Real.log m)) * I)‖ ^ 2 =
      ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 := by
  have hconj : ∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-((-t) * Real.log m)) * I) =
      (starRingEnd ℂ) (∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_div₀, Complex.conj_ofReal, map_natCast, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  rw [hconj, Complex.norm_conj]

/-- Main spectral bound for the difference kernel `Φ(δ, δ₃; t)` when `a` is real. -/
theorem diff_spectral_bound (M : Finset ℕ) (a : ℕ → ℝ) (T₀ H B δ δ₃ : ℝ)
    (hT₀ : 1 ≤ T₀) (hT₀H : T₀ ≤ H) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ₃ : 0 < δ₃) (hδ₃1 : δ₃ ≤ 1) (hδle : δ ≤ 4 * δ₃)
    (hHδ : 1 ≤ 6 * δ * H) (hHδ₃ : 1 ≤ δ₃ * H)
    (hsmall : ∫ t in (-T₀)..T₀, ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤ 384 * Real.pi)
    (hB : ∀ T : ℝ, H ≤ T → H / T * ∫ t in T..(2 * T),
      ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤ B) :
    ∫ t, ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 *
        ‖((Real.exp δ - 1)⁻¹ : ℂ) * ψhat δ t + (-((Real.exp δ₃ - 1)⁻¹) : ℂ) * ψhat δ₃ t‖ ^ 2 ≤
      900 * (T₀ * δ₃) ^ 2 * (384 * Real.pi) +
        72 * (∫ t in T₀..H, ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2) +
        4736 * B := by
  set f : ℝ → ℝ := fun t => ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2
  set w : ℝ → ℝ := fun t => ‖((Real.exp δ - 1)⁻¹ : ℂ) * ψhat δ t + (-((Real.exp δ₃ - 1)⁻¹) : ℂ) * ψhat δ₃ t‖ ^ 2
  have hf0 : ∀ t, 0 ≤ f t := fun t => sq_nonneg _
  have hfc : Continuous f := (continuous_finset_sum M fun m _ => by fun_prop).norm.pow 2
  have hfeven : ∀ t, f (-t) = f t := fun t => Dfun_even M a t
  set F0 : ℝ := (∑ m ∈ M, ‖(a m : ℂ) / (m : ℂ)‖) ^ 2
  have hfb : ∀ t, f t ≤ F0 := fun t => by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)) 2
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw0 : ∀ t, 0 ≤ w t := fun t => sq_nonneg _
  have hwc : Continuous w := by
    have hc1 : Continuous (fun t : ℝ => ψhat δ t) := by
      unfold ψhat; exact Continuous.div (by fun_prop) (by fun_prop) one_add_It_ne
    have hc2 : Continuous (fun t : ℝ => ψhat δ₃ t) := by
      unfold ψhat; exact Continuous.div (by fun_prop) (by fun_prop) one_add_It_ne
    exact ((continuous_const.mul hc1).add (continuous_const.mul hc2)).norm.pow 2
  have hw_eq : ∀ t, w t = ‖ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ) - ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ)‖ ^ 2 := by
    intro t; unfold w; congr 2; push_cast; ring
  have hw_le_36 : ∀ t, w t ≤ 36 := by
    intro t; rw [hw_eq]
    have h1 := ψhat_div_norm_sq_le_one δ t hδ hδ1
    have h2 := ψhat_div_norm_sq_le_one δ₃ t hδ₃ hδ₃1
    have h3 : ‖ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ) - ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ)‖ ^ 2 ≤
        2 * ‖ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ)‖ ^ 2 + 2 * ‖ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ)‖ ^ 2 := by
      have hn := norm_sub_le (ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ)) (ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ)‖ - ‖ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ)‖)]
    linarith
  have hw_le_inv : ∀ t, t ≠ 0 → w t ≤ 1184 * (H ^ 2 / t ^ 2) := by
    intro t ht; rw [hw_eq]
    have h1 := ψhat_div_norm_sq_le_inv δ t hδ hδ1 ht
    have h2 := ψhat_div_norm_sq_le_inv δ₃ t hδ₃ hδ₃1 ht
    have h3 : ‖ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ) - ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ)‖ ^ 2 ≤
        2 * ‖ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ)‖ ^ 2 + 2 * ‖ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ)‖ ^ 2 := by
      have hn := norm_sub_le (ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ)) (ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ)‖ - ‖ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ)‖)]
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hd1 : 1 / δ ^ 2 ≤ 36 * H ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hδ)]; nlinarith
    have hd2 : 1 / δ₃ ^ 2 ≤ H ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hδ₃)]; nlinarith
    have h1' : 16 / (δ ^ 2 * t ^ 2) ≤ 576 * (H ^ 2 / t ^ 2) := by
      rw [show 16 / (δ ^ 2 * t ^ 2) = 16 * (1 / δ ^ 2) / t ^ 2 by ring,
        show 576 * (H ^ 2 / t ^ 2) = 16 * (36 * H ^ 2) / t ^ 2 by ring]
      gcongr
    have h2' : 16 / (δ₃ ^ 2 * t ^ 2) ≤ 16 * (H ^ 2 / t ^ 2) := by
      rw [show 16 / (δ₃ ^ 2 * t ^ 2) = 16 * (1 / δ₃ ^ 2) / t ^ 2 by ring,
        show 16 * (H ^ 2 / t ^ 2) = 16 * H ^ 2 / t ^ 2 by ring]
      gcongr
    linarith
  have hw_small : ∀ t, |t| ≤ T₀ → w t ≤ 900 * (T₀ * δ₃) ^ 2 := by
    intro t ht; rw [hw_eq]
    have hsub : ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ) - ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ) =
        (ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ) - 1) - (ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ) - 1) := by ring
    rw [hsub]
    have h1 := ψhat_norm_sub_one δ t hδ
    have h2 := ψhat_norm_sub_one δ₃ t hδ₃
    have hE1 : Real.exp δ ≤ 3 := le_trans (Real.exp_le_exp.2 hδ1) (by linarith [Real.exp_one_lt_d9])
    have hE2 : Real.exp δ₃ ≤ 3 := le_trans (Real.exp_le_exp.2 hδ₃1) (by linarith [Real.exp_one_lt_d9])
    have h3 : ‖(ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ) - 1) - (ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ) - 1)‖ ≤
        30 * (T₀ * δ₃) := by
      calc ‖(ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ) - 1) - (ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ) - 1)‖
          ≤ ‖ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ) - 1‖ + ‖ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ) - 1‖ := norm_sub_le _ _
        _ ≤ 2 * Real.exp δ * δ * |t| + 2 * Real.exp δ₃ * δ₃ * |t| := add_le_add h1 h2
        _ ≤ 2 * 3 * (4 * δ₃) * T₀ + 2 * 3 * δ₃ * T₀ := by gcongr
        _ = 30 * (T₀ * δ₃) := by ring
    calc ‖(ψhat δ t / ((Real.exp δ - 1 : ℝ) : ℂ) - 1) - (ψhat δ₃ t / ((Real.exp δ₃ - 1 : ℝ) : ℂ) - 1)‖ ^ 2
        ≤ (30 * (T₀ * δ₃)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = 900 * (T₀ * δ₃) ^ 2 := by ring
  have hint : Integrable fun t => f t * w t := by
    have hH1 : 1 ≤ H := le_trans hT₀ hT₀H
    refine (integrable_inv_one_add_sq.const_mul (F0 * (36 + 1184 * H ^ 2))).mono'
      (hfc.mul hwc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 t) (hw0 t))]
    have hw_bd : w t ≤ (36 + 1184 * H ^ 2) * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      by_cases ht1 : |t| ≤ 1
      · have h1 := hw_le_36 t
        have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t, ht1]
        nlinarith [sq_nonneg H]
      · push_neg at ht1
        have ht0 : t ≠ 0 := fun h => by simp [h] at ht1; linarith
        have h1 := hw_le_inv t ht0
        have ht2 : 1 < t ^ 2 := by nlinarith [sq_abs t]
        have h2 : w t * t ^ 2 ≤ 1184 * H ^ 2 := by
          have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ t ^ 2)
          rwa [mul_div_assoc', div_mul_cancel₀ _ (by positivity)] at this
        have h3 := hw_le_36 t
        nlinarith
    calc f t * w t ≤ F0 * ((36 + 1184 * H ^ 2) * (1 + t ^ 2)⁻¹) := by gcongr; exact hfb t
      _ = F0 * (36 + 1184 * H ^ 2) * (1 + t ^ 2)⁻¹ := by ring
  -- Split ℝ into (-∞, -H], (-H, -T₀], (-T₀, T₀], (T₀, H], (H, ∞)
  have hsplit : ∫ t, f t * w t =
      (∫ t in Iic (-H), f t * w t) + (∫ t in Ioc (-H) (-T₀), f t * w t) +
      (∫ t in Ioc (-T₀) T₀, f t * w t) + (∫ t in Ioc T₀ H, f t * w t) +
      (∫ t in Ioi H, f t * w t) := by
    have h1 := setIntegral_union (t := Ioc (-H) (-T₀)) (Iic_disjoint_Ioc (le_refl (-H))) measurableSet_Ioc hint.integrableOn hint.integrableOn
    rw [Iic_union_Ioc_eq_Iic (by linarith)] at h1
    have h2 := setIntegral_union (t := Ioc (-T₀) T₀) (Iic_disjoint_Ioc (le_refl (-T₀))) measurableSet_Ioc hint.integrableOn hint.integrableOn
    rw [Iic_union_Ioc_eq_Iic (by linarith)] at h2
    have h3 := setIntegral_union (t := Ioc T₀ H) (Iic_disjoint_Ioc (le_refl T₀)) measurableSet_Ioc hint.integrableOn hint.integrableOn
    rw [Iic_union_Ioc_eq_Iic (by linarith)] at h3
    have h4 := setIntegral_union (Set.Iic_disjoint_Ioi (le_refl H)) measurableSet_Ioi hint.integrableOn hint.integrableOn
    rw [Iic_union_Ioi, Measure.restrict_univ] at h4
    linarith
  have hB' : ∀ T : ℝ, H ≤ T → ∫ t in T..(2 * T), f t ≤ B * (T / H) := by
    intro T hT
    have hH0 : 0 < H := by linarith
    have hT0 : 0 < T := by linarith
    have := hB T hT
    rw [div_mul_eq_mul_div, div_le_iff₀ hT0] at this
    rw [mul_div_assoc', le_div_iff₀ hH0]; linarith
  -- Piece 1: (H, ∞)
  have hp5 : ∫ t in Ioi H, f t * w t ≤ 2368 * B := by
    have htail := one_sided_tail f hf0 hfc F0 hfb H B (by linarith) hB'
    have hti : IntegrableOn (fun t => f t * (H ^ 2 / t ^ 2)) (Ioi H) := by
      have h2 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi H) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
      refine (h2.const_mul (F0 * H ^ 2)).mono'
        (hfc.measurable.mul (measurable_const.div (measurable_id.pow_const 2))).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := lt_trans (by linarith) ht
      rw [Real.norm_of_nonneg (mul_nonneg (hf0 t) (by positivity)), Real.rpow_neg ht0.le, Real.rpow_two, div_eq_mul_inv]
      have := hfb t
      have hp : 0 ≤ H ^ 2 * (t ^ 2)⁻¹ := by positivity
      nlinarith
    calc ∫ t in Ioi H, f t * w t
        ≤ ∫ t in Ioi H, 1184 * (f t * (H ^ 2 / t ^ 2)) := by
          refine setIntegral_mono_on hint.integrableOn (hti.const_mul 1184) measurableSet_Ioi fun t ht => ?_
          have ht0 : t ≠ 0 := by linarith [Set.mem_Ioi.1 ht]
          have := hw_le_inv t ht0
          nlinarith [hf0 t]
      _ = 1184 * ∫ t in Ioi H, f t * (H ^ 2 / t ^ 2) := integral_const_mul _ _
      _ ≤ 1184 * (2 * B) := by gcongr
      _ = 2368 * B := by ring
  -- Piece 2: (-∞, -H]
  have hp1 : ∫ t in Iic (-H), f t * w t ≤ 2368 * B := by
    have htail := one_sided_tail f hf0 hfc F0 hfb H B (by linarith) hB'
    have hti : IntegrableOn (fun t => f t * (H ^ 2 / t ^ 2)) (Ioi H) := by
      have h2 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi H) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
      refine (h2.const_mul (F0 * H ^ 2)).mono'
        (hfc.measurable.mul (measurable_const.div (measurable_id.pow_const 2))).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := lt_trans (by linarith) ht
      rw [Real.norm_of_nonneg (mul_nonneg (hf0 t) (by positivity)), Real.rpow_neg ht0.le, Real.rpow_two, div_eq_mul_inv]
      have := hfb t
      have hp : 0 ≤ H ^ 2 * (t ^ 2)⁻¹ := by positivity
      nlinarith
    have heq : ∫ t in Iic (-H), f t * w t = ∫ t in Ioi H, f t * w (-t) := by
      rw [← integral_comp_neg_Ioi H (fun t => f t * w t)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [hfeven]
    rw [heq]
    calc ∫ t in Ioi H, f t * w (-t)
        ≤ ∫ t in Ioi H, 1184 * (f t * (H ^ 2 / t ^ 2)) := by
          refine setIntegral_mono_on ?_ (hti.const_mul 1184) measurableSet_Ioi fun t ht => ?_
          · have : IntegrableOn (fun t => f (-t) * w (-t)) (Ioi H) :=
              (hint.comp_neg).integrableOn
            exact this.congr_fun (fun t _ => by dsimp only; rw [hfeven]) measurableSet_Ioi
          · have ht0 : -t ≠ 0 := by linarith [Set.mem_Ioi.1 ht]
            have := hw_le_inv (-t) ht0
            rw [neg_sq] at this
            nlinarith [hf0 t]
      _ = 1184 * ∫ t in Ioi H, f t * (H ^ 2 / t ^ 2) := integral_const_mul _ _
      _ ≤ 1184 * (2 * B) := by gcongr
      _ = 2368 * B := by ring
  -- Piece 3: (-T₀, T₀]
  have hp3 : ∫ t in Ioc (-T₀) T₀, f t * w t ≤ 900 * (T₀ * δ₃) ^ 2 * (384 * Real.pi) := by
    calc ∫ t in Ioc (-T₀) T₀, f t * w t
        ≤ ∫ t in Ioc (-T₀) T₀, (900 * (T₀ * δ₃) ^ 2) * f t := by
          refine setIntegral_mono_on hint.integrableOn
            ((hfc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _) measurableSet_Ioc fun t ht => ?_
          have htab : |t| ≤ T₀ := abs_le.2 ⟨ht.1.le, ht.2⟩
          have := hw_small t htab
          nlinarith [hf0 t]
      _ = 900 * (T₀ * δ₃) ^ 2 * ∫ t in (-T₀)..T₀, f t := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith)]
      _ ≤ 900 * (T₀ * δ₃) ^ 2 * (384 * Real.pi) := by gcongr
  -- Piece 4: (T₀, H]
  have hp4 : ∫ t in Ioc T₀ H, f t * w t ≤ 36 * ∫ t in T₀..H, f t := by
    calc ∫ t in Ioc T₀ H, f t * w t
        ≤ ∫ t in Ioc T₀ H, 36 * f t := by
          refine setIntegral_mono_on hint.integrableOn
            ((hfc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _) measurableSet_Ioc fun t _ => ?_
          have := hw_le_36 t; nlinarith [hf0 t]
      _ = 36 * ∫ t in T₀..H, f t := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hT₀H]
  -- Piece 5: (-H, -T₀]
  have hp2 : ∫ t in Ioc (-H) (-T₀), f t * w t ≤ 36 * ∫ t in T₀..H, f t := by
    calc ∫ t in Ioc (-H) (-T₀), f t * w t
        ≤ ∫ t in Ioc (-H) (-T₀), 36 * f t := by
          refine setIntegral_mono_on hint.integrableOn
            ((hfc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _) measurableSet_Ioc fun t _ => ?_
          have := hw_le_36 t; nlinarith [hf0 t]
      _ = 36 * ∫ t in (-H)..(-T₀), f t := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith)]
      _ = 36 * ∫ t in T₀..H, f t := by
          congr 1
          rw [← intervalIntegral.integral_comp_neg f]
          refine intervalIntegral.integral_congr fun t _ => hfeven t
  linarith

/-! ## Part F: Normalized multiplicative windows, shift bound, and Saffari–Vaughan -/

noncomputable def Ac (M : Finset ℕ) (a : ℕ → ℂ) (x u : ℝ) : ℂ :=
  (1 / (x * u) : ℂ) * ∑ m ∈ M, a m * (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u) then 1 else 0)

noncomputable def Ao (M : Finset ℕ) (a : ℕ → ℂ) (x u : ℝ) : ℂ :=
  (1 / (x * u) : ℂ) * ∑ m ∈ M, a m * (if x < (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u) then 1 else 0)

lemma Ac_meas (M : Finset ℕ) (a : ℕ → ℂ) : Measurable (Function.uncurry (Ac M a)) := by
  have h1 : Measurable fun p : ℝ × ℝ => (1 / (p.1 * p.2) : ℂ) :=
    measurable_const.div ((Complex.measurable_ofReal.comp measurable_fst).mul
      (Complex.measurable_ofReal.comp measurable_snd))
  have h2 : Measurable fun p : ℝ × ℝ =>
      ∑ m ∈ M, a m * (if p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2) then (1 : ℂ) else 0) :=
    Finset.measurable_sum M fun m _ =>
      measurable_const.mul (Measurable.ite
        ((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_le measurable_const (measurable_fst.mul (measurable_const.add measurable_snd))))
        measurable_const measurable_const)
  exact h1.mul h2

lemma Ao_meas (M : Finset ℕ) (a : ℕ → ℂ) : Measurable (Function.uncurry (Ao M a)) := by
  have h1 : Measurable fun p : ℝ × ℝ => (1 / (p.1 * p.2) : ℂ) :=
    measurable_const.div ((Complex.measurable_ofReal.comp measurable_fst).mul
      (Complex.measurable_ofReal.comp measurable_snd))
  have h2 : Measurable fun p : ℝ × ℝ =>
      ∑ m ∈ M, a m * (if p.1 < (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2) then (1 : ℂ) else 0) :=
    Finset.measurable_sum M fun m _ =>
      measurable_const.mul (Measurable.ite
        ((measurableSet_lt measurable_fst measurable_const).inter
          (measurableSet_le measurable_const (measurable_fst.mul (measurable_const.add measurable_snd))))
        measurable_const measurable_const)
  exact h1.mul h2

lemma Ao_ae (M : Finset ℕ) (a : ℕ → ℂ) (u : ℝ) :
    (fun x => Ao M a x u) =ᵐ[volume] (fun x => Ac M a x u) := by
  have hnull : volume (⋃ m ∈ M, ({(m : ℝ)} : Set ℝ)) = 0 :=
    measure_biUnion_null_iff M.countable_toSet |>.2 fun m _ => Real.volume_singleton
  filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
  unfold Ao Ac; congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hne : x ≠ (m : ℝ) := fun h => hx (Set.mem_biUnion hm (by simp [h]))
  have : (x < (m : ℝ)) ↔ (x ≤ (m : ℝ)) := ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩
  simp only [this]

lemma Ac_eq_Wsum (M : Finset ℕ) (a : ℕ → ℂ) (x u : ℝ) (hu : 0 < u) :
    Ac M a x u = (1 / (x * (Real.exp (Real.log (1 + u)) - 1)) : ℂ) * Wsum M a (Real.log (1 + u)) x := by
  unfold Ac Wsum
  rw [Real.exp_log (by linarith)]
  congr 1; push_cast; ring

lemma Ac_bound (M : Finset ℕ) (a : ℕ → ℂ) (x u : ℝ) (hx : 0 < x) (hu : 0 < u) :
    ‖Ac M a x u‖ ≤ (∑ m ∈ M, ‖a m‖) / (x * u) := by
  unfold Ac
  rw [norm_mul, one_div, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hu.le, inv_mul_eq_div]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  split_ifs <;> simp

lemma Ao_bound (M : Finset ℕ) (a : ℕ → ℂ) (x u : ℝ) (hx : 0 < x) (hu : 0 < u) :
    ‖Ao M a x u‖ ≤ (∑ m ∈ M, ‖a m‖) / (x * u) := by
  unfold Ao
  rw [norm_mul, one_div, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hu.le, inv_mul_eq_div]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  split_ifs <;> simp

lemma Ac_meas_left (M : Finset ℕ) (a : ℕ → ℂ) (u : ℝ) : Measurable (fun x : ℝ => Ac M a x u) := by
  unfold Ac
  have h1 : Measurable fun x : ℝ => (1 / ((x : ℂ) * (u : ℂ))) :=
    measurable_const.div ((Complex.measurable_ofReal.comp measurable_id).mul measurable_const)
  have h2 : Measurable fun x : ℝ =>
      ∑ m ∈ M, a m * (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u) then (1 : ℂ) else 0) :=
    Finset.measurable_sum M fun m _ =>
      measurable_const.mul (Measurable.ite
        ((measurableSet_le measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.mul_const (1 + u))))
        measurable_const measurable_const)
  exact h1.mul h2

lemma Ac_meas_right (M : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) : Measurable (fun u : ℝ => Ac M a x u) := by
  unfold Ac
  have h1 : Measurable fun u : ℝ => (1 / ((x : ℂ) * (u : ℂ))) :=
    measurable_const.div (measurable_const.mul (Complex.measurable_ofReal.comp measurable_id))
  have h2 : Measurable fun u : ℝ =>
      ∑ m ∈ M, a m * (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u) then (1 : ℂ) else 0) :=
    Finset.measurable_sum M fun m _ =>
      measurable_const.mul (Measurable.ite
        ((measurableSet_le (measurable_const : Measurable fun _ : ℝ => x) measurable_const).inter
          (measurableSet_le measurable_const ((measurable_const : Measurable fun _ : ℝ => x).mul (measurable_const.add measurable_id))))
        measurable_const measurable_const)
  exact h1.mul h2

lemma Ao_meas_right (M : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) : Measurable (fun u : ℝ => Ao M a x u) := by
  unfold Ao
  have h1 : Measurable fun u : ℝ => (1 / ((x : ℂ) * (u : ℂ))) :=
    measurable_const.div (measurable_const.mul (Complex.measurable_ofReal.comp measurable_id))
  have h2 : Measurable fun u : ℝ =>
      ∑ m ∈ M, a m * (if x < (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u) then (1 : ℂ) else 0) :=
    Finset.measurable_sum M fun m _ =>
      measurable_const.mul (Measurable.ite
        ((measurableSet_lt (measurable_const : Measurable fun _ : ℝ => x) measurable_const).inter
          (measurableSet_le measurable_const ((measurable_const : Measurable fun _ : ℝ => x).mul (measurable_const.add measurable_id))))
        measurable_const measurable_const)
  exact h1.mul h2

lemma Ao_meas_shift (M : Finset ℕ) (a : ℕ → ℂ) (h : ℝ) :
    Measurable (Function.uncurry fun x v => Ao M a (x + h) v) := by
  have h1 : Measurable fun p : ℝ × ℝ => (1 / (((p.1 + h : ℝ) : ℂ) * (p.2 : ℂ))) :=
    measurable_const.div ((Complex.measurable_ofReal.comp (measurable_fst.add_const h)).mul
      (Complex.measurable_ofReal.comp measurable_snd))
  have h2 : Measurable fun p : ℝ × ℝ =>
      ∑ m ∈ M, a m * (if p.1 + h < (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + h) * (1 + p.2) then (1 : ℂ) else 0) :=
    Finset.measurable_sum M fun m _ =>
      measurable_const.mul (Measurable.ite
        ((measurableSet_lt (measurable_fst.add_const h) measurable_const).inter
          (measurableSet_le measurable_const ((measurable_fst.add_const h).mul (measurable_const.add measurable_snd))))
        measurable_const measurable_const)
  exact h1.mul h2

/-- Pointwise bound for the shift error `‖Ac M a (x + h) u₃ - Ac M a x u₃‖`. -/
lemma shift_error (M : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1)
    (X x h u₃ : ℝ) (hX : 10 ≤ X) (hx1 : X ≤ x) (hx2 : x ≤ 2 * X)
    (hh0 : 0 ≤ h) (hhX : h ≤ X / 2) (hu₃0 : 0 < u₃) (hu₃1 : u₃ ≤ 1)
    (h1u : 1 ≤ X * u₃) :
    ‖Ac M a (x + h) u₃ - Ac M a x u₃‖ ≤ 10 * (h / (X * u₃) + 1 / (X * u₃)) := by
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x + h := by linarith
  set S1 := ∑ m ∈ M, a m * (if x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) then 1 else 0)
  set S2 := ∑ m ∈ M, a m * (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u₃) then 1 else 0)
  have hS2_bd : ‖S2‖ ≤ x * u₃ + 1 := by
    calc ‖S2‖ ≤ ∑ m ∈ M, ‖a m * (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u₃) then 1 else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ M, (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u₃) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun m _ => ?_; split_ifs
          · rw [mul_one]; exact ha m
          · simp
      _ = ((M.filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u₃))).card : ℝ) := by rw [Finset.sum_boole]
      _ ≤ ((Finset.Icc ⌈x⌉₊ ⌊x * (1 + u₃)⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card fun m hm => by
            rw [Finset.mem_filter] at hm
            exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hm.2.1, (Nat.le_floor_iff (by positivity)).2 hm.2.2⟩
      _ ≤ x * (1 + u₃) - x + 1 := nat_card_Icc_real x (x * (1 + u₃)) hx0.le (by nlinarith)
      _ = x * u₃ + 1 := by ring
  have hdiff_bd : ‖S1 - S2‖ ≤ 3 * h + 2 := by
    have hsub : S1 - S2 = ∑ m ∈ M, a m * ((if x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) then (1 : ℂ) else 0) -
        (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u₃) then 1 else 0)) := by
      simp only [S1, S2, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hsub]
    have hpt : ∀ m ∈ M, ‖a m * ((if x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) then (1 : ℂ) else 0) -
        (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u₃) then 1 else 0))‖ ≤
        (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h then (1 : ℝ) else 0) +
        (if x * (1 + u₃) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) then 1 else 0) := by
      intro m _
      have ha1 := ha m
      by_cases h1 : x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) <;>
        by_cases h2 : x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u₃)
      · rw [if_pos h1, if_pos h2, sub_self, mul_zero, norm_zero]; positivity
      · rw [if_pos h1, if_neg h2, sub_zero, mul_one]
        have h3 : x * (1 + u₃) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) :=
          ⟨by by_contra hc; push_neg at hc; exact h2 ⟨by linarith [h1.1], hc.le⟩, h1.2⟩
        rw [if_pos h3]; linarith [show (0 : ℝ) ≤ if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h then 1 else 0 by positivity]
      · rw [if_neg h1, if_pos h2, zero_sub, mul_neg_one, norm_neg]
        have h3 : x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h :=
          ⟨h2.1, by by_contra hc; push_neg at hc; exact h1 ⟨hc.le, by nlinarith [h2.2]⟩⟩
        rw [if_pos h3]; linarith [show (0 : ℝ) ≤ if x * (1 + u₃) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) then 1 else 0 by positivity]
      · rw [if_neg h1, if_neg h2, sub_self, mul_zero, norm_zero]; positivity
    have hcard1 : ∑ m ∈ M, (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h then (1 : ℝ) else 0) ≤ h + 1 := by
      rw [Finset.sum_boole]
      calc ((M.filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h)).card : ℝ)
          ≤ ((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℝ) := by
            exact_mod_cast Finset.card_le_card fun m hm => by
              rw [Finset.mem_filter] at hm
              exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hm.2.1, (Nat.le_floor_iff (by linarith)).2 hm.2.2⟩
        _ ≤ (x + h) - x + 1 := nat_card_Icc_real x (x + h) hx0.le (by linarith)
        _ = h + 1 := by ring
    have hcard2 : ∑ m ∈ M, (if x * (1 + u₃) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) then (1 : ℝ) else 0) ≤ 2 * h + 1 := by
      rw [Finset.sum_boole]
      calc ((M.filter (fun m : ℕ => x * (1 + u₃) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃))).card : ℝ)
          ≤ ((Finset.Icc ⌈x * (1 + u₃)⌉₊ ⌊(x + h) * (1 + u₃)⌋₊).card : ℝ) := by
            exact_mod_cast Finset.card_le_card fun m hm => by
              rw [Finset.mem_filter] at hm
              exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hm.2.1, (Nat.le_floor_iff (by positivity)).2 hm.2.2⟩
        _ ≤ (x + h) * (1 + u₃) - x * (1 + u₃) + 1 := nat_card_Icc_real _ _ (by positivity) (by nlinarith)
        _ = h * (1 + u₃) + 1 := by ring
        _ ≤ 2 * h + 1 := by nlinarith
    calc ‖∑ m ∈ M, a m * ((if x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) then (1 : ℂ) else 0) -
            (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u₃) then 1 else 0))‖
        ≤ ∑ m ∈ M, ‖a m * ((if x + h ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) then (1 : ℂ) else 0) -
            (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u₃) then 1 else 0))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ M, ((if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h then (1 : ℝ) else 0) +
            (if x * (1 + u₃) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) then 1 else 0)) := Finset.sum_le_sum hpt
      _ = (∑ m ∈ M, (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h then (1 : ℝ) else 0)) +
            ∑ m ∈ M, (if x * (1 + u₃) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + h) * (1 + u₃) then (1 : ℝ) else 0) := Finset.sum_add_distrib
      _ ≤ (h + 1) + (2 * h + 1) := add_le_add hcard1 hcard2
      _ = 3 * h + 2 := by ring
  have hsplit : Ac M a (x + h) u₃ - Ac M a x u₃ =
      (1 / ((x + h) * u₃) : ℂ) * (S1 - S2) + ((1 / ((x + h) * u₃) : ℂ) - (1 / (x * u₃) : ℂ)) * S2 := by
    unfold Ac; simp only [S1, S2]; push_cast; ring
  rw [hsplit]
  have hcoef : (1 / ((x + h) * u₃) : ℂ) - (1 / (x * u₃) : ℂ) = (((-h) / ((x + h) * x * u₃) : ℝ) : ℂ) := by
    have h1 : ((x + h) : ℂ) ≠ 0 := by exact_mod_cast hxh.ne'
    have h2 : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have h3 : (u₃ : ℂ) ≠ 0 := by exact_mod_cast hu₃0.ne'
    push_cast; field_simp; ring
  have hnorm1 : ‖(1 / ((x + h) * u₃) : ℂ) * (S1 - S2)‖ ≤ (3 * h + 2) / (X * u₃) := by
    rw [norm_mul, one_div, norm_inv, norm_mul, show ((x : ℂ) + (h : ℂ)) = ((x + h : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hxh.le, Real.norm_of_nonneg hu₃0.le,
      inv_mul_eq_div]
    calc ‖S1 - S2‖ / ((x + h) * u₃) ≤ (3 * h + 2) / ((x + h) * u₃) := by gcongr
      _ ≤ (3 * h + 2) / (X * u₃) := div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  have hnorm2 : ‖((1 / ((x + h) * u₃) : ℂ) - (1 / (x * u₃) : ℂ)) * S2‖ ≤ 2 * (h / (X * u₃)) := by
    rw [hcoef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hh0,
      abs_of_pos (by positivity : 0 < (x + h) * x * u₃)]
    have hxu : x * u₃ + 1 ≤ 2 * (x * u₃) := by nlinarith
    calc h / ((x + h) * x * u₃) * ‖S2‖
        ≤ h / ((x + h) * x * u₃) * (2 * (x * u₃)) := by gcongr; linarith
      _ = 2 * (h / (x + h)) := by field_simp
      _ ≤ 2 * (h / (X * u₃)) := by
          have : X * u₃ ≤ x + h := by nlinarith [hu₃1, hx1, hh0]
          gcongr
  calc ‖(1 / ((x + h) * u₃) : ℂ) * (S1 - S2) + ((1 / ((x + h) * u₃) : ℂ) - (1 / (x * u₃) : ℂ)) * S2‖
      ≤ ‖(1 / ((x + h) * u₃) : ℂ) * (S1 - S2)‖ + ‖((1 / ((x + h) * u₃) : ℂ) - (1 / (x * u₃) : ℂ)) * S2‖ :=
        norm_add_le _ _
    _ ≤ (3 * h + 2) / (X * u₃) + 2 * (h / (X * u₃)) := add_le_add hnorm1 hnorm2
    _ ≤ 10 * (h / (X * u₃) + 1 / (X * u₃)) := by
        have h3 : (3 * h + 2) / (X * u₃) = 3 * (h / (X * u₃)) + 2 * (1 / (X * u₃)) := by ring
        linarith [div_nonneg hh0 (mul_pos (by linarith : (0 : ℝ) < X) hu₃0).le,
          div_nonneg zero_le_one (mul_pos (by linarith : (0 : ℝ) < X) hu₃0).le]

/-- Mean square of `Ac M a y u - Ac M a y u₃` over `y ∈ [Y₁, Y₂]`. -/
theorem diff_window_ms (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (a : ℕ → ℂ)
    (u u₃ Y₁ Y₂ : ℝ) (hu : 0 < u) (hu₃ : 0 < u₃) (hY₁ : 0 < Y₁) (hY : Y₁ ≤ Y₂) :
    ∫ y in Y₁..Y₂, ‖Ac M a y u - Ac M a y u₃‖ ^ 2 ≤
      Y₂ * ((1 / (2 * Real.pi)) * ∫ t, ‖∑ m ∈ M, (a m / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 *
        ‖((Real.exp (Real.log (1 + u)) - 1)⁻¹ : ℂ) * ψhat (Real.log (1 + u)) t +
          (-((Real.exp (Real.log (1 + u₃)) - 1)⁻¹) : ℂ) * ψhat (Real.log (1 + u₃)) t‖ ^ 2) := by
  set δ := Real.log (1 + u)
  set δ₃ := Real.log (1 + u₃)
  have hδ : 0 < δ := Real.log_pos (by linarith)
  have hδ₃ : 0 < δ₃ := Real.log_pos (by linarith)
  set c₁ : ℝ := (Real.exp δ - 1)⁻¹
  set c₂ : ℝ := -((Real.exp δ₃ - 1)⁻¹)
  set b : ℕ → ℂ := fun m => a m / (m : ℂ)
  set F : ℝ → ℂ := fun v => (c₁ : ℂ) * (∑ m ∈ M, b m * (ψ δ (Real.log m - v) : ℂ)) +
      (c₂ : ℂ) * (∑ m ∈ M, b m * (ψ δ₃ (Real.log m - v) : ℂ))
  have hpl := herm_comb δ δ₃ hδ hδ₃ c₁ c₂ M (fun m => Real.log m) b
  have hcast : ∀ t : ℝ, ‖((Real.exp δ - 1)⁻¹ : ℂ) * ψhat δ t + (-((Real.exp δ₃ - 1)⁻¹) : ℂ) * ψhat δ₃ t‖ ^ 2 =
      ‖(c₁ : ℂ) * ψhat δ t + (c₂ : ℂ) * ψhat δ₃ t‖ ^ 2 := by
    intro t; simp only [c₁, c₂]; push_cast; rfl
  simp_rw [hcast]
  change ∫ y in Y₁..Y₂, ‖Ac M a y u - Ac M a y u₃‖ ^ 2 ≤
    Y₂ * ((1 / (2 * Real.pi)) * ∫ t, ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 *
      ‖(c₁ : ℂ) * ψhat δ t + (c₂ : ℂ) * ψhat δ₃ t‖ ^ 2)
  rw [← hpl]
  have hFmeas : Measurable F := by
    have m1 : Measurable fun v => ∑ m ∈ M, b m * (ψ δ (Real.log m - v) : ℂ) :=
      Finset.measurable_sum M fun m _ => measurable_const.mul
        (Complex.measurable_ofReal.comp ((ψ_meas δ).comp (measurable_const.sub measurable_id)))
    have m2 : Measurable fun v => ∑ m ∈ M, b m * (ψ δ₃ (Real.log m - v) : ℂ) :=
      Finset.measurable_sum M fun m _ => measurable_const.mul
        (Complex.measurable_ofReal.comp ((ψ_meas δ₃).comp (measurable_const.sub measurable_id)))
    exact (measurable_const.mul m1).add (measurable_const.mul m2)
  have hF2int : Integrable fun v => ‖F v‖ ^ 2 := by
    have hbd1 : ∀ d : ℝ, 0 < d → Integrable fun v => ‖∑ m ∈ M, b m * (ψ d (Real.log m - v) : ℂ)‖ ^ 2 := by
      intro d hd
      set B0 := ∑ m ∈ M, ‖b m‖ * Real.exp d
      have hGint : Integrable fun v => ∑ m ∈ M, ‖b m‖ * ψ d (Real.log m - v) :=
        integrable_finset_sum _ fun m _ => (ψ_int d _).const_mul _
      have hm : Measurable fun v => ∑ m ∈ M, b m * (ψ d (Real.log m - v) : ℂ) :=
        Finset.measurable_sum M fun m _ => measurable_const.mul
          (Complex.measurable_ofReal.comp ((ψ_meas d).comp (measurable_const.sub measurable_id)))
      refine (hGint.const_mul B0).mono' (hm.norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖∑ m ∈ M, b m * (ψ d (Real.log m - v) : ℂ)‖ ≤ ∑ m ∈ M, ‖b m‖ * ψ d (Real.log m - v) :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ψ_nonneg _ _)]))
      have h2 : ∑ m ∈ M, ‖b m‖ * ψ d (Real.log m - v) ≤ B0 :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (ψ_le _ _) (norm_nonneg _)
      nlinarith [norm_nonneg (∑ m ∈ M, b m * (ψ d (Real.log m - v) : ℂ))]
    refine (((hbd1 δ hδ).const_mul (2 * c₁ ^ 2)).add ((hbd1 δ₃ hδ₃).const_mul (2 * c₂ ^ 2))).mono'
      (hFmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    set z₁ := (c₁ : ℂ) * (∑ m ∈ M, b m * (ψ δ (Real.log m - v) : ℂ))
    set z₂ := (c₂ : ℂ) * (∑ m ∈ M, b m * (ψ δ₃ (Real.log m - v) : ℂ))
    have htri : ‖z₁ + z₂‖ ^ 2 ≤ 2 * ‖z₁‖ ^ 2 + 2 * ‖z₂‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z₁ z₂) 2
      nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖)]
    have hn1 : ‖z₁‖ ^ 2 = c₁ ^ 2 * ‖∑ m ∈ M, b m * (ψ δ (Real.log m - v) : ℂ)‖ ^ 2 := by
      simp [z₁, mul_pow, sq_abs]
    have hn2 : ‖z₂‖ ^ 2 = c₂ ^ 2 * ‖∑ m ∈ M, b m * (ψ δ₃ (Real.log m - v) : ℂ)‖ ^ 2 := by
      simp [z₂, mul_pow, sq_abs]
    dsimp only [Pi.add_apply, F]
    linarith
  have hstep1 : ∫ y in Y₁..Y₂, ‖Ac M a y u - Ac M a y u₃‖ ^ 2 =
      ∫ y in Ioi Y₁, (Iic Y₂).indicator (fun y => ‖Ac M a y u - Ac M a y u₃‖ ^ 2) y := by
    rw [intervalIntegral.integral_of_le hY, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  rw [hstep1, ← Real.exp_log hY₁, ← integral_comp_exp_Ioi]
  have hpt : ∀ x : ℝ, Real.exp x • (Iic Y₂).indicator (fun y => ‖Ac M a y u - Ac M a y u₃‖ ^ 2) (Real.exp x) ≤
      Y₂ * ‖F x‖ ^ 2 := by
    intro x
    rw [smul_eq_mul, Set.indicator_apply]
    split_ifs with h
    · have hex : 0 < Real.exp x := Real.exp_pos x
      have hAc_eq : Ac M a (Real.exp x) u - Ac M a (Real.exp x) u₃ = F x := by
        rw [Ac_eq_Wsum M a _ u hu, Ac_eq_Wsum M a _ u₃ hu₃, Wsum_eq M hM a δ _ hex,
          Wsum_eq M hM a δ₃ _ hex, Real.log_exp]
        have heC : ((Real.exp x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hex.ne'
        simp only [F, c₁, c₂, b]
        push_cast; field_simp; ring
      rw [hAc_eq]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    · rw [mul_zero]; exact mul_nonneg (by linarith) (sq_nonneg _)
  calc ∫ x in Ioi (Real.log Y₁), Real.exp x • (Iic Y₂).indicator (fun y => ‖Ac M a y u - Ac M a y u₃‖ ^ 2) (Real.exp x)
      ≤ ∫ x in Ioi (Real.log Y₁), Y₂ * ‖F x‖ ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
          (hF2int.const_mul _).integrableOn (Filter.Eventually.of_forall hpt)
        simp only [Pi.zero_apply, smul_eq_mul]
        exact mul_nonneg (Real.exp_pos x).le (Set.indicator_nonneg (fun _ _ => by positivity) _)
    _ ≤ ∫ x, Y₂ * ‖F x‖ ^ 2 :=
        setIntegral_le_integral (hF2int.const_mul _) (Filter.Eventually.of_forall fun x => mul_nonneg (by linarith) (sq_nonneg _))
    _ = Y₂ * ∫ x, ‖F x‖ ^ 2 := integral_const_mul _ _

lemma ii_of_meas_bound (g : ℝ → ℂ) (hgm : Measurable g) (K t₁ t₂ : ℝ) (ht : t₁ ≤ t₂)
    (hB : ∀ t ∈ Icc t₁ t₂, ‖g t‖ ≤ K) :
    IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume t₁ t₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine (integrableOn_const (C := K ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
    (hgm.norm.pow_const 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht' => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB t ⟨ht'.1.le, ht'.2⟩) 2

lemma norm_three_sq (z₁ z₂ z₃ : ℂ) : ‖z₁ - z₂ - z₃‖ ^ 2 ≤ 3 * ‖z₁‖ ^ 2 + 3 * ‖z₂‖ ^ 2 + 3 * ‖z₃‖ ^ 2 := by
  have h1 : ‖z₁ - z₂ - z₃‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ :=
    (norm_sub_le (z₁ - z₂) z₃).trans (add_le_add (norm_sub_le z₁ z₂) le_rfl)
  have h2 : ‖z₁ - z₂ - z₃‖ ^ 2 ≤ (‖z₁‖ + ‖z₂‖ + ‖z₃‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₃‖ - ‖z₁‖)]

/-- Pointwise Saffari–Vaughan decomposition of `(1/h) S(x, h) - Ac(x, u₃)` using `θ ∈ [2, 3]`. -/
theorem sv_diff_point (M : Finset ℕ) (a : ℕ → ℂ) (X h x u₃ : ℝ)
    (hX : 10 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X / 2) (hx1 : X ≤ x) (hx2 : x ≤ 2 * X)
    (hu₃ : 0 < u₃) (hwin : Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ ⊆ M) :
    ‖(1 / h : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m) - Ac M a x u₃‖ ^ 2 ≤
      54 * (X / h) * (∫ u in (h / (3 * X))..(3 * h / X), ‖Ac M a x u - Ac M a x u₃‖ ^ 2) +
      36 * (X / h) * (∫ v in (h / (3 * X))..(3 * h / X), ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2) +
      12 * ‖Ac M a (x + h) u₃ - Ac M a x u₃‖ ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hxh : 0 < x + h := by linarith
  set U₁ := h / (3 * X) with hU₁
  set U₂ := 3 * h / X with hU₂
  have hU₁0 : 0 < U₁ := by positivity
  have hU₁₂ : U₁ ≤ U₂ := by rw [hU₁, hU₂, div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  set S := ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m with hSdef
  have hSM : S = ∑ m ∈ M, a m * (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h then 1 else 0) := by
    have hfil : Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ = M.filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hm; exact ⟨hwin (Finset.mem_Icc.2 hm), Nat.ceil_le.1 hm.1, (Nat.le_floor_iff (by linarith)).1 hm.2⟩
      · rintro ⟨_, h1, h2⟩; exact ⟨Nat.ceil_le.2 h1, (Nat.le_floor_iff (by linarith)).2 h2⟩
    rw [hSdef, hfil, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  have hident : ∀ θ : ℝ, 2 ≤ θ → θ ≤ 3 →
      (1 / h : ℂ) * S - Ac M a x u₃ =
        (θ : ℂ) * (Ac M a x (θ * h / x) - Ac M a x u₃) -
        ((θ - 1 : ℝ) : ℂ) * (Ao M a (x + h) ((θ - 1) * h / (x + h)) - Ac M a (x + h) u₃) -
        ((θ - 1 : ℝ) : ℂ) * (Ac M a (x + h) u₃ - Ac M a x u₃) := by
    intro θ hθ1 hθ2
    have hθ0 : (θ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : θ ≠ 0)
    have hθm1 : ((θ - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : θ - 1 ≠ 0)
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hxhC : ((x + h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxh.ne'
    have hS : (1 / h : ℂ) * S = (θ : ℂ) * Ac M a x (θ * h / x) -
        ((θ - 1 : ℝ) : ℂ) * Ao M a (x + h) ((θ - 1) * h / (x + h)) := by
      unfold Ac Ao
      have c1 : (θ : ℂ) * (1 / ((x : ℂ) * ((θ * h / x : ℝ) : ℂ))) = (1 / h : ℂ) := by
        push_cast; field_simp
      have c2 : ((θ - 1 : ℝ) : ℂ) * (1 / (((x + h : ℝ) : ℂ) * (((θ - 1) * h / (x + h) : ℝ) : ℂ))) = (1 / h : ℂ) := by
        have h1 : (θ : ℂ) - 1 ≠ 0 := by exact_mod_cast (by linarith : θ - 1 ≠ 0)
        have h2 : (x : ℂ) + (h : ℂ) ≠ 0 := by exact_mod_cast hxh.ne'
        push_cast; field_simp
      rw [← mul_assoc, c1, ← mul_assoc, c2, ← mul_sub, hSM]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have e1 : x * (1 + θ * h / x) = x + θ * h := by field_simp
      have e2 : (x + h) * (1 + (θ - 1) * h / (x + h)) = x + θ * h := by
        have : x + h ≠ 0 := hxh.ne'; field_simp; ring
      rw [e1, e2, ← mul_sub]; congr 1
      rcases le_or_gt (m : ℝ) (x + h) with h2 | h2
      · have h3 : (m : ℝ) ≤ x + θ * h := by nlinarith
        have h4 : ¬ (x + h < (m : ℝ)) := not_lt.2 h2
        by_cases h1 : x ≤ (m : ℝ)
        · simp [h1, h2, h3, h4]
        · simp [h1, h4]
      · have h1 : x ≤ (m : ℝ) := by linarith
        have h2' : ¬ (m : ℝ) ≤ x + h := not_le.2 h2
        by_cases h3 : (m : ℝ) ≤ x + θ * h
        · simp [h1, h2', h2, h3]
        · simp [h2', h3]
    rw [hS]; push_cast; ring
  have hpt : ∀ θ ∈ Icc (2 : ℝ) 3,
      ‖(1 / h : ℂ) * S - Ac M a x u₃‖ ^ 2 ≤
        27 * ‖Ac M a x (θ * h / x) - Ac M a x u₃‖ ^ 2 +
        12 * ‖Ao M a (x + h) ((θ - 1) * h / (x + h)) - Ac M a (x + h) u₃‖ ^ 2 +
        12 * ‖Ac M a (x + h) u₃ - Ac M a x u₃‖ ^ 2 := by
    intro θ hθ
    rw [hident θ hθ.1 hθ.2]
    have h3 := norm_three_sq ((θ : ℂ) * (Ac M a x (θ * h / x) - Ac M a x u₃))
      (((θ - 1 : ℝ) : ℂ) * (Ao M a (x + h) ((θ - 1) * h / (x + h)) - Ac M a (x + h) u₃))
      (((θ - 1 : ℝ) : ℂ) * (Ac M a (x + h) u₃ - Ac M a x u₃))
    have hθsq : ‖(θ : ℂ)‖ ^ 2 ≤ 9 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hθ.1])]; nlinarith [hθ.1, hθ.2]
    have hθmsq : ‖((θ - 1 : ℝ) : ℂ)‖ ^ 2 ≤ 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hθ.1])]; nlinarith [hθ.1, hθ.2]
    simp only [norm_mul, mul_pow] at h3
    nlinarith [sq_nonneg ‖Ac M a x (θ * h / x) - Ac M a x u₃‖,
      sq_nonneg ‖Ao M a (x + h) ((θ - 1) * h / (x + h)) - Ac M a (x + h) u₃‖,
      sq_nonneg ‖Ac M a (x + h) u₃ - Ac M a x u₃‖]
  -- Integrability in θ ∈ [2, 3]
  set N := ∑ m ∈ M, ‖a m‖
  set K := N / (X * U₁) + N / (X * u₃)
  have hint1 : IntervalIntegrable (fun θ => ‖Ac M a x (θ * h / x) - Ac M a x u₃‖ ^ 2) volume 2 3 := by
    refine ii_of_meas_bound _ (((Ac_meas_right M a x).comp ((measurable_id.mul_const h).div_const x)).sub measurable_const)
      K 2 3 (by norm_num) fun θ hθ => ?_
    have hu : U₁ ≤ θ * h / x := by
      rw [hU₁, div_le_div_iff₀ (by positivity) hx0]
      have hθ1 : h ≤ θ * h := by nlinarith [hθ.1, hh0]
      have hX3 : x ≤ 3 * X := by linarith
      exact mul_le_mul hθ1 hX3 hx0.le (by linarith)
    have h1 := Ac_bound M a x (θ * h / x) hx0 (lt_of_lt_of_le hU₁0 hu)
    have h2 := Ac_bound M a x u₃ hx0 hu₃
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun m _ => norm_nonneg _
    calc ‖Ac M a x (θ * h / x) - Ac M a x u₃‖ ≤ ‖Ac M a x (θ * h / x)‖ + ‖Ac M a x u₃‖ := norm_sub_le _ _
      _ ≤ N / (x * (θ * h / x)) + N / (x * u₃) := add_le_add h1 h2
      _ ≤ N / (X * U₁) + N / (X * u₃) := add_le_add
          (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith))
          (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith))
  have hint2 : IntervalIntegrable (fun θ => ‖Ao M a (x + h) ((θ - 1) * h / (x + h)) - Ac M a (x + h) u₃‖ ^ 2) volume 2 3 := by
    refine ii_of_meas_bound _ (((Ao_meas_right M a (x + h)).comp (((measurable_id.sub_const 1).mul_const h).div_const (x + h))).sub measurable_const)
      K 2 3 (by norm_num) fun θ hθ => ?_
    have hv : U₁ ≤ (θ - 1) * h / (x + h) := by
      rw [hU₁, div_le_div_iff₀ (by positivity) hxh]
      have hθ1 : h ≤ (θ - 1) * h := by nlinarith [hθ.1, hh0]
      have hX3 : x + h ≤ 3 * X := by linarith
      exact mul_le_mul hθ1 hX3 hxh.le (by linarith)
    have h1 := Ao_bound M a (x + h) ((θ - 1) * h / (x + h)) hxh (lt_of_lt_of_le hU₁0 hv)
    have h2 := Ac_bound M a (x + h) u₃ hxh hu₃
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun m _ => norm_nonneg _
    calc ‖Ao M a (x + h) ((θ - 1) * h / (x + h)) - Ac M a (x + h) u₃‖
        ≤ ‖Ao M a (x + h) ((θ - 1) * h / (x + h))‖ + ‖Ac M a (x + h) u₃‖ := norm_sub_le _ _
      _ ≤ N / ((x + h) * ((θ - 1) * h / (x + h))) + N / ((x + h) * u₃) := add_le_add h1 h2
      _ ≤ N / (X * U₁) + N / (X * u₃) := add_le_add
          (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith))
          (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith))
  have hconst : ‖(1 / h : ℂ) * S - Ac M a x u₃‖ ^ 2 = ∫ _ in (2 : ℝ)..3, ‖(1 / h : ℂ) * S - Ac M a x u₃‖ ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hmono : ∫ _ in (2 : ℝ)..3, ‖(1 / h : ℂ) * S - Ac M a x u₃‖ ^ 2 ≤
      ∫ θ in (2 : ℝ)..3, (27 * ‖Ac M a x (θ * h / x) - Ac M a x u₃‖ ^ 2 +
        12 * ‖Ao M a (x + h) ((θ - 1) * h / (x + h)) - Ac M a (x + h) u₃‖ ^ 2 +
        12 * ‖Ac M a (x + h) u₃ - Ac M a x u₃‖ ^ 2) :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (((hint1.const_mul 27).add (hint2.const_mul 12)).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add ((hint1.const_mul 27).add (hint2.const_mul 12)) intervalIntegrable_const,
    intervalIntegral.integral_add (hint1.const_mul 27) (hint2.const_mul 12),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hmono
  -- Change of variables in integral 1: u = θ * (h / x)
  have hsub1 : ∫ θ in (2 : ℝ)..3, ‖Ac M a x (θ * h / x) - Ac M a x u₃‖ ^ 2 ≤
      (2 * X / h) * ∫ u in U₁..U₂, ‖Ac M a x u - Ac M a x u₃‖ ^ 2 := by
    have e1 : (fun θ : ℝ => ‖Ac M a x (θ * h / x) - Ac M a x u₃‖ ^ 2) =
        fun θ => ‖Ac M a x (θ * (h / x)) - Ac M a x u₃‖ ^ 2 := by funext θ; rw [mul_div_assoc]
    rw [e1, intervalIntegral.integral_comp_mul_right (fun u => ‖Ac M a x u - Ac M a x u₃‖ ^ 2) (by positivity : h / x ≠ 0),
      smul_eq_mul]
    have hi : IntervalIntegrable (fun u => ‖Ac M a x u - Ac M a x u₃‖ ^ 2) volume U₁ U₂ := by
      refine ii_of_meas_bound _ ((Ac_meas_right M a x).sub measurable_const) K U₁ U₂ hU₁₂ fun u hu => ?_
      have h1 := Ac_bound M a x u hx0 (lt_of_lt_of_le hU₁0 hu.1)
      have h2 := Ac_bound M a x u₃ hx0 hu₃
      have hN0 : 0 ≤ N := Finset.sum_nonneg fun m _ => norm_nonneg _
      calc ‖Ac M a x u - Ac M a x u₃‖ ≤ ‖Ac M a x u‖ + ‖Ac M a x u₃‖ := norm_sub_le _ _
        _ ≤ N / (x * u) + N / (x * u₃) := add_le_add h1 h2
        _ ≤ N / (X * U₁) + N / (X * u₃) := add_le_add
            (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith [hu.1]))
            (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith))
    have hle : ∫ u in (2 * (h / x))..(3 * (h / x)), ‖Ac M a x u - Ac M a x u₃‖ ^ 2 ≤
        ∫ u in U₁..U₂, ‖Ac M a x u - Ac M a x u₃‖ ^ 2 := by
      refine intervalIntegral.integral_mono_interval ?_ ?_ ?_ (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
      · rw [hU₁, mul_div_assoc', div_le_div_iff₀ (by positivity) hx0]; nlinarith
      · rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hx0 hx0]; nlinarith
      · rw [hU₂, mul_div_assoc', div_le_div_iff₀ hx0 (by linarith)]; nlinarith
    have hnn : 0 ≤ ∫ u in U₁..U₂, ‖Ac M a x u - Ac M a x u₃‖ ^ 2 :=
      intervalIntegral.integral_nonneg hU₁₂ fun _ _ => sq_nonneg _
    have hinv : (h / x)⁻¹ ≤ 2 * X / h := by rw [inv_div]; exact div_le_div_of_nonneg_right hx2 hh0.le
    calc (h / x)⁻¹ * ∫ u in (2 * (h / x))..(3 * (h / x)), ‖Ac M a x u - Ac M a x u₃‖ ^ 2
        ≤ (h / x)⁻¹ * ∫ u in U₁..U₂, ‖Ac M a x u - Ac M a x u₃‖ ^ 2 := by gcongr
      _ ≤ (2 * X / h) * ∫ u in U₁..U₂, ‖Ac M a x u - Ac M a x u₃‖ ^ 2 := by gcongr
  -- Change of variables in integral 2: v = (θ - 1) * (h / (x + h))
  have hsub2 : ∫ θ in (2 : ℝ)..3, ‖Ao M a (x + h) ((θ - 1) * h / (x + h)) - Ac M a (x + h) u₃‖ ^ 2 ≤
      (3 * X / h) * ∫ v in U₁..U₂, ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2 := by
    have e2 : (fun θ : ℝ => ‖Ao M a (x + h) ((θ - 1) * h / (x + h)) - Ac M a (x + h) u₃‖ ^ 2) =
        fun θ => ‖Ao M a (x + h) ((θ - 1) * (h / (x + h))) - Ac M a (x + h) u₃‖ ^ 2 := by
      funext θ; rw [mul_div_assoc]
    rw [e2, intervalIntegral.integral_comp_sub_right (fun s => ‖Ao M a (x + h) (s * (h / (x + h))) - Ac M a (x + h) u₃‖ ^ 2) 1,
      intervalIntegral.integral_comp_mul_right (fun v => ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2) (by positivity : h / (x + h) ≠ 0),
      smul_eq_mul]
    have hi : IntervalIntegrable (fun v => ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2) volume U₁ U₂ := by
      refine ii_of_meas_bound _ ((Ao_meas_right M a (x + h)).sub measurable_const) K U₁ U₂ hU₁₂ fun v hv => ?_
      have h1 := Ao_bound M a (x + h) v hxh (lt_of_lt_of_le hU₁0 hv.1)
      have h2 := Ac_bound M a (x + h) u₃ hxh hu₃
      have hN0 : 0 ≤ N := Finset.sum_nonneg fun m _ => norm_nonneg _
      calc ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ≤ ‖Ao M a (x + h) v‖ + ‖Ac M a (x + h) u₃‖ := norm_sub_le _ _
        _ ≤ N / ((x + h) * v) + N / ((x + h) * u₃) := add_le_add h1 h2
        _ ≤ N / (X * U₁) + N / (X * u₃) := add_le_add
            (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith [hv.1]))
            (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith))
    have hle : ∫ v in ((2 - 1) * (h / (x + h)))..((3 - 1) * (h / (x + h))),
          ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2 ≤
        ∫ v in U₁..U₂, ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2 := by
      refine intervalIntegral.integral_mono_interval ?_ ?_ ?_ (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
      · norm_num; rw [hU₁, div_le_div_iff₀ (by positivity) hxh]; nlinarith
      · norm_num; rw [mul_div_assoc', div_le_div_iff₀ hxh hxh]; nlinarith
      · norm_num; rw [hU₂, mul_div_assoc', div_le_div_iff₀ hxh (by linarith)]; nlinarith
    have hnn : 0 ≤ ∫ v in U₁..U₂, ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2 :=
      intervalIntegral.integral_nonneg hU₁₂ fun _ _ => sq_nonneg _
    have hinv : (h / (x + h))⁻¹ ≤ 3 * X / h := by
      rw [inv_div]; exact div_le_div_of_nonneg_right (by linarith) hh0.le
    calc (h / (x + h))⁻¹ * ∫ v in ((2 - 1) * (h / (x + h)))..((3 - 1) * (h / (x + h))),
            ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2
        ≤ (h / (x + h))⁻¹ * ∫ v in U₁..U₂, ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2 := by gcongr
      _ ≤ (3 * X / h) * ∫ v in U₁..U₂, ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2 := by gcongr
  have h1' : 27 * ∫ θ in (2 : ℝ)..3, ‖Ac M a x (θ * h / x) - Ac M a x u₃‖ ^ 2 ≤
      27 * ((2 * X / h) * ∫ u in U₁..U₂, ‖Ac M a x u - Ac M a x u₃‖ ^ 2) := by linarith [hsub1]
  have h2' : 12 * ∫ θ in (2 : ℝ)..3, ‖Ao M a (x + h) ((θ - 1) * h / (x + h)) - Ac M a (x + h) u₃‖ ^ 2 ≤
      12 * ((3 * X / h) * ∫ v in U₁..U₂, ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2) := by linarith [hsub2]
  have h0 : ‖(1 / h : ℂ) * S - Ac M a x u₃‖ ^ 2 = (3 - 2) * ‖(1 / h : ℂ) * S - Ac M a x u₃‖ ^ 2 := by ring
  rw [h0]
  calc (3 - 2) * ‖(1 / h : ℂ) * S - Ac M a x u₃‖ ^ 2
      ≤ 27 * ((2 * X / h) * ∫ u in U₁..U₂, ‖Ac M a x u - Ac M a x u₃‖ ^ 2) +
        12 * ((3 * X / h) * ∫ v in U₁..U₂, ‖Ao M a (x + h) v - Ac M a (x + h) u₃‖ ^ 2) +
        (3 - 2) * (12 * ‖Ac M a (x + h) u₃ - Ac M a x u₃‖ ^ 2) :=
          hmono.trans (add_le_add (add_le_add h1' h2') le_rfl)
    _ = _ := by ring

/-- Rectangle bound via Tonelli + `diff_window_ms` + `diff_spectral_bound`. -/
theorem rect_diff_bound (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (a : ℕ → ℝ)
    (V : ℝ → ℝ → ℂ) (hVm : Measurable (Function.uncurry V))
    (hVae : ∀ u, (fun x => V x u) =ᵐ[volume] (fun x => Ac M (fun m => (a m : ℂ)) x u))
    (X Y₁ Y₂ U₁ U₂ u₃ T₀ H B : ℝ)
    (hX : 10 ≤ X) (hY₁ : X ≤ Y₁) (hY : Y₁ ≤ Y₂) (hY₂ : Y₂ ≤ 3 * X)
    (hU₁ : 0 < U₁) (hU : U₁ ≤ U₂) (hU₂ : U₂ ≤ 1)
    (hu₃ : 0 < u₃) (hu₃1 : u₃ ≤ 1) (hU₂u₃ : U₂ ≤ 2 * u₃)
    (hT₀ : 1 ≤ T₀) (hT₀H : T₀ ≤ H) (hHU₁ : 1 ≤ 3 * U₁ * H) (hHu₃ : 1 ≤ (u₃ / 2) * H)
    (hVbd : ∀ x ∈ Ioc Y₁ Y₂, ∀ u ∈ Ioc U₁ U₂, ‖V x u‖ ≤ (∑ m ∈ M, ‖(a m : ℂ)‖) / (X * U₁))
    (hsmall : ∫ t in (-T₀)..T₀, ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤ 384 * Real.pi)
    (hB : ∀ T : ℝ, H ≤ T → H / T * ∫ t in T..(2 * T),
      ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤ B) :
    ∫ x in Y₁..Y₂, (∫ u in U₁..U₂, ‖V x u - Ac M (fun m => (a m : ℂ)) x u₃‖ ^ 2) ≤
      (U₂ - U₁) * (3 * X / (2 * Real.pi)) *
        (900 * (T₀ * Real.log (1 + u₃)) ^ 2 * (384 * Real.pi) +
          72 * (∫ t in T₀..H, ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2) +
          4736 * B) := by
  set aC : ℕ → ℂ := fun m => (a m : ℂ)
  set N := ∑ m ∈ M, ‖aC m‖
  set K := N / (X * U₁) + N / (X * u₃)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun m _ => norm_nonneg _
  have hG : Integrable (Function.uncurry fun x u => ‖V x u - Ac M aC x u₃‖ ^ 2)
      ((volume.restrict (Ioc Y₁ Y₂)).prod (volume.restrict (Ioc U₁ U₂))) := by
    have : IsFiniteMeasure (volume.restrict (Ioc Y₁ Y₂)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (Ioc U₁ U₂)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have hmeas : Measurable (Function.uncurry fun x u => ‖V x u - Ac M aC x u₃‖ ^ 2) :=
      ((hVm.sub ((Ac_meas_left M aC u₃).comp measurable_fst)).norm).pow_const 2
    refine (integrable_const (K ^ 2)).mono' hmeas.aestronglyMeasurable ?_
    have hprod_ae : ∀ᵐ p ∂((volume.restrict (Ioc Y₁ Y₂)).prod (volume.restrict (Ioc U₁ U₂))),
        p.1 ∈ Ioc Y₁ Y₂ ∧ p.2 ∈ Ioc U₁ U₂ := by
      rw [Measure.prod_restrict]
      exact (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2
        (Filter.Eventually.of_forall fun p hp => hp)
    filter_upwards [hprod_ae] with p hp
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hx0 : 0 < p.1 := by linarith [hp.1.1]
    have h1 := hVbd p.1 hp.1 p.2 hp.2
    have h2 := Ac_bound M aC p.1 u₃ hx0 hu₃
    have h3 : ‖V p.1 p.2 - Ac M aC p.1 u₃‖ ≤ K := by
      calc ‖V p.1 p.2 - Ac M aC p.1 u₃‖ ≤ ‖V p.1 p.2‖ + ‖Ac M aC p.1 u₃‖ := norm_sub_le _ _
        _ ≤ N / (X * U₁) + N / (p.1 * u₃) := add_le_add h1 h2
        _ ≤ N / (X * U₁) + N / (X * u₃) := add_le_add le_rfl
            (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith [hp.1.1]))
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hswap : ∫ x in Y₁..Y₂, (∫ u in U₁..U₂, ‖V x u - Ac M aC x u₃‖ ^ 2) =
      ∫ u in U₁..U₂, (∫ x in Y₁..Y₂, ‖V x u - Ac M aC x u₃‖ ^ 2) := by
    simp_rw [intervalIntegral.integral_of_le hY, intervalIntegral.integral_of_le hU]
    exact integral_integral_swap hG
  rw [hswap]
  set R := (3 * X / (2 * Real.pi)) *
      (900 * (T₀ * Real.log (1 + u₃)) ^ 2 * (384 * Real.pi) +
        72 * (∫ t in T₀..H, ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2) +
        4736 * B)
  have hinner : ∀ u ∈ Icc U₁ U₂, ∫ x in Y₁..Y₂, ‖V x u - Ac M aC x u₃‖ ^ 2 ≤ R := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hU₁ hu.1
    have hae : ∫ x in Y₁..Y₂, ‖V x u - Ac M aC x u₃‖ ^ 2 =
        ∫ x in Y₁..Y₂, ‖Ac M aC x u - Ac M aC x u₃‖ ^ 2 := by
      simp_rw [intervalIntegral.integral_of_le hY]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hVae u] with x hx _
      rw [hx]
    rw [hae]
    have hms := diff_window_ms M hM aC u u₃ Y₁ Y₂ hu0 hu₃ (by linarith) hY
    set δ := Real.log (1 + u)
    set δ₃ := Real.log (1 + u₃)
    have hδ0 : 0 < δ := Real.log_pos (by linarith)
    have hδ1 : δ ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u); linarith [hu.2]
    have hδ₃0 : 0 < δ₃ := Real.log_pos (by linarith)
    have hδ₃1 : δ₃ ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u₃); linarith
    have hδ_ge : u / 2 ≤ δ := by
      have h1 : 1 - 1 / (1 + u) ≤ Real.log (1 + u) := by
        have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + u)
        simpa [one_div] using this
      have h2 : u / 2 ≤ 1 - 1 / (1 + u) := by
        rw [show 1 - 1 / (1 + u) = u / (1 + u) by field_simp; ring]
        exact div_le_div_of_nonneg_left hu0.le (by linarith) (by linarith [hu.2])
      linarith
    have hδ₃_ge : u₃ / 2 ≤ δ₃ := by
      have h1 : 1 - 1 / (1 + u₃) ≤ Real.log (1 + u₃) := by
        have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + u₃)
        simpa [one_div] using this
      have h2 : u₃ / 2 ≤ 1 - 1 / (1 + u₃) := by
        rw [show 1 - 1 / (1 + u₃) = u₃ / (1 + u₃) by field_simp; ring]
        exact div_le_div_of_nonneg_left hu₃.le (by linarith) (by linarith)
      linarith
    have hδ_le_u : δ ≤ u := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u); linarith
    have hδle : δ ≤ 4 * δ₃ := by linarith [hu.2]
    have hHδ : 1 ≤ 6 * δ * H := by nlinarith [hu.1]
    have hHδ₃ : 1 ≤ δ₃ * H := by nlinarith
    have hsp := diff_spectral_bound M a T₀ H B δ δ₃ hT₀ hT₀H hδ0 hδ1 hδ₃0 hδ₃1 hδle hHδ hHδ₃ hsmall hB
    have hspec_nn : 0 ≤ ∫ t, ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 *
        ‖((Real.exp δ - 1)⁻¹ : ℂ) * ψhat δ t + (-((Real.exp δ₃ - 1)⁻¹) : ℂ) * ψhat δ₃ t‖ ^ 2 :=
      integral_nonneg fun t => by positivity
    calc ∫ x in Y₁..Y₂, ‖Ac M aC x u - Ac M aC x u₃‖ ^ 2
        ≤ Y₂ * ((1 / (2 * Real.pi)) * ∫ t, ‖∑ m ∈ M, (aC m / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 *
            ‖((Real.exp δ - 1)⁻¹ : ℂ) * ψhat δ t + (-((Real.exp δ₃ - 1)⁻¹) : ℂ) * ψhat δ₃ t‖ ^ 2) := hms
      _ ≤ (3 * X) * ((1 / (2 * Real.pi)) *
            (900 * (T₀ * δ₃) ^ 2 * (384 * Real.pi) +
              72 * (∫ t in T₀..H, ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2) +
              4736 * B)) := by
          have h1 : Y₂ * ((1 / (2 * Real.pi)) * ∫ t, ‖∑ m ∈ M, (aC m / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 *
              ‖((Real.exp δ - 1)⁻¹ : ℂ) * ψhat δ t + (-((Real.exp δ₃ - 1)⁻¹) : ℂ) * ψhat δ₃ t‖ ^ 2) ≤
              (3 * X) * ((1 / (2 * Real.pi)) * ∫ t, ‖∑ m ∈ M, (aC m / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 *
              ‖((Real.exp δ - 1)⁻¹ : ℂ) * ψhat δ t + (-((Real.exp δ₃ - 1)⁻¹) : ℂ) * ψhat δ₃ t‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hY₂ (mul_nonneg (by positivity) hspec_nn)
          exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsp (by positivity)) (by linarith))
      _ = R := by ring
  have hIint : IntervalIntegrable (fun u => ∫ x in Y₁..Y₂, ‖V x u - Ac M aC x u₃‖ ^ 2) volume U₁ U₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hU]
    refine hG.integral_prod_right.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [Function.uncurry]; rw [intervalIntegral.integral_of_le hY]
  calc ∫ u in U₁..U₂, ∫ x in Y₁..Y₂, ‖V x u - Ac M aC x u₃‖ ^ 2
      ≤ ∫ _ in U₁..U₂, R := intervalIntegral.integral_mono_on hU hIint intervalIntegrable_const hinner
    _ = (U₂ - U₁) * R := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = _ := by simp only [R]; ring

set_option maxHeartbeats 800000 in
/-- Integrating `sv_diff_point` over `x ∈ [X, 2X]` for any `1 ≤ h ≤ h₂`. -/
theorem single_diff_bound (X h₁ h : ℝ) (a : ℕ → ℝ) (B : ℝ)
    (hX : Real.exp 100000 ≤ X)
    (hh₁ : 1 ≤ h₁) (hh₁h : h₁ ≤ h) (hh₂ : h ≤ X / Real.log X ^ (1 / 5 : ℝ))
    (ha : ∀ m, |a m| ≤ 1)
    (hB : ∀ T : ℝ, X / h₁ ≤ T → (X / h₁) / T * ∫ t in T..(2 * T),
      ‖∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, (a m : ℂ) * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤ B) :
    let M := Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊
    let u₃ := Real.log X ^ (-(2 / 15 : ℝ))
    (1 / X) * ∫ x in X..(2 * X),
        ‖(1 / h : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (a m : ℂ)) - Ac M (fun m => (a m : ℂ)) x u₃‖ ^ 2 ≤
      1000000000 * (1 / Real.log X ^ (2 / 15 : ℝ) +
        (∫ t in (Real.log X ^ (1 / 15 : ℝ))..(X / h₁),
          ‖∑ m ∈ M, (a m : ℂ) * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) + B) := by
  intro M u₃
  set L := Real.log X with hLdef
  have hL : (100000 : ℝ) ≤ L := by
    rw [hLdef]; exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hX)).2 hX
  have hLpos : 0 < L := by linarith
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hX10 : 10 ≤ X := by
    have : (10 : ℝ) ≤ Real.exp 100000 := by
      have := Real.add_one_le_exp (100000 : ℝ); linarith
    linarith
  have hL_pow_15 : (2 : ℝ) ≤ L ^ (1 / 15 : ℝ) := by
    have h1 : (2 : ℝ) ^ (15 : ℕ) ≤ L := by norm_num; linarith
    calc (2 : ℝ) = ((2 : ℝ) ^ (15 : ℕ)) ^ (1 / 15 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ L ^ (1 / 15 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hL_pow_2_15 : (4 : ℝ) ≤ L ^ (2 / 15 : ℝ) := by
    have : L ^ (2 / 15 : ℝ) = (L ^ (1 / 15 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
    rw [this]; nlinarith
  have hL_pow_1_5 : (8 : ℝ) ≤ L ^ (1 / 5 : ℝ) := by
    have : L ^ (1 / 5 : ℝ) = (L ^ (1 / 15 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
    rw [this]; nlinarith [sq_nonneg (L ^ (1 / 15 : ℝ))]
  have hu₃_eq : u₃ = 1 / L ^ (2 / 15 : ℝ) := by
    simp only [u₃, hLdef]; rw [Real.rpow_neg hLpos.le, one_div]
  have hu₃0 : 0 < u₃ := by rw [hu₃_eq]; positivity
  have hu₃1 : u₃ ≤ 1 / 4 := by rw [hu₃_eq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hh0 : 0 < h := by linarith
  have hhX2 : h ≤ X / 2 := by
    have : X / L ^ (1 / 5 : ℝ) ≤ X / 8 := div_le_div_of_nonneg_left hXpos.le (by norm_num) hL_pow_1_5
    linarith
  set T₀ := L ^ (1 / 15 : ℝ)
  set H := X / h₁
  have hT₀1 : 1 ≤ T₀ := by linarith
  have hT₀H : T₀ ≤ H := by
    have h1 : L ^ (1 / 5 : ℝ) ≤ X / h := by
      rw [le_div_iff₀ hh0]
      have h1' := (le_div_iff₀ (by positivity : (0 : ℝ) < L ^ (1 / 5 : ℝ))).1 hh₂
      linarith
    have h2 : X / h ≤ X / h₁ := div_le_div_of_nonneg_left hXpos.le (by linarith) hh₁h
    have h3 : T₀ ≤ L ^ (1 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have hT₀X4 : T₀ ≤ X / 4 := by
    have h1 : T₀ ≤ L := by
      calc T₀ = L ^ (1 / 15 : ℝ) := rfl
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = L := Real.rpow_one L
    have h2 : L ≤ X / 4 := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < X / 4)
      have hlog4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith
        exact (Real.log_le_iff_le_exp (by norm_num)).2 this
      rw [Real.log_div hXpos.ne' (by norm_num)] at this
      have hL10 : 10 ≤ L := by linarith
      have : L - Real.log 4 ≤ X / 4 - 1 := by linarith
      -- Actually X ≥ exp(100000) so X/4 ≥ L easily from log(X/4) = L - log 4 ≤ X/4 - 1?
      -- No: we want L ≤ X/4, use log(X/8) ≤ X/8 - 1!
      have h8 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < X / 8)
      rw [Real.log_div hXpos.ne' (by norm_num)] at h8
      have hlog8 : Real.log 8 ≤ 3 := by
        have : (8 : ℝ) ≤ Real.exp 3 := by
          have := Real.add_one_le_exp (1 : ℝ)
          rw [show (3 : ℝ) = 1 + 1 + 1 by ring, Real.exp_add, Real.exp_add]; nlinarith
        exact (Real.log_le_iff_le_exp (by norm_num)).2 this
      linarith
    linarith
  have hMpos : ∀ m ∈ M, 0 < m := fun m hm => by
    have : X ≤ (m : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast (Finset.mem_Icc.1 hm).1)
    exact_mod_cast (by linarith : (0 : ℝ) < m)
  set aC : ℕ → ℂ := fun m => (a m : ℂ)
  have haC : ∀ m, ‖aC m‖ ≤ 1 := fun m => by simp [aC, ha m]
  have hDeq : ∀ t : ℝ, ∑ m ∈ M, (a m : ℂ) * (m : ℂ) ^ (-(1 + Complex.I * t)) =
      ∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I) := by
    intro t; refine Finset.sum_congr rfl fun m hm => ?_
    rw [cpow_conv m (hMpos m hm) t]; ring
  have hB' : ∀ T : ℝ, H ≤ T → H / T * ∫ t in T..(2 * T),
      ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤ B := by
    intro T hT; simpa only [← hDeq] using hB T hT
  have hsmall := small_t_L2_bound X T₀ hX10 hT₀1 hT₀X4 aC haC
  set U₁ := h / (3 * X)
  set U₂ := 3 * h / X
  have hU₁0 : 0 < U₁ := by positivity
  have hU₁₂ : U₁ ≤ U₂ := by rw [div_le_div_iff₀ (by positivity) hXpos]; nlinarith
  have hU₂u₃ : U₂ ≤ 2 * u₃ := by
    have h1 : h / X ≤ 1 / L ^ (1 / 5 : ℝ) := by
      rw [div_le_div_iff₀ hXpos (by positivity)]; linarith [(le_div_iff₀ (by positivity)).1 hh₂]
    have h2 : 1 / L ^ (1 / 5 : ℝ) ≤ (1 / 2) * u₃ := by
      rw [hu₃_eq, show (1 / 2) * (1 / L ^ (2 / 15 : ℝ)) = 1 / (2 * L ^ (2 / 15 : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : L ^ (1 / 5 : ℝ) = L ^ (1 / 15 : ℝ) * L ^ (2 / 15 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      rw [this]; nlinarith
    have : U₂ = 3 * (h / X) := by ring
    linarith
  have hU₂1 : U₂ ≤ 1 := by linarith
  have hHU₁ : 1 ≤ 3 * U₁ * H := by
    have : 3 * U₁ * H = h / h₁ := by simp only [U₁, H]; field_simp
    rw [this, one_le_div (by linarith)]; exact hh₁h
  have hHu₃ : 1 ≤ (u₃ / 2) * H := by
    have h1 : L ^ (1 / 5 : ℝ) ≤ H := by
      have : L ^ (1 / 5 : ℝ) ≤ X / h := by
        rw [le_div_iff₀ hh0]; linarith [(le_div_iff₀ (by positivity)).1 hh₂]
      have : X / h ≤ X / h₁ := div_le_div_of_nonneg_left hXpos.le (by linarith) hh₁h
      linarith
    have h2 : (u₃ / 2) * L ^ (1 / 5 : ℝ) = L ^ (1 / 15 : ℝ) / 2 := by
      rw [hu₃_eq]
      have : L ^ (1 / 5 : ℝ) = L ^ (1 / 15 : ℝ) * L ^ (2 / 15 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      rw [this]; field_simp
    have h3 : (1 : ℝ) ≤ L ^ (1 / 15 : ℝ) / 2 := by linarith
    have h4 : (u₃ / 2) * L ^ (1 / 5 : ℝ) ≤ (u₃ / 2) * H := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have h1Xu₃ : 1 ≤ X * u₃ := by
    have : L ^ (2 / 15 : ℝ) ≤ X := by
      calc L ^ (2 / 15 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = L := Real.rpow_one L
        _ ≤ X := by linarith [Real.log_le_sub_one_of_pos hXpos]
    rw [hu₃_eq, mul_one_div, one_le_div (by positivity)]; exact this
  -- Pointwise bound via sv_diff_point + shift_error
  have hshift_le : ∀ x ∈ Icc X (2 * X), ‖Ac M aC (x + h) u₃ - Ac M aC x u₃‖ ^ 2 ≤ 400 / L ^ (2 / 15 : ℝ) := by
    intro x hx
    have hs := shift_error M aC haC X x h u₃ hX10 hx.1 hx.2 hh0.le hhX2 hu₃0 (by linarith) h1Xu₃
    have h1 : h / (X * u₃) ≤ 1 / L ^ (1 / 15 : ℝ) := by
      rw [hu₃_eq]
      have hdiv : h / (X * (1 / L ^ (2 / 15 : ℝ))) = (h / X) * L ^ (2 / 15 : ℝ) := by field_simp
      rw [hdiv]
      have h1' : h / X ≤ 1 / L ^ (1 / 5 : ℝ) := by
        rw [div_le_div_iff₀ hXpos (by positivity)]; linarith [(le_div_iff₀ (by positivity)).1 hh₂]
      have h2' : L ^ (1 / 5 : ℝ) = L ^ (1 / 15 : ℝ) * L ^ (2 / 15 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      calc (h / X) * L ^ (2 / 15 : ℝ) ≤ (1 / L ^ (1 / 5 : ℝ)) * L ^ (2 / 15 : ℝ) := by gcongr
        _ = 1 / L ^ (1 / 15 : ℝ) := by rw [h2']; field_simp
    have h2 : 1 / (X * u₃) ≤ 1 / L ^ (1 / 15 : ℝ) := by
      have : 1 / (X * u₃) ≤ h / (X * u₃) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h3 : ‖Ac M aC (x + h) u₃ - Ac M aC x u₃‖ ≤ 20 / L ^ (1 / 15 : ℝ) := by
      have h3a : 10 * (h / (X * u₃) + 1 / (X * u₃)) ≤ 10 * (1 / L ^ (1 / 15 : ℝ) + 1 / L ^ (1 / 15 : ℝ)) := by linarith [h1, h2]
      have h3b : 10 * (1 / L ^ (1 / 15 : ℝ) + 1 / L ^ (1 / 15 : ℝ)) = 20 / L ^ (1 / 15 : ℝ) := by ring
      linarith [hs, h3a, h3b]
    have hsq : (20 / L ^ (1 / 15 : ℝ)) ^ 2 = 400 / L ^ (2 / 15 : ℝ) := by
      rw [div_pow, show (L ^ (1 / 15 : ℝ)) ^ 2 = L ^ (2 / 15 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num]
      norm_num
    rw [← hsq]; exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  -- Integrate sv_diff_point over x ∈ [X, 2X]
  set N := ∑ m ∈ M, ‖aC m‖
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun m _ => norm_nonneg _
  set K := N / (X * U₁) + N / (X * u₃)
  have hI1 : IntervalIntegrable (fun x => ∫ u in U₁..U₂, ‖Ac M aC x u - Ac M aC x u₃‖ ^ 2) volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have : IsFiniteMeasure (volume.restrict (Ioc X (2 * X))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (Ioc U₁ U₂)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have hG : Integrable (Function.uncurry fun x u => ‖Ac M aC x u - Ac M aC x u₃‖ ^ 2)
        ((volume.restrict (Ioc X (2 * X))).prod (volume.restrict (Ioc U₁ U₂))) := by
      have hmeas : Measurable (Function.uncurry fun x u => ‖Ac M aC x u - Ac M aC x u₃‖ ^ 2) :=
        (((Ac_meas M aC).sub ((Ac_meas_left M aC u₃).comp measurable_fst)).norm).pow_const 2
      refine (integrable_const (K ^ 2)).mono' hmeas.aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2 (Filter.Eventually.of_forall fun p hp => ?_)
      simp only [Function.uncurry]; rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := Ac_bound M aC p.1 p.2 (by linarith [hp.1.1]) (lt_of_lt_of_le hU₁0 hp.2.1.le)
      have h2 := Ac_bound M aC p.1 u₃ (by linarith [hp.1.1]) hu₃0
      have h3 : ‖Ac M aC p.1 p.2 - Ac M aC p.1 u₃‖ ≤ K := by
        calc ‖Ac M aC p.1 p.2 - Ac M aC p.1 u₃‖ ≤ ‖Ac M aC p.1 p.2‖ + ‖Ac M aC p.1 u₃‖ := norm_sub_le _ _
          _ ≤ N / (p.1 * p.2) + N / (p.1 * u₃) := add_le_add h1 h2
          _ ≤ N / (X * U₁) + N / (X * u₃) := add_le_add
              (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith [hp.1.1, hp.2.1]))
              (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith [hp.1.1]))
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    refine hG.integral_prod_left.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry]; rw [intervalIntegral.integral_of_le hU₁₂]
  have hI2 : IntervalIntegrable (fun x => ∫ v in U₁..U₂, ‖Ao M aC (x + h) v - Ac M aC (x + h) u₃‖ ^ 2) volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have : IsFiniteMeasure (volume.restrict (Ioc X (2 * X))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (Ioc U₁ U₂)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have hG : Integrable (Function.uncurry fun x v => ‖Ao M aC (x + h) v - Ac M aC (x + h) u₃‖ ^ 2)
        ((volume.restrict (Ioc X (2 * X))).prod (volume.restrict (Ioc U₁ U₂))) := by
      have hmeas : Measurable (Function.uncurry fun x v => ‖Ao M aC (x + h) v - Ac M aC (x + h) u₃‖ ^ 2) :=
        (((Ao_meas_shift M aC h).sub
          ((Ac_meas_left M aC u₃).comp (measurable_fst.add_const h))).norm).pow_const 2
      refine (integrable_const (K ^ 2)).mono' hmeas.aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2 (Filter.Eventually.of_forall fun p hp => ?_)
      simp only [Function.uncurry]; rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := Ao_bound M aC (p.1 + h) p.2 (by linarith [hp.1.1]) (lt_of_lt_of_le hU₁0 hp.2.1.le)
      have h2 := Ac_bound M aC (p.1 + h) u₃ (by linarith [hp.1.1]) hu₃0
      have h3 : ‖Ao M aC (p.1 + h) p.2 - Ac M aC (p.1 + h) u₃‖ ≤ K := by
        calc ‖Ao M aC (p.1 + h) p.2 - Ac M aC (p.1 + h) u₃‖
            ≤ ‖Ao M aC (p.1 + h) p.2‖ + ‖Ac M aC (p.1 + h) u₃‖ := norm_sub_le _ _
          _ ≤ N / ((p.1 + h) * p.2) + N / ((p.1 + h) * u₃) := add_le_add h1 h2
          _ ≤ N / (X * U₁) + N / (X * u₃) := add_le_add
              (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith [hp.1.1, hp.2.1]))
              (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith [hp.1.1]))
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    refine hG.integral_prod_left.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry]; rw [intervalIntegral.integral_of_le hU₁₂]
  have hLHS_ii : IntervalIntegrable (fun x =>
      ‖(1 / h : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, aC m) - Ac M aC x u₃‖ ^ 2) volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hm1 : Measurable fun x : ℝ => (1 / h : ℂ) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, aC m :=
      measurable_const.mul ((measurable_of_countable (fun p : ℕ × ℕ => ∑ m ∈ Finset.Icc p.1 p.2, aC m)).comp
        (Nat.measurable_ceil.prodMk (Nat.measurable_floor.comp (measurable_id.add_const h))))
    have hm2 : Measurable fun x : ℝ => Ac M aC x u₃ := Ac_meas_left M aC u₃
    set K0 := (h + 1) / h + N / (X * u₃)
    refine (integrableOn_const (C := K0 ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hm1.sub hm2).norm.pow_const 2).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖(1 / h : ℂ) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, aC m‖ ≤ (h + 1) / h := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh0.le, inv_mul_eq_div]
      gcongr
      calc ‖∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, aC m‖
          ≤ ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, ‖aC m‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (1 : ℝ) := Finset.sum_le_sum fun m _ => haC m
        _ = ((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℝ) := by simp
        _ ≤ (x + h) - x + 1 := nat_card_Icc_real x (x + h) (by linarith [hx.1]) (by linarith)
        _ = h + 1 := by ring
    have h2 : ‖Ac M aC x u₃‖ ≤ N / (X * u₃) :=
      (Ac_bound M aC x u₃ (by linarith [hx.1]) hu₃0).trans
        (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith [hx.1]))
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1 h2)) 2
  have hmono_x : ∫ x in X..(2 * X),
        ‖(1 / h : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, aC m) - Ac M aC x u₃‖ ^ 2 ≤
      ∫ x in X..(2 * X),
        (54 * (X / h) * (∫ u in U₁..U₂, ‖Ac M aC x u - Ac M aC x u₃‖ ^ 2) +
         36 * (X / h) * (∫ v in U₁..U₂, ‖Ao M aC (x + h) v - Ac M aC (x + h) u₃‖ ^ 2) +
         12 * (400 / L ^ (2 / 15 : ℝ))) := by
    refine intervalIntegral.integral_mono_on (by linarith) hLHS_ii
      (((hI1.const_mul _).add (hI2.const_mul _)).add intervalIntegrable_const) fun x hx => ?_
    have hwin : Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ ⊆ M := fun m hm => by
      rw [Finset.mem_Icc] at hm ⊢
      exact ⟨le_trans (Nat.ceil_mono hx.1) hm.1, le_trans hm.2 (Nat.floor_mono (by linarith [hx.2]))⟩
    have hsv := sv_diff_point M aC X h x u₃ hX10 (by linarith) hhX2 hx.1 hx.2 hu₃0 hwin
    have hsh := hshift_le x hx
    linarith
  rw [intervalIntegral.integral_add ((hI1.const_mul _).add (hI2.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_add (hI1.const_mul _) (hI2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono_x
  -- Apply rect_diff_bound to both integrals
  have hR1 := rect_diff_bound M hMpos a (Ac M aC) (Ac_meas M aC) (fun _ => Filter.EventuallyEq.rfl)
    X X (2 * X) U₁ U₂ u₃ T₀ H B hX10 le_rfl (by linarith) (by linarith)
    hU₁0 hU₁₂ hU₂1 hu₃0 (by linarith) hU₂u₃ hT₀1 hT₀H hHU₁ hHu₃
    (fun x hx u hu => (Ac_bound M aC x u (by linarith [hx.1]) (lt_of_lt_of_le hU₁0 hu.1.le)).trans
      (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith [hx.1, hu.1])))
    hsmall hB'
  have hshift_int : ∫ x in X..(2 * X), (∫ v in U₁..U₂, ‖Ao M aC (x + h) v - Ac M aC (x + h) u₃‖ ^ 2) =
      ∫ y in (X + h)..(2 * X + h), (∫ v in U₁..U₂, ‖Ao M aC y v - Ac M aC y u₃‖ ^ 2) :=
    intervalIntegral.integral_comp_add_right (fun y => ∫ v in U₁..U₂, ‖Ao M aC y v - Ac M aC y u₃‖ ^ 2) h
  have hR2 := rect_diff_bound M hMpos a (Ao M aC) (Ao_meas M aC) (Ao_ae M aC)
    X (X + h) (2 * X + h) U₁ U₂ u₃ T₀ H B hX10 (by linarith) (by linarith) (by linarith)
    hU₁0 hU₁₂ hU₂1 hu₃0 (by linarith) hU₂u₃ hT₀1 hT₀H hHU₁ hHu₃
    (fun x hx u hu => (Ao_bound M aC x u (by linarith [hx.1]) (lt_of_lt_of_le hU₁0 hu.1.le)).trans
      (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith [hx.1, hu.1])))
    hsmall hB'
  rw [hshift_int] at hmono_x
  -- Simplify constants!
  set J := ∫ t in T₀..H, ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2
  set E := 900 * (T₀ * Real.log (1 + u₃)) ^ 2 * (384 * Real.pi) + 72 * J + 4736 * B
  have hE0 : 0 ≤ E := by
    have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hT₀H fun _ _ => sq_nonneg _
    have hB0 : 0 ≤ B := by
      have := hB' H le_rfl
      have hnn : 0 ≤ ∫ t in H..(2 * H), ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      have : 0 ≤ H / H * ∫ t in H..(2 * H), ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 :=
        mul_nonneg (by positivity) hnn
      linarith
    positivity
  have hU_diff : (X / h) * (U₂ - U₁) ≤ 3 := by
    have : (X / h) * (U₂ - U₁) = 3 - 1 / 3 := by simp only [U₁, U₂]; field_simp
    linarith
  have hT₀δ₃ : (T₀ * Real.log (1 + u₃)) ^ 2 ≤ 1 / L ^ (2 / 15 : ℝ) := by
    have hlog : Real.log (1 + u₃) ≤ u₃ := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u₃); linarith
    have hlog0 : 0 ≤ Real.log (1 + u₃) := Real.log_nonneg (by linarith)
    have hprod : T₀ * u₃ = 1 / L ^ (1 / 15 : ℝ) := by
      rw [hu₃_eq]
      have : L ^ (2 / 15 : ℝ) = L ^ (1 / 15 : ℝ) * L ^ (1 / 15 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      rw [this]; simp only [T₀]; field_simp
    have hsq : (1 / L ^ (1 / 15 : ℝ)) ^ 2 = 1 / L ^ (2 / 15 : ℝ) := by
      rw [div_pow, one_pow, show (L ^ (1 / 15 : ℝ)) ^ 2 = L ^ (2 / 15 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num]
    rw [← hsq, ← hprod]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hlog0) (mul_le_mul_of_nonneg_left hlog (by linarith)) 2
  have hpi_le : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
  have hpi_ge : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h3pi : 3 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hJeq : J = ∫ t in T₀..H, ‖∑ m ∈ M, (a m : ℂ) * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ => by rw [hDeq t]
  have hE_le : E ≤ 2000000 * (1 / L ^ (2 / 15 : ℝ) + J + B) := by
    have h1 : 900 * (T₀ * Real.log (1 + u₃)) ^ 2 * (384 * Real.pi) ≤ 2000000 * (1 / L ^ (2 / 15 : ℝ)) := by
      calc 900 * (T₀ * Real.log (1 + u₃)) ^ 2 * (384 * Real.pi)
          ≤ 900 * (1 / L ^ (2 / 15 : ℝ)) * (384 * 4) := by gcongr
        _ = 1382400 * (1 / L ^ (2 / 15 : ℝ)) := by ring
        _ ≤ 2000000 * (1 / L ^ (2 / 15 : ℝ)) := by gcongr; norm_num
    have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hT₀H fun _ _ => sq_nonneg _
    have hB0 : 0 ≤ B := by
      have := hB' H le_rfl
      have hnn : 0 ≤ ∫ t in H..(2 * H), ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      have : 0 ≤ H / H * ∫ t in H..(2 * H), ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 :=
        mul_nonneg (by positivity) hnn
      linarith
    simp only [E]; linarith
  have hcomb : (1 / X) * ∫ x in X..(2 * X),
        ‖(1 / h : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, aC m) - Ac M aC x u₃‖ ^ 2 ≤
      270 * E + 4800 * (1 / L ^ (2 / 15 : ℝ)) := by
    have h1 : (1 / X) * (54 * (X / h) * ((U₂ - U₁) * (3 * X / (2 * Real.pi)) * E) +
        36 * (X / h) * ((U₂ - U₁) * (3 * X / (2 * Real.pi)) * E) +
        (2 * X - X) * (12 * (400 / L ^ (2 / 15 : ℝ)))) =
        90 * ((X / h) * (U₂ - U₁)) * (3 / (2 * Real.pi)) * E + 4800 * (1 / L ^ (2 / 15 : ℝ)) := by
      field_simp; ring
    have h2 : 90 * ((X / h) * (U₂ - U₁)) * (3 / (2 * Real.pi)) * E ≤ 270 * E := by
      have h2a : 90 * ((X / h) * (U₂ - U₁)) * (3 / (2 * Real.pi)) ≤ 270 := by
        calc 90 * ((X / h) * (U₂ - U₁)) * (3 / (2 * Real.pi))
            ≤ 90 * 3 * 1 := by gcongr
          _ = 270 := by ring
      exact mul_le_mul_of_nonneg_right h2a hE0
    have h3 : (1 / X) * ∫ x in X..(2 * X),
          ‖(1 / h : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, aC m) - Ac M aC x u₃‖ ^ 2 ≤
        (1 / X) * (54 * (X / h) * ((U₂ - U₁) * (3 * X / (2 * Real.pi)) * E) +
          36 * (X / h) * ((U₂ - U₁) * (3 * X / (2 * Real.pi)) * E) +
          (2 * X - X) * (12 * (400 / L ^ (2 / 15 : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left (hmono_x.trans ?_) (by positivity)
      have hp1 : 0 ≤ 54 * (X / h) := by positivity
      have hp2 : 0 ≤ 36 * (X / h) := by positivity
      nlinarith
    linarith
  rw [← hJeq]
  have h1L0 : 0 ≤ 1 / L ^ (2 / 15 : ℝ) := by positivity
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hT₀H fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := by
    have := hB' H le_rfl
    have hnn : 0 ≤ ∫ t in H..(2 * H), ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have : 0 ≤ H / H * ∫ t in H..(2 * H), ‖∑ m ∈ M, ((a m : ℂ) / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 :=
      mul_nonneg (by positivity) hnn
    linarith
  linarith

/-! ## Part G: Main theorem -/

theorem mr_lemma_14 : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨4000000000, Real.exp 100000, by norm_num, ?_⟩
  intro X h₁ hX hh₁ hh₁₂ a ha B hB
  set h₂ := X / Real.log X ^ (1 / 5 : ℝ) with hh₂def
  set M := Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊
  set u₃ := Real.log X ^ (-(2 / 15 : ℝ))
  set aC : ℕ → ℂ := fun m => (a m : ℂ)
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have h1 := single_diff_bound X h₁ h₁ a B hX hh₁ le_rfl hh₁₂ ha hB
  have h2 := single_diff_bound X h₁ h₂ a B hX hh₁ hh₁₂ le_rfl ha hB
  have hpt : ∀ x ∈ Icc X (2 * X),
      |(1 / h₁) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m) -
        (1 / h₂) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m)| ^ 2 ≤
      2 * ‖(1 / h₁ : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, aC m) - Ac M aC x u₃‖ ^ 2 +
      2 * ‖(1 / h₂ : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, aC m) - Ac M aC x u₃‖ ^ 2 := by
    intro x _
    set z₁ : ℂ := (1 / h₁ : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, aC m)
    set z₂ : ℂ := (1 / h₂ : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, aC m)
    set w : ℂ := Ac M aC x u₃
    have hnorm : |(1 / h₁) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m) -
        (1 / h₂) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m)| = ‖z₁ - z₂‖ := by
      have heq : (((1 / h₁) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m) -
          (1 / h₂) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m) : ℝ) : ℂ) = z₁ - z₂ := by
        simp only [z₁, z₂, aC]; push_cast; rfl
      rw [← heq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have htri : ‖z₁ - z₂‖ ≤ ‖z₁ - w‖ + ‖z₂ - w‖ := by
      have : z₁ - z₂ = (z₁ - w) - (z₂ - w) := by ring
      rw [this]; exact norm_sub_le _ _
    have hsq : ‖z₁ - z₂‖ ^ 2 ≤ (‖z₁ - w‖ + ‖z₂ - w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z₁ - w‖ - ‖z₂ - w‖)]
  -- Interval integrability of LHS and both RHS terms
  have hLHS_ii : IntervalIntegrable (fun x =>
      |(1 / h₁) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m) -
        (1 / h₂) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m)| ^ 2) volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hm1 : Measurable fun x : ℝ => (1 / h₁) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m :=
      measurable_const.mul ((measurable_of_countable (fun p : ℕ × ℕ => ∑ m ∈ Finset.Icc p.1 p.2, a m)).comp
        (Nat.measurable_ceil.prodMk (Nat.measurable_floor.comp (measurable_id.add_const h₁))))
    have hm2 : Measurable fun x : ℝ => (1 / h₂) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m :=
      measurable_const.mul ((measurable_of_countable (fun p : ℕ × ℕ => ∑ m ∈ Finset.Icc p.1 p.2, a m)).comp
        (Nat.measurable_ceil.prodMk (Nat.measurable_floor.comp (measurable_id.add_const h₂))))
    have hh₂0 : 0 < h₂ := lt_of_lt_of_le (by linarith) hh₁₂
    refine (integrableOn_const (C := ((h₁ + 1) / h₁ + (h₂ + 1) / h₂) ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
      (((hm1.sub hm2).abs).pow_const 2).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbd : ∀ h : ℝ, 0 < h → |(1 / h) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m| ≤ (h + 1) / h := by
      intro h hh
      rw [abs_mul, one_div, abs_inv, abs_of_pos hh, inv_mul_eq_div]
      gcongr
      calc |∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m|
          ≤ ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, |a m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (1 : ℝ) := Finset.sum_le_sum fun m _ => ha m
        _ = ((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℝ) := by simp
        _ ≤ (x + h) - x + 1 := nat_card_Icc_real x (x + h) (by linarith [hx.1]) (by linarith)
        _ = h + 1 := by ring
    have htri : |(1 / h₁) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m) -
        (1 / h₂) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m)| ≤ (h₁ + 1) / h₁ + (h₂ + 1) / h₂ :=
      (abs_sub _ _).trans (add_le_add (hbd h₁ (by linarith)) (hbd h₂ hh₂0))
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have hRHS_ii : ∀ h : ℝ, 0 < h → IntervalIntegrable (fun x =>
      ‖(1 / h : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, aC m) - Ac M aC x u₃‖ ^ 2) volume X (2 * X) := by
    intro h hh
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hm1 : Measurable fun x : ℝ => (1 / h : ℂ) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, aC m :=
      measurable_const.mul ((measurable_of_countable (fun p : ℕ × ℕ => ∑ m ∈ Finset.Icc p.1 p.2, aC m)).comp
        (Nat.measurable_ceil.prodMk (Nat.measurable_floor.comp (measurable_id.add_const h))))
    have hm2 : Measurable fun x : ℝ => Ac M aC x u₃ := Ac_meas_left M aC u₃
    have hu₃0 : 0 < u₃ := Real.rpow_pos_of_pos (Real.log_pos (by linarith [Real.add_one_le_exp (100000 : ℝ)])) _
    set N := ∑ m ∈ M, ‖aC m‖
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun m _ => norm_nonneg _
    refine (integrableOn_const (C := ((h + 1) / h + N / (X * u₃)) ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hm1.sub hm2).norm.pow_const 2).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb1 : ‖(1 / h : ℂ) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, aC m‖ ≤ (h + 1) / h := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh.le, inv_mul_eq_div]
      gcongr
      calc ‖∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, aC m‖
          ≤ ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, ‖aC m‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (1 : ℝ) := Finset.sum_le_sum fun m _ => by simp [aC, ha m]
        _ = ((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℝ) := by simp
        _ ≤ (x + h) - x + 1 := nat_card_Icc_real x (x + h) (by linarith [hx.1]) (by linarith)
        _ = h + 1 := by ring
    have hb2 : ‖Ac M aC x u₃‖ ≤ N / (X * u₃) :=
      (Ac_bound M aC x u₃ (by linarith [hx.1]) hu₃0).trans
        (div_le_div_of_nonneg_left hN0 (by positivity) (by nlinarith [hx.1]))
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hb1 hb2)) 2
  have hh₂0 : 0 < h₂ := lt_of_lt_of_le (by linarith) hh₁₂
  have hint_le : ∫ x in X..(2 * X),
        |(1 / h₁) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m) -
          (1 / h₂) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m)| ^ 2 ≤
      2 * (∫ x in X..(2 * X), ‖(1 / h₁ : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, aC m) - Ac M aC x u₃‖ ^ 2) +
      2 * (∫ x in X..(2 * X), ‖(1 / h₂ : ℂ) * (∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, aC m) - Ac M aC x u₃‖ ^ 2) := by
    have hm := intervalIntegral.integral_mono_on (by linarith) hLHS_ii
      (((hRHS_ii h₁ (by linarith)).const_mul 2).add ((hRHS_ii h₂ hh₂0).const_mul 2)) hpt
    rw [intervalIntegral.integral_add ((hRHS_ii h₁ (by linarith)).const_mul 2) ((hRHS_ii h₂ hh₂0).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    exact hm
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 1 / X)
  linarith

end MR14

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  MR14.mr_lemma_14
