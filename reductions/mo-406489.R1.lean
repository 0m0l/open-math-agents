import OMAStatements.S_mo_406489
import Mathlib

/-!
# Reduction of MathOverflow 406489 (The MMSE Characterization Conjecture)

This reduction proves inside `R1`:
1. Exact Bayes Gaussian-convolution identity: for any `(Ω, μ, X, Y)` with `X ⟂ᵢ Y`, `Y ~ N(0, 1)`,
   `X ∈ L²(μ)`, and any `t > 0`, letting `ν = μ.map X`:
   `mmse μ X Y t = (∫ x, x^2 ∂ν) - (√(2 π t))⁻¹ * E(ν, t)`, where
   `E(ν, t) = ∫ z, (∫ x, x * exp(-(z - x)^2 / (2 t)) ∂ν)^2 / (∫ x, exp(-(z - x)^2 / (2 t)) ∂ν)`.
   This eliminates the arbitrary probability spaces `(Ω, μ)`, `(Ω', μ')`, the Gaussian noises
   `Y, Y'`, `IndepFun`, and Mathlib's abstract `condExp`.
2. Integrability of the `z`-integrand in `E(ν, t)` for every `L²` probability measure `ν` and
   every `t > 0`, ensuring `E(ν, t)` is a genuine Lebesgue integral (never a junk value).
3. Translation invariance, reflection invariance, and scaling covariance of the Bayes MMSE
   functional, together with the large-noise limit `lim_{t → ∞} R(ν, t) = Var(ν)` for every `L²`
   probability measure `ν` (via an elementary truncation and Gaussian TV bound).
4. Variance equality `Var(X) = Var(X')`, complete proof of the degenerate `Var = 0` (Dirac) case,
   and standardization to mean `0`, variance `1` probability measures `ν, ν'` on `ℝ`.

This isolates the three independent obstructions to recovering a standardized law from `E(ν, t)`:
* `H1`: All-moment standardized laws with equal `E(·, t)` have equal moments of all orders up to
  reflection (extending Ledoux 2016 and Mansanarez–Poly–Swan 2024 beyond symmetric/sign-restricted
  cumulants).
* `H2`: Moment-indeterminate separation — two all-moment standardized laws with identical moments
  of all orders and equal `E(·, t)` must agree up to reflection (where the `t → ∞` Taylor expansion
  is identically equal to all orders).
* `H3`: Heavy-tailed `L²` standardized laws where at least one lacks a finite higher moment.
-/

namespace OMA.R_mo_406489_R1

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_406489
open scoped Topology

/-- Cumulant/moment recovery: two standardized all-moment laws with the same Gaussian-channel
Bayes energy for all `t > 0` have equal moments of all orders up to reflection. -/
def H1 : Prop :=
  ∀ (ν ν' : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'],
    (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν) →
    (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν') →
    (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
    (∫ x : ℝ, x ∂ν') = 0 → (∫ x : ℝ, x ^ 2 ∂ν') = 1 →
    (∀ t : ℝ, 0 < t →
      (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) =
      (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν') ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν'))) →
    (∀ k : ℕ, (∫ x : ℝ, x ^ k ∂ν') = ∫ x : ℝ, x ^ k ∂ν) ∨
      (∀ k : ℕ, (∫ x : ℝ, x ^ k ∂ν') = ∫ x : ℝ, (-x) ^ k ∂ν)

/-- Moment-indeterminate separation: two standardized all-moment laws with identical moments of all
orders and equal Gaussian-channel Bayes energy for all `t > 0` coincide up to reflection. -/
def H2 : Prop :=
  ∀ (ν ν' : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'],
    (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν) →
    (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν') →
    (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
    (∫ x : ℝ, x ∂ν') = 0 → (∫ x : ℝ, x ^ 2 ∂ν') = 1 →
    (∀ k : ℕ, (∫ x : ℝ, x ^ k ∂ν') = ∫ x : ℝ, x ^ k ∂ν) →
    (∀ t : ℝ, 0 < t →
      (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) =
      (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν') ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν'))) →
    ν' = ν ∨ ν' = ν.map Neg.neg

/-- Heavy-tailed `L²` regime: two standardized `L²` laws, at least one lacking a finite higher
moment, with equal Gaussian-channel Bayes energy for all `t > 0` coincide up to reflection. -/
def H3 : Prop :=
  ∀ (ν ν' : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'],
    MemLp id 2 ν → MemLp id 2 ν' →
    ((∃ k : ℕ, ¬ Integrable (fun x : ℝ => |x| ^ k) ν) ∨
      (∃ k : ℕ, ¬ Integrable (fun x : ℝ => |x| ^ k) ν')) →
    (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
    (∫ x : ℝ, x ∂ν') = 0 → (∫ x : ℝ, x ^ 2 ∂ν') = 1 →
    (∀ t : ℝ, 0 < t →
      (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) =
      (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν') ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν'))) →
    ν' = ν ∨ ν' = ν.map Neg.neg

-- ============================================================================
-- Block 1: Gaussian kernel integrability, positivity, and Cauchy-Schwarz
-- ============================================================================

lemma exp_neg_sq_le_one {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Real.exp (-u ^ 2 / (2 * t)) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_div]
  have : 0 ≤ u ^ 2 / (2 * t) := div_nonneg (sq_nonneg u) (by linarith)
  linarith

lemma integrable_id_of_memLp_two {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) :
    Integrable (fun x : ℝ => x) ν :=
  hν.integrable one_le_two

lemma integrable_sq_of_memLp_two {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) :
    Integrable (fun x : ℝ => x ^ 2) ν :=
  hν.integrable_sq

lemma integrable_gaussian_shift (t x : ℝ) (ht : 0 < t) :
    Integrable (fun z : ℝ => Real.exp (-(z - x) ^ 2 / (2 * t))) volume := by
  have h1 : Integrable (fun z : ℝ => Real.exp (-(1 / (2 * t)) * z ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have h2 := h1.comp_sub_right x
  refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [Function.comp_apply]
  congr 1
  ring

lemma integral_gaussian_shift (t x : ℝ) (ht : 0 < t) :
    (∫ z : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t))) = Real.sqrt (2 * Real.pi * t) := by
  have hshift : (∫ z : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t))) =
      ∫ z : ℝ, Real.exp (-(1 / (2 * t)) * z ^ 2) := by
    rw [← integral_sub_right_eq_self (fun z : ℝ => Real.exp (-(1 / (2 * t)) * z ^ 2)) x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    congr 1
    ring
  rw [hshift, integral_gaussian (1 / (2 * t))]
  congr 1
  field_simp [ht.ne']

lemma integrable_exp_kernel_nu {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (t z : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℝ => Real.exp (-(z - x) ^ 2 / (2 * t))) ν := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact exp_neg_sq_le_one ht (z - x)

lemma integrable_mul_exp_kernel_nu {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (t z : ℝ) (ht : 0 < t) {f : ℝ → ℝ} (hf : Integrable f ν) :
    Integrable (fun x : ℝ => f x * Real.exp (-(z - x) ^ 2 / (2 * t))) ν := by
  refine Integrable.mono' hf.norm
    (hf.aestronglyMeasurable.mul (by fun_prop))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (exp_neg_sq_le_one ht (z - x))

lemma gaussian_kernel_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (t z : ℝ) (ht : 0 < t) :
    0 < ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := by
  rw [integral_pos_iff_support_of_nonneg
    (fun x => Real.exp_nonneg _) (integrable_exp_kernel_nu t z ht)]
  have hsupp : Function.support (fun x : ℝ => Real.exp (-(z - x) ^ 2 / (2 * t))) = Set.univ := by
    ext x
    simp [Real.exp_ne_zero]
  rw [hsupp, measure_univ]
  exact zero_lt_one

lemma cauchy_schwarz_gaussian {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (t z : ℝ) (ht : 0 < t) {f : ℝ → ℝ} (hf1 : Integrable f ν)
    (hf2 : Integrable (fun x => (f x) ^ 2) ν) :
    (∫ x : ℝ, f x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 ≤
      (∫ x : ℝ, (f x) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) *
        (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) := by
  let w : ℝ → ℝ := fun x => Real.exp (-(z - x) ^ 2 / (2 * t))
  let A : ℝ := ∫ x : ℝ, (f x) ^ 2 * w x ∂ν
  let B : ℝ := ∫ x : ℝ, f x * w x ∂ν
  let C : ℝ := ∫ x : ℝ, w x ∂ν
  have hC : 0 < C := gaussian_kernel_pos t z ht
  have hAw : Integrable (fun x => (f x) ^ 2 * w x) ν := integrable_mul_exp_kernel_nu t z ht hf2
  have hBw : Integrable (fun x => f x * w x) ν := integrable_mul_exp_kernel_nu t z ht hf1
  have hCw : Integrable w ν := integrable_exp_kernel_nu t z ht
  let r : ℝ := B / C
  have hquad_nn : 0 ≤ ∫ x : ℝ, (f x - r) ^ 2 * w x ∂ν :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  have hexpand : (fun x : ℝ => (f x - r) ^ 2 * w x) =
      fun x => ((f x) ^ 2 * w x - (2 * r) * (f x * w x)) + r ^ 2 * w x := by
    funext x; ring
  have hsub_w : Integrable (fun x : ℝ => (f x) ^ 2 * w x - (2 * r) * (f x * w x)) ν :=
    hAw.sub (hBw.const_mul (2 * r))
  rw [hexpand, integral_add hsub_w (hCw.const_mul (r ^ 2)),
    integral_sub hAw (hBw.const_mul (2 * r)), integral_const_mul, integral_const_mul] at hquad_nn
  have hmul : 0 ≤ (A - 2 * r * B + r ^ 2 * C) * C := mul_nonneg hquad_nn hC.le
  have hsimp : (A - 2 * r * B + r ^ 2 * C) * C = A * C - B ^ 2 := by
    simp only [r]
    field_simp [hC.ne']
    ring
  linarith

lemma integrable_prod_gaussian_mul {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (t : ℝ) (ht : 0 < t) {f : ℝ → ℝ} (hf : Integrable f ν) :
    Integrable (fun p : ℝ × ℝ => f p.1 * Real.exp (-(p.2 - p.1) ^ 2 / (2 * t)))
      (ν.prod volume) := by
  rw [integrable_prod_iff]
  · refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · exact (integrable_gaussian_shift t x ht).const_mul (f x)
    · have hnorm : (fun x : ℝ => ∫ z : ℝ, ‖f x * Real.exp (-(z - x) ^ 2 / (2 * t))‖) =
          fun x : ℝ => ‖f x‖ * Real.sqrt (2 * Real.pi * t) := by
        funext x
        have hpt : (fun z : ℝ => ‖f x * Real.exp (-(z - x) ^ 2 / (2 * t))‖) =
            fun z : ℝ => ‖f x‖ * Real.exp (-(z - x) ^ 2 / (2 * t)) := by
          funext z
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        rw [hpt, integral_const_mul, integral_gaussian_shift t x ht]
      rw [hnorm]
      exact hf.norm.mul_const _
  · exact (hf.aestronglyMeasurable.comp_fst).mul (by fun_prop)

lemma integrable_bayes_integrand {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (t : ℝ) (ht : 0 < t) (hν2 : MemLp id 2 ν) :
    Integrable (fun z : ℝ =>
      (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
        (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) volume := by
  have hf1 : Integrable (fun x : ℝ => x) ν := integrable_id_of_memLp_two hν2
  have hf2 : Integrable (fun x : ℝ => x ^ 2) ν := integrable_sq_of_memLp_two hν2
  have hprod : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / (2 * t)))
      (ν.prod volume) := integrable_prod_gaussian_mul t ht hf2
  have hdom : Integrable (fun z : ℝ => ∫ x : ℝ, x ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)
      volume := hprod.integral_prod_right
  have hmeas_q : StronglyMeasurable
      (fun z : ℝ => ∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) := by
    have hm : StronglyMeasurable
        (fun p : ℝ × ℝ => p.2 * Real.exp (-(p.1 - p.2) ^ 2 / (2 * t))) := by fun_prop
    exact hm.integral_prod_right
  have hmeas_p : StronglyMeasurable
      (fun z : ℝ => ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) := by
    have hm : StronglyMeasurable
        (fun p : ℝ × ℝ => Real.exp (-(p.1 - p.2) ^ 2 / (2 * t))) := by fun_prop
    exact hm.integral_prod_right
  refine Integrable.mono' hdom ((hmeas_q.pow 2).div hmeas_p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hp_pos : 0 < ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := gaussian_kernel_pos t z ht
  have hnn : 0 ≤ (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
      (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) :=
    div_nonneg (sq_nonneg _) hp_pos.le
  rw [Real.norm_of_nonneg hnn, div_le_iff₀ hp_pos]
  exact cauchy_schwarz_gaussian t z ht hf1 hf2

lemma integral_gaussianReal_zero_one_shift (t x : ℝ) (ht : 0 < t) (φ : ℝ → ℝ) :
    (∫ y : ℝ, φ (x + Real.sqrt t * y) ∂gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi * t))⁻¹ *
        ∫ z : ℝ, φ z * Real.exp (-(z - x) ^ 2 / (2 * t)) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hpdf_nn : ∀ y : ℝ, 0 ≤ gaussianPDFReal 0 1 y := fun y => gaussianPDFReal_nonneg 0 1 y
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
    (Filter.Eventually.of_forall fun y => gaussianPDF_lt_top)]
  have hrew : (fun y : ℝ => (gaussianPDF 0 1 y).toReal • φ (x + Real.sqrt t * y)) =
      fun y : ℝ =>
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (φ (x + Real.sqrt t * y) * Real.exp (-((x + Real.sqrt t * y) - x) ^ 2 / (2 * t))) := by
    funext y
    rw [smul_eq_mul, toReal_gaussianPDF, gaussianPDFReal_def]
    simp only [NNReal.coe_one, sub_zero, mul_one, add_sub_cancel_left]
    have hsq : (Real.sqrt t * y) ^ 2 / (2 * t) = y ^ 2 / 2 := by
      rw [mul_pow, Real.sq_sqrt ht.le]
      field_simp [ht.ne']
    rw [neg_div, neg_div, hsq]
    ring
  rw [hrew, integral_const_mul]
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hch : (∫ y : ℝ, φ (x + Real.sqrt t * y) *
        Real.exp (-((x + Real.sqrt t * y) - x) ^ 2 / (2 * t))) =
      (Real.sqrt t)⁻¹ * ∫ z : ℝ, φ z * Real.exp (-(z - x) ^ 2 / (2 * t)) := by
    have h1 := Measure.integral_comp_mul_left
      (fun u : ℝ => φ (x + u) * Real.exp (-((x + u) - x) ^ 2 / (2 * t))) (Real.sqrt t)
    rw [abs_of_pos (inv_pos.mpr hsqrt_pos), smul_eq_mul] at h1
    rw [h1]
    congr 1
    exact integral_add_left_eq_self (fun z : ℝ => φ z * Real.exp (-(z - x) ^ 2 / (2 * t))) x
  rw [hch, ← mul_assoc]
  congr 1
  rw [← mul_inv, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

-- ============================================================================
-- Block 2: Exact Bayes identity for `mmse μ X Y t`
-- ============================================================================

lemma mmse_eq_bayes
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ) (hY_law : μ.map Y = gaussianReal 0 1)
    (hX2 : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    mmse μ X Y t =
      (∫ x : ℝ, x ^ 2 ∂(μ.map X)) -
        (Real.sqrt (2 * Real.pi * t))⁻¹ *
          ∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(μ.map X)) ^ 2 /
            (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(μ.map X)) := by
  let ν : Measure ℝ := μ.map X
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hX.aemeasurable
  have hν2 : MemLp id 2 ν := (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX2
  have hf1 : Integrable (fun x : ℝ => x) ν := integrable_id_of_memLp_two hν2
  have hf2 : Integrable (fun x : ℝ => x ^ 2) ν := integrable_sq_of_memLp_two hν2
  let p_nu : ℝ → ℝ := fun z => ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν
  let q_nu : ℝ → ℝ := fun z => ∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν
  let g : ℝ → ℝ := fun z => q_nu z / p_nu z
  let Z : Ω → ℝ := fun ω => X ω + Real.sqrt t * Y ω
  have hZ_meas : Measurable Z := hX.add (measurable_const.mul hY)
  have hp_meas : Measurable p_nu := by
    have hm : StronglyMeasurable (fun pr : ℝ × ℝ => Real.exp (-(pr.1 - pr.2) ^ 2 / (2 * t))) := by
      fun_prop
    exact hm.integral_prod_right.measurable
  have hq_meas : Measurable q_nu := by
    have hm : StronglyMeasurable
        (fun pr : ℝ × ℝ => pr.2 * Real.exp (-(pr.1 - pr.2) ^ 2 / (2 * t))) := by fun_prop
    exact hm.integral_prod_right.measurable
  have hg_meas : Measurable g := hq_meas.div hp_meas
  have hmap_prod : μ.map (fun ω => (X ω, Y ω)) = ν.prod (gaussianReal 0 1) := by
    rw [← hY_law]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind
  have hX_int : Integrable X μ := hX2.integrable one_le_two
  have hgZ_sq_int : Integrable (fun ω => (g (Z ω)) ^ 2) μ := by
    have hcomp_meas : Measurable (fun p : ℝ × ℝ => (g (p.1 + Real.sqrt t * p.2)) ^ 2) :=
      (hg_meas.comp (measurable_fst.add (measurable_const.mul measurable_snd))).pow_const 2
    have hmap_int : Integrable (fun p : ℝ × ℝ => (g (p.1 + Real.sqrt t * p.2)) ^ 2)
        (ν.prod (gaussianReal 0 1)) := by
      have hprod_ge : Integrable
          (fun pr : ℝ × ℝ => (g pr.2) ^ 2 * Real.exp (-(pr.2 - pr.1) ^ 2 / (2 * t)))
          (ν.prod volume) := by
        have hswap : Integrable
            (fun pr : ℝ × ℝ => (g pr.1) ^ 2 * Real.exp (-(pr.1 - pr.2) ^ 2 / (2 * t)))
            (volume.prod ν) := by
          rw [integrable_prod_iff]
          · refine ⟨Filter.Eventually.of_forall fun z =>
              (integrable_exp_kernel_nu t z ht).const_mul ((g z) ^ 2), ?_⟩
            have hnorm : (fun z : ℝ => ∫ x : ℝ,
                ‖(g z) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t))‖ ∂ν) =
                fun z : ℝ => (q_nu z) ^ 2 / p_nu z := by
              funext z
              have hpt : (fun x : ℝ => ‖(g z) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t))‖) =
                  fun x : ℝ => (g z) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) := by
                funext x
                rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
              rw [hpt, integral_const_mul]
              have hp_pos : 0 < p_nu z := gaussian_kernel_pos t z ht
              have hcalc : (g z) ^ 2 * p_nu z = (q_nu z) ^ 2 / p_nu z := by
                simp only [g]
                field_simp [hp_pos.ne']
              exact hcalc
            rw [hnorm]
            exact integrable_bayes_integrand t ht hν2
          · exact ((hg_meas.comp measurable_fst).pow_const 2).mul (by fun_prop) |>.aestronglyMeasurable
        exact hswap.swap
      rw [integrable_prod_iff hcomp_meas.aestronglyMeasurable]
      have hprod_slices := (integrable_prod_iff hprod_ge.aestronglyMeasurable).mp hprod_ge
      refine ⟨hprod_slices.1.mono fun x hx => ?_, ?_⟩
      · dsimp only at hx ⊢
        have hpdf_eq : gaussianPDF 0 1 =
            fun y => ((Real.toNNReal (gaussianPDFReal 0 1 y) : NNReal) : ENNReal) := by
          ext y
          rw [gaussianPDF_def]
          rfl
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, hpdf_eq,
          integrable_withDensity_iff_integrable_coe_smul
            (measurable_gaussianPDFReal 0 1).real_toNNReal]
        have hrew : (fun y : ℝ => ((Real.toNNReal (gaussianPDFReal 0 1 y) : ℝ) •
              (g (x + Real.sqrt t * y)) ^ 2)) =
            fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
              ((g (x + Real.sqrt t * y)) ^ 2 *
                Real.exp (-((x + Real.sqrt t * y) - x) ^ 2 / (2 * t))) := by
          funext y
          rw [smul_eq_mul, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 y), gaussianPDFReal_def]
          simp only [NNReal.coe_one, sub_zero, mul_one, add_sub_cancel_left]
          have hsq : (Real.sqrt t * y) ^ 2 / (2 * t) = y ^ 2 / 2 := by
            rw [mul_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne']
          rw [neg_div, neg_div, hsq]; ring
        rw [hrew]
        have hcomp_z := (hx.comp_add_left x).comp_mul_left' (Real.sqrt_pos.mpr ht).ne'
        exact hcomp_z.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      · have hnorm_eq : (fun x : ℝ => ∫ y : ℝ, ‖(g (x + Real.sqrt t * y)) ^ 2‖ ∂gaussianReal 0 1) =
            fun x : ℝ => (Real.sqrt (2 * Real.pi * t))⁻¹ *
              ∫ z : ℝ, ‖(g z) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t))‖ := by
          funext x
          have h1 : (fun y : ℝ => ‖(g (x + Real.sqrt t * y)) ^ 2‖) =
              fun y : ℝ => (g (x + Real.sqrt t * y)) ^ 2 := by
            funext y; exact Real.norm_of_nonneg (sq_nonneg _)
          have h2 : (fun z : ℝ => ‖(g z) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t))‖) =
              fun z : ℝ => (g z) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) := by
            funext z
            rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
          rw [h1, h2]
          exact integral_gaussianReal_zero_one_shift t x ht (fun z => (g z) ^ 2)
        rw [hnorm_eq]
        exact hprod_slices.2.const_mul _
    have hmeas_pair : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
    rw [← hmap_prod] at hmap_int
    exact (integrable_map_measure hcomp_meas.aestronglyMeasurable hmeas_pair.aemeasurable).mp hmap_int
  have hgZ_memLp : MemLp (fun ω => g (Z ω)) 2 μ :=
    (memLp_two_iff_integrable_sq (hg_meas.comp hZ_meas).aestronglyMeasurable).mpr hgZ_sq_int
  have hgZ_int : Integrable (fun ω => g (Z ω)) μ := hgZ_memLp.integrable one_le_two
  -- Helper: compute ∫ h(X, Z) ∂μ via Fubini on ν.prod (gaussianReal 0 1)
  have htransfer : ∀ (H : ℝ × ℝ → ℝ), Measurable H →
      Integrable (fun pr : ℝ × ℝ => H (pr.1, pr.2) * Real.exp (-(pr.2 - pr.1) ^ 2 / (2 * t)))
        (ν.prod volume) →
      (∫ ω, H (X ω, Z ω) ∂μ) =
        (Real.sqrt (2 * Real.pi * t))⁻¹ *
          ∫ z : ℝ, ∫ x : ℝ, H (x, z) * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := by
    intro H hH_meas hH_int
    have hcomp_meas : Measurable (fun p : ℝ × ℝ => H (p.1, p.1 + Real.sqrt t * p.2)) :=
      hH_meas.comp (measurable_fst.prodMk (measurable_fst.add (measurable_const.mul measurable_snd)))
    have hmeas_pair : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
    have hmap_eq : (∫ ω, H (X ω, Z ω) ∂μ) =
        ∫ p : ℝ × ℝ, H (p.1, p.1 + Real.sqrt t * p.2) ∂(ν.prod (gaussianReal 0 1)) := by
      rw [← hmap_prod, integral_map hmeas_pair.aemeasurable hcomp_meas.aestronglyMeasurable]
    rw [hmap_eq]
    have hH_slices := (integrable_prod_iff hH_int.aestronglyMeasurable).mp hH_int
    have hprod_int : Integrable (fun p : ℝ × ℝ => H (p.1, p.1 + Real.sqrt t * p.2))
        (ν.prod (gaussianReal 0 1)) := by
      rw [integrable_prod_iff hcomp_meas.aestronglyMeasurable]
      refine ⟨hH_slices.1.mono fun x hx => ?_, ?_⟩
      · dsimp only at hx ⊢
        have hpdf_eq : gaussianPDF 0 1 =
            fun y => ((Real.toNNReal (gaussianPDFReal 0 1 y) : NNReal) : ENNReal) := by
          ext y
          rw [gaussianPDF_def]
          rfl
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, hpdf_eq,
          integrable_withDensity_iff_integrable_coe_smul
            (measurable_gaussianPDFReal 0 1).real_toNNReal]
        have hrew : (fun y : ℝ => ((Real.toNNReal (gaussianPDFReal 0 1 y) : ℝ) •
              H (x, x + Real.sqrt t * y))) =
            fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
              (H (x, x + Real.sqrt t * y) *
                Real.exp (-((x + Real.sqrt t * y) - x) ^ 2 / (2 * t))) := by
          funext y
          rw [smul_eq_mul, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 y), gaussianPDFReal_def]
          simp only [NNReal.coe_one, sub_zero, mul_one, add_sub_cancel_left]
          have hsq : (Real.sqrt t * y) ^ 2 / (2 * t) = y ^ 2 / 2 := by
            rw [mul_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne']
          rw [neg_div, neg_div, hsq]; ring
        rw [hrew]
        have hcomp_z := (hx.comp_add_left x).comp_mul_left' (Real.sqrt_pos.mpr ht).ne'
        exact hcomp_z.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      · have hnorm_eq : (fun x : ℝ => ∫ y : ℝ, ‖H (x, x + Real.sqrt t * y)‖ ∂gaussianReal 0 1) =
            fun x : ℝ => (Real.sqrt (2 * Real.pi * t))⁻¹ *
              ∫ z : ℝ, ‖H (x, z) * Real.exp (-(z - x) ^ 2 / (2 * t))‖ := by
          funext x
          have h2 : (fun z : ℝ => ‖H (x, z) * Real.exp (-(z - x) ^ 2 / (2 * t))‖) =
              fun z : ℝ => ‖H (x, z)‖ * Real.exp (-(z - x) ^ 2 / (2 * t)) := by
            funext z; rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          rw [h2]
          exact integral_gaussianReal_zero_one_shift t x ht (fun z => ‖H (x, z)‖)
        rw [hnorm_eq]
        exact hH_slices.2.const_mul _
    rw [integral_prod _ hprod_int]
    have hinner : ∀ x : ℝ, (∫ y : ℝ, H (x, x + Real.sqrt t * y) ∂gaussianReal 0 1) =
        (Real.sqrt (2 * Real.pi * t))⁻¹ *
          ∫ z : ℝ, H (x, z) * Real.exp (-(z - x) ^ 2 / (2 * t)) :=
      fun x => integral_gaussianReal_zero_one_shift t x ht (fun z => H (x, z))
    simp_rw [hinner]
    rw [integral_const_mul, integral_integral_swap hH_int]
  -- Prove g ∘ Z =ᵐ[μ] μ[X | comap Z _]
  have hcond : (fun ω => g (Z ω)) =ᵐ[μ]
      μ[X | MeasurableSpace.comap Z (inferInstance : MeasurableSpace ℝ)] := by
    let mZ : MeasurableSpace Ω := MeasurableSpace.comap Z (inferInstance : MeasurableSpace ℝ)
    have hmZ : mZ ≤ _ := hZ_meas.comap_le
    have hgZ_mZ : Measurable[mZ] (fun ω => g (Z ω)) := fun s hs =>
      ⟨g ⁻¹' s, hg_meas hs, rfl⟩
    refine ae_eq_condExp_of_forall_setIntegral_eq hmZ hX_int
      (fun s _ _ => hgZ_int.integrableOn) ?_ hgZ_mZ.stronglyMeasurable.aestronglyMeasurable
    intro s hs _
    rcases hs with ⟨u, hu, rfl⟩
    have hX_ind : (∫ ω in Z ⁻¹' u, X ω ∂μ) = ∫ ω, u.indicator (fun _ => (1 : ℝ)) (Z ω) * X ω ∂μ := by
      rw [← integral_indicator (hZ_meas hu)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases hω : Z ω ∈ u <;> simp [hω]
    have hg_ind : (∫ ω in Z ⁻¹' u, g (Z ω) ∂μ) =
        ∫ ω, u.indicator (fun _ => (1 : ℝ)) (Z ω) * g (Z ω) ∂μ := by
      rw [← integral_indicator (hZ_meas hu)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases hω : Z ω ∈ u <;> simp [hω]
    rw [hX_ind, hg_ind]
    have hH1_int : Integrable
        (fun pr : ℝ × ℝ => (u.indicator (fun _ => (1 : ℝ)) pr.2 * pr.1) *
          Real.exp (-(pr.2 - pr.1) ^ 2 / (2 * t))) (ν.prod volume) := by
      refine Integrable.mono' (integrable_prod_gaussian_mul t ht hf1).norm
        (((measurable_const.indicator hu).comp measurable_snd |>.mul measurable_fst).mul
          (by fun_prop) |>.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun pr => ?_)
      by_cases hpr : pr.2 ∈ u
      · simp [hpr, norm_mul]
      · simp [hpr]; positivity
    have hH2_int : Integrable
        (fun pr : ℝ × ℝ => (u.indicator (fun _ => (1 : ℝ)) pr.2 * g pr.2) *
          Real.exp (-(pr.2 - pr.1) ^ 2 / (2 * t))) (ν.prod volume) := by
      have hswap : Integrable
          (fun pr : ℝ × ℝ => (u.indicator (fun _ => (1 : ℝ)) pr.1 * g pr.1) *
            Real.exp (-(pr.1 - pr.2) ^ 2 / (2 * t))) (volume.prod ν) := by
        rw [integrable_prod_iff]
        · refine ⟨Filter.Eventually.of_forall fun z => by
            dsimp only
            exact (integrable_exp_kernel_nu t z ht).const_mul _, ?_⟩
          have hdom : Integrable (fun z : ℝ => ‖q_nu z‖) volume := by
            have h1 := (integrable_prod_gaussian_mul t ht hf1).norm.integral_prod_right
            refine Integrable.mono' h1 hq_meas.norm.aestronglyMeasurable
              (Filter.Eventually.of_forall fun z => ?_)
            rw [norm_norm]
            exact norm_integral_le_integral_norm _
          refine Integrable.mono' hdom ?_ (Filter.Eventually.of_forall fun z => ?_)
          · have hnorm_z : (fun z : ℝ => ∫ x : ℝ,
                ‖(u.indicator (fun _ => (1 : ℝ)) z * g z) *
                  Real.exp (-(z - x) ^ 2 / (2 * t))‖ ∂ν) =
                fun z : ℝ => |u.indicator (fun _ => (1 : ℝ)) z * q_nu z| := by
              funext z
              have hpt : (fun x : ℝ => ‖(u.indicator (fun _ => (1 : ℝ)) z * g z) *
                    Real.exp (-(z - x) ^ 2 / (2 * t))‖) =
                  fun x : ℝ => |u.indicator (fun _ => (1 : ℝ)) z * g z| *
                    Real.exp (-(z - x) ^ 2 / (2 * t)) := by
                funext x
                rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
              rw [hpt, integral_const_mul]
              have hp_pos : 0 < p_nu z := gaussian_kernel_pos t z ht
              change |u.indicator (fun _ => (1 : ℝ)) z * g z| * p_nu z = _
              rw [← abs_of_pos hp_pos, ← abs_mul, mul_assoc]
              simp only [g, div_mul_cancel₀ _ hp_pos.ne']
            rw [hnorm_z]
            exact (((measurable_const.indicator hu).mul hq_meas).abs).aestronglyMeasurable
          · have hpt : (fun x : ℝ => ‖(u.indicator (fun _ => (1 : ℝ)) z * g z) *
                  Real.exp (-(z - x) ^ 2 / (2 * t))‖) =
                fun x : ℝ => |u.indicator (fun _ => (1 : ℝ)) z * g z| *
                  Real.exp (-(z - x) ^ 2 / (2 * t)) := by
              funext x
              rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hpt, integral_const_mul]
            have hp_pos : 0 < p_nu z := gaussian_kernel_pos t z ht
            change |u.indicator (fun _ => (1 : ℝ)) z * g z| * p_nu z ≤ ‖q_nu z‖
            by_cases hz : z ∈ u
            · simp only [Set.indicator_of_mem hz, one_mul, g, abs_div, abs_of_pos hp_pos,
                div_mul_cancel₀ _ hp_pos.ne', Real.norm_eq_abs, le_refl]
            · simp only [Set.indicator_of_notMem hz, zero_mul, abs_zero, norm_nonneg]
        · exact (((measurable_const.indicator hu).comp measurable_fst |>.mul
            (hg_meas.comp measurable_fst)).mul (by fun_prop)).aestronglyMeasurable
      exact hswap.swap
    rw [htransfer (fun pr => u.indicator (fun _ => (1 : ℝ)) pr.2 * g pr.2)
          (((measurable_const.indicator hu).comp measurable_snd).mul (hg_meas.comp measurable_snd))
          hH2_int,
        htransfer (fun pr => u.indicator (fun _ => (1 : ℝ)) pr.2 * pr.1)
          (((measurable_const.indicator hu).comp measurable_snd).mul measurable_fst)
          hH1_int]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have h1 : (∫ x : ℝ, (u.indicator (fun _ => (1 : ℝ)) z * g z) *
          Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) =
        u.indicator (fun _ => (1 : ℝ)) z * q_nu z := by
      rw [integral_const_mul]
      have hp_pos : 0 < p_nu z := gaussian_kernel_pos t z ht
      simp only [g, p_nu]
      rw [mul_assoc, div_mul_cancel₀ _ hp_pos.ne']
    have h2 : (∫ x : ℝ, (u.indicator (fun _ => (1 : ℝ)) z * x) *
          Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) =
        u.indicator (fun _ => (1 : ℝ)) z * q_nu z := by
      simp_rw [mul_assoc]
      rw [integral_const_mul]
    dsimp only
    rw [h1, h2]
  -- Evaluate mmse using hcond
  have hmmse_eq : mmse μ X Y t = ∫ ω, (X ω - g (Z ω)) ^ 2 ∂μ := by
    unfold mmse
    refine integral_congr_ae ?_
    filter_upwards [hcond] with ω hω
    rw [hω]
  rw [hmmse_eq]
  have hXsq_int : Integrable (fun ω => (X ω) ^ 2) μ := hX2.integrable_sq
  have hXg_int : Integrable (fun ω => X ω * g (Z ω)) μ := hX2.integrable_mul hgZ_memLp
  have hexp : (fun ω => (X ω - g (Z ω)) ^ 2) =
      fun ω => ((X ω) ^ 2 - 2 * (X ω * g (Z ω))) + (g (Z ω)) ^ 2 := by
    funext ω; ring
  have hsub_int : Integrable (fun ω => (X ω) ^ 2 - 2 * (X ω * g (Z ω))) μ :=
    hXsq_int.sub (hXg_int.const_mul 2)
  rw [hexp, integral_add hsub_int hgZ_sq_int,
    integral_sub hXsq_int (hXg_int.const_mul 2), integral_const_mul]
  have hterm1 : (∫ ω, (X ω) ^ 2 ∂μ) = ∫ x : ℝ, x ^ 2 ∂ν := by
    rw [← integral_map hX.aemeasurable (by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable]
  have hXg_prod_int : Integrable
      (fun pr : ℝ × ℝ => (pr.1 * g pr.2) * Real.exp (-(pr.2 - pr.1) ^ 2 / (2 * t)))
      (ν.prod volume) := by
    have hswap : Integrable
        (fun pr : ℝ × ℝ => (pr.2 * g pr.1) * Real.exp (-(pr.1 - pr.2) ^ 2 / (2 * t)))
        (volume.prod ν) := by
      rw [integrable_prod_iff]
      · refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
        · have hrew : (fun x : ℝ => (x * g z) * Real.exp (-(z - x) ^ 2 / (2 * t))) =
              fun x : ℝ => g z * (x * Real.exp (-(z - x) ^ 2 / (2 * t))) := by
            funext x; ring
          rw [hrew]
          exact (integrable_mul_exp_kernel_nu t z ht hf1).const_mul (g z)
        · have hdom : Integrable (fun z : ℝ =>
              ∫ x : ℝ, x ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) volume :=
            (integrable_prod_gaussian_mul t ht hf2).integral_prod_right
          have hnorm_le : ∀ z : ℝ,
              (∫ x : ℝ, ‖(x * g z) * Real.exp (-(z - x) ^ 2 / (2 * t))‖ ∂ν) ≤
              ∫ x : ℝ, x ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := by
            intro z
            have hpt : (fun x : ℝ => ‖(x * g z) * Real.exp (-(z - x) ^ 2 / (2 * t))‖) =
                fun x : ℝ => |g z| * (|x| * Real.exp (-(z - x) ^ 2 / (2 * t))) := by
              funext x
              rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                Real.norm_of_nonneg (Real.exp_nonneg _)]
              ring
            rw [hpt, integral_const_mul]
            have hp_pos : 0 < p_nu z := gaussian_kernel_pos t z ht
            have hcs1 : (∫ x : ℝ, |x| * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 ≤
                (∫ x : ℝ, x ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) * p_nu z := by
              have h := cauchy_schwarz_gaussian t z ht hf1.norm
                (by simpa [sq_abs] using hf2)
              simpa [sq_abs] using h
            have hcs2 : (q_nu z) ^ 2 ≤
                (∫ x : ℝ, x ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) * p_nu z :=
              cauchy_schwarz_gaussian t z ht hf1 hf2
            have hA_nn : 0 ≤ ∫ x : ℝ, x ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν :=
              integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
            have hprod_le : (|q_nu z| * ∫ x : ℝ, |x| * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 ≤
                ((∫ x : ℝ, x ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) * p_nu z) ^ 2 := by
              rw [mul_pow, sq_abs]
              have hnn1 : 0 ≤ (q_nu z) ^ 2 := sq_nonneg _
              have hnn2 : 0 ≤ (∫ x : ℝ, |x| * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 := sq_nonneg _
              have hnn3 : 0 ≤ (∫ x : ℝ, x ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) * p_nu z :=
                mul_nonneg hA_nn hp_pos.le
              nlinarith
            have hlin : |q_nu z| * (∫ x : ℝ, |x| * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ≤
                (∫ x : ℝ, x ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) * p_nu z := by
              have hl_nn : 0 ≤ |q_nu z| * ∫ x : ℝ, |x| * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν :=
                mul_nonneg (abs_nonneg _)
                  (integral_nonneg fun x => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
              have hr_nn : 0 ≤ (∫ x : ℝ, x ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) * p_nu z :=
                mul_nonneg hA_nn hp_pos.le
              nlinarith
            simp only [g, abs_div, abs_of_pos hp_pos]
            rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]
            exact hlin
          have hm_abs : StronglyMeasurable
              (fun z : ℝ => ∫ x : ℝ, ‖(x * g z) * Real.exp (-(z - x) ^ 2 / (2 * t))‖ ∂ν) := by
            have hm : StronglyMeasurable
                (fun pr : ℝ × ℝ => ‖(pr.2 * g pr.1) * Real.exp (-(pr.1 - pr.2) ^ 2 / (2 * t))‖) :=
              ((measurable_snd.mul (hg_meas.comp measurable_fst)).mul (by fun_prop)).norm.stronglyMeasurable
            exact hm.integral_prod_right
          refine Integrable.mono' hdom hm_abs.aestronglyMeasurable
            (Filter.Eventually.of_forall fun z => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          exact hnorm_le z
      · exact ((measurable_snd.mul (hg_meas.comp measurable_fst)).mul (by fun_prop)).aestronglyMeasurable
    exact hswap.swap
  have hgg_prod_int : Integrable
      (fun pr : ℝ × ℝ => (g pr.2) ^ 2 * Real.exp (-(pr.2 - pr.1) ^ 2 / (2 * t)))
      (ν.prod volume) := by
    have hswap : Integrable
        (fun pr : ℝ × ℝ => (g pr.1) ^ 2 * Real.exp (-(pr.1 - pr.2) ^ 2 / (2 * t)))
        (volume.prod ν) := by
      rw [integrable_prod_iff]
      · refine ⟨Filter.Eventually.of_forall fun z => by
          dsimp only
          exact (integrable_exp_kernel_nu t z ht).const_mul _, ?_⟩
        have hnorm : (fun z : ℝ => ∫ x : ℝ,
            ‖(g z) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t))‖ ∂ν) =
            fun z : ℝ => (q_nu z) ^ 2 / p_nu z := by
          funext z
          have hpt : (fun x : ℝ => ‖(g z) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t))‖) =
              fun x : ℝ => (g z) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) := by
            funext x
            rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
          rw [hpt, integral_const_mul]
          have hp_pos : 0 < p_nu z := gaussian_kernel_pos t z ht
          have hcalc : (g z) ^ 2 * p_nu z = (q_nu z) ^ 2 / p_nu z := by
            simp only [g]
            field_simp [hp_pos.ne']
          exact hcalc
        rw [hnorm]
        exact integrable_bayes_integrand t ht hν2
      · exact (((hg_meas.comp measurable_fst).pow_const 2).mul (by fun_prop)).aestronglyMeasurable
    exact hswap.swap
  have hterm2 : (∫ ω, X ω * g (Z ω) ∂μ) =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * ∫ z : ℝ, (q_nu z) ^ 2 / p_nu z := by
    rw [htransfer (fun pr => pr.1 * g pr.2) (measurable_fst.mul (hg_meas.comp measurable_snd))
      hXg_prod_int]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hrew : (fun x : ℝ => (x * g z) * Real.exp (-(z - x) ^ 2 / (2 * t))) =
        fun x : ℝ => g z * (x * Real.exp (-(z - x) ^ 2 / (2 * t))) := by
      funext x; ring
    dsimp only
    rw [hrew, integral_const_mul]
    simp only [g, q_nu]
    ring
  have hterm3 : (∫ ω, (g (Z ω)) ^ 2 ∂μ) =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * ∫ z : ℝ, (q_nu z) ^ 2 / p_nu z := by
    rw [htransfer (fun pr => (g pr.2) ^ 2) ((hg_meas.comp measurable_snd).pow_const 2) hgg_prod_int]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [integral_const_mul]
    have hp_pos : 0 < p_nu z := gaussian_kernel_pos t z ht
    have hcalc : (g z) ^ 2 * p_nu z = (q_nu z) ^ 2 / p_nu z := by
      simp only [g]
      field_simp [hp_pos.ne']
    exact hcalc
  rw [hterm1, hterm2, hterm3]
  ring

-- ============================================================================
-- Block 3: Translation invariance, reflection invariance, and scaling covariance
-- ============================================================================

lemma R_law_map_add {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : MemLp id 2 ν)
    (c t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 ∂(ν.map (· + c))) -
      (Real.sqrt (2 * Real.pi * t))⁻¹ *
        (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(ν.map (· + c))) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(ν.map (· + c)))) =
    (∫ x : ℝ, x ^ 2 ∂ν) -
      (Real.sqrt (2 * Real.pi * t))⁻¹ *
        (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) := by
  have hf1 : Integrable (fun x : ℝ => x) ν := integrable_id_of_memLp_two hν2
  have hf2 : Integrable (fun x : ℝ => x ^ 2) ν := integrable_sq_of_memLp_two hν2
  have hadd_m : Measurable (fun x : ℝ => x + c) := measurable_id.add measurable_const
  have hsq : (∫ x : ℝ, x ^ 2 ∂(ν.map (· + c))) =
      (∫ x : ℝ, x ^ 2 ∂ν) + 2 * c * (∫ x : ℝ, x ∂ν) + c ^ 2 := by
    rw [integral_map hadd_m.aemeasurable (by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable]
    have hexp : (fun x : ℝ => (x + c) ^ 2) = fun x => (x ^ 2 + (2 * c) * x) + c ^ 2 := by
      funext x; ring
    have hadd_int : Integrable (fun x : ℝ => x ^ 2 + (2 * c) * x) ν :=
      hf2.add (hf1.const_mul (2 * c))
    rw [hexp, integral_add hadd_int (integrable_const (c ^ 2)),
      integral_add hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  have hshift :
      (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(ν.map (· + c))) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(ν.map (· + c)))) =
      ∫ z : ℝ, (∫ x : ℝ, (x + c) * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) := by
    rw [← integral_add_right_eq_self _ c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hnum : (∫ x : ℝ, x * Real.exp (-((z + c) - x) ^ 2 / (2 * t)) ∂(ν.map (· + c))) =
        ∫ x : ℝ, (x + c) * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := by
      rw [integral_map hadd_m.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hsub : z + c - (x + c) = z - x := by ring
      dsimp only
      rw [hsub]
    have hden : (∫ x : ℝ, Real.exp (-((z + c) - x) ^ 2 / (2 * t)) ∂(ν.map (· + c))) =
        ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := by
      rw [integral_map hadd_m.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hsub : z + c - (x + c) = z - x := by ring
      dsimp only
      rw [hsub]
    dsimp only
    rw [hnum, hden]
  have hdecomp :
      (∫ z : ℝ, (∫ x : ℝ, (x + c) * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) =
      (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) +
        2 * c * (Real.sqrt (2 * Real.pi * t) * ∫ x : ℝ, x ∂ν) +
        c ^ 2 * Real.sqrt (2 * Real.pi * t) := by
    have hpt : ∀ z : ℝ,
        (∫ x : ℝ, (x + c) * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
            (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) =
        ((∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
            (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) +
          (2 * c) * (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) +
          c ^ 2 * (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) := by
      intro z
      have hlin : (∫ x : ℝ, (x + c) * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) =
          (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) +
            c * (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) := by
        have h1 : (fun x : ℝ => (x + c) * Real.exp (-(z - x) ^ 2 / (2 * t))) =
            fun x => x * Real.exp (-(z - x) ^ 2 / (2 * t)) +
              c * Real.exp (-(z - x) ^ 2 / (2 * t)) := by
          funext x; ring
        rw [h1, integral_add (integrable_mul_exp_kernel_nu t z ht hf1)
          ((integrable_exp_kernel_nu t z ht).const_mul c), integral_const_mul]
      have hp_pos : 0 < ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν :=
        gaussian_kernel_pos t z ht
      rw [hlin]
      set P : ℝ := ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν
      set Q : ℝ := ∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν
      field_simp [hp_pos.ne']
      ring
    simp_rw [hpt]
    have hi1 := integrable_bayes_integrand t ht hν2
    have hi2 : Integrable (fun z : ℝ => ∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)
        volume := (integrable_prod_gaussian_mul t ht hf1).integral_prod_right
    have hi3 : Integrable (fun z : ℝ => ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) volume := by
      simpa using (integrable_prod_gaussian_mul t ht (integrable_const (1 : ℝ))).integral_prod_right
    have hi12 : Integrable (fun z : ℝ =>
        (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) +
        (2 * c) * (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) volume :=
      hi1.add (hi2.const_mul (2 * c))
    rw [integral_add hi12 (hi3.const_mul (c ^ 2)),
      integral_add hi1 (hi2.const_mul (2 * c)), integral_const_mul, integral_const_mul]
    have hq_int : (∫ z : ℝ, ∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) =
        Real.sqrt (2 * Real.pi * t) * ∫ x : ℝ, x ∂ν := by
      rw [← integral_integral_swap (integrable_prod_gaussian_mul t ht hf1)]
      have hinner : ∀ x : ℝ, (∫ z : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t))) =
          Real.sqrt (2 * Real.pi * t) * x := by
        intro x
        rw [integral_const_mul, integral_gaussian_shift t x ht, mul_comm]
      simp_rw [hinner]
      rw [integral_const_mul]
    have hp_int : (∫ z : ℝ, ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) =
        Real.sqrt (2 * Real.pi * t) := by
      have h1 : Integrable (fun p : ℝ × ℝ => Real.exp (-(p.2 - p.1) ^ 2 / (2 * t)))
          (ν.prod volume) := by
        simpa only [one_mul] using integrable_prod_gaussian_mul t ht (integrable_const (1 : ℝ))
      rw [← integral_integral_swap h1]
      simp_rw [integral_gaussian_shift t _ ht]
      rw [integral_const, probReal_univ, one_smul]
    rw [hq_int, hp_int]
  rw [hsq, hshift, hdecomp]
  have hs_ne : Real.sqrt (2 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs_ne]
  ring

lemma E_map_neg {ν : Measure ℝ} [IsProbabilityMeasure ν] (t : ℝ) :
    (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(ν.map Neg.neg)) ^ 2 /
        (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(ν.map Neg.neg))) =
    ∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
        (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) := by
  rw [← integral_neg_eq_self (fun z : ℝ =>
    (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(ν.map Neg.neg)) ^ 2 /
      (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(ν.map Neg.neg))) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hnum : (∫ x : ℝ, x * Real.exp (-(-z - x) ^ 2 / (2 * t)) ∂(ν.map Neg.neg)) =
      -(∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) := by
    rw [integral_map measurable_neg.aemeasurable (by fun_prop), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hsq : (-z - -x) ^ 2 = (z - x) ^ 2 := by ring
    dsimp only
    rw [hsq]
    ring
  have hden : (∫ x : ℝ, Real.exp (-(-z - x) ^ 2 / (2 * t)) ∂(ν.map Neg.neg)) =
      ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := by
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hsq : (-z - -x) ^ 2 = (z - x) ^ 2 := by ring
    dsimp only
    rw [hsq]
  rw [hnum, hden, neg_sq]

lemma E_map_mul {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ t : ℝ} (hσ : 0 < σ) :
    (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·))) ^ 2 /
        (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·)))) =
    σ ^ 3 * ∫ u : ℝ, (∫ x : ℝ, x * Real.exp (-(u - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
        (∫ x : ℝ, Real.exp (-(u - x) ^ 2 / (2 * t)) ∂ν) := by
  have hm : Measurable (fun x : ℝ => σ * x) := measurable_const.mul measurable_id
  have hch := Measure.integral_comp_mul_left
    (fun z : ℝ => (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·))) ^ 2 /
      (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·)))) σ
  rw [abs_of_pos (inv_pos.mpr hσ), smul_eq_mul] at hch
  have hinv : (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·))) ^ 2 /
        (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·)))) =
      σ * ∫ u : ℝ, (∫ x : ℝ, x * Real.exp (-(σ * u - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·))) ^ 2 /
        (∫ x : ℝ, Real.exp (-(σ * u - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·))) := by
    rw [hch, ← mul_assoc σ σ⁻¹, mul_inv_cancel₀ hσ.ne', one_mul]
  rw [hinv]
  have hinner : ∀ u : ℝ,
      (∫ x : ℝ, x * Real.exp (-(σ * u - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·))) ^ 2 /
        (∫ x : ℝ, Real.exp (-(σ * u - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·))) =
      σ ^ 2 * ((∫ x : ℝ, x * Real.exp (-(u - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
        (∫ x : ℝ, Real.exp (-(u - x) ^ 2 / (2 * t)) ∂ν)) := by
    intro u
    have hnum : (∫ x : ℝ, x * Real.exp (-(σ * u - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·))) =
        σ * ∫ x : ℝ, x * Real.exp (-(u - x) ^ 2 / (2 * t)) ∂ν := by
      rw [integral_map hm.aemeasurable (by fun_prop), ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hexp : -(σ * u - σ * x) ^ 2 / (2 * (σ ^ 2 * t)) = -(u - x) ^ 2 / (2 * t) := by
        have h1 : (σ * u - σ * x) ^ 2 = σ ^ 2 * (u - x) ^ 2 := by ring
        rw [h1]
        have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
        field_simp [hσ2]
      dsimp only
      rw [hexp]
      ring
    have hden : (∫ x : ℝ, Real.exp (-(σ * u - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂(ν.map (σ * ·))) =
        ∫ x : ℝ, Real.exp (-(u - x) ^ 2 / (2 * t)) ∂ν := by
      rw [integral_map hm.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hexp : -(σ * u - σ * x) ^ 2 / (2 * (σ ^ 2 * t)) = -(u - x) ^ 2 / (2 * t) := by
        have h1 : (σ * u - σ * x) ^ 2 = σ ^ 2 * (u - x) ^ 2 := by ring
        rw [h1]
        have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
        field_simp [hσ2]
      dsimp only
      rw [hexp]
    rw [hnum, hden, mul_pow, mul_div_assoc]
  simp_rw [hinner]
  rw [integral_const_mul]
  ring

-- ============================================================================
-- Block 4: Gaussian TV bound, large-noise limit R(ν, t) → Var(ν), and Dirac case
-- ============================================================================

lemma integral_abs_exp_sub_exp_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    (∫ z : ℝ, |Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) ≤ 2 * x := by
  let f : ℝ → ℝ := fun z => Real.exp (-(z - x) ^ 2 / (2 * t))
  let g : ℝ → ℝ := fun z => Real.exp (-z ^ 2 / (2 * t))
  have hf_int : Integrable f volume := integrable_gaussian_shift t x ht
  have hg_int : Integrable g volume := by simpa using integrable_gaussian_shift t 0 ht
  have habs_int : Integrable (fun z => |f z - g z|) volume := (hf_int.sub hg_int).norm
  have hsplit : (∫ z : ℝ, |f z - g z|) =
      (∫ z in Set.Ici (x / 2), |f z - g z|) + (∫ z in Set.Iio (x / 2), |f z - g z|) := by
    have hdisj : Disjoint (Set.Ici (x / 2)) (Set.Iio (x / 2)) :=
      Set.disjoint_left.mpr fun z h1 h2 => not_le_of_gt (Set.mem_Iio.mp h2) (Set.mem_Ici.mp h1)
    rw [← setIntegral_union hdisj
      measurableSet_Iio habs_int.integrableOn habs_int.integrableOn,
      Set.Ici_union_Iio, setIntegral_univ]
  have hge : ∀ z ∈ Set.Ici (x / 2), g z ≤ f z := by
    intro z hz
    rw [Set.mem_Ici] at hz
    apply Real.exp_le_exp.mpr
    have hsq : (z - x) ^ 2 ≤ z ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hle : ∀ z ∈ Set.Iio (x / 2), f z ≤ g z := by
    intro z hz
    rw [Set.mem_Iio] at hz
    apply Real.exp_le_exp.mpr
    have hsq : z ^ 2 ≤ (z - x) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hpart1 : (∫ z in Set.Ici (x / 2), |f z - g z|) =
      ∫ u in Set.Ico (-(x / 2)) (x / 2), g u := by
    have h1 : (∫ z in Set.Ici (x / 2), |f z - g z|) =
        (∫ z in Set.Ici (x / 2), f z) - (∫ z in Set.Ici (x / 2), g z) := by
      rw [← integral_sub hf_int.integrableOn hg_int.integrableOn]
      refine setIntegral_congr_fun measurableSet_Ici (fun z hz => ?_)
      exact abs_of_nonneg (sub_nonneg.mpr (hge z hz))
    have hshift : (∫ z in Set.Ici (x / 2), f z) = ∫ u in Set.Ici (-(x / 2)), g u := by
      have hpre : (fun z : ℝ => z - x) ⁻¹' Set.Ici (-(x / 2)) = Set.Ici (x / 2) := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ici]; constructor <;> intro h <;> linarith
      have hm_sub : Measurable (fun z : ℝ => z - x) := by fun_prop
      rw [← hpre, ← integral_indicator (measurableSet_Ici.preimage hm_sub),
        ← integral_indicator measurableSet_Ici]
      have hcomp : (fun z : ℝ => ((fun z : ℝ => z - x) ⁻¹' Set.Ici (-(x / 2))).indicator f z) =
          fun z : ℝ => (Set.Ici (-(x / 2))).indicator g (z - x) := by
        funext z
        by_cases hz : z - x ∈ Set.Ici (-(x / 2))
        · rw [Set.indicator_of_mem (show z ∈ (fun z : ℝ => z - x) ⁻¹' Set.Ici (-(x / 2)) from hz),
            Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem
            (show z ∉ (fun z : ℝ => z - x) ⁻¹' Set.Ici (-(x / 2)) from hz),
            Set.indicator_of_notMem hz]
      rw [hcomp]
      exact integral_sub_right_eq_self ((Set.Ici (-(x / 2))).indicator g) x
    have hunion : (∫ u in Set.Ici (-(x / 2)), g u) =
        (∫ u in Set.Ico (-(x / 2)) (x / 2), g u) + (∫ u in Set.Ici (x / 2), g u) := by
      have hdisj : Disjoint (Set.Ico (-(x / 2)) (x / 2)) (Set.Ici (x / 2)) :=
        Set.disjoint_left.mpr fun u h1 h2 => not_le_of_gt (Set.mem_Ico.mp h1).2 (Set.mem_Ici.mp h2)
      rw [← setIntegral_union hdisj
        measurableSet_Ici hg_int.integrableOn hg_int.integrableOn,
        Set.Ico_union_Ici_eq_Ici (by linarith)]
    linarith
  have hpart2 : (∫ z in Set.Iio (x / 2), |f z - g z|) =
      ∫ u in Set.Ico (-(x / 2)) (x / 2), g u := by
    have h1 : (∫ z in Set.Iio (x / 2), |f z - g z|) =
        (∫ z in Set.Iio (x / 2), g z) - (∫ z in Set.Iio (x / 2), f z) := by
      rw [← integral_sub hg_int.integrableOn hf_int.integrableOn]
      refine setIntegral_congr_fun measurableSet_Iio (fun z hz => ?_)
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (hle z hz))
    have hshift : (∫ z in Set.Iio (x / 2), f z) = ∫ u in Set.Iio (-(x / 2)), g u := by
      have hpre : (fun z : ℝ => z - x) ⁻¹' Set.Iio (-(x / 2)) = Set.Iio (x / 2) := by
        ext z; simp only [Set.mem_preimage, Set.mem_Iio]; constructor <;> intro h <;> linarith
      have hm_sub : Measurable (fun z : ℝ => z - x) := by fun_prop
      rw [← hpre, ← integral_indicator (measurableSet_Iio.preimage hm_sub),
        ← integral_indicator measurableSet_Iio]
      have hcomp : (fun z : ℝ => ((fun z : ℝ => z - x) ⁻¹' Set.Iio (-(x / 2))).indicator f z) =
          fun z : ℝ => (Set.Iio (-(x / 2))).indicator g (z - x) := by
        funext z
        by_cases hz : z - x ∈ Set.Iio (-(x / 2))
        · rw [Set.indicator_of_mem (show z ∈ (fun z : ℝ => z - x) ⁻¹' Set.Iio (-(x / 2)) from hz),
            Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem
            (show z ∉ (fun z : ℝ => z - x) ⁻¹' Set.Iio (-(x / 2)) from hz),
            Set.indicator_of_notMem hz]
      rw [hcomp]
      exact integral_sub_right_eq_self ((Set.Iio (-(x / 2))).indicator g) x
    have hunion : (∫ u in Set.Iio (x / 2), g u) =
        (∫ u in Set.Iio (-(x / 2)), g u) + (∫ u in Set.Ico (-(x / 2)) (x / 2), g u) := by
      have hdisj : Disjoint (Set.Iio (-(x / 2))) (Set.Ico (-(x / 2)) (x / 2)) :=
        Set.disjoint_left.mpr fun u h1 h2 => not_le_of_gt (Set.mem_Iio.mp h1) (Set.mem_Ico.mp h2).1
      rw [← setIntegral_union hdisj
        measurableSet_Ico hg_int.integrableOn hg_int.integrableOn,
        Set.Iio_union_Ico_eq_Iio (by linarith)]
    linarith
  have hbound : (∫ u in Set.Ico (-(x / 2)) (x / 2), g u) ≤ x := by
    have h1 : (∫ u in Set.Ico (-(x / 2)) (x / 2), g u) ≤
        ∫ _u in Set.Ico (-(x / 2)) (x / 2), (1 : ℝ) := by
      refine setIntegral_mono_on hg_int.integrableOn (integrableOn_const (by simp))
        measurableSet_Ico (fun u _ => exp_neg_sq_le_one ht u)
    have h2 : (∫ _u in Set.Ico (-(x / 2)) (x / 2), (1 : ℝ)) = x := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    linarith
  linarith

lemma integral_abs_exp_sub_exp {t x : ℝ} (ht : 0 < t) :
    (∫ z : ℝ, |Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) ≤ 2 * |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact integral_abs_exp_sub_exp_nonneg ht hx
  · rw [abs_of_nonpos hx]
    have hneg : (∫ z : ℝ, |Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) =
        ∫ z : ℝ, |Real.exp (-(z - (-x)) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))| := by
      rw [← integral_neg_eq_self (fun z : ℝ =>
        |Real.exp (-(z - (-x)) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) volume]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      have h1 : (-z - -x) ^ 2 = (z - x) ^ 2 := by ring
      have h2 : (-z) ^ 2 = z ^ 2 := by ring
      dsimp only
      rw [h1, h2]
    rw [hneg]
    exact integral_abs_exp_sub_exp_nonneg ht (by linarith)

set_option maxHeartbeats 1000000 in
lemma tendsto_E_div_sqrt_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : MemLp id 2 ν) (hmean : (∫ x : ℝ, x ∂ν) = 0) :
    Tendsto (fun t : ℝ =>
      (Real.sqrt (2 * Real.pi * t))⁻¹ *
        ∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν))
      atTop (nhds 0) := by
  have hf1 : Integrable (fun x : ℝ => x) ν := integrable_id_of_memLp_two hν2
  have hf2 : Integrable (fun x : ℝ => x ^ 2) ν := integrable_sq_of_memLp_two hν2
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: pick M ≥ 1 so ν({|x| ≤ M}) ≥ 1/2 and ∫_{|x| > M} x^2 dν < ε / 20
  have htail_zero : Tendsto (fun n : ℕ => ∫ x : ℝ,
      ({x : ℝ | (n : ℝ) < |x|}).indicator (fun x => x ^ 2) x ∂ν) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) ∂ν := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => x ^ 2)
      (fun n => (hf2.indicator (measurableSet_lt measurable_const measurable_abs)).aestronglyMeasurable)
      hf2
      (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · by_cases hx : (n : ℝ) < |x|
      · simp [hx, Real.norm_of_nonneg (sq_nonneg x)]
      · simp [hx, sq_nonneg x]
    · obtain ⟨N, hN⟩ := exists_nat_gt |x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) (fun n hn => ?_)
      have hnot : ¬ ((n : ℝ) < |x|) := by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      simp [hnot]
  have hmass_one : Tendsto (fun n : ℕ => ∫ x : ℝ,
      ({x : ℝ | |x| ≤ (n : ℝ)}).indicator (fun _ => (1 : ℝ)) x ∂ν) atTop (nhds 1) := by
    suffices Tendsto (fun n : ℕ => ∫ x : ℝ,
        ({x : ℝ | |x| ≤ (n : ℝ)}).indicator (fun _ => (1 : ℝ)) x ∂ν)
        atTop (nhds (∫ _x : ℝ, (1 : ℝ) ∂ν)) by
      simpa using this
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((integrable_const (1 : ℝ)).indicator
        (measurableSet_le measurable_abs measurable_const)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · by_cases hx : |x| ≤ (n : ℝ) <;> simp [hx]
    · obtain ⟨N, hN⟩ := exists_nat_gt |x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) (fun n hn => ?_)
      have hle : |x| ≤ (n : ℝ) := by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      simp [hle]
  have hev1 : ∀ᶠ n : ℕ in atTop,
      (∫ x : ℝ, ({x : ℝ | (n : ℝ) < |x|}).indicator (fun x => x ^ 2) x ∂ν) < ε / 20 := by
    have h := (Metric.tendsto_atTop.mp htail_zero) (ε / 20) (by linarith)
    rcases h with ⟨N₁, hN₁⟩
    rw [eventually_atTop]
    refine ⟨N₁, fun n hn => ?_⟩
    have hd := hN₁ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)] at hd
    exact hd
  have hev2 : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) / 2 < ∫ x : ℝ, ({x : ℝ | |x| ≤ (n : ℝ)}).indicator (fun _ => (1 : ℝ)) x ∂ν := by
    have h := (Metric.tendsto_atTop.mp hmass_one) (1 / 2) (by norm_num)
    rcases h with ⟨N₂, hN₂⟩
    rw [eventually_atTop]
    refine ⟨N₂, fun n hn => ?_⟩
    have hd := hN₂ n hn
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hev3 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) := by
    rw [eventually_atTop]
    exact ⟨1, fun n hn => by exact_mod_cast hn⟩
  obtain ⟨N, ⟨hN_tail, hN_mass⟩, hN_ge1⟩ := ((hev1.and hev2).and hev3).exists
  let M : ℝ := (N : ℝ)
  have hM_pos : 0 < M := by linarith
  let A : Set ℝ := {x : ℝ | |x| ≤ M}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_abs measurable_const
  have hAc_eq : Aᶜ = {x : ℝ | M < |x|} := by ext x; simp [A]
  have hnuA_eq : (ν A).toReal = ∫ x : ℝ, A.indicator (fun _ => (1 : ℝ)) x ∂ν := by
    rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_one, Measure.real]
  have hnuA_half : (1 : ℝ) / 2 < (ν A).toReal := by rw [hnuA_eq]; exact hN_mass
  have hnuA_pos : 0 < (ν A).toReal := by linarith
  have hnuA_le1 : (ν A).toReal ≤ 1 := by
    rw [hnuA_eq]
    calc (∫ x : ℝ, A.indicator (fun _ => (1 : ℝ)) x ∂ν)
        ≤ ∫ _x : ℝ, (1 : ℝ) ∂ν :=
          integral_mono ((integrable_const 1).indicator hA_meas) (integrable_const 1)
            (fun x => by by_cases hx : x ∈ A <;> simp [hx])
      _ = 1 := by simp
  let m1 : ℝ := (∫ x in A, x ∂ν) / (ν A).toReal
  have hm1_abs_M : |m1| ≤ M := by
    simp only [m1, abs_div, abs_of_pos hnuA_pos]
    rw [div_le_iff₀ hnuA_pos]
    calc |∫ x in A, x ∂ν|
        ≤ ∫ x in A, |x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _x in A, M ∂ν := by
          refine setIntegral_mono_on hf1.norm.integrableOn (integrableOn_const (by simp))
            hA_meas (fun x hx => hx)
      _ = M * (ν A).toReal := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have htail_sq : (∫ x in Aᶜ, x ^ 2 ∂ν) < ε / 20 := by
    rw [← integral_indicator hA_meas.compl, hAc_eq]
    exact hN_tail
  have hm1_sq : m1 ^ 2 ≤ 4 * ∫ x in Aᶜ, x ^ 2 ∂ν := by
    have hsum0 : (∫ x in A, x ∂ν) + (∫ x in Aᶜ, x ∂ν) = 0 := by
      rw [← setIntegral_union disjoint_compl_right hA_meas.compl hf1.integrableOn hf1.integrableOn,
        Set.union_compl_self, setIntegral_univ, hmean]
    have heq_neg : (∫ x in A, x ∂ν) = -(∫ x in Aᶜ, x ∂ν) := by linarith
    have habs : |∫ x in A, x ∂ν| ≤ ∫ x in Aᶜ, |x| ∂ν := by
      rw [heq_neg, abs_neg]
      exact abs_integral_le_integral_abs
    have hcs_ac : (∫ x in Aᶜ, |x| ∂ν) ^ 2 ≤ ∫ x in Aᶜ, x ^ 2 ∂ν := by
      have h1 : (∫ x : ℝ, (Aᶜ.indicator (fun x => |x|) x) ∂ν) ^ 2 ≤
          (∫ x : ℝ, (Aᶜ.indicator (fun x => |x|) x) ^ 2 ∂ν) * (∫ _x : ℝ, (1 : ℝ) ∂ν) := by
        let r : ℝ := ∫ x : ℝ, Aᶜ.indicator (fun x => |x|) x ∂ν
        have hnn : 0 ≤ ∫ x : ℝ, (Aᶜ.indicator (fun x => |x|) x - r) ^ 2 ∂ν :=
          integral_nonneg (fun _ => sq_nonneg _)
        have hi1 : Integrable (Aᶜ.indicator (fun x : ℝ => |x|)) ν := hf1.norm.indicator hA_meas.compl
        have hi2 : Integrable (fun x : ℝ => (Aᶜ.indicator (fun x : ℝ => |x|) x) ^ 2) ν := by
          refine Integrable.congr (hf2.indicator hA_meas.compl)
            (Filter.Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ Aᶜ <;> simp [hx, sq_abs]
        have hexp : (fun x : ℝ => (Aᶜ.indicator (fun x => |x|) x - r) ^ 2) =
            fun x => ((Aᶜ.indicator (fun x => |x|) x) ^ 2 - (2 * r) * Aᶜ.indicator (fun x => |x|) x) +
              r ^ 2 := by funext x; ring
        have hsub_i : Integrable
            (fun x : ℝ => (Aᶜ.indicator (fun x => |x|) x) ^ 2 - (2 * r) * Aᶜ.indicator (fun x => |x|) x) ν :=
          hi2.sub (hi1.const_mul (2 * r))
        rw [hexp, integral_add hsub_i (integrable_const (r ^ 2)),
          integral_sub hi2 (hi1.const_mul (2 * r)), integral_const_mul, integral_const,
          probReal_univ, one_smul] at hnn
        simp only [integral_const, probReal_univ, one_smul, mul_one]
        nlinarith
      rw [integral_indicator hA_meas.compl] at h1
      have hsq_ind : (fun x : ℝ => (Aᶜ.indicator (fun x : ℝ => |x|) x) ^ 2) =
          Aᶜ.indicator (fun x => x ^ 2) := by
        funext x; by_cases hx : x ∈ Aᶜ <;> simp [hx, sq_abs]
      rw [hsq_ind, integral_indicator hA_meas.compl] at h1
      simpa using h1
    have hsq_num : (∫ x in A, x ∂ν) ^ 2 ≤ ∫ x in Aᶜ, x ^ 2 ∂ν := by
      calc (∫ x in A, x ∂ν) ^ 2
          = |∫ x in A, x ∂ν| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ x in Aᶜ, |x| ∂ν) ^ 2 := by
            have hnn1 : 0 ≤ |∫ x in A, x ∂ν| := abs_nonneg _
            nlinarith
        _ ≤ ∫ x in Aᶜ, x ^ 2 ∂ν := hcs_ac
    simp only [m1, div_pow]
    rw [div_le_iff₀ (sq_pos_of_pos hnuA_pos)]
    have hden_ge : (1 : ℝ) / 4 ≤ (ν A).toReal ^ 2 := by nlinarith
    have htail_nn : 0 ≤ ∫ x in Aᶜ, x ^ 2 ∂ν := integral_nonneg (fun _ => sq_nonneg _)
    nlinarith
  let f1 : ℝ → ℝ := A.indicator (fun x => x - m1)
  let f2 : ℝ → ℝ := fun x => if x ∈ A then m1 else x
  have hf1_plus_f2 : ∀ x : ℝ, f1 x + f2 x = x := by
    intro x
    by_cases hx : x ∈ A <;> simp [f1, f2, hx]
  have hf1_int0 : (∫ x : ℝ, f1 x ∂ν) = 0 := by
    simp only [f1, integral_indicator hA_meas]
    rw [integral_sub hf1.integrableOn (integrableOn_const (by simp)), setIntegral_const,
      smul_eq_mul, Measure.real]
    simp only [m1]
    rw [mul_div_cancel₀ _ hnuA_pos.ne', sub_self]
  have hf1_abs : ∀ x : ℝ, |f1 x| ≤ 2 * M := by
    intro x
    by_cases hx : x ∈ A
    · simp only [f1, Set.indicator_of_mem hx]
      have hxM : |x| ≤ M := hx
      calc |x - m1| ≤ |x| + |m1| := abs_sub x m1
        _ ≤ M + M := add_le_add hxM hm1_abs_M
        _ = 2 * M := by ring
    · simp only [f1, Set.indicator_of_notMem hx, abs_zero]
      linarith
  have hf1_int : Integrable f1 ν :=
    (hf1.sub (integrable_const m1)).indicator hA_meas
  have hf2_int : Integrable f2 ν := by
    have : f2 = fun x => x - f1 x := by funext x; linarith [hf1_plus_f2 x]
    rw [this]; exact hf1.sub hf1_int
  have hf2_sq_int : Integrable (fun x => (f2 x) ^ 2) ν := by
    have : (fun x : ℝ => (f2 x) ^ 2) =
        fun x => A.indicator (fun _ => m1 ^ 2) x + Aᶜ.indicator (fun x => x ^ 2) x := by
      funext x
      by_cases hx : x ∈ A <;> simp [f2, hx]
    rw [this]
    exact ((integrable_const _).indicator hA_meas).add (hf2.indicator hA_meas.compl)
  have hf2_sq_bd : (∫ x : ℝ, (f2 x) ^ 2 ∂ν) ≤ 5 * ∫ x in Aᶜ, x ^ 2 ∂ν := by
    have hrew : (fun x : ℝ => (f2 x) ^ 2) =
        fun x => A.indicator (fun _ => m1 ^ 2) x + Aᶜ.indicator (fun x => x ^ 2) x := by
      funext x
      by_cases hx : x ∈ A <;> simp [f2, hx]
    rw [hrew, integral_add ((integrable_const _).indicator hA_meas) (hf2.indicator hA_meas.compl),
      integral_indicator_const _ hA_meas, smul_eq_mul, Measure.real, integral_indicator hA_meas.compl]
    have : (ν A).toReal * m1 ^ 2 ≤ m1 ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hnuA_le1
    linarith
  -- Step 2: choose T > 0 so 16 * M^3 / √(2 π T) < ε / 2
  refine ⟨max 1 ((32 * M ^ 3 / ε) ^ 2 / (2 * Real.pi) + 1), fun t ht_ge => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) ht_ge)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have hE_nn : 0 ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ *
      ∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
        (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) :=
    mul_nonneg (inv_nonneg.mpr hsqrt_pos.le)
      (integral_nonneg fun z => div_nonneg (sq_nonneg _) (gaussian_kernel_pos t z ht).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hE_nn]
  -- Pointwise split q^2 / p ≤ 2 q1^2 / p + 2 q2^2 / p
  have hpt_bound : ∀ z : ℝ,
      (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ≤
      2 * (4 * M ^ 2 *
            ∫ x : ℝ, A.indicator (fun x =>
              |Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x ∂ν) +
        2 * (∫ x : ℝ, (f2 x) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) := by
    intro z
    have hp_pos : 0 < ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := gaussian_kernel_pos t z ht
    have hq_split : (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) =
        (∫ x : ℝ, f1 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) +
        (∫ x : ℝ, f2 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) := by
      rw [← integral_add (integrable_mul_exp_kernel_nu t z ht hf1_int)
        (integrable_mul_exp_kernel_nu t z ht hf2_int)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← add_mul, hf1_plus_f2 x]
    have h2ab : (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ≤
        2 * ((∫ x : ℝ, f1 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) +
        2 * ((∫ x : ℝ, f2 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) := by
      rw [hq_split, ← mul_add, ← add_div, div_le_iff₀ hp_pos, mul_assoc,
        div_mul_cancel₀ _ hp_pos.ne']
      nlinarith [sq_nonneg ((∫ x : ℝ, f1 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) -
        (∫ x : ℝ, f2 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν))]
    have hq1_le_2Mp : |∫ x : ℝ, f1 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν| ≤
        2 * M * ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := by
      calc |∫ x : ℝ, f1 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν|
          ≤ ∫ x : ℝ, |f1 x * Real.exp (-(z - x) ^ 2 / (2 * t))| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ, (2 * M) * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := by
            refine integral_mono (integrable_mul_exp_kernel_nu t z ht hf1_int).norm
              ((integrable_exp_kernel_nu t z ht).const_mul (2 * M)) (fun x => ?_)
            rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
            exact mul_le_mul_of_nonneg_right (hf1_abs x) (Real.exp_nonneg _)
        _ = 2 * M * ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := integral_const_mul _ _
    have hq1_sub : (∫ x : ℝ, f1 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) =
        ∫ x : ℝ, f1 x * (Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))) ∂ν := by
      have h0 : (∫ x : ℝ, f1 x * Real.exp (-z ^ 2 / (2 * t)) ∂ν) = 0 := by
        rw [integral_mul_const, hf1_int0, zero_mul]
      have h1 : (fun x : ℝ => f1 x * (Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t)))) =
          fun x => f1 x * Real.exp (-(z - x) ^ 2 / (2 * t)) - f1 x * Real.exp (-z ^ 2 / (2 * t)) := by
        funext x; ring
      rw [h1, integral_sub (integrable_mul_exp_kernel_nu t z ht hf1_int) (hf1_int.mul_const _),
        h0, sub_zero]
    have hq1_abs : |∫ x : ℝ, f1 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν| ≤
        2 * M * ∫ x : ℝ, A.indicator (fun x =>
          |Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x ∂ν := by
      rw [hq1_sub]
      calc |∫ x : ℝ, f1 x * (Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))) ∂ν|
          ≤ ∫ x : ℝ, |f1 x * (Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t)))| ∂ν :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ, (2 * M) * A.indicator (fun x =>
              |Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x ∂ν := by
            have hint_l : Integrable (fun x : ℝ =>
                |f1 x * (Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t)))|) ν := by
              refine ((integrable_mul_exp_kernel_nu t z ht hf1_int).sub
                (hf1_int.mul_const (Real.exp (-z ^ 2 / (2 * t))))).norm.congr
                (Filter.Eventually.of_forall fun x => ?_)
              simp only [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub]
            have hint_r : Integrable (fun x : ℝ =>
                A.indicator (fun x =>
                  |Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x) ν :=
              ((integrable_exp_kernel_nu t z ht).sub (integrable_const _)).norm.indicator hA_meas
            refine integral_mono hint_l (hint_r.const_mul (2 * M)) (fun x => ?_)
            by_cases hx : x ∈ A
            · simp only [Set.indicator_of_mem hx, abs_mul]
              exact mul_le_mul_of_nonneg_right (hf1_abs x) (abs_nonneg _)
            · simp [f1, hx]
        _ = 2 * M * ∫ x : ℝ, A.indicator (fun x =>
              |Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x ∂ν :=
            integral_const_mul _ _
    have hterm1_le : (∫ x : ℝ, f1 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ≤
        4 * M ^ 2 * ∫ x : ℝ, A.indicator (fun x =>
          |Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x ∂ν := by
      rw [div_le_iff₀ hp_pos, ← sq_abs]
      have hnn1 : 0 ≤ |∫ x : ℝ, f1 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν| := abs_nonneg _
      have hnn2 : 0 ≤ 2 * M * ∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν :=
        mul_nonneg (by linarith) hp_pos.le
      nlinarith [mul_le_mul hq1_le_2Mp hq1_abs hnn1 hnn2]
    have hterm2_le : (∫ x : ℝ, f2 x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
          (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ≤
        ∫ x : ℝ, (f2 x) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν := by
      rw [div_le_iff₀ hp_pos]
      exact cauchy_schwarz_gaussian t z ht hf2_int hf2_sq_int
    linarith
  -- Integrate the two upper-bound terms over z
  have hprod_tv : Integrable (fun pr : ℝ × ℝ =>
      A.indicator (fun x => |Real.exp (-(pr.2 - x) ^ 2 / (2 * t)) -
        Real.exp (-pr.2 ^ 2 / (2 * t))|) pr.1) (ν.prod volume) := by
    rw [integrable_prod_iff]
    · refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
      · by_cases hx : x ∈ A
        · simp only [Set.indicator_of_mem hx]
          exact ((integrable_gaussian_shift t x ht).sub
            (by simpa using integrable_gaussian_shift t 0 ht)).norm
        · simp [hx]
      · refine Integrable.mono' (integrable_const (2 * M)) ?_ (Filter.Eventually.of_forall fun x => ?_)
        · have hm : StronglyMeasurable (fun pr : ℝ × ℝ =>
              ‖A.indicator (fun x => |Real.exp (-(pr.2 - x) ^ 2 / (2 * t)) -
                Real.exp (-pr.2 ^ 2 / (2 * t))|) pr.1‖) := by
            have h1 : Measurable (fun pr : ℝ × ℝ =>
                |Real.exp (-(pr.2 - pr.1) ^ 2 / (2 * t)) - Real.exp (-pr.2 ^ 2 / (2 * t))|) := by
              fun_prop
            have h2_norm : (fun pr : ℝ × ℝ =>
                ‖A.indicator (fun x => |Real.exp (-(pr.2 - x) ^ 2 / (2 * t)) -
                  Real.exp (-pr.2 ^ 2 / (2 * t))|) pr.1‖) =
                fun pr : ℝ × ℝ => ‖(A ×ˢ Set.univ).indicator (fun pr : ℝ × ℝ =>
                  |Real.exp (-(pr.2 - pr.1) ^ 2 / (2 * t)) - Real.exp (-pr.2 ^ 2 / (2 * t))|) pr‖ := by
              funext ⟨x, z⟩; by_cases hx : x ∈ A <;> simp [hx]
            rw [h2_norm]
            exact (h1.indicator (hA_meas.prod MeasurableSet.univ)).norm.stronglyMeasurable
          exact hm.integral_prod_right.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          by_cases hx : x ∈ A
          · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_abs]
            have hle := integral_abs_exp_sub_exp (x := x) ht
            have hxM : |x| ≤ M := hx
            linarith
          · simp only [Set.indicator_of_notMem hx, norm_zero, integral_zero]
            linarith
    · have h1 : Measurable (fun pr : ℝ × ℝ =>
          |Real.exp (-(pr.2 - pr.1) ^ 2 / (2 * t)) - Real.exp (-pr.2 ^ 2 / (2 * t))|) := by
        fun_prop
      have h2 : (fun pr : ℝ × ℝ =>
          A.indicator (fun x => |Real.exp (-(pr.2 - x) ^ 2 / (2 * t)) -
            Real.exp (-pr.2 ^ 2 / (2 * t))|) pr.1) =
          (A ×ˢ Set.univ).indicator (fun pr : ℝ × ℝ =>
            |Real.exp (-(pr.2 - pr.1) ^ 2 / (2 * t)) - Real.exp (-pr.2 ^ 2 / (2 * t))|) := by
        funext ⟨x, z⟩; by_cases hx : x ∈ A <;> simp [hx]
      rw [h2]
      exact (h1.indicator (hA_meas.prod MeasurableSet.univ)).aestronglyMeasurable
  have hint_tv : Integrable (fun z : ℝ => ∫ x : ℝ,
      A.indicator (fun x => |Real.exp (-(z - x) ^ 2 / (2 * t)) -
        Real.exp (-z ^ 2 / (2 * t))|) x ∂ν) volume := hprod_tv.integral_prod_right
  have hint_f2 : Integrable (fun z : ℝ =>
      ∫ x : ℝ, (f2 x) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) volume :=
    (integrable_prod_gaussian_mul t ht hf2_sq_int).integral_prod_right
  have hsum_int : Integrable (fun z : ℝ =>
      2 * (4 * M ^ 2 * ∫ x : ℝ, A.indicator (fun x =>
          |Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x ∂ν) +
        2 * ∫ x : ℝ, (f2 x) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) volume :=
    ((hint_tv.const_mul (4 * M ^ 2)).const_mul 2).add (hint_f2.const_mul 2)
  have hE_le := integral_mono (integrable_bayes_integrand t ht hν2) hsum_int hpt_bound
  rw [integral_add ((hint_tv.const_mul (4 * M ^ 2)).const_mul 2) (hint_f2.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul] at hE_le
  have hI1_le : (∫ z : ℝ, ∫ x : ℝ, A.indicator (fun u =>
      |Real.exp (-(z - u) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x ∂ν) ≤ 2 * M := by
    rw [← integral_integral_swap hprod_tv]
    have hinner_le : ∀ x : ℝ, (∫ z : ℝ, A.indicator (fun u =>
        |Real.exp (-(z - u) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x) ≤ 2 * M := by
      intro x
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx]
        have hxM : |x| ≤ M := hx
        linarith [integral_abs_exp_sub_exp (x := x) ht]
      · simp only [Set.indicator_of_notMem hx, integral_zero]
        linarith
    have hleft : Integrable (fun x : ℝ => ∫ z : ℝ, A.indicator (fun u =>
        |Real.exp (-(z - u) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x) ν :=
      hprod_tv.integral_prod_left
    calc (∫ x : ℝ, (∫ z : ℝ, A.indicator (fun u =>
            |Real.exp (-(z - u) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x) ∂ν)
        ≤ ∫ _x : ℝ, (2 * M) ∂ν :=
          integral_mono hleft (integrable_const (2 * M)) hinner_le
      _ = 2 * M := by simp
  have hI2_eq : (∫ z : ℝ, ∫ x : ℝ, (f2 x) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) =
      Real.sqrt (2 * Real.pi * t) * ∫ x : ℝ, (f2 x) ^ 2 ∂ν := by
    rw [← integral_integral_swap (integrable_prod_gaussian_mul t ht hf2_sq_int)]
    have hinner : ∀ x : ℝ, (∫ z : ℝ, (f2 x) ^ 2 * Real.exp (-(z - x) ^ 2 / (2 * t))) =
        Real.sqrt (2 * Real.pi * t) * (f2 x) ^ 2 := by
      intro x
      rw [integral_const_mul, integral_gaussian_shift t x ht, mul_comm]
    simp_rw [hinner, integral_const_mul]
  have hcomb : (Real.sqrt (2 * Real.pi * t))⁻¹ *
      (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
        (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) ≤
      (Real.sqrt (2 * Real.pi * t))⁻¹ * (16 * M ^ 3) + 2 * ∫ x : ℝ, (f2 x) ^ 2 ∂ν := by
    have h1 := mul_le_mul_of_nonneg_left hE_le (inv_nonneg.mpr hsqrt_pos.le)
    rw [hI2_eq, mul_add] at h1
    have h2 : (Real.sqrt (2 * Real.pi * t))⁻¹ *
        (2 * (Real.sqrt (2 * Real.pi * t) * ∫ x : ℝ, (f2 x) ^ 2 ∂ν)) =
        2 * ∫ x : ℝ, (f2 x) ^ 2 ∂ν := by
      field_simp [hsqrt_pos.ne']
    rw [h2] at h1
    have h3 : (Real.sqrt (2 * Real.pi * t))⁻¹ *
        (2 * (4 * M ^ 2 * ∫ z : ℝ, ∫ x : ℝ, A.indicator (fun x =>
          |Real.exp (-(z - x) ^ 2 / (2 * t)) - Real.exp (-z ^ 2 / (2 * t))|) x ∂ν)) ≤
        (Real.sqrt (2 * Real.pi * t))⁻¹ * (16 * M ^ 3) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsqrt_pos.le)
      nlinarith
    linarith
  have hpart_t : (Real.sqrt (2 * Real.pi * t))⁻¹ * (16 * M ^ 3) < ε / 2 := by
    have ht_big : (32 * M ^ 3 / ε) ^ 2 / (2 * Real.pi) < t := by
      have := le_trans (le_max_right _ _) ht_ge
      linarith
    have hsq_big : (32 * M ^ 3 / ε) ^ 2 < 2 * Real.pi * t := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)] at ht_big
      linarith
    have hsqrt_big : 32 * M ^ 3 / ε < Real.sqrt (2 * Real.pi * t) :=
      Real.lt_sqrt_of_sq_lt hsq_big
    rw [inv_mul_eq_div, div_lt_iff₀ hsqrt_pos]
    have h32 : 32 * M ^ 3 < ε * Real.sqrt (2 * Real.pi * t) := by
      rw [div_lt_iff₀ hε] at hsqrt_big
      linarith
    linarith
  linarith

lemma eq_dirac_zero_of_integral_sq_eq_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : MemLp id 2 ν) (hsq : (∫ x : ℝ, x ^ 2 ∂ν) = 0) :
    ν = Measure.dirac 0 := by
  have hae : (fun x : ℝ => x ^ 2) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (integrable_sq_of_memLp_two hν2)).mp hsq
  have hzero : ∀ᵐ x : ℝ ∂ν, x = 0 := by
    filter_upwards [hae] with x hx
    exact sq_eq_zero_iff.mp hx
  have hcompl_zero : ν ({(0 : ℝ)}ᶜ) = 0 := by
    rwa [ae_iff] at hzero
  ext s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem h0, Pi.one_apply]
    have hsub : sᶜ ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := fun x hx hEq =>
      hx (by rw [Set.mem_singleton_iff] at hEq; exact hEq ▸ h0)
    have hsc : ν sᶜ = 0 := measure_mono_null hsub hcompl_zero
    have hunion := measure_add_measure_compl (μ := ν) hs
    rw [hsc, add_zero, measure_univ] at hunion
    exact hunion
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0]
    have hsub : s ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := fun x hx hEq =>
      h0 (by rw [Set.mem_singleton_iff] at hEq; exact hEq ▸ hx)
    exact measure_mono_null hsub hcompl_zero

-- ============================================================================
-- Block 5: Main reduction theorem
-- ============================================================================

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_406489.main := by
  intro hH1 hH2 hH3 Ω _ μ _ X Y Ω' _ μ' _ X' Y' hX hY hind hY_law hX2
    hX' hY' hind' hY'_law hX'2 hmmse_eq
  let ν₀ : Measure ℝ := μ.map X
  let ν₀' : Measure ℝ := μ'.map X'
  have : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_map hX.aemeasurable
  have : IsProbabilityMeasure ν₀' := Measure.isProbabilityMeasure_map hX'.aemeasurable
  have hν₀2 : MemLp id 2 ν₀ := (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX2
  have hν₀'2 : MemLp id 2 ν₀' :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX'.aemeasurable).mpr hX'2
  -- Center both distributions
  let m : ℝ := ∫ x : ℝ, x ∂ν₀
  let m' : ℝ := ∫ x : ℝ, x ∂ν₀'
  let ν₁ : Measure ℝ := ν₀.map (· + (-m))
  let ν₁' : Measure ℝ := ν₀'.map (· + (-m'))
  have hm_sub : Measurable (fun x : ℝ => x + (-m)) := by fun_prop
  have hm'_sub : Measurable (fun x : ℝ => x + (-m')) := by fun_prop
  have : IsProbabilityMeasure ν₁ := Measure.isProbabilityMeasure_map hm_sub.aemeasurable
  have : IsProbabilityMeasure ν₁' := Measure.isProbabilityMeasure_map hm'_sub.aemeasurable
  have hν₁2 : MemLp id 2 ν₁ := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hm_sub.aemeasurable]
    exact hν₀2.add (memLp_const (-m))
  have hν₁'2 : MemLp id 2 ν₁' := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hm'_sub.aemeasurable]
    exact hν₀'2.add (memLp_const (-m'))
  have hν₁_mean : (∫ x : ℝ, x ∂ν₁) = 0 := by
    rw [integral_map hm_sub.aemeasurable (by fun_prop : Measurable (fun x : ℝ => x)).aestronglyMeasurable,
      integral_add (integrable_id_of_memLp_two hν₀2) (integrable_const (-m)),
      integral_const, probReal_univ, one_smul]
    simp [m]
  have hν₁'_mean : (∫ x : ℝ, x ∂ν₁') = 0 := by
    rw [integral_map hm'_sub.aemeasurable (by fun_prop : Measurable (fun x : ℝ => x)).aestronglyMeasurable,
      integral_add (integrable_id_of_memLp_two hν₀'2) (integrable_const (-m')),
      integral_const, probReal_univ, one_smul]
    simp [m']
  -- Equal centered R_law for all t > 0
  have hR₁_eq : ∀ t : ℝ, 0 < t →
      (∫ x : ℝ, x ^ 2 ∂ν₁) -
        (Real.sqrt (2 * Real.pi * t))⁻¹ *
          (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν₁) ^ 2 /
            (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν₁)) =
      (∫ x : ℝ, x ^ 2 ∂ν₁') -
        (Real.sqrt (2 * Real.pi * t))⁻¹ *
          (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν₁') ^ 2 /
            (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν₁')) := by
    intro t ht
    rw [R_law_map_add hν₀2 (-m) t ht, R_law_map_add hν₀'2 (-m') t ht,
      ← mmse_eq_bayes hX hY hind hY_law hX2 ht,
      ← mmse_eq_bayes hX' hY' hind' hY'_law hX'2 ht]
    exact hmmse_eq t ht.le
  -- Recover equal variances from t → ∞
  have hvar_eq : (∫ x : ℝ, x ^ 2 ∂ν₁) = ∫ x : ℝ, x ^ 2 ∂ν₁' := by
    have ht1 : Tendsto (fun t : ℝ =>
        (∫ x : ℝ, x ^ 2 ∂ν₁) -
          (Real.sqrt (2 * Real.pi * t))⁻¹ *
            (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν₁) ^ 2 /
              (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν₁)))
        atTop (nhds (∫ x : ℝ, x ^ 2 ∂ν₁)) := by
      simpa using tendsto_const_nhds.sub (tendsto_E_div_sqrt_zero hν₁2 hν₁_mean)
    have ht2 : Tendsto (fun t : ℝ =>
        (∫ x : ℝ, x ^ 2 ∂ν₁') -
          (Real.sqrt (2 * Real.pi * t))⁻¹ *
            (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν₁') ^ 2 /
              (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν₁')))
        atTop (nhds (∫ x : ℝ, x ^ 2 ∂ν₁')) := by
      simpa using tendsto_const_nhds.sub (tendsto_E_div_sqrt_zero hν₁'2 hν₁'_mean)
    have ht1' : Tendsto (fun t : ℝ =>
        (∫ x : ℝ, x ^ 2 ∂ν₁') -
          (Real.sqrt (2 * Real.pi * t))⁻¹ *
            (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν₁') ^ 2 /
              (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν₁')))
        atTop (nhds (∫ x : ℝ, x ^ 2 ∂ν₁)) := by
      refine ht1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact hR₁_eq t ht
    exact tendsto_nhds_unique ht1' ht2
  let v : ℝ := ∫ x : ℝ, x ^ 2 ∂ν₁
  have hv_nn : 0 ≤ v := integral_nonneg (fun _ => sq_nonneg _)
  -- Case 1: degenerate Var = 0 (Dirac)
  by_cases hv0 : v = 0
  · have hν₁_dir : ν₁ = Measure.dirac 0 := eq_dirac_zero_of_integral_sq_eq_zero hν₁2 hv0
    have hν₁'_dir : ν₁' = Measure.dirac 0 :=
      eq_dirac_zero_of_integral_sq_eq_zero hν₁'2 (hvar_eq.symm.trans hv0)
    have hmap_dirac : ∀ (f : ℝ → ℝ) (a : ℝ), Measurable f →
        (Measure.dirac a).map f = Measure.dirac (f a) := by
      intro f a hf
      ext s hs
      rw [Measure.map_apply hf hs, Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ hs]
      rfl
    have hν₀_dir : ν₀ = Measure.dirac m := by
      have hcomp : ν₀ = ν₁.map (· + m) := by
        simp only [ν₁]
        rw [Measure.map_map (by fun_prop : Measurable (fun x : ℝ => x + m)) hm_sub]
        have : ((fun x : ℝ => x + m) ∘ (fun x : ℝ => x + (-m))) = id := by
          funext x; simp
        rw [this, Measure.map_id]
      rw [hcomp, hν₁_dir, hmap_dirac _ _ (by fun_prop)]
      simp
    have hν₀'_dir : ν₀' = Measure.dirac m' := by
      have hcomp : ν₀' = ν₁'.map (· + m') := by
        simp only [ν₁']
        rw [Measure.map_map (by fun_prop : Measurable (fun x : ℝ => x + m')) hm'_sub]
        have : ((fun x : ℝ => x + m') ∘ (fun x : ℝ => x + (-m'))) = id := by
          funext x; simp
        rw [this, Measure.map_id]
      rw [hcomp, hν₁'_dir, hmap_dirac _ _ (by fun_prop)]
      simp
    refine ⟨m' - m, Or.inl ?_⟩
    change ν₀' = μ.map ((fun x : ℝ => x + (m' - m)) ∘ X)
    rw [← Measure.map_map (by fun_prop : Measurable (fun x : ℝ => x + (m' - m))) hX]
    change ν₀' = ν₀.map (fun x : ℝ => x + (m' - m))
    rw [hν₀_dir, hν₀'_dir, hmap_dirac _ _ (by fun_prop)]
    simp
  -- Case 2: non-degenerate Var > 0; standardize to mean 0, variance 1
  · have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
    let σ : ℝ := Real.sqrt v
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
    have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv_pos.le
    let ν : Measure ℝ := ν₁.map (σ⁻¹ * ·)
    let ν' : Measure ℝ := ν₁'.map (σ⁻¹ * ·)
    have hm_sc : Measurable (fun x : ℝ => σ⁻¹ * x) := by fun_prop
    have hm_sc_inv : Measurable (fun x : ℝ => σ * x) := by fun_prop
    have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hm_sc.aemeasurable
    have : IsProbabilityMeasure ν' := Measure.isProbabilityMeasure_map hm_sc.aemeasurable
    have hν2 : MemLp id 2 ν := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id hm_sc.aemeasurable]
      exact hν₁2.const_mul σ⁻¹
    have hν'2 : MemLp id 2 ν' := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id hm_sc.aemeasurable]
      exact hν₁'2.const_mul σ⁻¹
    have hν_mean : (∫ x : ℝ, x ∂ν) = 0 := by
      rw [integral_map hm_sc.aemeasurable (by fun_prop : Measurable (fun x : ℝ => x)).aestronglyMeasurable,
        integral_const_mul, hν₁_mean, mul_zero]
    have hν'_mean : (∫ x : ℝ, x ∂ν') = 0 := by
      rw [integral_map hm_sc.aemeasurable (by fun_prop : Measurable (fun x : ℝ => x)).aestronglyMeasurable,
        integral_const_mul, hν₁'_mean, mul_zero]
    have hν_var : (∫ x : ℝ, x ^ 2 ∂ν) = 1 := by
      rw [integral_map hm_sc.aemeasurable (by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable]
      simp_rw [mul_pow]
      rw [integral_const_mul]
      change (σ⁻¹) ^ 2 * v = 1
      rw [inv_pow, hσ_sq, inv_mul_cancel₀ hv_pos.ne']
    have hν'_var : (∫ x : ℝ, x ^ 2 ∂ν') = 1 := by
      rw [integral_map hm_sc.aemeasurable (by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable]
      simp_rw [mul_pow]
      rw [integral_const_mul, ← hvar_eq]
      change (σ⁻¹) ^ 2 * v = 1
      rw [inv_pow, hσ_sq, inv_mul_cancel₀ hv_pos.ne']
    have hE_eq : ∀ t : ℝ, 0 < t →
        (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν) ^ 2 /
            (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν)) =
        (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν') ^ 2 /
            (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν')) := by
      intro t ht
      have hs := hR₁_eq (σ ^ 2 * t) (mul_pos (sq_pos_of_pos hσ_pos) ht)
      rw [hvar_eq] at hs
      have hsqrt_ne : (Real.sqrt (2 * Real.pi * (σ ^ 2 * t)))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
      have hE₁_eq :
          (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂ν₁) ^ 2 /
              (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂ν₁)) =
          (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂ν₁') ^ 2 /
              (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂ν₁')) := by
        have hsub : (Real.sqrt (2 * Real.pi * (σ ^ 2 * t)))⁻¹ *
            (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂ν₁) ^ 2 /
              (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂ν₁)) =
          (Real.sqrt (2 * Real.pi * (σ ^ 2 * t)))⁻¹ *
            (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂ν₁') ^ 2 /
              (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * (σ ^ 2 * t))) ∂ν₁')) := by linarith
        exact mul_left_cancel₀ hsqrt_ne hsub
      have hsc1 : ν₁ = ν.map (σ * ·) := by
        simp only [ν]
        rw [Measure.map_map hm_sc_inv hm_sc]
        have : ((fun x : ℝ => σ * x) ∘ (fun x : ℝ => σ⁻¹ * x)) = id := by
          funext x; simp [← mul_assoc, mul_inv_cancel₀ hσ_pos.ne']
        rw [this, Measure.map_id]
      have hsc2 : ν₁' = ν'.map (σ * ·) := by
        simp only [ν']
        rw [Measure.map_map hm_sc_inv hm_sc]
        have : ((fun x : ℝ => σ * x) ∘ (fun x : ℝ => σ⁻¹ * x)) = id := by
          funext x; simp [← mul_assoc, mul_inv_cancel₀ hσ_pos.ne']
        rw [this, Measure.map_id]
      rw [hsc1, hsc2, E_map_mul hσ_pos, E_map_mul hσ_pos] at hE₁_eq
      exact mul_left_cancel₀ (pow_ne_zero 3 hσ_pos.ne') hE₁_eq
    -- Dispatch to H1 + H2 (if all moments exist) or H3 (otherwise)
    have hstd_eq : ν' = ν ∨ ν' = ν.map Neg.neg := by
      by_cases hall : (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν) ∧
          (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν')
      · rcases hH1 ν ν' hall.1 hall.2 hν_mean hν_var hν'_mean hν'_var hE_eq with hmom | hmom_neg
        · exact hH2 ν ν' hall.1 hall.2 hν_mean hν_var hν'_mean hν'_var hmom hE_eq
        · have : IsProbabilityMeasure (ν.map Neg.neg) :=
            Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
          have hneg_all : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) (ν.map Neg.neg) := by
            intro k
            rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
            exact (hall.1 k).congr (Filter.Eventually.of_forall fun x => by simp)
          have hneg_mean : (∫ x : ℝ, x ∂(ν.map Neg.neg)) = 0 := by
            rw [integral_map measurable_neg.aemeasurable
              (by fun_prop : Measurable (fun x : ℝ => x)).aestronglyMeasurable,
              integral_neg, hν_mean, neg_zero]
          have hneg_var : (∫ x : ℝ, x ^ 2 ∂(ν.map Neg.neg)) = 1 := by
            rw [integral_map measurable_neg.aemeasurable
              (by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable]
            simpa using hν_var
          have hneg_mom : ∀ k : ℕ, (∫ x : ℝ, x ^ k ∂ν') = ∫ x : ℝ, x ^ k ∂(ν.map Neg.neg) := by
            intro k
            rw [integral_map measurable_neg.aemeasurable
              (by fun_prop : Measurable (fun x : ℝ => x ^ k)).aestronglyMeasurable]
            exact hmom_neg k
          have hneg_E : ∀ t : ℝ, 0 < t →
              (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(ν.map Neg.neg)) ^ 2 /
                  (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂(ν.map Neg.neg))) =
              (∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν') ^ 2 /
                  (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂ν')) := by
            intro t ht
            rw [E_map_neg t]
            exact hE_eq t ht
          rcases hH2 (ν.map Neg.neg) ν' hneg_all hall.2 hneg_mean hneg_var hν'_mean hν'_var
              hneg_mom hneg_E with h1 | h2
          · exact Or.inr h1
          · left
            rw [h2, Measure.map_map measurable_neg measurable_neg]
            have : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := by funext x; simp
            rw [this, Measure.map_id]
      · have hfail : (∃ k : ℕ, ¬ Integrable (fun x : ℝ => |x| ^ k) ν) ∨
            (∃ k : ℕ, ¬ Integrable (fun x : ℝ => |x| ^ k) ν') := by
          by_contra hcon
          apply hall
          constructor <;> intro k <;> by_contra hk
          · exact hcon (Or.inl ⟨k, hk⟩)
          · exact hcon (Or.inr ⟨k, hk⟩)
        exact hH3 ν ν' hν2 hν'2 hfail hν_mean hν_var hν'_mean hν'_var hE_eq
    -- Undo standardization to recover μ'.map X' = μ.map (X + c) or μ.map (-X + c)
    have hback : ∀ (f : ℝ → ℝ), Measurable f → ν' = ν.map f →
        ν₀' = ν₀.map (fun x => σ * f (σ⁻¹ * (x + (-m))) + m') := by
      intro f hf hEq
      have hm_add' : Measurable (fun x : ℝ => x + m') := by fun_prop
      have h1 : ν₀' = (ν'.map (σ * ·)).map (· + m') := by
        simp only [ν', ν₁']
        rw [Measure.map_map hm_sc_inv hm_sc,
          Measure.map_map hm_add' (hm_sc_inv.comp hm_sc),
          Measure.map_map (hm_add'.comp (hm_sc_inv.comp hm_sc)) hm'_sub]
        have : (((fun x : ℝ => x + m') ∘ ((fun x : ℝ => σ * x) ∘ (fun x : ℝ => σ⁻¹ * x))) ∘
            (fun x : ℝ => x + (-m'))) = id := by
          funext x
          simp only [Function.comp_apply, id_eq]
          rw [← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
          ring
        rw [this, Measure.map_id]
      rw [h1, hEq]
      simp only [ν, ν₁]
      rw [Measure.map_map hm_sc_inv hf,
        Measure.map_map hm_add' (hm_sc_inv.comp hf),
        Measure.map_map (hm_add'.comp (hm_sc_inv.comp hf)) hm_sc,
        Measure.map_map ((hm_add'.comp (hm_sc_inv.comp hf)).comp hm_sc) hm_sub]
      rfl
    rcases hstd_eq with hsame | hrefl
    · refine ⟨m' - m, Or.inl ?_⟩
      have h := hback id measurable_id (by simpa using hsame)
      change ν₀' = μ.map ((fun x : ℝ => x + (m' - m)) ∘ X)
      rw [← Measure.map_map (by fun_prop : Measurable (fun x : ℝ => x + (m' - m))) hX]
      change ν₀' = ν₀.map (fun x : ℝ => x + (m' - m))
      rw [h]
      congr 1
      funext x
      rw [id_eq, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
      ring
    · refine ⟨m' + m, Or.inr ?_⟩
      have h := hback Neg.neg measurable_neg hrefl
      change ν₀' = μ.map ((fun x : ℝ => -x + (m' + m)) ∘ X)
      rw [← Measure.map_map (by fun_prop : Measurable (fun x : ℝ => -x + (m' + m))) hX]
      change ν₀' = ν₀.map (fun x : ℝ => -x + (m' + m))
      rw [h]
      congr 1
      funext x
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
      ring

end OMA.R_mo_406489_R1
