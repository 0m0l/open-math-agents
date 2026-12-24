import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H2_R1
import Mathlib

/-!
# Cahen–Mellin Inversion and Contour Shifting for Entire Dirichlet Series

Proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H2_R1.H3`:
for any sequence `a : ℕ → ℂ` with `LSeriesSummable a 3` whose L-series extends to an entire
function `L : ℂ → ℂ` of polynomial growth in vertical strips, the weighted heat sums
`t ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℂ)^m * a (n + 1) * Real.exp (-((n + 1 : ℕ) : ℝ) * t)`
are `O(1)` as `t → 0⁺` for every `m : ℕ`.

The proof combines two self-contained layers:
1. `GammaCahen`: Vertical-strip super-polynomial decay of `Complex.Gamma` via functional-equation
   shifts (`gamma_poly_decay`, `gamma_line_decay`) and the Cahen–Mellin integral formula for
   `exp(-x)` (`cahen_mellin_exp`) via Fourier inversion.
2. `ContourShift`: Termwise Cahen–Mellin representation on `Re(s) = m + 7/2`, pole subtraction at
   `s = 0` via `Γ(s + 1) * dslope (fun z ↦ L(z - m) t^{-z}) 0 s`, and Cauchy's rectangle theorem
   shifting the vertical contour to `Re(s) = -1/2` to obtain a `t`-uniform bound on `(0, 1]`.
-/

/-
# Vertical Polynomial Decay of `Complex.Gamma` and the Cahen–Mellin Formula

Proves:
1. `GammaCahen.gamma_norm_le_real`: `‖Complex.Gamma s‖ ≤ Real.Gamma s.re` for `0 < s.re`.
2. `GammaCahen.gamma_poly_decay`: arbitrary polynomial vertical decay `‖Complex.Gamma s‖ ≤ C / |s.im|^k`
   on any closed vertical strip `σ₀ ≤ s.re ≤ σ₁`, `1 ≤ |s.im|` via iterated `Γ(s + 1) = s Γ(s)`.
3. `GammaCahen.gamma_line_decay`: `‖Complex.Gamma (σ + τ I)‖ ≤ C / (1 + |τ|)^k` on any vertical
   line avoiding nonpositive integers.
4. `GammaCahen.cahen_mellin_exp`: `e^{-x} = (1 / 2π) ∫ Γ(σ + iτ) x^{-(σ + iτ)} dτ` for `σ > 0, x > 0`
   via Mathlib's `MeasureTheory.Integrable.fourier_inversion`.
-/

namespace GammaCahen

open Real Complex Set MeasureTheory Filter
open scoped Topology FourierTransform

/-- For `0 < s.re`, `‖Complex.Gamma s‖ ≤ Real.Gamma s.re`. -/
theorem gamma_norm_le_real {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  calc ‖∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1)‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (s.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t)),
          Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simp

/-- Shifting `Complex.Gamma` right by `m` steps divides the norm by at least `|s.im|^m`. -/
private lemma gamma_norm_le_shift (m : ℕ) {s : ℂ} (him : s.im ≠ 0) :
    ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + (m : ℂ))‖ / |s.im| ^ m := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hs_ne : s ≠ 0 := fun h0 => him (by simp [h0])
    have hrec : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs_ne
    have him_pos : 0 < |s.im| := abs_pos.mpr him
    have hstep : ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + 1)‖ / |s.im| := by
      have h1 : ‖Complex.Gamma (s + 1)‖ = ‖s‖ * ‖Complex.Gamma s‖ := by rw [hrec, norm_mul]
      have h2 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      rw [le_div_iff₀ him_pos]
      nlinarith [norm_nonneg (Complex.Gamma s)]
    have him1 : (s + 1).im ≠ 0 := by simpa using him
    have hih := ih him1
    have him_eq : |(s + 1).im| = |s.im| := by simp
    rw [him_eq] at hih
    have hadd : s + ((m + 1 : ℕ) : ℂ) = (s + 1) + (m : ℂ) := by push_cast; ring
    rw [hadd, pow_succ']
    calc ‖Complex.Gamma s‖
        ≤ ‖Complex.Gamma (s + 1)‖ / |s.im| := hstep
      _ ≤ (‖Complex.Gamma ((s + 1) + (m : ℂ))‖ / |s.im| ^ m) / |s.im| :=
          div_le_div_of_nonneg_right hih him_pos.le
      _ = ‖Complex.Gamma ((s + 1) + (m : ℂ))‖ / (|s.im| * |s.im| ^ m) := by
          rw [div_div, mul_comm]

/-- Arbitrary polynomial vertical decay of `Complex.Gamma` on any closed strip `σ₀ ≤ s.re ≤ σ₁`,
`1 ≤ |s.im|`. -/
theorem gamma_poly_decay (σ₀ σ₁ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → 1 ≤ |s.im| →
      ‖Complex.Gamma s‖ ≤ C / |s.im| ^ k := by
  let n : ℕ := Nat.ceil (max 0 (1 - σ₀))
  have hn : 1 ≤ σ₀ + (n : ℝ) := by
    have h1 : max 0 (1 - σ₀) ≤ (n : ℝ) := Nat.le_ceil _
    have h2 : 1 - σ₀ ≤ max 0 (1 - σ₀) := le_max_right _ _
    linarith
  let b : ℝ := max 1 (σ₁ + ((n + k : ℕ) : ℝ))
  have hcont : ContinuousOn Real.Gamma (Icc (1 : ℝ) b) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1
    refine (Real.differentiableAt_Gamma fun m hm => ?_).continuousAt.continuousWithinAt
    linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun s hs0 hs1 him => ?_⟩
  have him_ne : s.im ≠ 0 := by
    intro h0; rw [h0, abs_zero] at him; linarith
  have hshift := gamma_norm_le_shift (n + k) him_ne
  have hre_ge1 : 1 ≤ (s + ((n + k : ℕ) : ℂ)).re := by
    simp only [add_re, natCast_re, Nat.cast_add]; linarith
  have hre_leb : (s + ((n + k : ℕ) : ℂ)).re ≤ b := by
    simp only [add_re, natCast_re]
    exact le_trans (by linarith) (le_max_right _ _)
  have hgam_le : ‖Complex.Gamma (s + ((n + k : ℕ) : ℂ))‖ ≤ max C 0 := by
    have h1 := gamma_norm_le_real (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hre_ge1)
    have h2 := hC (s + ((n + k : ℕ) : ℂ)).re ⟨hre_ge1, hre_leb⟩
    rw [Real.norm_eq_abs] at h2
    exact le_trans h1 (le_trans (le_abs_self _) (le_trans h2 (le_max_left _ _)))
  have hpow : |s.im| ^ k ≤ |s.im| ^ (n + k) := by
    have : |s.im| ^ k * 1 ≤ |s.im| ^ k * |s.im| ^ n :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ him) (by positivity)
    rw [mul_one, ← pow_add, add_comm] at this
    exact this
  calc ‖Complex.Gamma s‖
      ≤ ‖Complex.Gamma (s + ((n + k : ℕ) : ℂ))‖ / |s.im| ^ (n + k) := hshift
    _ ≤ max C 0 / |s.im| ^ (n + k) := div_le_div_of_nonneg_right hgam_le (by positivity)
    _ ≤ max C 0 / |s.im| ^ k :=
        div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hpow

/-- Polynomial decay on any vertical line `σ + τ I` avoiding nonpositive integers. -/
theorem gamma_line_decay (σ : ℝ) (hσ : ∀ n : ℕ, σ ≠ -(n : ℝ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / (1 + |τ|) ^ k := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := gamma_poly_decay σ σ k
  have hcont : ContinuousOn (fun τ : ℝ => Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I))
      (Icc (-1 : ℝ) 1) := by
    intro τ _
    have hne : ∀ m : ℕ, (σ : ℂ) + (τ : ℂ) * Complex.I ≠ -(m : ℂ) := by
      intro m heq
      have hre := congrArg Complex.re heq
      simp at hre
      exact hσ m hre
    have hd : ContinuousAt (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) τ := by fun_prop
    exact (ContinuousAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I)
      (g := Complex.Gamma) (Complex.differentiableAt_Gamma _ hne).continuousAt hd).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C : ℝ := max (max C₁ 0 * 2 ^ k) (C₂ * 2 ^ k)
  refine ⟨C, le_trans (by positivity) (le_max_right _ _), fun τ => ?_⟩
  by_cases h1 : 1 ≤ |τ|
  · have hbd := hC₂ ((σ : ℂ) + (τ : ℂ) * Complex.I) (by simp) (by simp) (by simpa using h1)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at hbd
    have h2 : (1 + |τ|) ^ k ≤ (2 * |τ|) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    rw [mul_pow] at h2
    calc ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ C₂ / |τ| ^ k := hbd
      _ = (C₂ * 2 ^ k) / (2 ^ k * |τ| ^ k) := by
          field_simp [pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ (C₂ * 2 ^ k) / (1 + |τ|) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      _ ≤ C / (1 + |τ|) ^ k :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · push Not at h1
    have hmem : τ ∈ Icc (-1 : ℝ) 1 := abs_le.mp h1.le
    have hbd := hC₁ τ hmem
    have h2 : (1 + |τ|) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    calc ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ max C₁ 0 := le_trans hbd (le_max_left _ _)
      _ = (max C₁ 0 * 2 ^ k) / 2 ^ k := by
          field_simp [pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ (max C₁ 0 * 2 ^ k) / (1 + |τ|) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      _ ≤ C / (1 + |τ|) ^ k :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Integrability of `u ↦ exp (σ * u) * exp (-exp u)` on `ℝ` for `σ > 0`. -/
private lemma integrable_exp_mul_exp_neg_exp {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : ℝ => ((Real.exp (σ * u) * Real.exp (-Real.exp u) : ℝ) : ℂ)) volume := by
  have hcont : Continuous (fun u : ℝ => ((Real.exp (σ * u) * Real.exp (-Real.exp u) : ℝ) : ℂ)) := by
    fun_prop
  -- Split into `Iic 0` (dominated by `exp (σ * u)`) and `Ioi 0` (dominated by `C * exp (-u)`).
  have hleft : IntegrableOn (fun u : ℝ => ((Real.exp (σ * u) * Real.exp (-Real.exp u) : ℝ) : ℂ))
      (Iic 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-σ * u)) (Ioi 0) volume :=
      exp_neg_integrableOn_Ioi 0 hσ
    rw [← integrable_indicator_iff measurableSet_Ioi] at h1
    have h2 := h1.comp_neg
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (σ * u)) (Iic 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Iic]
      refine h2.congr ?_
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
        rw [ae_iff]; simp [measure_singleton (0 : ℝ)]
      filter_upwards [hne] with u hu
      by_cases hle : u ≤ 0
      · have hpos : 0 < -u := by linarith [lt_of_le_of_ne hle hu]
        simp [Set.indicator, hpos, hle, mul_neg]
      · have hnpos : ¬(0 < -u) := by linarith
        simp [Set.indicator, hnpos, hle]
    refine hdom.mono' hcont.aestronglyMeasurable.restrict (Filter.Eventually.of_forall fun u => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hle1 : Real.exp (-Real.exp u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos u])
    nlinarith [Real.exp_pos (σ * u)]
  have hright : IntegrableOn (fun u : ℝ => ((Real.exp (σ * u) * Real.exp (-Real.exp u) : ℝ) : ℂ))
      (Ioi 0) volume := by
    -- For `u > 0`, `exp u ≥ 1 + u + ...` and `σ * u + u - exp u` is bounded above.
    -- In fact `exp(u) ≥ (σ + 1) * u - C` by `exp(y) ≥ y + 1` at `y = u - log(σ + 1)`.
    let a : ℝ := σ + 1
    have ha : 0 < a := by linarith
    have hbound : ∀ u : ℝ, 0 < u → σ * u - Real.exp u ≤ -u + a * (Real.log a - 1) + a := by
      intro u _
      have h1 : (u - Real.log a) + 1 ≤ Real.exp (u - Real.log a) := Real.add_one_le_exp _
      rw [Real.exp_sub, Real.exp_log ha, le_div_iff₀ ha] at h1
      have : a * (u - Real.log a + 1) ≤ Real.exp u := by linarith
      dsimp only [a] at this ⊢
      linarith
    let C : ℝ := Real.exp (a * (Real.log a - 1) + a)
    have hdom : IntegrableOn (fun u : ℝ => C * Real.exp (-(1 : ℝ) * u)) (Ioi 0) volume :=
      (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1)).const_mul C
    refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add]
    have hle := hbound u (Set.mem_Ioi.mp hu)
    have h2 : Real.exp (σ * u + -Real.exp u) ≤ Real.exp ((a * (Real.log a - 1) + a) + -(1 : ℝ) * u) :=
      Real.exp_le_exp.mpr (by linarith)
    simpa only [C, Real.exp_add] using h2
  have hunion : (Iic (0 : ℝ)) ∪ Ioi 0 = Set.univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hleft.union hright

/-- Fourier transform of `u ↦ exp(σ u) exp(-exp u)` is `ξ ↦ Complex.Gamma (σ - 2π ξ I)`. -/
private lemma fourier_exp_mul_exp_neg_exp {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    𝓕 (fun u : ℝ => ((Real.exp (σ * u) * Real.exp (-Real.exp u) : ℝ) : ℂ)) ξ =
      Complex.Gamma ((σ : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I) := by
  have hs_re : 0 < ((σ : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I).re := by simp [hσ]
  rw [Complex.Gamma_eq_integral hs_re, Complex.GammaIntegral, Real.fourier_eq']
  have himg : Real.exp '' (Set.univ : Set ℝ) = Ioi (0 : ℝ) := by
    ext r; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ Real.exp_pos u, fun hr => ⟨Real.log r, Real.exp_log hr⟩⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    MeasureTheory.setIntegral_univ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul, Complex.real_smul, abs_of_pos (Real.exp_pos u), RCLike.inner_apply,
    conj_trivial]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Cahen–Mellin integral formula: for `σ > 0` and `x > 0`,
`(1 / (2π)) ∫ Γ(σ + iτ) x^{-(σ + iτ)} dτ = e^{-x}`. -/
theorem cahen_mellin_exp {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℂ) *
      ∫ τ : ℝ, Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) *
        ((x : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) =
      (Real.exp (-x) : ℂ) := by
  let f : ℝ → ℂ := fun u => ((Real.exp (σ * u) * Real.exp (-Real.exp u) : ℝ) : ℂ)
  have hf_int : Integrable f volume := integrable_exp_mul_exp_neg_exp hσ
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hF_eq : 𝓕 f = fun ξ : ℝ => Complex.Gamma ((σ : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I) :=
    funext (fourier_exp_mul_exp_neg_exp hσ)
  have hF_int : Integrable (𝓕 f) volume := by
    rw [hF_eq]
    have hσ_ne : ∀ n : ℕ, σ ≠ -(n : ℝ) := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨C, hC_nn, hC⟩ := gamma_line_decay σ hσ_ne 2
    have hcont_F : Continuous (fun ξ : ℝ => Complex.Gamma ((σ : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I)) := by
      rw [continuous_iff_continuousAt]
      intro ξ
      have hne : ∀ m : ℕ, (σ : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I ≠ -(m : ℂ) := by
        intro m heq
        have hre := congrArg Complex.re heq
        simp at hre
        exact hσ_ne m hre
      have hd : ContinuousAt (fun t : ℝ => (σ : ℂ) - (2 * Real.pi * t : ℝ) * Complex.I) ξ := by
        fun_prop
      exact ContinuousAt.comp (g := Complex.Gamma) (Complex.differentiableAt_Gamma _ hne).continuousAt hd
    have hdom_tau : Integrable (fun τ : ℝ => C / (1 + |τ|) ^ 2) volume := by
      have h1 : Integrable (fun τ : ℝ => (1 + τ ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have hmeas : AEStronglyMeasurable (fun τ : ℝ => C / (1 + |τ|) ^ 2) volume :=
        (continuous_const.div (by fun_prop) fun τ => pow_ne_zero 2 (by positivity)).aestronglyMeasurable
      refine (h1.const_mul (2 * C)).mono' hmeas (Filter.Eventually.of_forall fun τ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
      have hle : 1 + τ ^ 2 ≤ 2 * (1 + |τ|) ^ 2 := by
        have : |τ| ^ 2 = τ ^ 2 := sq_abs τ
        nlinarith [abs_nonneg τ]
      have hinv : ((1 + |τ|) ^ 2)⁻¹ ≤ 2 * (1 + τ ^ 2)⁻¹ := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        have : (2 * (1 + τ ^ 2)⁻¹)⁻¹ = (1 + τ ^ 2) / 2 := by field_simp
        rw [this]
        linarith
      calc C * ((1 + |τ|) ^ 2)⁻¹ ≤ C * (2 * (1 + τ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hC_nn
        _ = 2 * C * (1 + τ ^ 2)⁻¹ := by ring
    have hdom_xi : Integrable (fun ξ : ℝ => C / (1 + |-(2 * Real.pi * ξ)|) ^ 2) volume := by
      have hmul := hdom_tau.comp_mul_left' (neg_ne_zero.mpr (by positivity : (2 * Real.pi) ≠ 0))
      simpa [neg_mul] using hmul
    refine hdom_xi.mono' hcont_F.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    have hbd := hC (-(2 * Real.pi * ξ))
    have heq_arg : (σ : ℂ) + ((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I =
        (σ : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I := by push_cast; ring
    rwa [heq_arg] at hbd
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) (Real.log x)
  rw [hF_eq, Real.fourierInv_eq'] at hinv
  -- Change of variables `τ = -(2 * π) * ξ` in `hinv`
  let g : ℝ → ℂ := fun τ =>
    Complex.exp (-(τ : ℂ) * Complex.I * (Real.log x : ℂ)) *
      Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)
  have hchg : ∫ ξ : ℝ, g (-(2 * Real.pi) * ξ) =
      |(2 * Real.pi)⁻¹| • ∫ τ : ℝ, g τ := by
    have := Measure.integral_comp_mul_left g (-(2 * Real.pi))
    simpa [abs_neg, abs_inv] using this
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hinv_eq : ∫ ξ : ℝ, Complex.exp ((2 * Real.pi * inner ℝ ξ (Real.log x) : ℝ) * Complex.I) •
      Complex.Gamma ((σ : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I) =
      ∫ ξ : ℝ, g (-(2 * Real.pi) * ξ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [g]
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2 <;> push_cast <;> ring
  rw [hinv_eq, hchg, abs_of_pos (inv_pos.mpr h2pi_pos), Complex.real_smul] at hinv
  -- Now `((2 * π)⁻¹ : ℂ) * ∫ τ, g τ = f (log x) = x^σ * exp(-x)`
  have hf_val : f (Real.log x) = ((x : ℂ) ^ (σ : ℂ)) * (Real.exp (-x) : ℂ) := by
    dsimp only [f]
    rw [Complex.ofReal_mul, Real.exp_log hx, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, Complex.ofReal_exp]
    congr 2; push_cast; ring
  rw [hf_val] at hinv
  have hxσ_ne : (x : ℂ) ^ (σ : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
    exact Complex.exp_ne_zero _
  have hterm : ∀ τ : ℝ, Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) *
      ((x : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) =
      ((x : ℂ) ^ (σ : ℂ))⁻¹ * g τ := by
    intro τ
    dsimp only [g]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.exp_neg, ← Complex.ofReal_log hx.le]
    have hmul : Complex.exp (-((Real.log x : ℂ) * (σ : ℂ))) *
        Complex.exp (-(τ : ℂ) * Complex.I * (Real.log x : ℂ)) =
        Complex.exp ((Real.log x : ℂ) * -((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) *
          Complex.exp ((Real.log x : ℂ) * -((σ : ℂ) + (τ : ℂ) * Complex.I))
        = Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) *
            (Complex.exp (-((Real.log x : ℂ) * (σ : ℂ))) *
              Complex.exp (-(τ : ℂ) * Complex.I * (Real.log x : ℂ))) := by rw [hmul]
      _ = Complex.exp (-((Real.log x : ℂ) * (σ : ℂ))) *
            (Complex.exp (-(τ : ℂ) * Complex.I * (Real.log x : ℂ)) *
              Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by ring
  simp_rw [hterm, integral_const_mul]
  have hinv' : (1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, g τ = ((x : ℂ) ^ (σ : ℂ)) * (Real.exp (-x) : ℂ) := by
    simpa [one_div] using hinv
  calc (1 / (2 * Real.pi) : ℂ) * (((x : ℂ) ^ (σ : ℂ))⁻¹ * ∫ τ : ℝ, g τ)
      = ((x : ℂ) ^ (σ : ℂ))⁻¹ * ((1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, g τ) := by ring
    _ = ((x : ℂ) ^ (σ : ℂ))⁻¹ * (((x : ℂ) ^ (σ : ℂ)) * (Real.exp (-x) : ℂ)) := by rw [hinv']
    _ = (Real.exp (-x) : ℂ) := inv_mul_cancel_left₀ hxσ_ne _

end GammaCahen

/-
# Cahen–Mellin Contour Shift for Entire Dirichlet Series of Polynomial Strip Growth

Given Gamma-function vertical-strip decay and the Cahen–Mellin integral for `exp(-x)`,
proves that for any `a : ℕ → ℂ` with `LSeriesSummable a 3` whose L-series extends to an
entire function `L : ℂ → ℂ` of polynomial growth in vertical strips, the weighted heat sums
`t ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℂ)^m * a (n + 1) * Real.exp (-((n + 1 : ℕ) : ℝ) * t)`
are `O(1)` as `t → 0⁺` for every `m : ℕ`.
-/

namespace ContourShift

open MeasureTheory Set Filter Topology Asymptotics

private lemma integrable_inv_one_add_abs_sq :
    Integrable (fun τ : ℝ ↦ (1 : ℝ) / (1 + |τ|) ^ 2) := by
  have hcont : Continuous (fun τ : ℝ ↦ (1 : ℝ) / (1 + |τ|) ^ 2) := by
    refine continuous_const.div (Continuous.pow (continuous_const.add continuous_abs) 2) ?_
    intro τ
    have : (0 : ℝ) < 1 + |τ| := by positivity
    positivity
  have hmid : IntegrableOn (fun τ : ℝ ↦ (1 : ℝ) / (1 + |τ|) ^ 2) (Icc (-1 : ℝ) 1) :=
    hcont.integrableOn_Icc
  have hIoi_rpow : IntegrableOn (fun τ : ℝ ↦ τ ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  have hpos : IntegrableOn (fun τ : ℝ ↦ (1 : ℝ) / (1 + |τ|) ^ 2) (Ioi (1 : ℝ)) := by
    refine hIoi_rpow.mono' hcont.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun τ (hτ : 1 < τ) ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by linarith : 0 ≤ τ),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast, ← one_div]
    refine one_div_le_one_div_of_le (sq_pos_of_pos (by linarith : 0 < τ)) ?_
    have h1 : τ ≤ 1 + |τ| := by rw [abs_of_pos (by linarith)]; linarith
    exact pow_le_pow_left₀ (by linarith) h1 2
  have hIio_rpow : IntegrableOn (fun τ : ℝ ↦ (-τ) ^ (-2 : ℝ)) (Iio (-1 : ℝ)) := by
    have hpre : (fun τ : ℝ ↦ -τ) ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
      ext t; simp [lt_neg]
    rw [← hpre]
    exact hIoi_rpow.comp_neg
  have hneg : IntegrableOn (fun τ : ℝ ↦ (1 : ℝ) / (1 + |τ|) ^ 2) (Iio (-1 : ℝ)) := by
    refine hIio_rpow.mono' hcont.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Iio]
    refine Eventually.of_forall fun τ (hτ : τ < -1) ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by linarith : 0 ≤ -τ),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast, ← one_div]
    refine one_div_le_one_div_of_le (sq_pos_of_pos (by linarith : 0 < -τ)) ?_
    have h1 : -τ ≤ 1 + |τ| := by rw [abs_of_neg (by linarith)]; linarith
    exact pow_le_pow_left₀ (by linarith) h1 2
  have hunion : Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ioi (1 : ℝ) = Set.univ := by
    ext τ
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge τ (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt τ 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← hunion]
  exact (hneg.union hmid).union hpos

private lemma cpow_neg_eq_exp_neg_mul_log {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ((t : ℂ) ^ (-s)) = Complex.exp (-s * Complex.log (t : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')]
  congr 1
  ring

private lemma norm_cpow_neg_of_pos {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖(t : ℂ) ^ (-s)‖ = t ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht (-s)]
  simp

private lemma differentiable_cpow_neg_of_pos {t : ℝ} (ht : 0 < t) :
    Differentiable ℂ (fun s : ℂ ↦ (t : ℂ) ^ (-s)) := by
  have heq : (fun s : ℂ ↦ (t : ℂ) ^ (-s)) = fun s : ℂ ↦ Complex.exp (-s * Complex.log (t : ℂ)) := by
    ext s; exact cpow_neg_eq_exp_neg_mul_log ht s
  rw [heq]
  exact Complex.differentiable_exp.comp (differentiable_id.neg.mul_const _)

private lemma lseries_eq_tsum_succ (a : ℕ → ℂ) (z : ℂ) :
    LSeries a z = ∑' n : ℕ, a (n + 1) / (((n + 1 : ℕ) : ℂ) ^ z) := by
  rw [LSeries]
  have h1 : ∑' n : ℕ, LSeries.term a z (n + 1) = ∑' n : ℕ, LSeries.term a z n := by
    refine Function.Injective.tsum_eq Nat.succ_injective ?_
    intro n hn
    rcases n with _ | n
    · exact absurd (LSeries.term_zero a z) hn
    · exact ⟨n, rfl⟩
  rw [← h1]
  refine tsum_congr fun n ↦ LSeries.term_of_ne_zero (Nat.succ_ne_zero n) a z

theorem heat_sum_isBigO
    (hgamma_poly : ∀ (σ₀ σ₁ : ℝ), σ₀ ≤ σ₁ → ∀ (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → 1 ≤ |s.im| →
        ‖Complex.Gamma s‖ ≤ C / |s.im| ^ k)
    (hgamma_line : ∀ (σ : ℝ), (∀ n : ℕ, σ ≠ -(n : ℝ)) → ∀ (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ : ℝ, ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / (1 + |τ|) ^ k)
    (hcahen : ∀ (σ x : ℝ), 0 < σ → 0 < x →
      (1 / (2 * Real.pi) : ℂ) *
        ∫ τ : ℝ, Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) *
          ((x : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) =
      (Real.exp (-x) : ℂ))
    (a : ℕ → ℂ) (ha : LSeriesSummable a 3)
    (L : ℂ → ℂ) (hL_diff : Differentiable ℂ L)
    (hL_eq : ∀ z : ℂ, 3 < z.re → L z = LSeries a z)
    (hL_strip : ∀ σ₀ σ₁ : ℝ, ∃ C : ℝ, ∃ q : ℕ, ∀ z : ℂ,
      σ₀ ≤ z.re → z.re ≤ σ₁ → ‖L z‖ ≤ C * (1 + |z.im|) ^ q)
    (m : ℕ) :
    (fun t : ℝ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * a (n + 1) *
      Real.exp (-((n + 1 : ℕ) : ℝ) * t)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) := by
  set σ₀ : ℝ := -(1 / 2 : ℝ)
  set σ₁ : ℝ := (m : ℝ) + 7 / 2
  have hσ₀_lt : σ₀ < σ₁ := by
    dsimp only [σ₀, σ₁]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hσ₁_pos : 0 < σ₁ := by dsimp only [σ₁]; positivity
  have hσ₀_ne : ∀ n : ℕ, σ₀ ≠ -(n : ℝ) := by
    intro n h
    have h1 : (n : ℝ) = 1 / 2 := by dsimp only [σ₀] at h; linarith
    have h2 : (2 * n : ℕ) = 1 := by
      have : ((2 * n : ℕ) : ℝ) = 1 := by push_cast; linarith
      exact_mod_cast this
    omega
  have hσ₁_ne : ∀ n : ℕ, σ₁ ≠ -(n : ℝ) := by
    intro n h
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  -- Strip polynomial growth of `L (s - m)` for `σ₀ ≤ s.re ≤ σ₁`
  obtain ⟨C_L_raw, q, hL_raw⟩ := hL_strip (σ₀ - (m : ℝ)) (σ₁ - (m : ℝ))
  set C_L : ℝ := max C_L_raw 0
  have hCL_nonneg : 0 ≤ C_L := le_max_right _ _
  have hL_bd : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ →
      ‖L (s - (m : ℂ))‖ ≤ C_L * (1 + |s.im|) ^ q := by
    intro s hs0 hs1
    have hre : (s - (m : ℂ)).re = s.re - (m : ℝ) := by simp
    have him : (s - (m : ℂ)).im = s.im := by simp
    have h1 := hL_raw (s - (m : ℂ)) (by linarith) (by linarith)
    rw [him] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- Gamma bounds on vertical lines and the strip
  obtain ⟨C_Γ₀, hCΓ₀_nn, hΓ₀⟩ := hgamma_line σ₀ hσ₀_ne (q + 2)
  obtain ⟨C_Γ₁, hCΓ₁_nn, hΓ₁⟩ := hgamma_line σ₁ hσ₁_ne (q + 2)
  obtain ⟨C_Γ₁_2, hCΓ₁_2_nn, hΓ₁_2⟩ := hgamma_line σ₁ hσ₁_ne 2
  obtain ⟨C_strip, hCstrip_nn, hstrip⟩ := hgamma_poly σ₀ σ₁ hσ₀_lt.le (q + 2)
  -- Key summability of `‖a (n + 1)‖ / (n + 1)^(7/2)`
  have ha_norm_sum : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ / ((n + 1 : ℕ) : ℝ) ^ (7 / 2 : ℝ)) := by
    have h3 : Summable (fun n : ℕ ↦ ‖LSeries.term a 3 (n + 1)‖) :=
      (ha.norm).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h3
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hre3 : (3 : ℂ).re = 3 := rfl
    rw [hre3]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
    exact Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
  -- Uniform bound constant `K_bound` for `t ∈ Ioc 0 1`
  set K_line : ℝ := C_Γ₀ * (C_L + ‖L (-(m : ℂ))‖) *
    ∫ τ : ℝ, (1 : ℝ) / (1 + |τ|) ^ 2
  set K_bound : ℝ := ‖(Real.exp (-1) : ℂ) * L (-(m : ℂ))‖ + K_line / (2 * Real.pi)
  refine IsBigO.of_bound K_bound ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_le1 : t ≤ 1 := ht.2
  rw [norm_one, mul_one]
  -- Define `H_t(s) = L(s - m) * t^{-s}` and the pole-cancelled holomorphic function `G_t`
  let H : ℂ → ℂ := fun s ↦ L (s - (m : ℂ)) * ((t : ℂ) ^ (-s))
  have hH_diff : Differentiable ℂ H :=
    (hL_diff.comp (differentiable_id.sub_const _)).mul (differentiable_cpow_neg_of_pos ht_pos)
  have hH0 : H 0 = L (-(m : ℂ)) := by simp [H]
  let G : ℂ → ℂ := fun s ↦ Complex.Gamma (s + 1) * dslope H 0 s
  have hG_eq : ∀ s : ℂ, s ≠ 0 →
      G s = Complex.Gamma s * (L (s - (m : ℂ)) * ((t : ℂ) ^ (-s)) - L (-(m : ℂ))) := by
    intro s hs
    simp only [G, dslope_of_ne _ hs, slope_def_field, sub_zero, hH0, H]
    rw [Complex.Gamma_add_one s hs]
    field_simp [hs]
  have hG_diffOn : DifferentiableOn ℂ G {s : ℂ | -1 < s.re} := by
    have hdslope_diff : DifferentiableOn ℂ (dslope H 0) Set.univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr hH_diff.differentiableOn
    have hGamma_diff : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.Gamma (s + 1)) {s : ℂ | -1 < s.re} := by
      intro s hs
      have hre : -1 < s.re := hs
      have hne : ∀ k : ℕ, s + 1 ≠ -(k : ℂ) := by
        intro k hk
        have := congrArg Complex.re hk
        simp at this
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      exact ((Complex.differentiableAt_Gamma (s + 1) hne).comp s
        (differentiableAt_id.add_const 1)).differentiableWithinAt
    exact hGamma_diff.mul (hdslope_diff.mono (subset_univ _))
  -- Vertical-line integrability of `G (σ₁ + iτ)` and `G (σ₀ + iτ)`
  have hG_σ₁_int : Integrable (fun τ : ℝ ↦ G ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have hcont : Continuous (fun τ : ℝ ↦ G ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)) := by
      refine hG_diffOn.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun τ ↦ ?_
      simp [σ₁]; linarith
    refine (integrable_inv_one_add_abs_sq.const_mul
      (C_Γ₁ * (C_L * t ^ (-σ₁) + ‖L (-(m : ℂ))‖))).mono' hcont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun τ ↦ ?_
    set s : ℂ := (σ₁ : ℂ) + (τ : ℂ) * Complex.I
    have hs_ne : s ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [s] at this; linarith
    have hs_re : s.re = σ₁ := by simp [s]
    have hs_im : s.im = τ := by simp [s]
    rw [hG_eq s hs_ne, norm_mul]
    have h1 : ‖Complex.Gamma s‖ ≤ C_Γ₁ / (1 + |τ|) ^ (q + 2) := hΓ₁ τ
    have h2 : ‖L (s - (m : ℂ)) * ((t : ℂ) ^ (-s)) - L (-(m : ℂ))‖ ≤
        (C_L * t ^ (-σ₁) + ‖L (-(m : ℂ))‖) * (1 + |τ|) ^ q := by
      have hL1 := hL_bd s (by rw [hs_re]; exact hσ₀_lt.le) (by rw [hs_re])
      rw [hs_im] at hL1
      have hge1 : (1 : ℝ) ≤ (1 + |τ|) ^ q := one_le_pow₀ (by linarith [abs_nonneg τ])
      calc ‖L (s - (m : ℂ)) * ((t : ℂ) ^ (-s)) - L (-(m : ℂ))‖
          ≤ ‖L (s - (m : ℂ))‖ * ‖(t : ℂ) ^ (-s)‖ + ‖L (-(m : ℂ))‖ := by
            simpa [norm_mul] using norm_sub_le (L (s - (m : ℂ)) * ((t : ℂ) ^ (-s))) (L (-(m : ℂ)))
        _ ≤ (C_L * (1 + |τ|) ^ q) * t ^ (-σ₁) + ‖L (-(m : ℂ))‖ * (1 + |τ|) ^ q := by
            rw [norm_cpow_neg_of_pos ht_pos s, hs_re]
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right hL1 (by positivity)
            · exact le_mul_of_one_le_right (norm_nonneg _) hge1
        _ = (C_L * t ^ (-σ₁) + ‖L (-(m : ℂ))‖) * (1 + |τ|) ^ q := by ring
    have hpos1 : (0 : ℝ) < 1 + |τ| := by positivity
    calc ‖Complex.Gamma s‖ * ‖L (s - (m : ℂ)) * ((t : ℂ) ^ (-s)) - L (-(m : ℂ))‖
        ≤ (C_Γ₁ / (1 + |τ|) ^ (q + 2)) * ((C_L * t ^ (-σ₁) + ‖L (-(m : ℂ))‖) * (1 + |τ|) ^ q) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C_Γ₁ * (C_L * t ^ (-σ₁) + ‖L (-(m : ℂ))‖) * (1 / (1 + |τ|) ^ 2) := by
          rw [pow_add]; field_simp [hpos1.ne']
  have hG_σ₀_bd : ∀ τ : ℝ, ‖G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
      C_Γ₀ * (C_L + ‖L (-(m : ℂ))‖) * (1 / (1 + |τ|) ^ 2) := by
    intro τ
    set s : ℂ := (σ₀ : ℂ) + (τ : ℂ) * Complex.I
    have hs_ne : s ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [s, σ₀] at this
    have hs_re : s.re = σ₀ := by simp [s]
    have hs_im : s.im = τ := by simp [s]
    rw [hG_eq s hs_ne, norm_mul]
    have h1 : ‖Complex.Gamma s‖ ≤ C_Γ₀ / (1 + |τ|) ^ (q + 2) := hΓ₀ τ
    have ht_half : t ^ (-σ₀) ≤ 1 := by
      have hneg : -σ₀ = 1 / 2 := by dsimp only [σ₀]; ring
      rw [hneg]
      exact Real.rpow_le_one ht_pos.le ht_le1 (by norm_num)
    have h2 : ‖L (s - (m : ℂ)) * ((t : ℂ) ^ (-s)) - L (-(m : ℂ))‖ ≤
        (C_L + ‖L (-(m : ℂ))‖) * (1 + |τ|) ^ q := by
      have hL1 := hL_bd s (by rw [hs_re]) (by rw [hs_re]; exact hσ₀_lt.le)
      rw [hs_im] at hL1
      have hge1 : (1 : ℝ) ≤ (1 + |τ|) ^ q := one_le_pow₀ (by linarith [abs_nonneg τ])
      calc ‖L (s - (m : ℂ)) * ((t : ℂ) ^ (-s)) - L (-(m : ℂ))‖
          ≤ ‖L (s - (m : ℂ))‖ * ‖(t : ℂ) ^ (-s)‖ + ‖L (-(m : ℂ))‖ := by
            simpa [norm_mul] using norm_sub_le (L (s - (m : ℂ)) * ((t : ℂ) ^ (-s))) (L (-(m : ℂ)))
        _ ≤ (C_L * (1 + |τ|) ^ q) * 1 + ‖L (-(m : ℂ))‖ * (1 + |τ|) ^ q := by
            rw [norm_cpow_neg_of_pos ht_pos s, hs_re]
            apply add_le_add
            · exact mul_le_mul hL1 ht_half (by positivity) (by positivity)
            · exact le_mul_of_one_le_right (norm_nonneg _) hge1
        _ = (C_L + ‖L (-(m : ℂ))‖) * (1 + |τ|) ^ q := by ring
    have hpos1 : (0 : ℝ) < 1 + |τ| := by positivity
    calc ‖Complex.Gamma s‖ * ‖L (s - (m : ℂ)) * ((t : ℂ) ^ (-s)) - L (-(m : ℂ))‖
        ≤ (C_Γ₀ / (1 + |τ|) ^ (q + 2)) * ((C_L + ‖L (-(m : ℂ))‖) * (1 + |τ|) ^ q) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C_Γ₀ * (C_L + ‖L (-(m : ℂ))‖) * (1 / (1 + |τ|) ^ 2) := by
          rw [pow_add]; field_simp [hpos1.ne']
  have hG_σ₀_int : Integrable (fun τ : ℝ ↦ G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have hcont : Continuous (fun τ : ℝ ↦ G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)) := by
      refine hG_diffOn.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun τ ↦ ?_
      simp [σ₀]; norm_num
    exact (integrable_inv_one_add_abs_sq.const_mul
      (C_Γ₀ * (C_L + ‖L (-(m : ℂ))‖))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall hG_σ₀_bd)
  -- Horizontal contour pieces vanish as `T → ∞`
  have hhoriz_tendsto : ∀ (sgn : ℝ), |sgn| = 1 →
      Tendsto (fun T : ℝ ↦ ∫ x in σ₀..σ₁, G ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    set C_h : ℝ := (σ₁ - σ₀) * (C_strip * (C_L * (2 : ℝ) ^ q * t ^ (-σ₁) + ‖L (-(m : ℂ))‖))
    have hzero : Tendsto (fun T : ℝ ↦ C_h * (T ^ 2)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ (T ^ 2)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using h1.const_mul C_h
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := by linarith
    have habs_y : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
    have hbound : ∀ x ∈ Set.uIoc σ₀ σ₁,
        ‖G ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
          C_strip * (C_L * (2 : ℝ) ^ q * t ^ (-σ₁) + ‖L (-(m : ℂ))‖) * (T ^ 2)⁻¹ := by
      intro x hx
      rw [Set.uIoc_of_le hσ₀_lt.le] at hx
      set s : ℂ := (x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I
      have hs_re : s.re = x := by simp [s]
      have hs_im : s.im = sgn * T := by simp [s]
      have hs_ne : s ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp [s] at this
        rcases this with rfl | rfl
        · simp at hsgn
        · linarith
      rw [hG_eq s hs_ne, norm_mul]
      have h1 : ‖Complex.Gamma s‖ ≤ C_strip / T ^ (q + 2) := by
        have := hstrip s (by rw [hs_re]; exact hx.1.le) (by rw [hs_re]; exact hx.2)
          (by rw [hs_im, habs_y]; exact hT)
        rwa [hs_im, habs_y] at this
      have ht_x : t ^ (-x) ≤ t ^ (-σ₁) := by
        have h1' : (t⁻¹) ^ x ≤ (t⁻¹) ^ σ₁ :=
          Real.rpow_le_rpow_of_exponent_le (one_le_inv₀ ht_pos |>.mpr ht_le1) hx.2
        rwa [Real.inv_rpow ht_pos.le, Real.inv_rpow ht_pos.le,
          ← Real.rpow_neg ht_pos.le, ← Real.rpow_neg ht_pos.le] at h1'
      have h2 : ‖L (s - (m : ℂ)) * ((t : ℂ) ^ (-s)) - L (-(m : ℂ))‖ ≤
          (C_L * (2 : ℝ) ^ q * t ^ (-σ₁) + ‖L (-(m : ℂ))‖) * T ^ q := by
        have hL1 := hL_bd s (by rw [hs_re]; exact hx.1.le) (by rw [hs_re]; exact hx.2)
        rw [hs_im, habs_y] at hL1
        have h1T : (1 + T) ^ q ≤ (2 * T) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
        have hTq1 : (1 : ℝ) ≤ T ^ q := one_le_pow₀ hT
        calc ‖L (s - (m : ℂ)) * ((t : ℂ) ^ (-s)) - L (-(m : ℂ))‖
            ≤ ‖L (s - (m : ℂ))‖ * ‖(t : ℂ) ^ (-s)‖ + ‖L (-(m : ℂ))‖ := by
              simpa [norm_mul] using norm_sub_le (L (s - (m : ℂ)) * ((t : ℂ) ^ (-s))) (L (-(m : ℂ)))
          _ ≤ (C_L * (2 * T) ^ q) * t ^ (-σ₁) + ‖L (-(m : ℂ))‖ * T ^ q := by
              rw [norm_cpow_neg_of_pos ht_pos s, hs_re]
              apply add_le_add
              · exact mul_le_mul (hL1.trans (mul_le_mul_of_nonneg_left h1T hCL_nonneg))
                  ht_x (by positivity) (by positivity)
              · exact le_mul_of_one_le_right (norm_nonneg _) hTq1
          _ = (C_L * (2 : ℝ) ^ q * t ^ (-σ₁) + ‖L (-(m : ℂ))‖) * T ^ q := by
              rw [mul_pow]; ring
      calc ‖Complex.Gamma s‖ * ‖L (s - (m : ℂ)) * ((t : ℂ) ^ (-s)) - L (-(m : ℂ))‖
          ≤ (C_strip / T ^ (q + 2)) *
              ((C_L * (2 : ℝ) ^ q * t ^ (-σ₁) + ‖L (-(m : ℂ))‖) * T ^ q) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C_strip * (C_L * (2 : ℝ) ^ q * t ^ (-σ₁) + ‖L (-(m : ℂ))‖) * (T ^ 2)⁻¹ := by
            rw [pow_add]; field_simp [hT_pos.ne']
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [abs_of_pos (sub_pos.mpr hσ₀_lt)] at hnorm
    refine hnorm.trans (le_of_eq ?_)
    dsimp only [C_h]; ring
  -- Apply Cauchy's rectangle theorem and send `T → ∞` to shift contour from `σ₁` to `σ₀`
  have hshift :
      (∫ τ : ℝ, G ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)) =
      (∫ τ : ℝ, G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have hrect : ∀ T : ℝ, 1 ≤ T →
        (((∫ x in σ₀..σ₁, G ((x : ℂ) + (((-1) * T : ℝ) : ℂ) * Complex.I)) -
          (∫ x in σ₀..σ₁, G ((x : ℂ) + ((1 * T : ℝ) : ℂ) * Complex.I))) +
          Complex.I • (∫ y in (-T)..T, G ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) -
          Complex.I • (∫ y in (-T)..T, G ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      intro T hT
      have hdiff : DifferentiableOn ℂ G
          (Set.uIcc ((σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).re
                    ((σ₁ : ℂ) + (T : ℂ) * Complex.I).re ×ℂ
           Set.uIcc ((σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im
                    ((σ₁ : ℂ) + (T : ℂ) * Complex.I).im) := by
        refine hG_diffOn.mono ?_
        intro s hs
        have hre : s.re ∈ Set.uIcc σ₀ σ₁ := by simpa using hs.1
        rw [Set.uIcc_of_le hσ₀_lt.le] at hre
        change -1 < s.re
        dsimp only [σ₀] at hre
        linarith [hre.1]
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
        ((σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((σ₁ : ℂ) + (T : ℂ) * Complex.I) hdiff
      simpa using h0
    have htend_σ₁ : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, G ((σ₁ : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (∫ τ : ℝ, G ((σ₁ : ℂ) + (τ : ℂ) * Complex.I))) :=
      intervalIntegral_tendsto_integral hG_σ₁_int tendsto_neg_atTop_atBot tendsto_id
    have htend_σ₀ : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, G ((σ₀ : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (∫ τ : ℝ, G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I))) :=
      intervalIntegral_tendsto_integral hG_σ₀_int tendsto_neg_atTop_atBot tendsto_id
    have htend_all : Tendsto (fun T : ℝ ↦
        (((∫ x in σ₀..σ₁, G ((x : ℂ) + (((-1) * T : ℝ) : ℂ) * Complex.I)) -
          (∫ x in σ₀..σ₁, G ((x : ℂ) + ((1 * T : ℝ) : ℂ) * Complex.I))) +
          Complex.I • (∫ y in (-T)..T, G ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) -
          Complex.I • (∫ y in (-T)..T, G ((σ₀ : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 (((0 - 0) + Complex.I • (∫ τ : ℝ, G ((σ₁ : ℂ) + (τ : ℂ) * Complex.I))) -
          Complex.I • (∫ τ : ℝ, G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)))) :=
      (((hhoriz_tendsto (-1) (by norm_num)).sub (hhoriz_tendsto 1 (by norm_num))).add
        (htend_σ₁.const_smul Complex.I)).sub (htend_σ₀.const_smul Complex.I)
    have htend_zero : Tendsto (fun T : ℝ ↦
        (((∫ x in σ₀..σ₁, G ((x : ℂ) + (((-1) * T : ℝ) : ℂ) * Complex.I)) -
          (∫ x in σ₀..σ₁, G ((x : ℂ) + ((1 * T : ℝ) : ℂ) * Complex.I))) +
          Complex.I • (∫ y in (-T)..T, G ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) -
          Complex.I • (∫ y in (-T)..T, G ((σ₀ : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
        exact (hrect T hT).symm)
    have heq0 := tendsto_nhds_unique htend_all htend_zero
    simp only [sub_self, zero_add, smul_eq_mul] at heq0
    have hmul_eq : Complex.I * (∫ τ : ℝ, G ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)) =
        Complex.I * (∫ τ : ℝ, G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)) := sub_eq_zero.mp heq0
    exact mul_left_cancel₀ Complex.I_ne_zero hmul_eq
  -- Evaluate the `Re(s) = σ₁` integral via `integral_tsum` + `hcahen`
  have hGamma_σ₁_int : Integrable (fun τ : ℝ ↦ Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have hcont : Continuous (fun τ : ℝ ↦ Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr fun τ ↦ ?_
      have hne : ∀ k : ℕ, (σ₁ : ℂ) + (τ : ℂ) * Complex.I ≠ -(k : ℂ) := by
        intro k hk
        have := congrArg Complex.re hk
        simp at this
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      exact ContinuousAt.comp (g := Complex.Gamma)
        (f := fun τ : ℝ ↦ (σ₁ : ℂ) + (τ : ℂ) * Complex.I)
        (Complex.differentiableAt_Gamma _ hne).continuousAt
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt)
    refine (integrable_inv_one_add_abs_sq.const_mul C_Γ₁_2).mono' hcont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun τ ↦ ?_
    simpa [div_eq_mul_inv, one_div] using hΓ₁_2 τ
  have hconst_eval : (1 / (2 * Real.pi) : ℂ) *
      ∫ τ : ℝ, Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I) * L (-(m : ℂ)) =
      (Real.exp (-1) : ℂ) * L (-(m : ℂ)) := by
    rw [integral_mul_const, ← mul_assoc]
    have hc1 := hcahen σ₁ 1 hσ₁_pos zero_lt_one
    simp only [Complex.ofReal_one, Complex.one_cpow, mul_one] at hc1
    rw [hc1]
  have hmain_eval : (1 / (2 * Real.pi) : ℂ) *
      ∫ τ : ℝ, Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I) *
        (L (((σ₁ : ℂ) + (τ : ℂ) * Complex.I) - (m : ℂ)) *
          ((t : ℂ) ^ (-((σ₁ : ℂ) + (τ : ℂ) * Complex.I)))) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * a (n + 1) *
        Real.exp (-((n + 1 : ℕ) : ℝ) * t) := by
    let F : ℕ → ℝ → ℂ := fun n τ ↦
      ((n + 1 : ℕ) : ℂ) ^ m * a (n + 1) *
        (Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I) *
          ((((n + 1 : ℕ) : ℝ) * t : ℂ) ^ (-((σ₁ : ℂ) + (τ : ℂ) * Complex.I))))
    have hF_eq : ∀ τ : ℝ,
        Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I) *
          (L (((σ₁ : ℂ) + (τ : ℂ) * Complex.I) - (m : ℂ)) *
            ((t : ℂ) ^ (-((σ₁ : ℂ) + (τ : ℂ) * Complex.I)))) =
        ∑' n : ℕ, F n τ := by
      intro τ
      set s : ℂ := (σ₁ : ℂ) + (τ : ℂ) * Complex.I
      have hre_gt : 3 < (s - (m : ℂ)).re := by
        simp [s, σ₁]; norm_num
      rw [hL_eq _ hre_gt, lseries_eq_tsum_succ, ← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [F]
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hmul_cpow : ((((n + 1 : ℕ) : ℝ) * t : ℂ) ^ (-s)) =
          (((n + 1 : ℕ) : ℂ) ^ (-s)) * ((t : ℂ) ^ (-s)) := by
        have h1 : (((n + 1 : ℕ) : ℝ) * t : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) * (t : ℂ) := by
          push_cast; rfl
        rw [h1, Complex.mul_cpow_ofReal_nonneg hn_pos.le ht_pos.le]
        simp
      have hpow_m : (((n + 1 : ℕ) : ℂ) ^ m) * (((n + 1 : ℕ) : ℂ) ^ (-s)) =
          (((n + 1 : ℕ) : ℂ) ^ (s - (m : ℂ)))⁻¹ := by
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
          ← Complex.cpow_neg]
        congr 1; ring
      rw [hmul_cpow, div_eq_mul_inv]
      linear_combination (a (n + 1) * Complex.Gamma s * ((t : ℂ) ^ (-s))) * hpow_m.symm
    have hF_norm : ∀ n : ℕ, ∀ τ : ℝ,
        ‖F n τ‖ = (‖a (n + 1)‖ / ((n + 1 : ℕ) : ℝ) ^ (7 / 2 : ℝ)) * t ^ (-σ₁) *
          ‖Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)‖ := by
      intro n τ
      set s : ℂ := (σ₁ : ℂ) + (τ : ℂ) * Complex.I
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hnt_pos : 0 < ((n + 1 : ℕ) : ℝ) * t := mul_pos hn_pos ht_pos
      have hs_re : s.re = σ₁ := by simp [s]
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have hcpow_n : ‖((((n + 1 : ℕ) : ℝ) * t : ℂ) ^ (-s))‖ = (((n + 1 : ℕ) : ℝ) * t) ^ (-σ₁) := by
        have h1 : ((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) = (((n + 1 : ℕ) : ℝ) * t : ℂ) := by
          push_cast; rfl
        rw [← h1, norm_cpow_neg_of_pos hnt_pos s, hs_re]
      rw [hcpow_n, Real.mul_rpow hn_pos.le ht_pos.le]
      have hpow_comb : ((n + 1 : ℕ) : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) ^ (-σ₁) =
          1 / ((n + 1 : ℕ) : ℝ) ^ (7 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) m, ← Real.rpow_add hn_pos,
          show (m : ℝ) + -σ₁ = -(7 / 2 : ℝ) by dsimp only [σ₁]; ring,
          Real.rpow_neg hn_pos.le, one_div]
      calc ((n + 1 : ℕ) : ℝ) ^ m * ‖a (n + 1)‖ *
              (‖Complex.Gamma s‖ * (((n + 1 : ℕ) : ℝ) ^ (-σ₁) * t ^ (-σ₁)))
          = ‖a (n + 1)‖ * (((n + 1 : ℕ) : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) ^ (-σ₁)) *
              t ^ (-σ₁) * ‖Complex.Gamma s‖ := by ring
        _ = (‖a (n + 1)‖ / ((n + 1 : ℕ) : ℝ) ^ (7 / 2 : ℝ)) * t ^ (-σ₁) *
              ‖Complex.Gamma s‖ := by rw [hpow_comb]; ring
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
      intro n
      have hnt_pos : 0 < ((n + 1 : ℕ) : ℝ) * t := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) ht_pos
      have hcont_c : Continuous (fun τ : ℝ ↦
          ((((n + 1 : ℕ) : ℝ) * t : ℂ) ^ (-((σ₁ : ℂ) + (τ : ℂ) * Complex.I)))) := by
        have h1 : (fun τ : ℝ ↦ ((((n + 1 : ℕ) : ℝ) * t : ℂ) ^ (-((σ₁ : ℂ) + (τ : ℂ) * Complex.I)))) =
            fun τ : ℝ ↦ (((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) ^ (-((σ₁ : ℂ) + (τ : ℂ) * Complex.I))) := by
          ext τ; push_cast; rfl
        rw [h1]
        exact (differentiable_cpow_neg_of_pos hnt_pos).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      exact (hGamma_σ₁_int.aestronglyMeasurable.mul hcont_c.aestronglyMeasurable).const_mul _
    have hF_tsum_lt : ∑' n : ℕ, ∫⁻ τ : ℝ, ‖F n τ‖ₑ ≠ ⊤ := by
      have hterm_eq : ∀ n : ℕ, ∫⁻ τ : ℝ, ‖F n τ‖ₑ =
          ENNReal.ofReal ((‖a (n + 1)‖ / ((n + 1 : ℕ) : ℝ) ^ (7 / 2 : ℝ)) * t ^ (-σ₁) *
            ∫ τ : ℝ, ‖Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)‖) := by
        intro n
        have h1 : (fun τ : ℝ ↦ ‖F n τ‖ₑ) =
            fun τ : ℝ ↦ ENNReal.ofReal ((‖a (n + 1)‖ / ((n + 1 : ℕ) : ℝ) ^ (7 / 2 : ℝ)) * t ^ (-σ₁)) *
              ‖Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)‖ₑ := by
          ext τ
          rw [← ofReal_norm, hF_norm n τ, ENNReal.ofReal_mul (by positivity), ofReal_norm]
        rw [h1, lintegral_const_mul'' _ hGamma_σ₁_int.aestronglyMeasurable.enorm,
          ← ofReal_integral_norm_eq_lintegral_enorm hGamma_σ₁_int,
          ← ENNReal.ofReal_mul (by positivity)]
      simp_rw [hterm_eq]
      have hsum_real : Summable (fun n : ℕ ↦
          (‖a (n + 1)‖ / ((n + 1 : ℕ) : ℝ) ^ (7 / 2 : ℝ)) * t ^ (-σ₁) *
            ∫ τ : ℝ, ‖Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)‖) := by
        have := (ha_norm_sum.mul_right (t ^ (-σ₁))).mul_right
          (∫ τ : ℝ, ‖Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)‖)
        exact this
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
        have h1 : 0 ≤ ∫ τ : ℝ, ‖Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)‖ :=
          integral_nonneg (fun _ ↦ norm_nonneg _)
        positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    simp_rw [hF_eq]
    rw [MeasureTheory.integral_tsum hF_meas hF_tsum_lt, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    rw [integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi) : ℂ), mul_assoc]
    have hnt_pos : 0 < ((n + 1 : ℕ) : ℝ) * t := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) ht_pos
    have hc := hcahen σ₁ (((n + 1 : ℕ) : ℝ) * t) hσ₁_pos hnt_pos
    have hcast : ((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) = (((n + 1 : ℕ) : ℝ) * t : ℂ) := by
      push_cast; rfl
    rw [hcast] at hc
    rw [hc]
    congr 2
    ring
  -- Combine `hmain_eval`, `hconst_eval`, `hshift`, and `hG_σ₀_bd`
  have hG_σ₁_split :
      (1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, G ((σ₁ : ℂ) + (τ : ℂ) * Complex.I) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * a (n + 1) *
        Real.exp (-((n + 1 : ℕ) : ℝ) * t)) -
      (Real.exp (-1) : ℂ) * L (-(m : ℂ)) := by
    have hcongr : (fun τ : ℝ ↦ G ((σ₁ : ℂ) + (τ : ℂ) * Complex.I)) =
        fun τ : ℝ ↦
          Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I) *
            (L (((σ₁ : ℂ) + (τ : ℂ) * Complex.I) - (m : ℂ)) *
              ((t : ℂ) ^ (-((σ₁ : ℂ) + (τ : ℂ) * Complex.I)))) -
          Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I) * L (-(m : ℂ)) := by
      ext τ
      have hs_ne : (σ₁ : ℂ) + (τ : ℂ) * Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      rw [hG_eq _ hs_ne, mul_sub]
    have hint_c : Integrable (fun τ : ℝ ↦
        Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I) * L (-(m : ℂ))) :=
      hGamma_σ₁_int.mul_const _
    have hint_m : Integrable (fun τ : ℝ ↦
        Complex.Gamma ((σ₁ : ℂ) + (τ : ℂ) * Complex.I) *
          (L (((σ₁ : ℂ) + (τ : ℂ) * Complex.I) - (m : ℂ)) *
            ((t : ℂ) ^ (-((σ₁ : ℂ) + (τ : ℂ) * Complex.I))))) := by
      have h1 := hG_σ₁_int.add hint_c
      refine h1.congr (Eventually.of_forall fun τ ↦ ?_)
      simp [hcongr]
    rw [hcongr, integral_sub hint_m hint_c, mul_sub, hmain_eval, hconst_eval]
  have hS_eq :
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * a (n + 1) *
        Real.exp (-((n + 1 : ℕ) : ℝ) * t)) =
      (Real.exp (-1) : ℂ) * L (-(m : ℂ)) +
      (1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I) := by
    rw [← hshift, hG_σ₁_split]; ring
  rw [hS_eq]
  have hnorm_int : ‖∫ τ : ℝ, G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ K_line := by
    calc ‖∫ τ : ℝ, G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ ∫ τ : ℝ, ‖G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ τ : ℝ, C_Γ₀ * (C_L + ‖L (-(m : ℂ))‖) * (1 / (1 + |τ|) ^ 2) :=
          integral_mono hG_σ₀_int.norm (integrable_inv_one_add_abs_sq.const_mul _) hG_σ₀_bd
      _ = K_line := integral_const_mul _ _
  have hnorm_fac : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [one_div, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
  calc ‖(Real.exp (-1) : ℂ) * L (-(m : ℂ)) +
          (1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)‖
      ≤ ‖(Real.exp (-1) : ℂ) * L (-(m : ℂ))‖ +
          ‖(1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)‖ :=
        norm_add_le _ _
    _ = ‖(Real.exp (-1) : ℂ) * L (-(m : ℂ))‖ +
          (1 / (2 * Real.pi)) * ‖∫ τ : ℝ, G ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)‖ := by
        congr 1
        rw [norm_mul, hnorm_fac]
    _ ≤ ‖(Real.exp (-1) : ℂ) * L (-(m : ℂ))‖ + (1 / (2 * Real.pi)) * K_line := by
        gcongr
    _ = K_bound := by dsimp only [K_bound]; ring

end ContourShift


theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H2_R1.H3 := by
  intro a ha ⟨L, hL_diff, hL_eq, hL_strip⟩ m
  exact ContourShift.heat_sum_isBigO
    (fun σ₀ σ₁ _ k ↦ GammaCahen.gamma_poly_decay σ₀ σ₁ k)
    (fun σ hσ k ↦ GammaCahen.gamma_line_decay σ hσ k)
    (fun _ _ hσ hx ↦ GammaCahen.cahen_mellin_exp hσ hx)
    a ha L hL_diff hL_eq hL_strip m
