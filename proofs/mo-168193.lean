import OMAStatements.S_mo_168193
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Proof of `mo-168193` (Spaces of distributions with algebraic decay)

Complete first-principles proof of `the main theorem`, organized into:
1. Algebraic and symmetry closure of `IsAlgDecayDist` (`0`, `+`, `•`, `derivCLM`, `translateDist`).
2. General smoothness and iterated differentiation under the integral sign for bounded continuous
   kernels convolved with Schwartz functions, plus Peetre's inequality and a concrete `ContDiffBump`
   Schwartz test function.
3. Strict inclusion hierarchy `𝒪'_C ⊊ D'_alg ⊊ 𝓢'` and failure of closure under multiplication
   by `t` on `invSqrtDist`.
4. Fourier regularity gain from algebraic decay (`ContDiff ℝ k`, boundedness, Riemann–Lebesgue).
5. Exact Fourier transform of `cauchyFun` and `cauchyDist` via `Iic 0` / `Ioi 0` exponential
   integrals, Fourier inversion, Fubini symmetry, and non-differentiability at `0`.
-/

open MeasureTheory SchwartzMap TemperedDistribution FourierTransform Filter Topology

namespace OMA.S_mo_168193

/-! ### Elementary inequalities and Schwartz bounds -/

private lemma peetre_sq (t y : ℝ) :
    1 + t ^ 2 ≤ 2 * (1 + (t - y) ^ 2) * (1 + y ^ 2) := by
  nlinarith [sq_nonneg (t - 2 * y), sq_nonneg ((t - y) * y)]

private lemma one_add_rpow_pos (α t : ℝ) : 0 < 1 + |t| ^ α := by
  have h : 0 ≤ |t| ^ α := Real.rpow_nonneg (abs_nonneg t) α
  linarith

private lemma one_add_rpow_le_two_mul_of_le {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (t : ℝ) :
    1 + |t| ^ α ≤ 2 * (1 + |t| ^ β) := by
  by_cases ht : |t| ≤ 1
  · have h1 : |t| ^ α ≤ 1 := Real.rpow_le_one (abs_nonneg t) ht hα.le
    have h2 : 0 ≤ |t| ^ β := Real.rpow_nonneg (abs_nonneg t) β
    linarith
  · push Not at ht
    have h1 : |t| ^ α ≤ |t| ^ β := Real.rpow_le_rpow_of_exponent_le ht.le hαβ
    have h2 : 0 ≤ |t| ^ β := Real.rpow_nonneg (abs_nonneg t) β
    linarith

private lemma one_add_rpow_shift_le {α : ℝ} (hα : 0 < α) (h t : ℝ) :
    1 + |t| ^ α ≤ (2 * 2 ^ α * (1 + |h| ^ α)) * (1 + |t - h| ^ α) := by
  have h2α : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hha : 0 ≤ |h| ^ α := Real.rpow_nonneg (abs_nonneg h) α
  have htha : 0 ≤ |t - h| ^ α := Real.rpow_nonneg (abs_nonneg (t - h)) α
  have htri : |t| ≤ 2 * max |t - h| |h| := by
    have h1 : |t| ≤ |t - h| + |h| := by
      simpa [sub_add_cancel] using abs_add_le (t - h) h
    have h2 : |t - h| ≤ max |t - h| |h| := le_max_left _ _
    have h3 : |h| ≤ max |t - h| |h| := le_max_right _ _
    linarith
  have hpow : |t| ^ α ≤ 2 ^ α * (|t - h| ^ α + |h| ^ α) := by
    have hmax0 : 0 ≤ max |t - h| |h| := le_trans (abs_nonneg h) (le_max_right _ _)
    calc
      |t| ^ α ≤ (2 * max |t - h| |h|) ^ α :=
        Real.rpow_le_rpow (abs_nonneg t) htri hα.le
      _ = 2 ^ α * (max |t - h| |h|) ^ α :=
        Real.mul_rpow (by norm_num) hmax0
      _ ≤ 2 ^ α * (|t - h| ^ α + |h| ^ α) := by
        gcongr
        rcases le_total |t - h| |h| with hle | hle
        · rw [max_eq_right hle]
          linarith
        · rw [max_eq_left hle]
          linarith
  have hpow2 : |t - h| ^ α + |h| ^ α ≤ (1 + |h| ^ α) * (1 + |t - h| ^ α) := by
    nlinarith
  have h1le : (1 : ℝ) ≤ 2 ^ α * (1 + |h| ^ α) * (1 + |t - h| ^ α) := by
    have h2ge1 : (1 : ℝ) ≤ 2 ^ α := Real.one_le_rpow (by norm_num) hα.le
    nlinarith
  nlinarith

private lemma schwartz_one_add_sq_mul_bound (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1 + t ^ 2) * ‖f t‖ ≤ C := by
  obtain ⟨C0, hC0⟩ := f.decay' 0 0
  obtain ⟨C2, hC2⟩ := f.decay' 2 0
  refine ⟨max C0 0 + max C2 0, by positivity, fun t => ?_⟩
  have h0 : ‖f t‖ ≤ max C0 0 := by
    have := hC0 t
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact le_trans this (le_max_left _ _)
  have h2 : t ^ 2 * ‖f t‖ ≤ max C2 0 := by
    have := hC2 t
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at this
    exact le_trans this (le_max_left _ _)
  linarith

private lemma schwartz_integrable_one_add_sq_mul (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ => (1 + t ^ 2) * ‖f t‖) volume := by
  obtain ⟨C0, hC0⟩ := f.decay' 0 0
  obtain ⟨C2, hC2⟩ := f.decay' 2 0
  obtain ⟨C4, hC4⟩ := f.decay' 4 0
  let M : ℝ := max C0 0 + 2 * max C2 0 + max C4 0
  have hdom : Integrable (fun t : ℝ => M * (1 + t ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul M
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact ((continuous_const.add (continuous_pow 2)).mul f.continuous.norm).aestronglyMeasurable
  · have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have h0 : ‖f t‖ ≤ max C0 0 := by
      have := hC0 t
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact le_trans this (le_max_left _ _)
    have h2 : t ^ 2 * ‖f t‖ ≤ max C2 0 := by
      have := hC2 t
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at this
      exact le_trans this (le_max_left _ _)
    have h4 : t ^ 4 * ‖f t‖ ≤ max C4 0 := by
      have := hC4 t
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      have habs4 : |t| ^ 4 = t ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
      rw [habs4] at this
      exact le_trans this (le_max_left _ _)
    have hexp : (1 + t ^ 2) * ‖f t‖ * (1 + t ^ 2) =
        ‖f t‖ + 2 * (t ^ 2 * ‖f t‖) + t ^ 4 * ‖f t‖ := by ring
    rw [hexp]
    dsimp [M]
    linarith

/-! ### Part 1: Vector space, differentiation, and translation invariance of `IsAlgDecayDist` -/

private lemma hasAlgDecay_zero : HasAlgDecay (0 : ℝ → ℂ) := by
  refine ⟨contDiff_const, fun n => ⟨0, 1, zero_lt_one, fun t => ?_⟩⟩
  have h0 : iteratedDeriv n (0 : ℝ → ℂ) t = 0 := by
    change iteratedDeriv n (fun _ : ℝ => (0 : ℂ)) t = 0
    cases n with
    | zero => simp
    | succ m =>
      rw [iteratedDeriv_succ']
      simp
  rw [h0, norm_zero, zero_div]

private lemma hasAlgDecay_add {g₁ g₂ : ℝ → ℂ} (h₁ : HasAlgDecay g₁) (h₂ : HasAlgDecay g₂) :
    HasAlgDecay (g₁ + g₂) := by
  refine ⟨h₁.1.add h₂.1, fun n => ?_⟩
  obtain ⟨C₁, α₁, hα₁, hb₁⟩ := h₁.2 n
  obtain ⟨C₂, α₂, hα₂, hb₂⟩ := h₂.2 n
  let α : ℝ := min α₁ α₂
  have hα : 0 < α := lt_min hα₁ hα₂
  refine ⟨2 * max C₁ 0 + 2 * max C₂ 0, α, hα, fun t => ?_⟩
  have hiter : iteratedDeriv n (g₁ + g₂) t = iteratedDeriv n g₁ t + iteratedDeriv n g₂ t := by
    have hc1 : ContDiffAt ℝ n g₁ t := (h₁.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hc2 : ContDiffAt ℝ n g₂ t := (h₂.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    exact iteratedDeriv_add hc1 hc2
  rw [hiter]
  have hposα : 0 < 1 + |t| ^ α := one_add_rpow_pos α t
  have hpos1 : 0 < 1 + |t| ^ α₁ := one_add_rpow_pos α₁ t
  have hpos2 : 0 < 1 + |t| ^ α₂ := one_add_rpow_pos α₂ t
  have hcmp1 : 1 + |t| ^ α ≤ 2 * (1 + |t| ^ α₁) :=
    one_add_rpow_le_two_mul_of_le hα (min_le_left _ _) t
  have hcmp2 : 1 + |t| ^ α ≤ 2 * (1 + |t| ^ α₂) :=
    one_add_rpow_le_two_mul_of_le hα (min_le_right _ _) t
  have hb1' : ‖iteratedDeriv n g₁ t‖ ≤ (2 * max C₁ 0) / (1 + |t| ^ α) := by
    have h1 := hb₁ t
    have h1' : C₁ / (1 + |t| ^ α₁) ≤ max C₁ 0 / (1 + |t| ^ α₁) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hpos1.le
    have h1'' : max C₁ 0 / (1 + |t| ^ α₁) ≤ (2 * max C₁ 0) / (1 + |t| ^ α) := by
      rw [div_le_div_iff₀ hpos1 hposα]
      have hM : 0 ≤ max C₁ 0 := le_max_right _ _
      nlinarith
    exact le_trans (le_trans h1 h1') h1''
  have hb2' : ‖iteratedDeriv n g₂ t‖ ≤ (2 * max C₂ 0) / (1 + |t| ^ α) := by
    have h2 := hb₂ t
    have h2' : C₂ / (1 + |t| ^ α₂) ≤ max C₂ 0 / (1 + |t| ^ α₂) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hpos2.le
    have h2'' : max C₂ 0 / (1 + |t| ^ α₂) ≤ (2 * max C₂ 0) / (1 + |t| ^ α) := by
      rw [div_le_div_iff₀ hpos2 hposα]
      have hM : 0 ≤ max C₂ 0 := le_max_right _ _
      nlinarith
    exact le_trans (le_trans h2 h2') h2''
  calc
    ‖iteratedDeriv n g₁ t + iteratedDeriv n g₂ t‖
        ≤ ‖iteratedDeriv n g₁ t‖ + ‖iteratedDeriv n g₂ t‖ := norm_add_le _ _
    _ ≤ (2 * max C₁ 0) / (1 + |t| ^ α) + (2 * max C₂ 0) / (1 + |t| ^ α) :=
        add_le_add hb1' hb2'
    _ = (2 * max C₁ 0 + 2 * max C₂ 0) / (1 + |t| ^ α) := by ring

private lemma hasAlgDecay_smul (c : ℂ) {g : ℝ → ℂ} (hg : HasAlgDecay g) :
    HasAlgDecay (c • g) := by
  refine ⟨contDiff_const.smul hg.1, fun n => ?_⟩
  obtain ⟨C, α, hα, hb⟩ := hg.2 n
  refine ⟨‖c‖ * C, α, hα, fun t => ?_⟩
  have hiter : iteratedDeriv n (c • g) t = c * iteratedDeriv n g t := by
    simp [iteratedDeriv_const_smul_field]
  rw [hiter, norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hb t) (norm_nonneg c)

private lemma iteratedDeriv_comp_sub_const (g : ℝ → ℂ) (h : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => g (t - h)) = fun t : ℝ => iteratedDeriv n g (t - h) := by
  induction n with
  | zero =>
    ext t
    simp
  | succ m ih =>
    ext t
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    simpa [sub_eq_add_neg] using deriv_comp_add_const (iteratedDeriv m g) (-h) t

private lemma hasAlgDecay_comp_sub_const (h : ℝ) {g : ℝ → ℂ} (hg : HasAlgDecay g) :
    HasAlgDecay (fun t : ℝ => g (t - h)) := by
  refine ⟨hg.1.comp (contDiff_id.sub contDiff_const), fun n => ?_⟩
  obtain ⟨C, α, hα, hb⟩ := hg.2 n
  let K : ℝ := 2 * 2 ^ α * (1 + |h| ^ α)
  have hK : 0 < K := by
    have h2 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have hh : 0 ≤ |h| ^ α := Real.rpow_nonneg (abs_nonneg h) α
    dsimp [K]
    positivity
  refine ⟨K * max C 0, α, hα, fun t => ?_⟩
  rw [iteratedDeriv_comp_sub_const]
  have hpos1 : 0 < 1 + |t - h| ^ α := one_add_rpow_pos α (t - h)
  have hpos2 : 0 < 1 + |t| ^ α := one_add_rpow_pos α t
  have hshift : 1 + |t| ^ α ≤ K * (1 + |t - h| ^ α) := one_add_rpow_shift_le hα h t
  calc
    ‖iteratedDeriv n g (t - h)‖ ≤ C / (1 + |t - h| ^ α) := hb (t - h)
    _ ≤ max C 0 / (1 + |t - h| ^ α) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hpos1.le
    _ ≤ (K * max C 0) / (1 + |t| ^ α) := by
      rw [div_le_div_iff₀ hpos1 hpos2]
      have hM : 0 ≤ max C 0 := le_max_right _ _
      nlinarith

private lemma isAlgDecayDist_zero : IsAlgDecayDist 0 := by
  intro f
  have h : distConv 0 f = 0 := by
    ext t
    simp [distConv]
  rw [h]
  exact hasAlgDecay_zero

private lemma isAlgDecayDist_add {u v : 𝓢'(ℝ, ℂ)}
    (hu : IsAlgDecayDist u) (hv : IsAlgDecayDist v) : IsAlgDecayDist (u + v) := by
  intro f
  have h : distConv (u + v) f = distConv u f + distConv v f := by
    ext t
    simp [distConv]
  rw [h]
  exact hasAlgDecay_add (hu f) (hv f)

private lemma isAlgDecayDist_smul (c : ℂ) {u : 𝓢'(ℝ, ℂ)}
    (hu : IsAlgDecayDist u) : IsAlgDecayDist (c • u) := by
  intro f
  have h : distConv (c • u) f = c • distConv u f := by
    ext t
    simp [distConv]
  rw [h]
  exact hasAlgDecay_smul c (hu f)

private lemma neg_deriv_reflectTranslate (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    -(SchwartzMap.derivCLM ℂ ℂ (reflectTranslate t f)) =
      reflectTranslate t (SchwartzMap.derivCLM ℂ ℂ f) := by
  ext y
  change -(deriv (fun z : ℝ => f (t - z)) y) = deriv (fun z : ℝ => f z) (t - y)
  have hdf : HasDerivAt (fun z : ℝ => f z) (deriv (fun z : ℝ => f z) (t - y)) (t - y) :=
    ((f.smooth 1).differentiable (by simp) (t - y)).hasDerivAt
  have hsub : HasDerivAt (fun z : ℝ => t - z) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub t
  have hcomp : HasDerivAt (fun z : ℝ => f (t - z))
      ((-1 : ℝ) • deriv (fun z : ℝ => f z) (t - y)) y := by
    simpa [Function.comp_def] using hdf.scomp y hsub
  rw [hcomp.deriv]
  simp

private lemma isAlgDecayDist_deriv {u : 𝓢'(ℝ, ℂ)}
    (hu : IsAlgDecayDist u) : IsAlgDecayDist (TemperedDistribution.derivCLM ℂ u) := by
  intro f
  have h : distConv (TemperedDistribution.derivCLM ℂ u) f =
      distConv u (SchwartzMap.derivCLM ℂ ℂ f) := by
    ext t
    simp only [distConv, TemperedDistribution.derivCLM_apply_apply]
    rw [neg_deriv_reflectTranslate]
  rw [h]
  exact hu (SchwartzMap.derivCLM ℂ ℂ f)

private lemma isAlgDecayDist_translate (h : ℝ) {u : 𝓢'(ℝ, ℂ)}
    (hu : IsAlgDecayDist u) : IsAlgDecayDist (translateDist h u) := by
  intro f
  have hEq : distConv (translateDist h u) f = fun t => distConv u f (t - h) := by
    ext t
    have hcomp : SchwartzMap.compSubConstCLM ℂ (-h) (reflectTranslate t f) =
        reflectTranslate (t - h) f := by
      ext y
      change f (t - (y - -h)) = f (t - h - y)
      congr 1
      ring
    change u (SchwartzMap.compSubConstCLM ℂ (-h) (reflectTranslate t f)) =
      u (reflectTranslate (t - h) f)
    rw [hcomp]
  rw [hEq]
  exact hasAlgDecay_comp_sub_const h (hu f)

/-! ### Part 2a: `𝒪'_C ⊆ D'_alg` and `δ₀ ∈ 𝒪'_C` -/

private lemma isAlgDecayDist_of_isRapidDecayDist {u : 𝓢'(ℝ, ℂ)}
    (hu : IsRapidDecayDist u) : IsAlgDecayDist u := by
  intro f
  obtain ⟨hsmooth, hrapid⟩ := hu f
  refine ⟨hsmooth, fun n => ?_⟩
  obtain ⟨C0, hC0⟩ := hrapid 0 n
  obtain ⟨C1, hC1⟩ := hrapid 1 n
  refine ⟨C0 + C1, 1, zero_lt_one, fun t => ?_⟩
  have hpos : 0 < 1 + |t| ^ (1 : ℝ) := one_add_rpow_pos 1 t
  rw [le_div_iff₀ hpos, Real.rpow_one]
  have h0 : ‖iteratedDeriv n (distConv u f) t‖ ≤ C0 := by
    simpa [pow_zero, one_mul] using hC0 t
  have h1 : |t| * ‖iteratedDeriv n (distConv u f) t‖ ≤ C1 := by
    simpa [pow_one] using hC1 t
  linarith

private lemma isRapidDecayDist_delta_zero :
    IsRapidDecayDist (TemperedDistribution.delta (0 : ℝ)) := by
  intro f
  have hconv : distConv (TemperedDistribution.delta (0 : ℝ)) f = fun t => f t := by
    ext t
    change f (t - 0) = f t
    simp
  rw [hconv]
  refine ⟨f.smooth ⊤, fun k n => ?_⟩
  obtain ⟨C, hC⟩ := f.decay' k n
  refine ⟨C, fun t => ?_⟩
  have h := hC t
  rwa [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h

/-! ### Part 2b & 3: Smoothness and iterated derivatives of convolution with bounded continuous kernels -/

private noncomputable def convK (K : ℝ → ℂ) (f : 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ :=
  ∫ y : ℝ, f (t - y) * K y

private lemma hasDerivAt_convK {K : ℝ → ℂ} (hKcont : Continuous K) (hKbd : ∀ y : ℝ, ‖K y‖ ≤ 1)
    (f : 𝓢(ℝ, ℂ)) (t₀ : ℝ) :
    HasDerivAt (convK K f) (convK K (SchwartzMap.derivCLM ℂ ℂ f) t₀) t₀ := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ f
  obtain ⟨C, hC0, hC⟩ := schwartz_one_add_sq_mul_bound g
  let bound : ℝ → ℝ := fun y => (4 * C) * (1 + (t₀ - y) ^ 2)⁻¹
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun y => f (t - y) * K y) volume :=
    Filter.Eventually.of_forall fun t =>
      ((f.continuous.comp (continuous_const.sub continuous_id)).mul hKcont).aestronglyMeasurable
  have hF_int : Integrable (fun y => f (t₀ - y) * K y) volume := by
    have hdom : Integrable (fun y => ‖f (t₀ - y)‖) volume :=
      (f.integrable.norm).comp_sub_left t₀
    refine hdom.mono' ((f.continuous.comp (continuous_const.sub continuous_id)).mul
      hKcont).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    calc
      ‖f (t₀ - y)‖ * ‖K y‖ ≤ ‖f (t₀ - y)‖ * 1 :=
        mul_le_mul_of_nonneg_left (hKbd y) (norm_nonneg _)
      _ = ‖f (t₀ - y)‖ := mul_one _
  have hF'_meas : AEStronglyMeasurable (fun y => g (t₀ - y) * K y) volume :=
    ((g.continuous.comp (continuous_const.sub continuous_id)).mul hKcont).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_inv_one_add_sq.comp_sub_left t₀).const_mul (4 * C)
  have hbound_le : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball t₀ 1, ‖g (t - y) * K y‖ ≤ bound y := by
    refine Filter.Eventually.of_forall fun y t ht => ?_
    have hdist : |t - t₀| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hpeetre : 1 + (t₀ - y) ^ 2 ≤ 4 * (1 + (t - y) ^ 2) := by
      have hp := peetre_sq (t₀ - y) (t - y)
      have hsub : (t₀ - y) - (t - y) = -(t - t₀) := by ring
      rw [hsub] at hp
      have hsq : (-(t - t₀)) ^ 2 ≤ 1 := by
        rw [neg_sq, ← sq_abs]
        nlinarith [abs_nonneg (t - t₀)]
      nlinarith [sq_nonneg (t - y)]
    have hpos1 : 0 < 1 + (t - y) ^ 2 := by positivity
    have hpos2 : 0 < 1 + (t₀ - y) ^ 2 := by positivity
    have hg : ‖g (t - y)‖ ≤ C / (1 + (t - y) ^ 2) := by
      rw [le_div_iff₀ hpos1, mul_comm]
      exact hC (t - y)
    have hdiv : C / (1 + (t - y) ^ 2) ≤ (4 * C) * (1 + (t₀ - y) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hpos1 hpos2]
      nlinarith
    calc
      ‖g (t - y) * K y‖ = ‖g (t - y)‖ * ‖K y‖ := norm_mul _ _
      _ ≤ ‖g (t - y)‖ * 1 := mul_le_mul_of_nonneg_left (hKbd y) (norm_nonneg _)
      _ = ‖g (t - y)‖ := mul_one _
      _ ≤ C / (1 + (t - y) ^ 2) := hg
      _ ≤ bound y := hdiv
  have hderiv : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun x => f (x - y) * K y) (g (t - y) * K y) t := by
    refine Filter.Eventually.of_forall fun y t _ => ?_
    have hdf : HasDerivAt (fun z : ℝ => f z) (g (t - y)) (t - y) :=
      ((f.smooth 1).differentiable (by simp) (t - y)).hasDerivAt
    have hsub : HasDerivAt (fun x : ℝ => x - y) 1 t := (hasDerivAt_id t).sub_const y
    have hcomp : HasDerivAt (fun x : ℝ => f (x - y)) (g (t - y)) t := by
      simpa [Function.comp_def] using hdf.scomp t hsub
    exact hcomp.mul_const (K y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound_le hbound_int hderiv).2

private lemma iteratedDeriv_convK {K : ℝ → ℂ} (hKcont : Continuous K)
    (hKbd : ∀ y : ℝ, ‖K y‖ ≤ 1) (n : ℕ) :
    ∀ f : 𝓢(ℝ, ℂ),
      iteratedDeriv n (convK K f) = convK K ((SchwartzMap.derivCLM ℂ ℂ)^[n] f) := by
  induction n with
  | zero =>
    intro f
    ext t
    simp [convK]
  | succ m ih =>
    intro f
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (convK K f) = convK K (SchwartzMap.derivCLM ℂ ℂ f) := by
      ext t
      exact (hasDerivAt_convK hKcont hKbd f t).deriv
    rw [hd]
    exact ih (SchwartzMap.derivCLM ℂ ℂ f)

private lemma contDiff_convK_nat {K : ℝ → ℂ} (hKcont : Continuous K)
    (hKbd : ∀ y : ℝ, ‖K y‖ ≤ 1) (n : ℕ) :
    ∀ f : 𝓢(ℝ, ℂ), ContDiff ℝ (n : ℕ∞) (convK K f) := by
  induction n with
  | zero =>
    intro f
    simp only [Nat.cast_zero, WithTop.coe_zero, contDiff_zero]
    exact Differentiable.continuous (fun t => (hasDerivAt_convK hKcont hKbd f t).differentiableAt)
  | succ m ih =>
    intro f
    simp only [Nat.cast_succ, WithTop.coe_add, WithTop.coe_one, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_convK hKcont hKbd f t).differentiableAt,
      fun htop => by simp at htop, ?_⟩
    have hd : deriv (convK K f) = convK K (SchwartzMap.derivCLM ℂ ℂ f) := by
      ext t
      exact (hasDerivAt_convK hKcont hKbd f t).deriv
    rw [hd]
    exact ih (SchwartzMap.derivCLM ℂ ℂ f)

private lemma contDiff_convK {K : ℝ → ℂ} (hKcont : Continuous K)
    (hKbd : ∀ y : ℝ, ‖K y‖ ≤ 1) (f : 𝓢(ℝ, ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (convK K f) :=
  contDiff_infty.mpr fun n => contDiff_convK_nat hKcont hKbd n f

/-! ### Concrete bump test function in `𝓢(ℝ, ℂ)` -/

private def bump0 : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def bumpSchwartz : 𝓢(ℝ, ℂ) :=
  (bump0.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump0.contDiff)

private lemma bumpSchwartz_apply (x : ℝ) : bumpSchwartz x = (bump0 x : ℂ) := rfl

private lemma bump0_one_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : bump0 x = 1 := by
  apply bump0.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
  exact hx

private lemma bump0_zero_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) : bump0 x = 0 := by
  apply bump0.zero_of_le_dist
  simpa [bump0, dist_zero_right, Real.norm_eq_abs] using hx

/-! ### Part 2c: `cauchyDist ∈ D'_alg \ 𝒪'_C` and `volume ∉ D'_alg` -/

private lemma cauchyFun_continuous : Continuous cauchyFun := by
  unfold cauchyFun
  exact (Complex.continuous_ofReal.comp (continuous_const.add (continuous_pow 2))).inv₀
    fun x => by
      dsimp only [Function.comp_apply, Pi.add_apply]
      have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
      exact_mod_cast h.ne'

private lemma cauchyFun_norm_le_one (y : ℝ) : ‖cauchyFun y‖ ≤ 1 := by
  unfold cauchyFun
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])

private lemma distConv_cauchyDist (f : 𝓢(ℝ, ℂ)) :
    distConv cauchyDist f = convK cauchyFun f := by
  ext t
  rfl

private lemma isAlgDecayDist_cauchyDist : IsAlgDecayDist cauchyDist := by
  intro f
  rw [distConv_cauchyDist]
  refine ⟨contDiff_convK cauchyFun_continuous cauchyFun_norm_le_one f, fun n => ?_⟩
  rw [iteratedDeriv_convK cauchyFun_continuous cauchyFun_norm_le_one n f]
  let g : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℂ ℂ)^[n] f
  let I : ℝ := ∫ z : ℝ, (1 + z ^ 2) * ‖g z‖
  refine ⟨2 * I, 2, by norm_num, fun t => ?_⟩
  have hpos : 0 < 1 + |t| ^ (2 : ℝ) := one_add_rpow_pos 2 t
  rw [le_div_iff₀ hpos]
  have habs2 : |t| ^ (2 : ℝ) = t ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [habs2]
  have hint_g : Integrable (fun y : ℝ => (1 + (t - y) ^ 2) * ‖g (t - y)‖) volume :=
    (schwartz_integrable_one_add_sq_mul g).comp_sub_left t
  have hbound : ∀ y : ℝ, (1 + t ^ 2) * ‖g (t - y) * cauchyFun y‖ ≤
      2 * ((1 + (t - y) ^ 2) * ‖g (t - y)‖) := by
    intro y
    have hpy : 0 < 1 + y ^ 2 := by positivity
    rw [norm_mul]
    have hc : ‖cauchyFun y‖ = (1 + y ^ 2)⁻¹ := by
      unfold cauchyFun
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hc]
    have hp := peetre_sq t y
    have hdiv : (1 + t ^ 2) * (1 + y ^ 2)⁻¹ ≤ 2 * (1 + (t - y) ^ 2) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpy]
      linarith
    calc
      (1 + t ^ 2) * (‖g (t - y)‖ * (1 + y ^ 2)⁻¹)
          = ((1 + t ^ 2) * (1 + y ^ 2)⁻¹) * ‖g (t - y)‖ := by ring
      _ ≤ (2 * (1 + (t - y) ^ 2)) * ‖g (t - y)‖ :=
          mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
      _ = 2 * ((1 + (t - y) ^ 2) * ‖g (t - y)‖) := by ring
  have hnorm_int : Integrable (fun y : ℝ => ‖g (t - y) * cauchyFun y‖) volume := by
    refine ((g.integrable.norm).comp_sub_left t).mono'
      (((g.continuous.comp (continuous_const.sub continuous_id)).mul
        cauchyFun_continuous).norm).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    calc
      ‖g (t - y)‖ * ‖cauchyFun y‖ ≤ ‖g (t - y)‖ * 1 :=
        mul_le_mul_of_nonneg_left (cauchyFun_norm_le_one y) (norm_nonneg _)
      _ = ‖g (t - y)‖ := mul_one _
  calc
    ‖convK cauchyFun g t‖ * (1 + t ^ 2)
        = (1 + t ^ 2) * ‖∫ y : ℝ, g (t - y) * cauchyFun y‖ := by rw [mul_comm]; rfl
    _ ≤ (1 + t ^ 2) * ∫ y : ℝ, ‖g (t - y) * cauchyFun y‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫ y : ℝ, (1 + t ^ 2) * ‖g (t - y) * cauchyFun y‖ := by
        rw [← integral_const_mul]
    _ ≤ ∫ y : ℝ, 2 * ((1 + (t - y) ^ 2) * ‖g (t - y)‖) :=
        integral_mono (hnorm_int.const_mul _) (hint_g.const_mul 2) hbound
    _ = 2 * ∫ y : ℝ, (1 + (t - y) ^ 2) * ‖g (t - y)‖ := integral_const_mul _ _
    _ = 2 * I := by
        congr 1
        exact MeasureTheory.integral_sub_left_eq_self (fun z => (1 + z ^ 2) * ‖g z‖) volume t

private lemma not_isRapidDecayDist_cauchyDist : ¬ IsRapidDecayDist cauchyDist := by
  intro hrapid
  obtain ⟨C, hC⟩ := (hrapid bumpSchwartz).2 3 0
  let t : ℝ := max (max C 0 + 5) 2
  have ht2 : 2 ≤ t := le_max_right _ _
  have htC : C + 5 ≤ t := by
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : max C 0 + 5 ≤ t := le_max_left _ _
    linarith
  have ht0 : 0 < t := by linarith
  have hre : (distConv cauchyDist bumpSchwartz t).re =
      ∫ y : ℝ, bump0 (t - y) * (1 + y ^ 2)⁻¹ := by
    rw [distConv_cauchyDist]
    have hint : Integrable (fun y : ℝ => bumpSchwartz (t - y) * cauchyFun y) volume := by
      refine ((bumpSchwartz.integrable.norm).comp_sub_left t).mono'
        (((bumpSchwartz.continuous.comp (continuous_const.sub continuous_id)).mul
          cauchyFun_continuous)).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      calc
        ‖bumpSchwartz (t - y)‖ * ‖cauchyFun y‖ ≤ ‖bumpSchwartz (t - y)‖ * 1 :=
          mul_le_mul_of_nonneg_left (cauchyFun_norm_le_one y) (norm_nonneg _)
        _ = ‖bumpSchwartz (t - y)‖ := mul_one _
    rw [convK, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change (bumpSchwartz (t - y) * cauchyFun y).re = bump0 (t - y) * (1 + y ^ 2)⁻¹
    have hc : cauchyFun y = (((1 + y ^ 2)⁻¹ : ℝ) : ℂ) := by
      simp [cauchyFun]
    rw [bumpSchwartz_apply, hc, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_real : Integrable (fun y : ℝ => bump0 (t - y) * (1 + y ^ 2)⁻¹) volume := by
    refine integrable_inv_one_add_sq.mono'
      (((bump0.continuous.comp (continuous_const.sub continuous_id)).mul
        ((continuous_const.add (continuous_pow 2) : Continuous fun y : ℝ => 1 + y ^ 2).inv₀
          fun y => (show (0 : ℝ) < 1 + y ^ 2 by positivity).ne'))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg bump0.nonneg (by positivity))]
    exact mul_le_of_le_one_left (by positivity) bump0.le_one
  have hlower : 2 * (1 + (t + 1) ^ 2)⁻¹ ≤ ∫ y : ℝ, bump0 (t - y) * (1 + y ^ 2)⁻¹ := by
    have hset : ∫ y in Set.Icc (t - 1) (t + 1), bump0 (t - y) * (1 + y ^ 2)⁻¹ ≤
        ∫ y : ℝ, bump0 (t - y) * (1 + y ^ 2)⁻¹ :=
      setIntegral_le_integral hint_real
        (Filter.Eventually.of_forall fun y => mul_nonneg bump0.nonneg (by positivity))
    have hconst : ∫ _ in Set.Icc (t - 1) (t + 1), (1 + (t + 1) ^ 2)⁻¹ ≤
        ∫ y in Set.Icc (t - 1) (t + 1), bump0 (t - y) * (1 + y ^ 2)⁻¹ := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint_real.integrableOn
        measurableSet_Icc (fun y hy => ?_)
      have hty : t - y ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor <;> linarith [hy.1, hy.2]
      rw [bump0_one_on_Icc hty, one_mul]
      have hy0 : 0 ≤ y := by linarith [hy.1]
      have hsq : y ^ 2 ≤ (t + 1) ^ 2 := by nlinarith [hy.2]
      exact inv_anti₀ (by positivity) (by linarith)
    have hval : ∫ _ in Set.Icc (t - 1) (t + 1), (1 + (t + 1) ^ 2)⁻¹ =
        2 * (1 + (t + 1) ^ 2)⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    linarith
  have hnorm_ge : 2 * (1 + (t + 1) ^ 2)⁻¹ ≤ ‖distConv cauchyDist bumpSchwartz t‖ := by
    calc
      2 * (1 + (t + 1) ^ 2)⁻¹ ≤ (distConv cauchyDist bumpSchwartz t).re := by
        rw [hre]; exact hlower
      _ ≤ |(distConv cauchyDist bumpSchwartz t).re| := le_abs_self _
      _ ≤ ‖distConv cauchyDist bumpSchwartz t‖ := Complex.abs_re_le_norm _
  have hup := hC t
  simp only [iteratedDeriv_zero] at hup
  have ht_abs : |t| = t := abs_of_pos ht0
  rw [ht_abs] at hup
  have hmul : t ^ 3 * (2 * (1 + (t + 1) ^ 2)⁻¹) ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left hnorm_ge (by positivity)) hup
  have hpos : 0 < 1 + (t + 1) ^ 2 := by positivity
  have hmul' : 2 * t ^ 3 ≤ C * (1 + (t + 1) ^ 2) := by
    have : t ^ 3 * (2 / (1 + (t + 1) ^ 2)) ≤ C := by simpa [div_eq_mul_inv] using hmul
    rw [← mul_div_assoc, div_le_iff₀ hpos] at this
    linarith
  nlinarith

private lemma not_isAlgDecayDist_volume :
    ¬ IsAlgDecayDist (MeasureTheory.volume.toTemperedDistribution (E := ℝ)) := by
  intro halg
  obtain ⟨C, α, hα, hC⟩ := (halg bumpSchwartz).2 0
  have hconv : ∀ t : ℝ, distConv (MeasureTheory.volume.toTemperedDistribution (E := ℝ))
      bumpSchwartz t = ∫ y : ℝ, bumpSchwartz y := by
    intro t
    change ∫ y : ℝ, bumpSchwartz (t - y) = ∫ y : ℝ, bumpSchwartz y
    exact MeasureTheory.integral_sub_left_eq_self (fun y => bumpSchwartz y) volume t
  have hre : (∫ y : ℝ, bumpSchwartz y).re = ∫ y : ℝ, bump0 y := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      bumpSchwartz.integrable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [Complex.reCLM_apply, bumpSchwartz_apply]
  have hge2 : (2 : ℝ) ≤ ∫ y : ℝ, bump0 y := by
    have hint : Integrable (fun y : ℝ => bump0 y) volume :=
      bump0.continuous.integrable_of_hasCompactSupport bump0.hasCompactSupport
    have hset : ∫ y in Set.Icc (-1 : ℝ) 1, bump0 y ≤ ∫ y : ℝ, bump0 y :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall fun y => bump0.nonneg)
    have hconst : ∫ _ in Set.Icc (-1 : ℝ) 1, (1 : ℝ) ≤ ∫ y in Set.Icc (-1 : ℝ) 1, bump0 y := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
        measurableSet_Icc (fun y hy => ?_)
      rw [bump0_one_on_Icc hy]
    have hval : ∫ _ in Set.Icc (-1 : ℝ) 1, (1 : ℝ) = 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    linarith
  have hnorm_ge : ∀ t : ℝ,
      2 ≤ ‖distConv (MeasureTheory.volume.toTemperedDistribution (E := ℝ)) bumpSchwartz t‖ := by
    intro t
    rw [hconv t]
    calc
      (2 : ℝ) ≤ (∫ y : ℝ, bumpSchwartz y).re := by rw [hre]; exact hge2
      _ ≤ |(∫ y : ℝ, bumpSchwartz y).re| := le_abs_self _
      _ ≤ ‖∫ y : ℝ, bumpSchwartz y‖ := Complex.abs_re_le_norm _
  let M : ℝ := max C 0 + 1
  have hM : 0 < M := by positivity
  let t : ℝ := M ^ (1 / α)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hM (1 / α)
  have htpow : |t| ^ α = M := by
    rw [abs_of_pos ht0]
    dsimp [t]
    rw [← Real.rpow_mul hM.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hbound := hC t
  simp only [iteratedDeriv_zero] at hbound
  have h2le : 2 ≤ C / (1 + |t| ^ α) := le_trans (hnorm_ge t) hbound
  have hpos : 0 < 1 + |t| ^ α := one_add_rpow_pos α t
  rw [le_div_iff₀ hpos, htpow] at h2le
  have hCM : C ≤ max C 0 := le_max_left _ _
  dsimp [M] at h2le
  linarith

/-! ### Part 3: `invSqrtDist ∈ D'_alg`, while `t · invSqrtDist ∉ D'_alg` -/

private lemma invSqrtFun_continuous : Continuous invSqrtFun := by
  unfold invSqrtFun
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))).inv₀
    fun x => by
      dsimp only [Function.comp_apply, Pi.add_apply]
      have h : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
      exact_mod_cast h.ne'

private lemma invSqrtFun_norm_le_one (y : ℝ) : ‖invSqrtFun y‖ ≤ 1 := by
  unfold invSqrtFun
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : 1 ≤ Real.sqrt (1 + y ^ 2) :=
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg y])
  exact inv_le_one_of_one_le₀ h1

private lemma distConv_invSqrtDist (f : 𝓢(ℝ, ℂ)) :
    distConv invSqrtDist f = convK invSqrtFun f := by
  ext t
  rfl

private lemma isAlgDecayDist_invSqrtDist : IsAlgDecayDist invSqrtDist := by
  intro f
  rw [distConv_invSqrtDist]
  refine ⟨contDiff_convK invSqrtFun_continuous invSqrtFun_norm_le_one f, fun n => ?_⟩
  rw [iteratedDeriv_convK invSqrtFun_continuous invSqrtFun_norm_le_one n f]
  let g : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℂ ℂ)^[n] f
  let I : ℝ := ∫ z : ℝ, (1 + z ^ 2) * ‖g z‖
  refine ⟨2 * Real.sqrt 2 * I, 1, zero_lt_one, fun t => ?_⟩
  have hpos : 0 < 1 + |t| ^ (1 : ℝ) := one_add_rpow_pos 1 t
  rw [le_div_iff₀ hpos, Real.rpow_one]
  have hint_g : Integrable (fun y : ℝ => (1 + (t - y) ^ 2) * ‖g (t - y)‖) volume :=
    (schwartz_integrable_one_add_sq_mul g).comp_sub_left t
  have h1t : 1 + |t| ≤ 2 * Real.sqrt (1 + t ^ 2) := by
    have hsq : (1 + |t|) ^ 2 ≤ (2 * Real.sqrt (1 + t ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    have hsum : 0 < (1 + |t|) + 2 * Real.sqrt (1 + t ^ 2) := by positivity
    have hprod : ((1 + |t|) - 2 * Real.sqrt (1 + t ^ 2)) *
        ((1 + |t|) + 2 * Real.sqrt (1 + t ^ 2)) ≤ 0 := by linarith
    nlinarith
  have hbound : ∀ y : ℝ, Real.sqrt (1 + t ^ 2) * ‖g (t - y) * invSqrtFun y‖ ≤
      Real.sqrt 2 * ((1 + (t - y) ^ 2) * ‖g (t - y)‖) := by
    intro y
    rw [norm_mul]
    have hi : ‖invSqrtFun y‖ = (Real.sqrt (1 + y ^ 2))⁻¹ := by
      unfold invSqrtFun
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hi]
    have hp : Real.sqrt (1 + t ^ 2) ≤
        Real.sqrt 2 * Real.sqrt (1 + (t - y) ^ 2) * Real.sqrt (1 + y ^ 2) := by
      have h1 := Real.sqrt_le_sqrt (peetre_sq t y)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
      exact h1
    have hsy : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hdiv : Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + y ^ 2))⁻¹ ≤
        Real.sqrt 2 * (1 + (t - y) ^ 2) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hsy]
      have hle : Real.sqrt (1 + (t - y) ^ 2) ≤ 1 + (t - y) ^ 2 := by
        have hge1 : 1 ≤ 1 + (t - y) ^ 2 := by nlinarith [sq_nonneg (t - y)]
        have hsq : (Real.sqrt (1 + (t - y) ^ 2)) ^ 2 ≤ (1 + (t - y) ^ 2) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [Real.sqrt_nonneg (1 + (t - y) ^ 2)]
      calc
        Real.sqrt (1 + t ^ 2)
            ≤ Real.sqrt 2 * Real.sqrt (1 + (t - y) ^ 2) * Real.sqrt (1 + y ^ 2) := hp
        _ ≤ Real.sqrt 2 * (1 + (t - y) ^ 2) * Real.sqrt (1 + y ^ 2) := by gcongr
    calc
      Real.sqrt (1 + t ^ 2) * (‖g (t - y)‖ * (Real.sqrt (1 + y ^ 2))⁻¹)
          = (Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + y ^ 2))⁻¹) * ‖g (t - y)‖ := by ring
      _ ≤ (Real.sqrt 2 * (1 + (t - y) ^ 2)) * ‖g (t - y)‖ :=
          mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
      _ = Real.sqrt 2 * ((1 + (t - y) ^ 2) * ‖g (t - y)‖) := by ring
  have hnorm_int : Integrable (fun y : ℝ => ‖g (t - y) * invSqrtFun y‖) volume := by
    refine ((g.integrable.norm).comp_sub_left t).mono'
      (((g.continuous.comp (continuous_const.sub continuous_id)).mul
        invSqrtFun_continuous).norm).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    calc
      ‖g (t - y)‖ * ‖invSqrtFun y‖ ≤ ‖g (t - y)‖ * 1 :=
        mul_le_mul_of_nonneg_left (invSqrtFun_norm_le_one y) (norm_nonneg _)
      _ = ‖g (t - y)‖ := mul_one _
  have hsqrt_est : Real.sqrt (1 + t ^ 2) * ‖convK invSqrtFun g t‖ ≤ Real.sqrt 2 * I := by
    calc
      Real.sqrt (1 + t ^ 2) * ‖convK invSqrtFun g t‖
          ≤ Real.sqrt (1 + t ^ 2) * ∫ y : ℝ, ‖g (t - y) * invSqrtFun y‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.sqrt_nonneg _)
      _ = ∫ y : ℝ, Real.sqrt (1 + t ^ 2) * ‖g (t - y) * invSqrtFun y‖ := by
          rw [← integral_const_mul]
      _ ≤ ∫ y : ℝ, Real.sqrt 2 * ((1 + (t - y) ^ 2) * ‖g (t - y)‖) :=
          integral_mono (hnorm_int.const_mul _) (hint_g.const_mul _) hbound
      _ = Real.sqrt 2 * ∫ y : ℝ, (1 + (t - y) ^ 2) * ‖g (t - y)‖ := integral_const_mul _ _
      _ = Real.sqrt 2 * I := by
          congr 1
          exact MeasureTheory.integral_sub_left_eq_self (fun z => (1 + z ^ 2) * ‖g z‖) volume t
  calc
    ‖convK invSqrtFun g t‖ * (1 + |t|)
        ≤ ‖convK invSqrtFun g t‖ * (2 * Real.sqrt (1 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left h1t (norm_nonneg _)
    _ = 2 * (Real.sqrt (1 + t ^ 2) * ‖convK invSqrtFun g t‖) := by ring
    _ ≤ 2 * (Real.sqrt 2 * I) := mul_le_mul_of_nonneg_left hsqrt_est (by norm_num)
    _ = 2 * Real.sqrt 2 * I := by ring

private lemma not_isAlgDecayDist_mul_t_invSqrtDist :
    ¬ IsAlgDecayDist
      (TemperedDistribution.smulLeftCLM ℂ (fun t : ℝ => (t : ℂ)) invSqrtDist) := by
  intro halg
  obtain ⟨C, α, hα, hC⟩ := (halg bumpSchwartz).2 0
  have htemp : Function.HasTemperateGrowth (fun t : ℝ => (t : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth
  have hlower : ∀ t : ℝ, 3 ≤ t →
      (1 : ℝ) ≤ ‖distConv
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) invSqrtDist)
        bumpSchwartz t‖ := by
    intro t ht3
    have hval : distConv
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) invSqrtDist)
        bumpSchwartz t =
        ∫ y : ℝ, (y : ℂ) * bumpSchwartz (t - y) * invSqrtFun y := by
      simp only [distConv, TemperedDistribution.smulLeftCLM_apply_apply, invSqrtDist,
        Function.HasTemperateGrowth.toTemperedDistribution_apply,
        SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul]
      rfl
    have hint_c : Integrable (fun y : ℝ => (y : ℂ) * bumpSchwartz (t - y) * invSqrtFun y) volume := by
      have hbd : ∀ y : ℝ, ‖(y : ℂ) * invSqrtFun y‖ ≤ 1 := by
        intro y
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        unfold invSqrtFun
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
          div_le_one (Real.sqrt_pos.mpr (by positivity))]
        have hsq : |y| ^ 2 ≤ (Real.sqrt (1 + y ^ 2)) ^ 2 := by
          rw [sq_abs, Real.sq_sqrt (by positivity)]
          linarith
        nlinarith [abs_nonneg y, Real.sqrt_nonneg (1 + y ^ 2)]
      refine ((bumpSchwartz.integrable.norm).comp_sub_left t).mono'
        (((Complex.continuous_ofReal.mul
          (bumpSchwartz.continuous.comp (continuous_const.sub continuous_id))).mul
          invSqrtFun_continuous)).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      have heq : (y : ℂ) * bumpSchwartz (t - y) * invSqrtFun y =
          ((y : ℂ) * invSqrtFun y) * bumpSchwartz (t - y) := by ring
      rw [heq, norm_mul]
      calc
        ‖(y : ℂ) * invSqrtFun y‖ * ‖bumpSchwartz (t - y)‖
            ≤ 1 * ‖bumpSchwartz (t - y)‖ :=
            mul_le_mul_of_nonneg_right (hbd y) (norm_nonneg _)
        _ = ‖bumpSchwartz (t - y)‖ := one_mul _
    have hre : (distConv
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) invSqrtDist)
        bumpSchwartz t).re =
        ∫ y : ℝ, y * bump0 (t - y) * (Real.sqrt (1 + y ^ 2))⁻¹ := by
      rw [hval, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change ((y : ℂ) * bumpSchwartz (t - y) * invSqrtFun y).re =
        y * bump0 (t - y) * (Real.sqrt (1 + y ^ 2))⁻¹
      have hi : invSqrtFun y = (((Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ) := by
        simp [invSqrtFun]
      rw [bumpSchwartz_apply, hi, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hnonneg : ∀ y : ℝ, 0 ≤ y * bump0 (t - y) * (Real.sqrt (1 + y ^ 2))⁻¹ := by
      intro y
      by_cases hy : 2 ≤ |t - y|
      · rw [bump0_zero_of_two_le_abs hy, mul_zero, zero_mul]
      · push Not at hy
        have hy_pos : 0 ≤ y := by
          have := (abs_lt.mp hy).2
          linarith
        exact mul_nonneg (mul_nonneg hy_pos bump0.nonneg) (by positivity)
    have hint_r : Integrable (fun y : ℝ => y * bump0 (t - y) * (Real.sqrt (1 + y ^ 2))⁻¹) volume := by
      have h := Complex.reCLM.integrable_comp hint_c
      refine h.congr (Filter.Eventually.of_forall fun y => ?_)
      change ((y : ℂ) * bumpSchwartz (t - y) * invSqrtFun y).re =
        y * bump0 (t - y) * (Real.sqrt (1 + y ^ 2))⁻¹
      have hi : invSqrtFun y = (((Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ) := by
        simp [invSqrtFun]
      rw [bumpSchwartz_apply, hi, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hset : ∫ y in Set.Icc (t - 1) (t + 1), y * bump0 (t - y) * (Real.sqrt (1 + y ^ 2))⁻¹ ≤
        ∫ y : ℝ, y * bump0 (t - y) * (Real.sqrt (1 + y ^ 2))⁻¹ :=
      setIntegral_le_integral hint_r (Filter.Eventually.of_forall hnonneg)
    have hconst : ∫ _ in Set.Icc (t - 1) (t + 1), ((1 / 2 : ℝ)) ≤
        ∫ y in Set.Icc (t - 1) (t + 1), y * bump0 (t - y) * (Real.sqrt (1 + y ^ 2))⁻¹ := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint_r.integrableOn
        measurableSet_Icc (fun y hy => ?_)
      have hty : t - y ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor <;> linarith [hy.1, hy.2]
      rw [bump0_one_on_Icc hty, mul_one, ← div_eq_mul_inv]
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hy2 : 2 ≤ y := by linarith [hy.1]
      have hsq : ((1 / 2 : ℝ) * Real.sqrt (1 + y ^ 2)) ^ 2 ≤ y ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [Real.sqrt_nonneg (1 + y ^ 2)]
    have hval1 : ∫ _ in Set.Icc (t - 1) (t + 1), ((1 / 2 : ℝ)) = 1 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    calc
      (1 : ℝ) ≤ (distConv
          (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) invSqrtDist)
          bumpSchwartz t).re := by rw [hre]; linarith
      _ ≤ |(distConv
          (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) invSqrtDist)
          bumpSchwartz t).re| := le_abs_self _
      _ ≤ ‖distConv
          (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) invSqrtDist)
          bumpSchwartz t‖ := Complex.abs_re_le_norm _
  let M : ℝ := max (max C 0 + 1) (3 ^ α)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let t : ℝ := M ^ (1 / α)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hM (1 / α)
  have ht3 : 3 ≤ t := by
    have h3 : 3 ^ α ≤ M := le_max_right _ _
    have h3' := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 1 / α)
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hα.ne', Real.rpow_one] at h3'
    exact h3'
  have htpow : |t| ^ α = M := by
    rw [abs_of_pos ht0]
    dsimp [t]
    rw [← Real.rpow_mul hM.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hbound := hC t
  simp only [iteratedDeriv_zero] at hbound
  have h1le : 1 ≤ C / (1 + |t| ^ α) := le_trans (hlower t ht3) hbound
  have hpos : 0 < 1 + |t| ^ α := one_add_rpow_pos α t
  rw [le_div_iff₀ hpos, htpow] at h1le
  have hCM : C + 1 ≤ M := le_trans (by linarith [le_max_left C 0]) (le_max_left _ _)
  linarith

/-! ### Part 4: Fourier transform regularity gain from algebraic decay -/

private lemma integrable_pow_mul_norm_of_alg_decay {k n : ℕ} {α C : ℝ} {g : ℝ → ℂ}
    (hn : n ≤ k) (hα : (k : ℝ) + 1 < α) (hg : Continuous g)
    (hbd : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t| ^ α)) :
    Integrable (fun t : ℝ => ‖t‖ ^ n * ‖g t‖) volume := by
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hcont : Continuous (fun t : ℝ => ‖t‖ ^ n * ‖g t‖) :=
    (continuous_norm.pow n).mul hg.norm
  have hIcc : IntegrableOn (fun t : ℝ => ‖t‖ ^ n * ‖g t‖) (Set.Icc (-1 : ℝ) 1) volume :=
    hcont.integrableOn_Icc
  have hexp : (n : ℝ) - α < -1 := by
    have hnk : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hIoi : IntegrableOn (fun t : ℝ => ‖t‖ ^ n * ‖g t‖) (Set.Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => M * t ^ ((n : ℝ) - α)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul M
    refine hdom.mono' hcont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_pos ht0]
    have hpos : 0 < 1 + t ^ α := by
      have : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
      linarith
    have hgt : ‖g t‖ ≤ M / t ^ α := by
      calc
        ‖g t‖ ≤ C / (1 + |t| ^ α) := hbd t
        _ = C / (1 + t ^ α) := by rw [abs_of_pos ht0]
        _ ≤ M / (1 + t ^ α) := div_le_div_of_nonneg_right (le_max_left _ _) hpos.le
        _ ≤ M / t ^ α := by
          gcongr
          linarith
    calc
      t ^ n * ‖g t‖ ≤ t ^ n * (M / t ^ α) := mul_le_mul_of_nonneg_left hgt (by positivity)
      _ = M * (t ^ (n : ℝ) / t ^ α) := by rw [Real.rpow_natCast]; ring
      _ = M * t ^ ((n : ℝ) - α) := by rw [← Real.rpow_sub ht0]
  have hIio : IntegrableOn (fun t : ℝ => ‖t‖ ^ n * ‖g t‖) (Set.Iio (-1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => M * (-t) ^ ((n : ℝ) - α)) (Set.Iio (-1 : ℝ)) volume := by
      have h1 : IntegrableOn (fun u : ℝ => M * u ^ ((n : ℝ) - α)) (Set.Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul M
      have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
        ext x
        simp [lt_neg]
      have h2 := h1.comp_neg
      simpa [hpre] using h2
    refine hdom.mono' hcont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Iio).mono fun t ht => ?_)
    have ht1 : t < -1 := ht
    have hnt0 : 0 < -t := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_neg (by linarith)]
    have hpos : 0 < 1 + (-t) ^ α := by
      have : 0 < (-t) ^ α := Real.rpow_pos_of_pos hnt0 α
      linarith
    have hgt : ‖g t‖ ≤ M / (-t) ^ α := by
      calc
        ‖g t‖ ≤ C / (1 + |t| ^ α) := hbd t
        _ = C / (1 + (-t) ^ α) := by rw [abs_of_neg (by linarith)]
        _ ≤ M / (1 + (-t) ^ α) := div_le_div_of_nonneg_right (le_max_left _ _) hpos.le
        _ ≤ M / (-t) ^ α := by
          gcongr
          linarith
    calc
      (-t) ^ n * ‖g t‖ ≤ (-t) ^ n * (M / (-t) ^ α) :=
        mul_le_mul_of_nonneg_left hgt (by positivity)
      _ = M * ((-t) ^ (n : ℝ) / (-t) ^ α) := by rw [Real.rpow_natCast]; ring
      _ = M * (-t) ^ ((n : ℝ) - α) := by rw [← Real.rpow_sub hnt0]
  have hunion : IntegrableOn (fun t : ℝ => ‖t‖ ^ n * ‖g t‖)
      (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) volume :=
    (hIio.union hIcc).union hIoi
  have huniv : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases h1 : x < -1
    · left; left; exact h1
    · by_cases h2 : x ≤ 1
      · left; right; exact ⟨not_lt.mp h1, h2⟩
      · right; exact not_le.mp h2
  rw [huniv] at hunion
  exact integrableOn_univ.mp hunion

private lemma fourier_regularity_of_alg_decay (k : ℕ) (α C : ℝ) (g : ℝ → ℂ)
    (hα : (k : ℝ) + 1 < α) (hg : Continuous g)
    (hbd : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t| ^ α)) :
    ContDiff ℝ (k : ℕ∞) (𝓕 g) ∧
      (∃ M : ℝ, ∀ ξ : ℝ, ‖𝓕 g ξ‖ ≤ M) ∧
      Filter.Tendsto (𝓕 g) (Filter.cocompact ℝ) (nhds 0) := by
  have hint_all : ∀ n : ℕ, (n : ℕ∞) ≤ (k : ℕ∞) →
      Integrable (fun t : ℝ => ‖t‖ ^ n * ‖g t‖) volume := by
    intro n hn
    exact integrable_pow_mul_norm_of_alg_decay (Nat.cast_le.mp hn) hα hg hbd
  refine ⟨Real.contDiff_fourier hint_all, ?_, Real.zero_at_infty_fourier g⟩
  refine ⟨∫ t : ℝ, ‖g t‖, fun ξ => ?_⟩
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    ‖∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • g t‖
        ≤ ∫ t : ℝ, ‖Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • g t‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ‖g t‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### Part 5: Exact Fourier transform of `cauchyFun` and `cauchyDist`, and sharp regularity -/

private noncomputable def laplaceFun (ξ : ℝ) : ℂ :=
  ↑(Real.pi * Real.exp (-2 * Real.pi * |ξ|))

private lemma laplaceFun_continuous : Continuous laplaceFun := by
  unfold laplaceFun
  fun_prop

private lemma laplaceFun_integrable : Integrable laplaceFun volume := by
  have hIoi : IntegrableOn laplaceFun (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ => Real.exp ((-2 * Real.pi) * ξ)) (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0
    have h2 : IntegrableOn (fun ξ : ℝ => ((Real.pi * Real.exp ((-2 * Real.pi) * ξ) : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) volume :=
      Complex.ofRealCLM.integrable_comp (h1.const_mul Real.pi)
    refine h2.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    simp only [laplaceFun, abs_of_pos (Set.mem_Ioi.mp hξ)]
  have hIic : IntegrableOn laplaceFun (Set.Iic (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ => Real.exp ((2 * Real.pi) * ξ)) (Set.Iic (0 : ℝ)) volume :=
      integrableOn_exp_mul_Iic (by linarith [Real.pi_pos]) 0
    have h2 : IntegrableOn (fun ξ : ℝ => ((Real.pi * Real.exp ((2 * Real.pi) * ξ) : ℝ) : ℂ))
        (Set.Iic (0 : ℝ)) volume :=
      Complex.ofRealCLM.integrable_comp (h1.const_mul Real.pi)
    refine h2.congr_fun (fun ξ hξ => ?_) measurableSet_Iic
    have habs : |ξ| = -ξ := abs_of_nonpos (Set.mem_Iic.mp hξ)
    simp only [laplaceFun, habs]
    ring_nf
  have hunion : IntegrableOn laplaceFun (Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) volume :=
    hIic.union hIoi
  rw [Set.Iic_union_Ioi] at hunion
  exact integrableOn_univ.mp hunion

private lemma fourierInv_laplaceFun (t : ℝ) : 𝓕⁻ laplaceFun t = cauchyFun t := by
  rw [Real.fourierInv_eq']
  simp only [RCLike.inner_apply, conj_trivial, mul_comm t]
  have hint : Integrable (fun ξ : ℝ =>
      Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) • laplaceFun ξ) volume := by
    refine laplaceFun_integrable.norm.mono'
      (((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.mul continuous_const))).mul
          continuous_const)).smul laplaceFun_continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit : ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) • laplaceFun ξ =
      (∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) • laplaceFun ξ) +
      (∫ ξ in Set.Iic (0 : ℝ),
        Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) • laplaceFun ξ) := by
    have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
    simpa [Set.compl_Ioi] using h.symm
  rw [hsplit]
  let a₁ : ℂ := (-2 * (Real.pi : ℂ)) + 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I
  let a₂ : ℂ := (2 * (Real.pi : ℂ)) + 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I
  have ha₁_re : a₁.re < 0 := by
    dsimp [a₁]
    simp [Real.pi_pos]
  have ha₂_re : 0 < a₂.re := by
    dsimp [a₂]
    simp [Real.pi_pos]
  have hIoi : ∫ ξ in Set.Ioi (0 : ℝ),
      Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) • laplaceFun ξ =
      -(Real.pi : ℂ) / a₁ := by
    have hcongr : ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) • laplaceFun ξ =
        ∫ ξ in Set.Ioi (0 : ℝ), (Real.pi : ℂ) * Complex.exp (a₁ * (ξ : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
      have hξ0 : 0 < ξ := Set.mem_Ioi.mp hξ
      simp only [laplaceFun, abs_of_pos hξ0, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      dsimp [a₁]
      push_cast
      ring
    rw [hcongr, integral_const_mul, integral_exp_mul_complex_Ioi ha₁_re 0]
    simp [div_eq_mul_inv]
  have hIic : ∫ ξ in Set.Iic (0 : ℝ),
      Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) • laplaceFun ξ =
      (Real.pi : ℂ) / a₂ := by
    have hcongr : ∫ ξ in Set.Iic (0 : ℝ),
        Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) • laplaceFun ξ =
        ∫ ξ in Set.Iic (0 : ℝ), (Real.pi : ℂ) * Complex.exp (a₂ * (ξ : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Iic fun ξ hξ => ?_
      have hξ0 : ξ ≤ 0 := Set.mem_Iic.mp hξ
      simp only [laplaceFun, abs_of_nonpos hξ0, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      dsimp [a₂]
      push_cast
      ring
    rw [hcongr, integral_const_mul, integral_exp_mul_complex_Iic ha₂_re 0]
    simp [div_eq_mul_inv]
  rw [hIoi, hIic]
  have ha₁_ne : a₁ ≠ 0 := fun h => by
    have := congr_arg Complex.re h
    simp [ha₁_re.ne] at this
  have ha₂_ne : a₂ ≠ 0 := fun h => by
    have := congr_arg Complex.re h
    simp [ha₂_re.ne'] at this
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden_ne : (1 + (t : ℂ) ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  unfold cauchyFun
  push_cast
  rw [div_add_div _ _ ha₁_ne ha₂_ne, div_eq_iff (mul_ne_zero ha₁_ne ha₂_ne)]
  apply mul_left_cancel₀ hden_ne
  have hcalc : (1 + (t : ℂ) ^ 2) * (1 + (t : ℂ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hden_ne
  rw [← mul_assoc, hcalc, one_mul]
  dsimp [a₁, a₂]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

private lemma cauchyFun_integrable : Integrable cauchyFun volume :=
  (Complex.ofRealCLM.integrable_comp integrable_inv_one_add_sq).congr
    (Filter.Eventually.of_forall fun t => by simp [cauchyFun])

private lemma fourier_cauchyFun : ∀ ξ : ℝ, 𝓕 cauchyFun ξ = laplaceFun ξ := by
  have hinv : 𝓕⁻ laplaceFun = cauchyFun := funext fourierInv_laplaceFun
  have hfour : 𝓕 laplaceFun = cauchyFun := by
    ext t
    have h1 : 𝓕 laplaceFun t = 𝓕⁻ laplaceFun (-t) := by
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [h1, fourierInv_laplaceFun]
    simp [cauchyFun]
  have hint_f : Integrable (𝓕 laplaceFun) volume := by
    rw [hfour]
    exact cauchyFun_integrable
  have hEq : 𝓕 (𝓕⁻ laplaceFun) = laplaceFun :=
    laplaceFun_continuous.fourier_fourierInv_eq laplaceFun_integrable hint_f
  rw [hinv] at hEq
  intro ξ
  exact congr_fun hEq ξ

private lemma fourier_cauchyDist_apply (f : 𝓢(ℝ, ℂ)) :
    (𝓕 cauchyDist) f = ∫ ξ : ℝ, f ξ * laplaceFun ξ := by
  change cauchyDist (𝓕 f) = ∫ ξ : ℝ, f ξ * laplaceFun ξ
  simp only [cauchyDist, Function.HasTemperateGrowth.toTemperedDistribution_apply, smul_eq_mul]
  have hfub : ∫ x : ℝ, (𝓕 (f : ℝ → ℂ) x) * cauchyFun x =
      ∫ ξ : ℝ, (f ξ) * (𝓕 cauchyFun ξ) := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (μ := volume) (ν := volume)
      (L := innerₗ ℝ)
      Real.continuous_fourierChar (innerSL ℝ (E := ℝ)).continuous₂
      f.integrable cauchyFun_integrable
    have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
      ext
      simp
    rw [hflip] at h
    change ∫ ξ : ℝ, (𝓕 (f : ℝ → ℂ) ξ) • cauchyFun ξ = ∫ x : ℝ, (f x) • (𝓕 cauchyFun x) at h
    simpa only [smul_eq_mul] using h
  have hstep : ∫ x : ℝ, (𝓕 f) x * cauchyFun x = ∫ ξ : ℝ, f ξ * (𝓕 cauchyFun ξ) := by
    simpa [SchwartzMap.fourier_coe] using hfub
  rw [hstep]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [fourier_cauchyFun ξ]

private lemma not_differentiableAt_fourier_cauchyFun_zero :
    ¬ DifferentiableAt ℝ (𝓕 cauchyFun) 0 := by
  intro hdiff
  have hEq : 𝓕 cauchyFun = laplaceFun := funext fourier_cauchyFun
  rw [hEq] at hdiff
  have hreal : DifferentiableAt ℝ (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * |ξ|)) 0 := by
    have hcomp := (Complex.reCLM.differentiableAt).comp 0 hdiff
    have hfun : (⇑Complex.reCLM ∘ laplaceFun) =
        (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * |ξ|)) := by
      ext ξ
      change (laplaceFun ξ).re = Real.pi * Real.exp (-2 * Real.pi * |ξ|)
      exact Complex.ofReal_re _
    rwa [hfun] at hcomp
  let d : ℝ := deriv (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * |ξ|)) 0
  have hd0 : HasDerivAt (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * |ξ|)) d 0 :=
    hreal.hasDerivAt
  have hpos_eq : Set.EqOn (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * |ξ|))
      (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * ξ)) (Set.Ioi (0 : ℝ)) := by
    intro ξ hξ
    simp [abs_of_pos (Set.mem_Ioi.mp hξ)]
  have hneg_eq : Set.EqOn (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * |ξ|))
      (fun ξ : ℝ => Real.pi * Real.exp (2 * Real.pi * ξ)) (Set.Iio (0 : ℝ)) := by
    intro ξ hξ
    simp only [abs_of_neg (Set.mem_Iio.mp hξ)]
    ring_nf
  have hright_lin : HasDerivAt (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * ξ))
      (Real.pi * (Real.exp (-2 * Real.pi * 0) * (-2 * Real.pi))) 0 := by
    have h1 : HasDerivAt (fun ξ : ℝ => -2 * Real.pi * ξ) (-2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 * Real.pi)
    simpa [mul_assoc] using (h1.exp).const_mul Real.pi
  have hleft_lin : HasDerivAt (fun ξ : ℝ => Real.pi * Real.exp (2 * Real.pi * ξ))
      (Real.pi * (Real.exp (2 * Real.pi * 0) * (2 * Real.pi))) 0 := by
    have h1 : HasDerivAt (fun ξ : ℝ => 2 * Real.pi * ξ) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
    simpa [mul_assoc] using (h1.exp).const_mul Real.pi
  have hd_right : d = -2 * Real.pi ^ 2 := by
    have h1 : HasDerivWithinAt (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * |ξ|))
        d (Set.Ioi (0 : ℝ)) 0 := hd0.hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * |ξ|))
        (Real.pi * (Real.exp (-2 * Real.pi * 0) * (-2 * Real.pi))) (Set.Ioi (0 : ℝ)) 0 :=
      (hright_lin.hasDerivWithinAt).congr hpos_eq (by simp)
    have hEq' : d = Real.pi * (Real.exp (-2 * Real.pi * 0) * (-2 * Real.pi)) :=
      (h1.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))).symm.trans
        (h2.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ)))
    simp only [mul_zero, Real.exp_zero, one_mul] at hEq'
    linarith
  have hd_left : d = 2 * Real.pi ^ 2 := by
    have h1 : HasDerivWithinAt (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * |ξ|))
        d (Set.Iio (0 : ℝ)) 0 := hd0.hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun ξ : ℝ => Real.pi * Real.exp (-2 * Real.pi * |ξ|))
        (Real.pi * (Real.exp (2 * Real.pi * 0) * (2 * Real.pi))) (Set.Iio (0 : ℝ)) 0 :=
      (hleft_lin.hasDerivWithinAt).congr hneg_eq (by simp)
    have hEq' : d = Real.pi * (Real.exp (2 * Real.pi * 0) * (2 * Real.pi)) :=
      (h1.derivWithin (uniqueDiffWithinAt_Iio (0 : ℝ))).symm.trans
        (h2.derivWithin (uniqueDiffWithinAt_Iio (0 : ℝ)))
    simp only [mul_zero, Real.exp_zero, one_mul] at hEq'
    linarith
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  linarith

end OMA.S_mo_168193

open OMA.S_mo_168193 in
theorem OMA.solution : type_of% @OMA.S_mo_168193.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨isAlgDecayDist_zero,
      fun _ _ hu hv => isAlgDecayDist_add hu hv,
      fun c _ hu => isAlgDecayDist_smul c hu,
      fun _ hu => isAlgDecayDist_deriv hu,
      fun h _ hu => isAlgDecayDist_translate h hu⟩
  · exact ⟨fun _ hu => isAlgDecayDist_of_isRapidDecayDist hu,
      isRapidDecayDist_delta_zero,
      ⟨isAlgDecayDist_cauchyDist, not_isRapidDecayDist_cauchyDist⟩,
      not_isAlgDecayDist_volume⟩
  · exact ⟨isAlgDecayDist_invSqrtDist, not_isAlgDecayDist_mul_t_invSqrtDist⟩
  · exact fourier_regularity_of_alg_decay
  · refine ⟨fourier_cauchyFun, fourier_cauchyDist_apply, ?_,
      not_differentiableAt_fourier_cauchyFun_zero⟩
    rw [show 𝓕 cauchyFun = laplaceFun from funext fourier_cauchyFun]
    exact laplaceFun_continuous
