import OMAStatements.S_arxiv_2109_08369
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Sharp L^p Estimates of Powers of the Complex Riesz Transform (arxiv-2109.08369)

We prove two complete structural theorems for `rieszPowNorm k p`:

1. **Exact `p = 2` evaluation (`rieszPowNorm_two`)**:
   - Prove the `L^1 ∩ L^2` Fourier inversion bridge `fourierInv_ae_eq_Lp` via
     `ae_eq_of_integral_contDiff_smul_eq`, Plancherel on `L^2`, and Fubini.
   - Since `‖(ζ / ‖ζ‖)^k‖ = 1` a.e. on `ℂ`, conclude `eLpNorm (rieszPow k f) 2 = eLpNorm f 2`
     for every Schwartz function `f`, hence `rieszPowNorm k 2 = 1 = ENNReal.ofReal (gammaRatio k 2 2)`.

2. **Exact `L^p`–`L^q` duality (`rieszPowNorm_conjugate_eq`)**:
   - Establish the reflection-adjoint identity
     `∫ x, rieszPow k f x * g x = ∫ x, f x * rieszPow k (g ∘ Neg.neg) (-x)` on Schwartz functions
     via Fourier Fubini and `Real.fourierInv_eq_fourier_comp_neg`.
   - Prove the dual `L^p` norm characterization `eLpNorm_le_of_dual_schwartz` against Schwartz
     functions using `ContDiffBump` localization and `MemLp.exist_eLpNorm_sub_le`.
   - Deduce `rieszPowNorm k p = rieszPowNorm k (p / (p - 1))` for all `1 < p`, completely
     eliminating the `1 < p < 2` branch of `OMA.S_arxiv_2109_08369.main`.

This reduces Conjecture 1.5 cleanly to two hypotheses on the open range `2 < p`:
- `H1`: Sharp lower bound `ENNReal.ofReal (gammaRatio k p (p / (p - 1))) ≤ rieszPowNorm k p`
  (Theorem 1.2 of Carbonaro–Dragičević–Kovač).
- `H2`: Sharp upper bound `rieszPowNorm k p ≤ ENNReal.ofReal (gammaRatio k p (p / (p - 1)))`
  (open Conjecture 1.5 / generalized Iwaniec conjecture).
-/

namespace OMA.R_arxiv_2109_08369_R1

open MeasureTheory FourierTransform Real
open scoped ENNReal ComplexInnerProductSpace ContDiff

open OMA.S_arxiv_2109_08369

/-- H1: Sharp lower bound `‖R^k‖_p ≥ Γ(1/p) Γ(1/q + k/2) / (Γ(1/q) Γ(1/p + k/2))` for all
`k ≥ 1` and `p > 2` (Theorem 1.2 of Carbonaro–Dragičević–Kovač). -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ p : ℝ, 2 < p →
    ENNReal.ofReal (gammaRatio k p (p / (p - 1))) ≤ rieszPowNorm k p

/-- H2: Sharp upper bound `‖R^k‖_p ≤ Γ(1/p) Γ(1/q + k/2) / (Γ(1/q) Γ(1/p + k/2))` for all
`k ≥ 1` and `p > 2` (open Conjecture 1.5). -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ p : ℝ, 2 < p →
    rieszPowNorm k p ≤ ENNReal.ofReal (gammaRatio k p (p / (p - 1)))

section Helpers

/-! ### Part 1: Riesz multiplier properties and the `L^2` Plancherel bridge -/

lemma rieszSymbol_norm_eq_one (k : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ‖(ζ / (‖ζ‖ : ℂ)) ^ k‖ = 1 := by
  rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ζ),
    div_self (norm_ne_zero_iff.mpr hζ), one_pow]

lemma rieszSymbol_norm_le_one (k : ℕ) (ζ : ℂ) :
    ‖(ζ / (‖ζ‖ : ℂ)) ^ k‖ ≤ 1 := by
  by_cases hζ : ζ = 0
  · subst hζ
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [zero_pow hk]
  · exact (rieszSymbol_norm_eq_one k hζ).le

lemma rieszSymbol_measurable (k : ℕ) :
    Measurable (fun ζ : ℂ => (ζ / (‖ζ‖ : ℂ)) ^ k) :=
  (measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)).pow_const k

lemma rieszSymbol_mul_fourier_integrable (k : ℕ) (f : SchwartzMap ℂ ℂ) :
    Integrable (fun ζ : ℂ => (ζ / (‖ζ‖ : ℂ)) ^ k * 𝓕 (⇑f) ζ) volume := by
  let Ff : SchwartzMap ℂ ℂ := 𝓕 f
  have hFf : Integrable (fun ζ : ℂ => 𝓕 (⇑f) ζ) volume := by
    change Integrable (⇑Ff) volume
    exact Ff.integrable
  refine hFf.norm.mono' ?_ ?_
  · exact (rieszSymbol_measurable k).aestronglyMeasurable.mul hFf.aestronglyMeasurable
  · filter_upwards with ζ
    rw [norm_mul]
    calc ‖(ζ / (‖ζ‖ : ℂ)) ^ k‖ * ‖𝓕 (⇑f) ζ‖
        ≤ 1 * ‖𝓕 (⇑f) ζ‖ := mul_le_mul_of_nonneg_right (rieszSymbol_norm_le_one k ζ) (norm_nonneg _)
      _ = ‖𝓕 (⇑f) ζ‖ := one_mul _

lemma rieszSymbol_mul_fourier_memLp_two (k : ℕ) (f : SchwartzMap ℂ ℂ) :
    MemLp (fun ζ : ℂ => (ζ / (‖ζ‖ : ℂ)) ^ k * 𝓕 (⇑f) ζ) 2 volume := by
  let Ff : SchwartzMap ℂ ℂ := 𝓕 f
  have hFf : MemLp (fun ζ : ℂ => 𝓕 (⇑f) ζ) 2 volume := by
    change MemLp (⇑Ff) 2 volume
    exact Ff.memLp 2 volume
  refine hFf.mono ((rieszSymbol_measurable k).aestronglyMeasurable.mul hFf.aestronglyMeasurable) ?_
  filter_upwards with ζ
  rw [norm_mul]
  calc ‖(ζ / (‖ζ‖ : ℂ)) ^ k‖ * ‖𝓕 (⇑f) ζ‖
      ≤ 1 * ‖𝓕 (⇑f) ζ‖ := mul_le_mul_of_nonneg_right (rieszSymbol_norm_le_one k ζ) (norm_nonneg _)
    _ = ‖𝓕 (⇑f) ζ‖ := one_mul _

lemma rieszPow_continuous (k : ℕ) (f : SchwartzMap ℂ ℂ) :
    Continuous (rieszPow k ⇑f) := by
  unfold rieszPow
  have hcont : Continuous (fun p : ℂ × ℂ => (-innerₗ ℂ) p.1 p.2) :=
    (continuous_inner (𝕜 := ℝ)).neg
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hcont
    (rieszSymbol_mul_fourier_integrable k f)

lemma rieszPow_norm_le (k : ℕ) (f : SchwartzMap ℂ ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℂ, ‖rieszPow k ⇑f x‖ ≤ M := by
  refine ⟨∫ ζ : ℂ, ‖(ζ / (‖ζ‖ : ℂ)) ^ k * 𝓕 (⇑f) ζ‖,
    integral_nonneg (fun _ => norm_nonneg _), fun x => ?_⟩
  unfold rieszPow
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

lemma integral_fourier_mul_eq_of_integrable {f g : ℂ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ ξ : ℂ, 𝓕 f ξ * g ξ = ∫ x : ℂ, f x * 𝓕 g x := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℂ)
    Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hf hg
  have hflip : (innerₗ ℂ).flip = innerₗ ℂ := by
    ext x y
    exact real_inner_comm x y
  rw [hflip] at h
  exact h

lemma integral_fourierInv_mul_eq_of_integrable {f g : ℂ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ ξ : ℂ, 𝓕⁻ f ξ * g ξ = ∫ x : ℂ, f x * 𝓕⁻ g x := by
  have hcont : Continuous (fun p : ℂ × ℂ => (-innerₗ ℂ) p.1 p.2) :=
    (continuous_inner (𝕜 := ℝ)).neg
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := -innerₗ ℂ)
    Real.continuous_fourierChar hcont hf hg
  have hflip : (-innerₗ ℂ).flip = -innerₗ ℂ := by
    ext x y
    simp [real_inner_comm]
  rw [hflip] at h
  exact h

lemma star_fourier_ofReal {φ : ℂ → ℝ} (w : ℂ) :
    star (𝓕 (fun x : ℂ => (φ x : ℂ)) w) = 𝓕⁻ (fun x : ℂ => (φ x : ℂ)) w := by
  rw [Real.fourier_eq, Real.fourierInv_eq, RCLike.star_def, ← integral_conj]
  congr 1
  ext x
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal]
  congr 1
  simp only [Real.fourierChar_apply, ← Complex.exp_conj, map_mul, map_neg, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1
  ring

lemma fourierInv_ae_eq_Lp {h : ℂ → ℂ} (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    𝓕⁻ h =ᵐ[volume] (𝓕⁻ (hh2.toLp h) : Lp ℂ 2 volume) := by
  have hcont_h : Continuous (𝓕⁻ h) := by
    have hcont : Continuous (fun p : ℂ × ℂ => (-innerₗ ℂ) p.1 p.2) :=
      (continuous_inner (𝕜 := ℝ)).neg
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hcont hh1
  have hloc1 : LocallyIntegrable (𝓕⁻ h) volume := hcont_h.locallyIntegrable
  have hloc2 : LocallyIntegrable (⇑(𝓕⁻ (hh2.toLp h) : Lp ℂ 2 volume)) volume :=
    (Lp.memLp _).locallyIntegrable one_le_two
  apply ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2
  intro φ hφ_diff hφ_supp
  let ψ : SchwartzMap ℂ ℂ :=
    (hφ_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ_diff)
  have hψ_val : ∀ x : ℂ, ψ x = (φ x : ℂ) := fun _ => rfl
  have hLHS : ∫ x : ℂ, φ x • 𝓕⁻ h x = ∫ ζ : ℂ, h ζ * 𝓕⁻ (⇑ψ) ζ := by
    have hrew : (fun x : ℂ => φ x • 𝓕⁻ h x) = (fun x : ℂ => 𝓕⁻ h x * ψ x) := by
      ext x
      rw [hψ_val, Complex.real_smul, mul_comm]
    rw [hrew]
    exact integral_fourierInv_mul_eq_of_integrable hh1 ψ.integrable
  have hRHS : ∫ x : ℂ, φ x • (𝓕⁻ (hh2.toLp h) : Lp ℂ 2 volume) x =
      ∫ ζ : ℂ, h ζ * 𝓕⁻ (⇑ψ) ζ := by
    let F2 : Lp ℂ 2 volume := 𝓕⁻ (hh2.toLp h)
    have hinner1 : inner ℂ (ψ.toLp 2 volume) F2 = ∫ x : ℂ, φ x • F2 x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
      rw [hx, RCLike.inner_apply', hψ_val, Complex.conj_ofReal, Complex.real_smul]
    have hinner2 : inner ℂ (ψ.toLp 2 volume) F2 = inner ℂ ((𝓕 ψ).toLp 2 volume) (hh2.toLp h) := by
      rw [← MeasureTheory.Lp.inner_fourier_eq, SchwartzMap.toLp_fourier_eq]
      congr 1
      exact FourierInvPair.fourier_fourierInv_eq (hh2.toLp h)
    have hinner3 : inner ℂ ((𝓕 ψ).toLp 2 volume) (hh2.toLp h) = ∫ ζ : ℂ, h ζ * 𝓕⁻ (⇑ψ) ζ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume, hh2.coeFn_toLp] with ζ h1 h2
      rw [h1, h2, RCLike.inner_apply', mul_comm]
      congr 1
      change star (𝓕 (fun x : ℂ => (φ x : ℂ)) ζ) = 𝓕⁻ (fun x : ℂ => (φ x : ℂ)) ζ
      exact star_fourier_ofReal ζ
    rw [← hinner1, hinner2, hinner3]
  rw [hLHS, hRHS]

lemma eLpNorm_rieszPow_two (k : ℕ) (f : SchwartzMap ℂ ℂ) :
    eLpNorm (rieszPow k ⇑f) 2 volume = eLpNorm (⇑f) 2 volume := by
  let h : ℂ → ℂ := fun ζ => (ζ / (‖ζ‖ : ℂ)) ^ k * 𝓕 (⇑f) ζ
  have hh1 : Integrable h volume := rieszSymbol_mul_fourier_integrable k f
  have hh2 : MemLp h 2 volume := rieszSymbol_mul_fourier_memLp_two k f
  have hae : rieszPow k ⇑f =ᵐ[volume] (𝓕⁻ (hh2.toLp h) : Lp ℂ 2 volume) :=
    fourierInv_ae_eq_Lp hh1 hh2
  have h1 : eLpNorm (rieszPow k ⇑f) 2 volume = eLpNorm (⇑(𝓕⁻ (hh2.toLp h) : Lp ℂ 2 volume)) 2 volume :=
    eLpNorm_congr_ae hae
  have h2 : eLpNorm (⇑(𝓕⁻ (hh2.toLp h) : Lp ℂ 2 volume)) 2 volume =
      eLpNorm (⇑(hh2.toLp h)) 2 volume := by
    have hnorm : ‖(𝓕⁻ (hh2.toLp h) : Lp ℂ 2 volume)‖ = ‖hh2.toLp h‖ :=
      (Lp.fourierTransformₗᵢ ℂ ℂ).symm.norm_map (hh2.toLp h)
    rw [Lp.norm_def, Lp.norm_def] at hnorm
    exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hnorm
  have h3 : eLpNorm (⇑(hh2.toLp h)) 2 volume = eLpNorm h 2 volume :=
    eLpNorm_congr_ae hh2.coeFn_toLp
  let Ff : SchwartzMap ℂ ℂ := 𝓕 f
  have h4 : eLpNorm h 2 volume = eLpNorm (⇑Ff) 2 volume := by
    apply eLpNorm_congr_norm_ae
    have hzero : volume ({0} : Set ℂ) = 0 := by simp
    have hae_ne : ∀ᵐ ζ : ℂ ∂volume, ζ ≠ 0 := by
      rw [ae_iff]
      simp [hzero]
    filter_upwards [hae_ne] with ζ hζ
    change ‖(ζ / (‖ζ‖ : ℂ)) ^ k * 𝓕 (⇑f) ζ‖ = ‖𝓕 (⇑f) ζ‖
    rw [norm_mul, rieszSymbol_norm_eq_one k hζ, one_mul]
  have h5 : eLpNorm (⇑Ff) 2 volume = eLpNorm (⇑f) 2 volume := by
    have hnorm : ‖Ff.toLp 2 volume‖ = ‖f.toLp 2 volume‖ :=
      SchwartzMap.norm_fourier_toL2_eq f
    rw [Lp.norm_def, Lp.norm_def] at hnorm
    have heq := (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hnorm
    rw [eLpNorm_congr_ae (Ff.coeFn_toLp 2 volume), eLpNorm_congr_ae (f.coeFn_toLp 2 volume)] at heq
    exact heq
  rw [h1, h2, h3, h4, h5]

lemma exists_schwartz_eLpNorm_ne_zero (p : ℝ) (hp : 0 < p) :
    ∃ f : SchwartzMap ℂ ℂ, eLpNorm (⇑f) (ENNReal.ofReal p) volume ≠ 0 := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : SchwartzMap ℂ ℂ :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  refine ⟨f, ?_⟩
  intro h0
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hae : (⇑f : ℂ → ℂ) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable hp0).mp h0
  have hzero : ∀ x : ℂ, f x = 0 :=
    fun x => congrFun (Measure.eq_of_ae_eq hae f.continuous continuous_const) x
  have h1 : f 0 = 1 := by
    change ((χ 0 : ℝ) : ℂ) = 1
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
    simp
  exact one_ne_zero (h1.symm.trans (hzero 0))

lemma gammaRatio_two (k : ℕ) : gammaRatio k 2 (2 / (2 - 1)) = 1 := by
  unfold gammaRatio
  have h2 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  rw [h2]
  have h1 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2' : Real.Gamma (1 / 2 + (k : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  exact div_self (mul_ne_zero h1 h2')

lemma rieszPowNorm_two (k : ℕ) :
    rieszPowNorm k 2 = ENNReal.ofReal (gammaRatio k 2 (2 / (2 - 1))) := by
  rw [gammaRatio_two, ENNReal.ofReal_one]
  unfold rieszPowNorm
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h2]
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    rw [eLpNorm_rieszPow_two k f]
    have htop : eLpNorm (⇑f) 2 volume ≠ ⊤ := (f.memLp 2 volume).eLpNorm_lt_top.ne
    rw [ENNReal.div_self hf htop]
  · obtain ⟨f, hf⟩ := exists_schwartz_eLpNorm_ne_zero 2 (by norm_num)
    rw [h2] at hf
    have htop : eLpNorm (⇑f) 2 volume ≠ ⊤ := (f.memLp 2 volume).eLpNorm_lt_top.ne
    calc (1 : ENNReal)
        = eLpNorm (rieszPow k ⇑f) 2 volume / eLpNorm (⇑f) 2 volume := by
          rw [eLpNorm_rieszPow_two k f, ENNReal.div_self hf htop]
      _ ≤ ⨆ (g : SchwartzMap ℂ ℂ) (_ : eLpNorm (⇑g) 2 volume ≠ 0),
            eLpNorm (rieszPow k ⇑g) 2 volume / eLpNorm (⇑g) 2 volume :=
          le_iSup₂ (f := fun (g : SchwartzMap ℂ ℂ) (_ : eLpNorm (⇑g) 2 volume ≠ 0) =>
            eLpNorm (rieszPow k ⇑g) 2 volume / eLpNorm (⇑g) 2 volume) f hf

/-! ### Part 2: Exact `L^p`–`L^q` duality -/

lemma integral_rieszPow_mul_eq (k : ℕ) (f g : SchwartzMap ℂ ℂ) :
    ∫ x : ℂ, rieszPow k (⇑f) x * g x =
      ∫ x : ℂ, f x * rieszPow k (fun z : ℂ => g (-z)) (-x) := by
  let m : ℂ → ℂ := fun ζ => (ζ / (‖ζ‖ : ℂ)) ^ k
  let g_neg : SchwartzMap ℂ ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) g
  have hg_neg_val : (⇑g_neg : ℂ → ℂ) = fun z => g (-z) := rfl
  have h1 : ∫ x : ℂ, rieszPow k (⇑f) x * g x =
      ∫ ζ : ℂ, (m ζ * 𝓕 (⇑f) ζ) * 𝓕⁻ (⇑g) ζ :=
    integral_fourierInv_mul_eq_of_integrable (rieszSymbol_mul_fourier_integrable k f) g.integrable
  have h2 : ∀ ζ : ℂ, 𝓕⁻ (⇑g) ζ = 𝓕 (⇑g_neg) ζ := fun ζ => by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    rfl
  have h3 : ∫ ζ : ℂ, (m ζ * 𝓕 (⇑f) ζ) * 𝓕⁻ (⇑g) ζ =
      ∫ ζ : ℂ, 𝓕 (⇑f) ζ * (m ζ * 𝓕 (⇑g_neg) ζ) := by
    congr 1
    ext ζ
    rw [h2 ζ]
    ring
  have h4 : ∫ ζ : ℂ, 𝓕 (⇑f) ζ * (m ζ * 𝓕 (⇑g_neg) ζ) =
      ∫ x : ℂ, f x * 𝓕 (fun ζ : ℂ => m ζ * 𝓕 (⇑g_neg) ζ) x :=
    integral_fourier_mul_eq_of_integrable f.integrable (rieszSymbol_mul_fourier_integrable k g_neg)
  have h5 : ∀ x : ℂ, 𝓕 (fun ζ : ℂ => m ζ * 𝓕 (⇑g_neg) ζ) x =
      rieszPow k (fun z : ℂ => g (-z)) (-x) := fun x => by
    unfold rieszPow
    rw [Real.fourierInv_eq_fourier_neg, neg_neg, ← hg_neg_val]
  rw [h1, h3, h4]
  congr 1
  ext x
  rw [h5 x]

lemma eLpNorm_le_of_dual_schwartz {u : ℂ → ℂ} (hu_cont : Continuous u)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : ℂ, ‖u x‖ ≤ M)
    {p q : ℝ} (hpq : p.HolderConjugate q) {C : ENNReal}
    (hC : ∀ g : SchwartzMap ℂ ℂ,
      ENNReal.ofReal ‖∫ x : ℂ, u x * g x‖ ≤ C * eLpNorm (⇑g) (ENNReal.ofReal q) volume) :
    eLpNorm u (ENNReal.ofReal p) volume ≤ C := by
  classical
  by_cases hCtop : C = ⊤
  · rw [hCtop]; exact le_top
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by simp [hq_pos]
  have hq_ne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_ge1 : (1 : ENNReal) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq1.le
  have hpq_mul : (p - 1) * q = p := by
    have h := hpq.inv_add_inv_eq_one
    have hp0 : p ≠ 0 := hp_pos.ne'
    have hq0 : q ≠ 0 := hq_pos.ne'
    field_simp at h
    linarith
  have hball_bound : ∀ R : ℕ, 1 ≤ R →
      (∫⁻ x in Metric.closedBall (0 : ℂ) (R : ℝ), ‖u x‖ₑ ^ p) ^ (1 / p) ≤ C := by
    intro R hR
    let B : Set ℂ := Metric.closedBall (0 : ℂ) (R : ℝ)
    have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hB_fin : volume B < ⊤ := (isCompact_closedBall (0 : ℂ) (R : ℝ)).measure_lt_top
    have hup_int : IntegrableOn (fun x : ℂ => ‖u x‖ ^ p) B volume :=
      (hu_cont.norm.rpow_const (fun _ => Or.inr hp_pos.le)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) (R : ℝ))
    set I : ℝ := ∫ x in B, ‖u x‖ ^ p
    have hI_nonneg : 0 ≤ I := setIntegral_nonneg hB_meas (fun x _ => Real.rpow_nonneg (norm_nonneg _) p)
    have hI_lint : ∫⁻ x in B, ‖u x‖ₑ ^ p = ENNReal.ofReal I := by
      symm
      rw [ofReal_integral_eq_lintegral_ofReal hup_int
        (ae_of_all _ (fun x => Real.rpow_nonneg (norm_nonneg _) p))]
      refine setLIntegral_congr_fun hB_meas (fun x _ => ?_)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    rw [hI_lint, ENNReal.ofReal_rpow_of_nonneg hI_nonneg (by positivity)]
    by_cases hI0 : I = 0
    · rw [hI0, Real.zero_rpow (by positivity), ENNReal.ofReal_zero]
      exact zero_le
    have hI_pos : 0 < I := lt_of_le_of_ne hI_nonneg (Ne.symm hI0)
    -- Construct the dual extremal test function `w` supported on `B`.
    let w : ℂ → ℂ := fun x => if x ∈ B then ((‖u x‖ ^ (p - 2) : ℝ) : ℂ) * star (u x) else 0
    have hw_meas : Measurable w := by
      refine Measurable.ite hB_meas ?_ measurable_const
      exact (Complex.continuous_ofReal.measurable.comp
        (hu_cont.norm.measurable.pow_const (p - 2))).mul (continuous_star.measurable.comp hu_cont.measurable)
    have hw_norm : ∀ x : ℂ, ‖w x‖ = if x ∈ B then ‖u x‖ ^ (p - 1) else 0 := by
      intro x
      by_cases hx : x ∈ B
      · simp only [w, hx, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_star]
        by_cases hux : u x = 0
        · rw [hux, norm_zero, mul_zero, Real.zero_rpow (by linarith)]
        · have hpos : 0 < ‖u x‖ := norm_pos_iff.mpr hux
          calc ‖u x‖ ^ (p - 2) * ‖u x‖
              = ‖u x‖ ^ (p - 2) * ‖u x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ‖u x‖ ^ ((p - 2) + 1) := (Real.rpow_add hpos _ _).symm
            _ = ‖u x‖ ^ (p - 1) := by ring_nf
      · simp [w, hx]
    have hw_mul : ∀ x : ℂ, u x * w x = if x ∈ B then ((‖u x‖ ^ p : ℝ) : ℂ) else 0 := by
      intro x
      by_cases hx : x ∈ B
      · simp only [w, hx, ↓reduceIte]
        by_cases hux : u x = 0
        · simp [hux, Real.zero_rpow hp_pos.ne']
        · have hpos : 0 < ‖u x‖ := norm_pos_iff.mpr hux
          have hconj : u x * star (u x) = ((‖u x‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.mul_conj', Real.rpow_two]
            norm_cast
          calc u x * (((‖u x‖ ^ (p - 2) : ℝ) : ℂ) * star (u x))
              = ((‖u x‖ ^ (p - 2) : ℝ) : ℂ) * (u x * star (u x)) := by ring
            _ = ((‖u x‖ ^ (p - 2) : ℝ) : ℂ) * ((‖u x‖ ^ (2 : ℝ) : ℝ) : ℂ) := by rw [hconj]
            _ = ((‖u x‖ ^ (p - 2) * ‖u x‖ ^ (2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
            _ = ((‖u x‖ ^ ((p - 2) + 2) : ℝ) : ℂ) := by rw [← Real.rpow_add hpos]
            _ = ((‖u x‖ ^ p : ℝ) : ℂ) := by ring_nf
      · simp [w, hx]
    have hw_int_mul : ∫ x : ℂ, u x * w x = (I : ℂ) := by
      simp_rw [hw_mul]
      have hrew : (fun x : ℂ => if x ∈ B then ((‖u x‖ ^ p : ℝ) : ℂ) else 0) =
          B.indicator (fun x : ℂ => ((‖u x‖ ^ p : ℝ) : ℂ)) := by
        ext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [hrew, integral_indicator hB_meas]
      exact Complex.ofRealCLM.integral_comp_comm hup_int
    have hw_qpow : ∀ x : ℂ, ‖w x‖ₑ ^ q = B.indicator (fun y => ‖u y‖ₑ ^ p) x := by
      intro x
      rw [← ofReal_norm, hw_norm x]
      by_cases hx : x ∈ B
      · simp only [hx, ↓reduceIte, Set.indicator_of_mem]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le,
          ← Real.rpow_mul (norm_nonneg _), hpq_mul, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      · simp [hx, hq_pos]
    have hw_eLp : eLpNorm w (ENNReal.ofReal q) volume = ENNReal.ofReal (I ^ (1 / q)) := by
      rw [eLpNorm_eq_eLpNorm' hq_ne0 hq_ne_top, eLpNorm', ENNReal.toReal_ofReal hq_pos.le]
      simp_rw [hw_qpow]
      rw [lintegral_indicator hB_meas, hI_lint,
        ← ENNReal.ofReal_rpow_of_nonneg hI_nonneg (by positivity)]
    have hw_memLp : MemLp w (ENNReal.ofReal q) volume :=
      ⟨hw_meas.aestronglyMeasurable, by rw [hw_eLp]; exact ENNReal.ofReal_lt_top⟩
    -- Smooth cutoff `χ = 1` on `B`, supported in `K = closedBall 0 (R + 1)`.
    let χ : ContDiffBump (0 : ℂ) := ⟨(R : ℝ), (R : ℝ) + 1, by positivity, by linarith⟩
    let K : Set ℂ := Metric.closedBall (0 : ℂ) ((R : ℝ) + 1)
    have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
    have hK_fin : volume K < ⊤ := (isCompact_closedBall (0 : ℂ) ((R : ℝ) + 1)).measure_lt_top
    have hBK : B ⊆ K := Metric.closedBall_subset_closedBall (by linarith)
    have hI_le : I ≤ C.toReal * I ^ (1 / q) := by
      apply le_of_forall_pos_le_add
      intro δ hδ
      set L : ℝ := C.toReal + M * (volume K).toReal ^ (1 / p)
      have hL_nonneg : 0 ≤ L := by positivity
      set ε : ℝ := δ / (L + 1)
      have hε_pos : 0 < ε := div_pos hδ (by linarith)
      obtain ⟨g₀, hg₀_supp, hg₀_diff, hg₀_err⟩ :=
        MemLp.exist_eLpNorm_sub_le hq_ne_top hq_ge1 hw_memLp hε_pos
      let g_fn : ℂ → ℂ := fun x => (χ x : ℂ) * g₀ x
      have hg_supp : HasCompactSupport g_fn := hg₀_supp.mul_left
      have hg_diff : ContDiff ℝ ∞ g_fn :=
        (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hg₀_diff
      let g : SchwartzMap ℂ ℂ := hg_supp.toSchwartzMap hg_diff
      have hg_ptwise : ∀ x : ℂ, ‖w x - g x‖ ≤ ‖w x - g₀ x‖ := by
        intro x
        change ‖w x - (χ x : ℂ) * g₀ x‖ ≤ ‖w x - g₀ x‖
        by_cases hx : x ∈ B
        · have hχ1 : χ x = 1 := χ.one_of_mem_closedBall hx
          simp [hχ1]
        · have hw0 : w x = 0 := by simp [w, hx]
          rw [hw0, zero_sub, zero_sub, norm_neg, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg χ.nonneg]
          exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
      have hg_err_q : eLpNorm (w - ⇑g) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal ε := by
        refine le_trans (eLpNorm_mono (fun x => hg_ptwise x)) hg₀_err
      have hg_q_le : eLpNorm (⇑g) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (I ^ (1 / q) + ε) := by
        have htri : eLpNorm (⇑g) (ENNReal.ofReal q) volume ≤
            eLpNorm w (ENNReal.ofReal q) volume + eLpNorm (⇑g - w) (ENNReal.ofReal q) volume := by
          have hrew : (⇑g : ℂ → ℂ) = w + (⇑g - w) := by ext x; simp
          conv_lhs => rw [hrew]
          exact eLpNorm_add_le hw_memLp.1 (g.continuous.aestronglyMeasurable.sub hw_memLp.1) hq_ge1
        have hsymm : eLpNorm (⇑g - w) (ENNReal.ofReal q) volume =
            eLpNorm (w - ⇑g) (ENNReal.ofReal q) volume := by
          have hneg : (⇑g - w : ℂ → ℂ) = -(w - ⇑g) := by ext x; simp
          rw [hneg, eLpNorm_neg]
        rw [hsymm, hw_eLp] at htri
        calc eLpNorm (⇑g) (ENNReal.ofReal q) volume
            ≤ ENNReal.ofReal (I ^ (1 / q)) + ENNReal.ofReal ε :=
              le_trans htri (by gcongr)
          _ = ENNReal.ofReal (I ^ (1 / q) + ε) :=
              (ENNReal.ofReal_add (Real.rpow_nonneg hI_nonneg _) hε_pos.le).symm
      -- Bound the `L^1` error `∫⁻ x, ‖w x - g x‖ₑ` via Hölder on `K`.
      have hwg_supp : ∀ x : ℂ, x ∉ K → w x - g x = 0 := by
        intro x hx
        have hxB : x ∉ B := fun h => hx (hBK h)
        have hw0 : w x = 0 := by simp [w, hxB]
        have hdist : χ.rOut ≤ dist x 0 := by
          have hnot : ¬ dist x 0 ≤ (R : ℝ) + 1 := by simpa [K, Metric.mem_closedBall] using hx
          exact le_of_not_ge hnot
        have hχ0 : χ x = 0 := χ.zero_of_le_dist hdist
        change w x - (χ x : ℂ) * g₀ x = 0
        rw [hw0, hχ0]
        simp
      have hwg_l1 : ∫⁻ x : ℂ, ‖w x - g x‖ₑ ≤ (volume K) ^ (1 / p) * ENNReal.ofReal ε := by
        have hrew : (fun x : ℂ => ‖w x - g x‖ₑ) =
            (K.indicator (fun _ => (1 : ENNReal))) * (fun x : ℂ => ‖w x - g x‖ₑ) := by
          ext x
          by_cases hx : x ∈ K
          · simp [hx]
          · simp [hx, hwg_supp x hx]
        rw [hrew]
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
          ((aemeasurable_const (b := (1 : ENNReal))).indicator hK_meas)
          ((hw_meas.aestronglyMeasurable.sub g.continuous.aestronglyMeasurable).enorm)
        have hK_pow : (∫⁻ x : ℂ, (K.indicator (fun _ => (1 : ENNReal)) x) ^ p) ^ (1 / p) =
            (volume K) ^ (1 / p) := by
          have h1 : (fun x : ℂ => (K.indicator (fun _ => (1 : ENNReal)) x) ^ p) =
              K.indicator (1 : ℂ → ENNReal) := by
            ext x; by_cases hx : x ∈ K <;> simp [hx, ENNReal.zero_rpow_of_pos hp_pos]
          rw [h1]
          change (∫⁻ x : ℂ, K.indicator (1 : ℂ → ENNReal) x) ^ (1 / p) = _
          rw [lintegral_indicator_one hK_meas]
        have hq_norm : (∫⁻ a : ℂ, ‖(w - ⇑g) a‖ₑ ^ q) ^ (1 / q) =
            eLpNorm (w - ⇑g) (ENNReal.ofReal q) volume := by
          rw [eLpNorm_eq_eLpNorm' hq_ne0 hq_ne_top, eLpNorm', ENNReal.toReal_ofReal hq_pos.le]
        rw [hK_pow, hq_norm] at hholder
        exact le_trans hholder (by gcongr)
      -- Compare `∫ u * w` and `∫ u * g` using `‖u‖ ≤ M`.
      have huw_int : Integrable (fun x : ℂ => u x * w x) volume := by
        simp_rw [hw_mul]
        have hrew : (fun x : ℂ => if x ∈ B then ((‖u x‖ ^ p : ℝ) : ℂ) else 0) =
            B.indicator (fun x : ℂ => ((‖u x‖ ^ p : ℝ) : ℂ)) := by
          ext x; by_cases hx : x ∈ B <;> simp [hx]
        rw [hrew, integrable_indicator_iff hB_meas]
        exact (Complex.continuous_ofReal.comp
          (hu_cont.norm.rpow_const (fun _ => Or.inr hp_pos.le))).continuousOn.integrableOn_compact
            (isCompact_closedBall (0 : ℂ) (R : ℝ))
      have hug_int : Integrable (fun x : ℂ => u x * g x) volume := by
        refine (g.integrable.norm.const_mul M).mono'
          (hu_cont.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
      have hwg_int : Integrable (fun x : ℂ => ‖w x - g x‖) volume := by
        refine ⟨(hw_meas.aestronglyMeasurable.sub g.continuous.aestronglyMeasurable).norm, ?_⟩
        rw [HasFiniteIntegral]
        have hfin : (volume K) ^ (1 / p) * ENNReal.ofReal ε < ⊤ :=
          ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK_fin.ne)
            ENNReal.ofReal_lt_top
        refine lt_of_le_of_lt ?_ hfin
        simpa [enorm_norm] using hwg_l1
      have hdiff_bound : ‖(∫ x : ℂ, u x * w x) - (∫ x : ℂ, u x * g x)‖ ≤
          M * (volume K).toReal ^ (1 / p) * ε := by
        rw [← integral_sub huw_int hug_int]
        have hsub : (fun x : ℂ => u x * w x - u x * g x) = fun x => u x * (w x - g x) := by
          ext x; ring
        rw [hsub]
        have hstep1 : ‖∫ x : ℂ, u x * (w x - g x)‖ ≤ ∫ x : ℂ, M * ‖w x - g x‖ := by
          refine le_trans (norm_integral_le_integral_norm _) ?_
          apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
            (hwg_int.const_mul M)
          filter_upwards with x
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
        rw [integral_const_mul] at hstep1
        have hstep2 : ∫ x : ℂ, ‖w x - g x‖ ≤ (volume K).toReal ^ (1 / p) * ε := by
          have hreal := ENNReal.toReal_mono
            (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK_fin.ne).ne
              ENNReal.ofReal_ne_top) hwg_l1
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hε_pos.le] at hreal
          have hof : ENNReal.ofReal (∫ x : ℂ, ‖w x - g x‖) = ∫⁻ x : ℂ, ‖w x - g x‖ₑ := by
            rw [ofReal_integral_eq_lintegral_ofReal hwg_int (ae_of_all _ (fun _ => norm_nonneg _))]
            congr 1; ext x; exact ofReal_norm _
          rwa [← hof, ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _))] at hreal
        calc ‖∫ x : ℂ, u x * (w x - g x)‖
            ≤ M * ∫ x : ℂ, ‖w x - g x‖ := hstep1
          _ ≤ M * ((volume K).toReal ^ (1 / p) * ε) := mul_le_mul_of_nonneg_left hstep2 hM0
          _ = M * (volume K).toReal ^ (1 / p) * ε := by ring
      have hg_dual : ‖∫ x : ℂ, u x * g x‖ ≤ C.toReal * (I ^ (1 / q) + ε) := by
        have h1 : ENNReal.ofReal ‖∫ x : ℂ, u x * g x‖ ≤ C * ENNReal.ofReal (I ^ (1 / q) + ε) :=
          le_trans (hC g) (by gcongr)
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hCtop ENNReal.ofReal_ne_top) h1
        rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)] at h2
        exact h2
      have hI_tri : I ≤ ‖∫ x : ℂ, u x * g x‖ + ‖(∫ x : ℂ, u x * w x) - (∫ x : ℂ, u x * g x)‖ := by
        have hnormI : ‖∫ x : ℂ, u x * w x‖ = I := by
          rw [hw_int_mul, Complex.norm_real, Real.norm_of_nonneg hI_nonneg]
        rw [← hnormI]
        calc ‖∫ x : ℂ, u x * w x‖
            = ‖(∫ x : ℂ, u x * g x) + ((∫ x : ℂ, u x * w x) - (∫ x : ℂ, u x * g x))‖ := by ring_nf
          _ ≤ ‖∫ x : ℂ, u x * g x‖ + ‖(∫ x : ℂ, u x * w x) - (∫ x : ℂ, u x * g x)‖ := norm_add_le _ _
      have hLε : L * ε ≤ δ := by
        dsimp only [ε]
        have hposL : 0 < L + 1 := by linarith
        rw [mul_div_assoc', div_le_iff₀ hposL]
        nlinarith
      calc I ≤ C.toReal * (I ^ (1 / q) + ε) + M * (volume K).toReal ^ (1 / p) * ε :=
            le_trans hI_tri (add_le_add hg_dual hdiff_bound)
        _ = C.toReal * I ^ (1 / q) + L * ε := by dsimp only [L]; ring
        _ ≤ C.toReal * I ^ (1 / q) + δ := by linarith
    -- Divide `I ≤ C.toReal * I ^ (1 / q)` by `I ^ (1 / q) > 0`.
    have hIq_pos : 0 < I ^ (1 / q) := Real.rpow_pos_of_pos hI_pos _
    have hIp_le : I ^ (1 / p) ≤ C.toReal := by
      have hprod : I ^ (1 / p) * I ^ (1 / q) = I := by
        rw [← Real.rpow_add hI_pos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
      have hmul : I ^ (1 / p) * I ^ (1 / q) ≤ C.toReal * I ^ (1 / q) := by
        rw [hprod]; exact hI_le
      exact le_of_mul_le_mul_right hmul hIq_pos
    calc ENNReal.ofReal (I ^ (1 / p))
        ≤ ENNReal.ofReal C.toReal := ENNReal.ofReal_le_ofReal hIp_le
      _ = C := ENNReal.ofReal_toReal hCtop
  -- Pass from closed balls `B_R` to all of `ℂ` via monotone convergence.
  rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top, eLpNorm', ENNReal.toReal_ofReal hp_pos.le]
  let ind : ℕ → ℂ → ENNReal :=
    fun R => (Metric.closedBall (0 : ℂ) ((R : ℝ) + 1)).indicator (fun x : ℂ => ‖u x‖ₑ ^ p)
  have hmono : Monotone ind := by
    intro R₁ R₂ h12 x
    apply Set.indicator_le_indicator_of_subset
    · exact Metric.closedBall_subset_closedBall (by linarith [Nat.cast_le (α := ℝ).mpr h12])
    · intro _; exact zero_le
  have hsup_pt : ∀ x : ℂ, ‖u x‖ₑ ^ p = ⨆ R : ℕ, ind R x := by
    intro x
    apply le_antisymm
    · obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
      have hx : x ∈ Metric.closedBall (0 : ℂ) ((R : ℝ) + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      calc ‖u x‖ₑ ^ p
          = ind R x := by
            dsimp only [ind]
            exact (Set.indicator_of_mem hx (fun y => ‖u y‖ₑ ^ p)).symm
        _ ≤ ⨆ R' : ℕ, ind R' x := le_iSup (fun R' => ind R' x) R
    · refine iSup_le fun R => ?_
      exact Set.indicator_le_self _ _ x
  have hmeas_ind : ∀ R : ℕ, Measurable (ind R) :=
    fun R => (hu_cont.measurable.enorm.pow_const p).indicator Metric.isClosed_closedBall.measurableSet
  have hlint_sup : ∫⁻ x : ℂ, ‖u x‖ₑ ^ p =
      ⨆ R : ℕ, ∫⁻ x in Metric.closedBall (0 : ℂ) ((R : ℝ) + 1), ‖u x‖ₑ ^ p := by
    calc ∫⁻ x : ℂ, ‖u x‖ₑ ^ p
        = ∫⁻ x : ℂ, ⨆ R : ℕ, ind R x := by congr 1; ext x; exact hsup_pt x
      _ = ⨆ R : ℕ, ∫⁻ x : ℂ, ind R x := lintegral_iSup hmeas_ind hmono
      _ = ⨆ R : ℕ, ∫⁻ x in Metric.closedBall (0 : ℂ) ((R : ℝ) + 1), ‖u x‖ₑ ^ p := by
          congr 1; ext R
          exact lintegral_indicator Metric.isClosed_closedBall.measurableSet _
  rw [hlint_sup]
  have hpow_le : (⨆ R : ℕ, ∫⁻ x in Metric.closedBall (0 : ℂ) ((R : ℝ) + 1), ‖u x‖ₑ ^ p) ≤ C ^ p := by
    refine iSup_le fun R => ?_
    have hR := hball_bound (R + 1) (Nat.succ_pos R)
    push_cast at hR
    have hpow := ENNReal.rpow_le_rpow hR hp_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
  calc (⨆ R : ℕ, ∫⁻ x in Metric.closedBall (0 : ℂ) ((R : ℝ) + 1), ‖u x‖ₑ ^ p) ^ (1 / p)
      ≤ (C ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow_le (by positivity)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

lemma rieszPowNorm_le_conjugate (k : ℕ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    rieszPowNorm k p ≤ rieszPowNorm k q := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by simp [hq_pos]
  have hq_ne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold rieszPowNorm
  refine iSup₂_le fun f hf => ?_
  have hf_ne_top : eLpNorm (⇑f) (ENNReal.ofReal p) volume ≠ ⊤ :=
    (f.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne
  rw [ENNReal.div_le_iff hf hf_ne_top]
  obtain ⟨M, hM0, hM⟩ := rieszPow_norm_le k f
  apply eLpNorm_le_of_dual_schwartz (rieszPow_continuous k f) hM0 hM hpq
  intro g
  rw [integral_rieszPow_mul_eq k f g]
  let g_neg : SchwartzMap ℂ ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) g
  have hg_neg_val : (⇑g_neg : ℂ → ℂ) = fun z => g (-z) := rfl
  have hneg_mp : MeasurePreserving (Neg.neg : ℂ → ℂ) volume volume :=
    Measure.measurePreserving_neg volume
  have hneg_meas : MeasurableEmbedding (Neg.neg : ℂ → ℂ) :=
    (Homeomorph.neg ℂ).measurableEmbedding
  have hg_eLp : eLpNorm (⇑g_neg) (ENNReal.ofReal q) volume = eLpNorm (⇑g) (ENNReal.ofReal q) volume := by
    rw [eLpNorm_eq_eLpNorm' hq_ne0 hq_ne_top, eLpNorm_eq_eLpNorm' hq_ne0 hq_ne_top,
      eLpNorm', eLpNorm', ENNReal.toReal_ofReal hq_pos.le]
    congr 1
    exact hneg_mp.lintegral_comp_emb hneg_meas (fun z => ‖g z‖ₑ ^ q)
  have hRg_eLp : eLpNorm (fun x : ℂ => rieszPow k (⇑g_neg) (-x)) (ENNReal.ofReal q) volume =
      eLpNorm (rieszPow k ⇑g_neg) (ENNReal.ofReal q) volume := by
    rw [eLpNorm_eq_eLpNorm' hq_ne0 hq_ne_top, eLpNorm_eq_eLpNorm' hq_ne0 hq_ne_top,
      eLpNorm', eLpNorm', ENNReal.toReal_ofReal hq_pos.le]
    congr 1
    exact hneg_mp.lintegral_comp_emb hneg_meas (fun z => ‖rieszPow k (⇑g_neg) z‖ₑ ^ q)
  have hholder : ENNReal.ofReal ‖∫ x : ℂ, f x * rieszPow k (fun z : ℂ => g (-z)) (-x)‖ ≤
      eLpNorm (⇑f) (ENNReal.ofReal p) volume *
        eLpNorm (rieszPow k ⇑g_neg) (ENNReal.ofReal q) volume := by
    have hnorm_le : ENNReal.ofReal ‖∫ x : ℂ, f x * rieszPow k (⇑g_neg) (-x)‖ ≤
        ∫⁻ x : ℂ, ‖f x‖ₑ * ‖rieszPow k (⇑g_neg) (-x)‖ₑ := by
      calc ENNReal.ofReal ‖∫ x : ℂ, f x * rieszPow k (⇑g_neg) (-x)‖
          = ‖∫ x : ℂ, f x * rieszPow k (⇑g_neg) (-x)‖ₑ := ofReal_norm _
        _ ≤ ∫⁻ x : ℂ, ‖f x * rieszPow k (⇑g_neg) (-x)‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ x : ℂ, ‖f x‖ₑ * ‖rieszPow k (⇑g_neg) (-x)‖ₑ := by
            congr 1; ext x; exact enorm_mul _ _
    have hRg_cont : Continuous (fun x : ℂ => rieszPow k (⇑g_neg) (-x)) :=
      (rieszPow_continuous k g_neg).comp continuous_neg
    have hL := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
      f.continuous.aestronglyMeasurable.enorm
      hRg_cont.aestronglyMeasurable.enorm
    have hfp : (∫⁻ x : ℂ, ‖f x‖ₑ ^ p) ^ (1 / p) = eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
      rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top, eLpNorm', ENNReal.toReal_ofReal hp_pos.le]
    have hgq : (∫⁻ x : ℂ, ‖rieszPow k (⇑g_neg) (-x)‖ₑ ^ q) ^ (1 / q) =
        eLpNorm (rieszPow k ⇑g_neg) (ENNReal.ofReal q) volume := by
      rw [← hRg_eLp, eLpNorm_eq_eLpNorm' hq_ne0 hq_ne_top, eLpNorm',
        ENNReal.toReal_ofReal hq_pos.le]
    rw [hfp, hgq] at hL
    exact le_trans hnorm_le hL
  have hRg_bound : eLpNorm (rieszPow k ⇑g_neg) (ENNReal.ofReal q) volume ≤
      rieszPowNorm k q * eLpNorm (⇑g) (ENNReal.ofReal q) volume := by
    by_cases hg0 : eLpNorm (⇑g_neg) (ENNReal.ofReal q) volume = 0
    · have hae0 : (⇑g_neg : ℂ → ℂ) =ᵐ[volume] 0 :=
        (eLpNorm_eq_zero_iff g_neg.continuous.aestronglyMeasurable hq_ne0).mp hg0
      have hFg0 : 𝓕 (⇑g_neg) = 0 := by
        ext ζ
        rw [Real.fourier_congr_ae hae0]
        simp [Real.fourier_eq]
      have hRg0 : rieszPow k ⇑g_neg = 0 := by
        unfold rieszPow
        ext x
        rw [hFg0, Real.fourierInv_eq]
        simp
      rw [hRg0, eLpNorm_zero]
      exact zero_le
    · have hg_ne_top : eLpNorm (⇑g_neg) (ENNReal.ofReal q) volume ≠ ⊤ :=
        (g_neg.memLp (ENNReal.ofReal q) volume).eLpNorm_lt_top.ne
      rw [← hg_eLp]
      have hsup : eLpNorm (rieszPow k ⇑g_neg) (ENNReal.ofReal q) volume /
            eLpNorm (⇑g_neg) (ENNReal.ofReal q) volume ≤ rieszPowNorm k q :=
        le_iSup₂ (f := fun (h : SchwartzMap ℂ ℂ) (_ : eLpNorm (⇑h) (ENNReal.ofReal q) volume ≠ 0) =>
          eLpNorm (rieszPow k ⇑h) (ENNReal.ofReal q) volume /
            eLpNorm (⇑h) (ENNReal.ofReal q) volume) g_neg hg0
      exact (ENNReal.div_le_iff hg0 hg_ne_top).mp hsup
  calc ENNReal.ofReal ‖∫ x : ℂ, f x * rieszPow k (fun z : ℂ => g (-z)) (-x)‖
      ≤ eLpNorm (⇑f) (ENNReal.ofReal p) volume *
          eLpNorm (rieszPow k ⇑g_neg) (ENNReal.ofReal q) volume := hholder
    _ ≤ eLpNorm (⇑f) (ENNReal.ofReal p) volume *
          (rieszPowNorm k q * eLpNorm (⇑g) (ENNReal.ofReal q) volume) := by gcongr
    _ = rieszPowNorm k q * eLpNorm (⇑f) (ENNReal.ofReal p) volume *
          eLpNorm (⇑g) (ENNReal.ofReal q) volume := by ring

lemma rieszPowNorm_conjugate_eq (k : ℕ) {p : ℝ} (hp : 1 < p) :
    rieszPowNorm k p = rieszPowNorm k (p / (p - 1)) := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp, by
    have h1 : p - 1 ≠ 0 := by linarith
    have h2 : p ≠ 0 := by linarith
    field_simp
    ring⟩
  exact le_antisymm (rieszPowNorm_le_conjugate k hpq) (rieszPowNorm_le_conjugate k hpq.symm)

end Helpers

/-! ### Main reduction theorem -/

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2109_08369.main := by
  intro h1 h2 k hk
  constructor
  · intro p hp
    rcases eq_or_lt_of_le hp with rfl | hlt
    · exact rieszPowNorm_two k
    · exact le_antisymm (h2 k hk p hlt) (h1 k hk p hlt)
  · intro p hp1 hp2
    set q : ℝ := p / (p - 1)
    have hq2 : 2 < q := by
      dsimp only [q]
      rw [lt_div_iff₀ (by linarith : 0 < p - 1)]
      linarith
    have hqq : q / (q - 1) = p := by
      dsimp only [q]
      have h1 : p - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hq_eq : rieszPowNorm k q = ENNReal.ofReal (gammaRatio k q (q / (q - 1))) :=
      le_antisymm (h2 k hk q hq2) (h1 k hk q hq2)
    rw [rieszPowNorm_conjugate_eq k hp1]
    change rieszPowNorm k q = ENNReal.ofReal (gammaRatio k q p)
    rw [hq_eq, hqq]

end OMA.R_arxiv_2109_08369_R1
