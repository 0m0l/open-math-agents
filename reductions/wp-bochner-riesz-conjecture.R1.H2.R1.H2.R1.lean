import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1

/-!
# Bochner–Riesz in dimension `n ≥ 2`: the `L²` case, and the split of the rest

The remaining step asks, for every `n ≥ 2`, `1 < p` and `δ` above the critical index
`n |1/p - 1/2| - 1/2`, for a uniform bound of the Bochner–Riesz operator
`f ↦ 𝓕⁻ ((1 - |ξ|²)₊^δ · 𝓕 f)` on the `L^p` unit sphere of Schwartz functions.

This file proves the case `p = 2` for every dimension and every `δ > 0`, with constant `1`.
The multiplier takes values in `[0, 1]`, so the statement is Plancherel's theorem, but the
operator in the step is the pointwise inverse Fourier *integral* of `m · 𝓕 f`, which is not a
Schwartz function. The proof identifies that integral with the `L²` inverse Fourier transform:
* `integral_smul_fourierInv`: the Fubini pairing `∫ φ · 𝓕⁻ g = ∫ 𝓕⁻ φ · g` for integrable `g`
  and Schwartz `φ`;
* `coeFn_fourierInv_toLp`: for `g ∈ L¹ ∩ L²` the `L²` inverse transform of `g` agrees a.e. with
  the integral `𝓕⁻ g`; both sides define the same tempered distribution, and a locally
  integrable function is determined a.e. by its pairings with compactly supported smooth
  test functions;
* `eLpNorm_fourierInv_mul_le`: hence `‖𝓕⁻ (m · 𝓕 f)‖₂ ≤ ‖f‖₂` whenever `|m| ≤ 1`.

The cases `p ≠ 2` are split along the known/open line:
* `H1`: the plane, `n = 2`, every `p ≠ 2` (the Carleson–Sjölin theorem);
* `H2`: `n ≥ 3` and `1 < p < 2`;
* `H3`: `n ≥ 3` and `2 < p` (dual to `H2`).
-/

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

namespace OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1_H2_R1

/-- Pairing identity for the inverse Fourier integral of an integrable function. -/
private theorem integral_smul_fourierInv {n : ℕ} (g : (EuclideanSpace ℝ (Fin n)) → ℂ) (hg : Integrable g)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    ∫ x, φ x • (𝓕⁻ g) x = ∫ ξ, (𝓕⁻ (φ : (EuclideanSpace ℝ (Fin n)) → ℂ)) ξ • g ξ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (L := -(innerₗ (EuclideanSpace ℝ (Fin n)))) Real.continuous_fourierChar
    (by
      have hc : Continuous fun p : (EuclideanSpace ℝ (Fin n)) × (EuclideanSpace ℝ (Fin n)) => -(inner ℝ p.1 p.2) := continuous_inner.neg
      simpa using hc) hg φ.integrable
  have e1 : ∀ k : (EuclideanSpace ℝ (Fin n)) → ℂ, VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ (EuclideanSpace ℝ (Fin n)))) k = 𝓕⁻ k := by
    intro k; funext w; rw [Real.fourierInv_eq, VectorFourier.fourierIntegral]; simp
  have e2 : ∀ k : (EuclideanSpace ℝ (Fin n)) → ℂ, VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ (EuclideanSpace ℝ (Fin n)))).flip k = 𝓕⁻ k := by
    intro k; funext w; rw [Real.fourierInv_eq, VectorFourier.fourierIntegral]; simp [real_inner_comm]
  rw [e1, e2] at h
  simp only [smul_eq_mul] at h ⊢
  calc ∫ x, φ x * 𝓕⁻ g x = ∫ x, 𝓕⁻ g x * φ x := by congr 1; funext x; ring
    _ = ∫ x, g x * 𝓕⁻ (⇑φ) x := h
    _ = _ := by congr 1; funext x; ring

/-- For `g ∈ L¹ ∩ L²`, the `L²` inverse Fourier transform agrees a.e. with the integral one. -/
private theorem coeFn_fourierInv_toLp {n : ℕ} (g : (EuclideanSpace ℝ (Fin n)) → ℂ) (hg : Integrable g) (hg2 : MemLp g 2) :
    (((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : (EuclideanSpace ℝ (Fin n)) → ℂ)) =ᵐ[volume] 𝓕⁻ g := by
  set G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := hg2.toLp g with hGdef
  have key : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      ∫ x, φ x • ((𝓕⁻ G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : (EuclideanSpace ℝ (Fin n)) → ℂ) x =
        ∫ x, φ x • (𝓕⁻ g) x := by
    intro φ
    rw [← Lp.toTemperedDistribution_apply, ← Lp.fourierInv_toTemperedDistribution_eq,
      TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
      integral_smul_fourierInv g hg φ, SchwartzMap.fourierInv_coe]
    apply integral_congr_ae
    filter_upwards [hg2.coeFn_toLp] with x hx
    rw [hx]
  have hHloc : LocallyIntegrable
      (((𝓕⁻ G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : (EuclideanSpace ℝ (Fin n)) → ℂ)) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  have hcont : Continuous (𝓕⁻ g) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 hg)]
    exact BoundedContinuousFunction.continuous _
  refine ae_eq_of_integral_contDiff_smul_eq hHloc hcont.locallyIntegrable ?_
  intro ψ hψ hψc
  have hφc : HasCompactSupport (fun x => (ψ x : ℂ)) := hψc.comp_left Complex.ofReal_zero
  have hφd : ContDiff ℝ (⊤ : ℕ∞) (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have := key (hφc.toSchwartzMap hφd)
  simp only [HasCompactSupport.toSchwartzMap_toFun] at this
  simpa only [Complex.real_smul, smul_eq_mul] using this

private theorem eLpNorm_fourier_schwartz {n : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    eLpNorm (⇑(𝓕 f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)) 2 volume = eLpNorm (f : (EuclideanSpace ℝ (Fin n)) → ℂ) 2 volume := by
  have h := SchwartzMap.norm_fourier_toL2_eq f
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h
  have h1 : eLpNorm (⇑(𝓕 f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)) 2 volume ≠ ⊤ :=
    (SchwartzMap.memLp (𝓕 f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) 2 volume).eLpNorm_ne_top
  have h2 : eLpNorm (f : (EuclideanSpace ℝ (Fin n)) → ℂ) 2 volume ≠ ⊤ := (SchwartzMap.memLp f 2 volume).eLpNorm_ne_top
  exact (ENNReal.toReal_eq_toReal_iff' h1 h2).1 h

/-- Plancherel bound: a Fourier multiplier of modulus at most one is `L²`-contractive on
Schwartz functions, with the inverse transform taken as the pointwise integral. -/
private theorem eLpNorm_fourierInv_mul_le {n : ℕ} (m : (EuclideanSpace ℝ (Fin n)) → ℝ) (hm : Measurable m) (hm1 : ∀ ξ, |m ξ| ≤ 1)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) => ((m ξ : ℝ) : ℂ) * 𝓕 (f : (EuclideanSpace ℝ (Fin n)) → ℂ) ξ)) 2 volume ≤
      eLpNorm (f : (EuclideanSpace ℝ (Fin n)) → ℂ) 2 volume := by
  set g : (EuclideanSpace ℝ (Fin n)) → ℂ := fun ξ => ((m ξ : ℝ) : ℂ) * 𝓕 (f : (EuclideanSpace ℝ (Fin n)) → ℂ) ξ with hgdef
  have hF : 𝓕 (f : (EuclideanSpace ℝ (Fin n)) → ℂ) = ⇑(𝓕 f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) := (SchwartzMap.fourier_coe f).symm
  have hbound : ∀ ξ, ‖g ξ‖ ≤ ‖(𝓕 f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) ξ‖ := by
    intro ξ
    simp only [hgdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, hF]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm1 ξ)
  have hmeas : AEStronglyMeasurable g volume := by
    simp only [hgdef, hF]
    exact ((Complex.measurable_ofReal.comp hm).mul
      (𝓕 f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ).continuous.measurable).aestronglyMeasurable
  have hg1 : Integrable g := (𝓕 f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ).integrable.mono hmeas (ae_of_all _ hbound)
  have hg2 : MemLp g 2 := MemLp.of_le ((𝓕 f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ).memLp 2) hmeas (ae_of_all _ hbound)
  set G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := hg2.toLp g with hGdef
  have hn : ‖(𝓕⁻ G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))‖ = ‖G‖ := by
    rw [← Lp.norm_fourier_eq, FourierInvPair.fourier_fourierInv_eq]
  have hplanch := eLpNorm_fourier_schwartz f
  calc eLpNorm (𝓕⁻ g) 2 volume
      = eLpNorm (((𝓕⁻ G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : (EuclideanSpace ℝ (Fin n)) → ℂ)) 2 volume :=
        eLpNorm_congr_ae (coeFn_fourierInv_toLp g hg1 hg2).symm
    _ = ‖(𝓕⁻ G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))‖ₑ := (Lp.enorm_def _).symm
    _ = ‖G‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, hn]
    _ = eLpNorm g 2 volume := by rw [Lp.enorm_def]; exact eLpNorm_congr_ae hg2.coeFn_toLp
    _ ≤ eLpNorm (⇑(𝓕 f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)) 2 volume := eLpNorm_mono hbound
    _ = eLpNorm (f : (EuclideanSpace ℝ (Fin n)) → ℂ) 2 volume := hplanch

/-- The Bochner–Riesz multiplier `(1 - |ξ|²)₊^δ` is measurable with values in `[0, 1]`. -/
private theorem br_multiplier (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin n) => (max (1 - ‖ξ‖ ^ 2) 0) ^ δ) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), |(max (1 - ‖ξ‖ ^ 2) 0) ^ δ| ≤ 1 := by
  refine ⟨by fun_prop, fun ξ => ?_⟩
  have h0 : 0 ≤ max (1 - ‖ξ‖ ^ 2) 0 := le_max_right _ _
  have h1 : max (1 - ‖ξ‖ ^ 2) 0 ≤ 1 :=
    max_le (by nlinarith [sq_nonneg ‖ξ‖]) zero_le_one
  rw [abs_of_nonneg (Real.rpow_nonneg h0 δ)]
  exact Real.rpow_le_one h0 h1 hδ.le

/-- The `L²` case: for every dimension and every `δ > 0` the Bochner–Riesz operator does not
increase the `L²` norm of a Schwartz function. -/
theorem bochnerRiesz_L2 (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
      2 volume ≤ eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume :=
  eLpNorm_fourierInv_mul_le _ (br_multiplier n δ hδ).1 (br_multiplier n δ hδ).2 f

/-- The plane: boundedness above the critical index for every `p ≠ 2`
(the Carleson–Sjölin range). -/
def H1 : Prop :=
  ∀ p δ : ℝ, 1 < p → p ≠ 2 → 0 < δ →
    (2 : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ →
    ∃ C : ℕ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ,
      eLpNorm (f : EuclideanSpace ℝ (Fin 2) → ℂ) (ENNReal.ofReal p) volume = 1 →
      eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 2) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin 2) → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)

/-- Dimension at least three, `1 < p < 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p δ : ℝ, 1 < p → p < 2 → 0 < δ →
    (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ →
    ∃ C : ℕ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 →
      eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)

/-- Dimension at least three, `2 < p`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p δ : ℝ, 2 < p → 0 < δ →
    (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ →
    ∃ C : ℕ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 →
      eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)

theorem main : H1 → H2 → H3 → OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn p δ hp hδ hcrit
  rcases lt_trichotomy p 2 with hlt | heq | hgt
  · rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
    · exact h1 p δ hp hlt.ne hδ (by exact_mod_cast hcrit)
    · exact h2 n hn3 p δ hp hlt hδ hcrit
  · subst heq
    refine ⟨1, fun f hf => ?_⟩
    have h2r : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [h2r] at hf ⊢
    have hb := bochnerRiesz_L2 n δ hδ f
    rw [hf] at hb
    simpa using hb
  · rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
    · exact h1 p δ hp hgt.ne' hδ (by exact_mod_cast hcrit)
    · exact h3 n hn3 p δ hgt hδ hcrit

end OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1_H2_R1
