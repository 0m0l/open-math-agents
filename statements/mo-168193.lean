import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Spaces of distributions with algebraic decay (`mo-168193`)

Formalization of MathOverflow 168193 (*Define the space of distributions with algebraic decay?*):
a tempered distribution `u ∈ 𝓢'(ℝ, ℂ)` is said to have *algebraic decay* if for every Schwartz
test function `f ∈ 𝓢(ℝ, ℂ)`, the convolution `u * f` is smooth and all its derivatives satisfy
a polynomial-type decay bound `‖(u * f)^(n)(t)‖ ≤ C / (1 + |t|^α)` for some `α > 0`.

We formalize this space `IsAlgDecayDist` alongside Schwartz's space of rapidly decreasing
distributions `IsRapidDecayDist` (`𝒪'_C`) and establish:
1. Algebraic and symmetry properties: `IsAlgDecayDist` is a `ℂ`-vector subspace of `𝓢'(ℝ, ℂ)`
   closed under distributional differentiation and translation.
2. Strict inclusion hierarchy `𝒪'_C ⊊ D'_alg ⊊ 𝓢'`: every rapidly decreasing distribution
   (including `δ₀`) has algebraic decay; the Cauchy distribution `cauchyDist` (`(1 + t²)⁻¹`)
   lies in `D'_alg \ 𝒪'_C`; and Lebesgue measure (`1`) lies in `𝓢' \ D'_alg`.
3. Failure of closure under multiplication by `t` (in contrast to `𝒪'_C`): `invSqrtDist`
   (`(√(1 + t²))⁻¹`) has algebraic decay, whereas `t · invSqrtDist` does not.
4. Fourier regularity gain: if a continuous function `g : ℝ → ℂ` decays like
   `C / (1 + |t|^α)` with `α > k + 1`, then `𝓕 g` is `C^k`, bounded, and vanishes at infinity.
5. Sharp Fourier regularity on `D'_alg`: the distributional Fourier transform of `cauchyDist`
   is represented by `ξ ↦ π * exp (-2π |ξ|)`, which is continuous yet not differentiable at `0`.
-/

open MeasureTheory SchwartzMap TemperedDistribution FourierTransform

namespace OMA.S_mo_168193

/-- Reflection-translation `y ↦ f (t - y)` as a continuous linear map on `𝓢(ℝ, ℂ)`. -/
noncomputable def reflectTranslate (t : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz (g := fun y : ℝ => t - y) (K := 1) ℂ (by fun_prop)
    (fun _ _ => by simp [edist_dist, dist_eq_norm, abs_sub_comm])

/-- Translation of a tempered distribution by `h`, given by `⟨τ_h u, f⟩ = ⟨u, y ↦ f (y + h)⟩`. -/
noncomputable def translateDist (h : ℝ) (u : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compSubConstCLM ℂ (-h)) u

/-- Convolution `(u * f)(t) = ⟨u, y ↦ f (t - y)⟩` of a tempered distribution with a Schwartz
test function. -/
noncomputable def distConv (u : 𝓢'(ℝ, ℂ)) (f : 𝓢(ℝ, ℂ)) : ℝ → ℂ :=
  fun t => u (reflectTranslate t f)

/-- A smooth function `g : ℝ → ℂ` has *algebraic decay* if for every `n : ℕ` there exist
`C : ℝ` and `α > 0` such that `‖g^(n)(t)‖ ≤ C / (1 + |t|^α)` for all `t : ℝ`. -/
def HasAlgDecay (g : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧
    ∀ n : ℕ, ∃ C α : ℝ, 0 < α ∧ ∀ t : ℝ, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t| ^ α)

/-- A smooth function `g : ℝ → ℂ` is *rapidly decreasing* (Schwartz) if for all `k, n : ℕ`,
`|t|^k * ‖g^(n)(t)‖` is globally bounded. -/
def IsRapidDecayFun (g : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧
    ∀ k n : ℕ, ∃ C : ℝ, ∀ t : ℝ, |t| ^ k * ‖iteratedDeriv n g t‖ ≤ C

/-- A tempered distribution `u ∈ 𝓢'(ℝ, ℂ)` has *algebraic decay* (`D'_alg`) if `u * f` has
algebraic decay for every `f ∈ 𝓢(ℝ, ℂ)`. -/
def IsAlgDecayDist (u : 𝓢'(ℝ, ℂ)) : Prop :=
  ∀ f : 𝓢(ℝ, ℂ), HasAlgDecay (distConv u f)

/-- A tempered distribution `u ∈ 𝓢'(ℝ, ℂ)` is *rapidly decreasing* (`𝒪'_C`) if `u * f` is
rapidly decreasing for every `f ∈ 𝓢(ℝ, ℂ)`. -/
def IsRapidDecayDist (u : 𝓢'(ℝ, ℂ)) : Prop :=
  ∀ f : 𝓢(ℝ, ℂ), IsRapidDecayFun (distConv u f)

/-- The Cauchy kernel `t ↦ (1 + t²)⁻¹` as a complex-valued function on `ℝ`. -/
noncomputable def cauchyFun (t : ℝ) : ℂ :=
  ((1 + t ^ 2 : ℝ)⁻¹ : ℂ)

/-- The Cauchy kernel viewed as a tempered distribution in `𝓢'(ℝ, ℂ)`. -/
noncomputable def cauchyDist : 𝓢'(ℝ, ℂ) :=
  Function.HasTemperateGrowth.toTemperedDistribution volume (f := cauchyFun) (by
    have h : cauchyFun = fun t : ℝ => (((1 + ‖t‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) := by
      ext t
      simp [cauchyFun, Real.rpow_neg_one]
    rw [h]
    exact Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1)))

/-- The inverse square-root kernel `t ↦ (√(1 + t²))⁻¹` as a complex-valued function on `ℝ`. -/
noncomputable def invSqrtFun (t : ℝ) : ℂ :=
  ((Real.sqrt (1 + t ^ 2))⁻¹ : ℂ)

/-- The inverse square-root kernel viewed as a tempered distribution in `𝓢'(ℝ, ℂ)`. -/
noncomputable def invSqrtDist : 𝓢'(ℝ, ℂ) :=
  Function.HasTemperateGrowth.toTemperedDistribution volume (f := invSqrtFun) (by
    have h : invSqrtFun = fun t : ℝ => (((1 + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      ext t
      have hpos : 0 ≤ 1 + t ^ 2 := by positivity
      simp [invSqrtFun, Real.sqrt_eq_rpow, Real.rpow_neg hpos]
    rw [h]
    exact Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-(1 / 2 : ℝ))))

/-- Main theorem answering MathOverflow 168193 on the space `D'_alg` of tempered distributions
with algebraic decay: vector-space and operator invariance, strict inclusions
`𝒪'_C ⊊ D'_alg ⊊ 𝓢'`, non-closure under multiplication by `t`, Fourier regularity gain from
algebraic decay, and the sharp Fourier transform of `cauchyDist`. -/
theorem main :
    (IsAlgDecayDist 0 ∧
      (∀ u v, IsAlgDecayDist u → IsAlgDecayDist v → IsAlgDecayDist (u + v)) ∧
      (∀ (c : ℂ) u, IsAlgDecayDist u → IsAlgDecayDist (c • u)) ∧
      (∀ u, IsAlgDecayDist u → IsAlgDecayDist (TemperedDistribution.derivCLM ℂ u)) ∧
      (∀ (h : ℝ) u, IsAlgDecayDist u → IsAlgDecayDist (translateDist h u))) ∧
    ((∀ u, IsRapidDecayDist u → IsAlgDecayDist u) ∧
      IsRapidDecayDist (TemperedDistribution.delta 0) ∧
      (IsAlgDecayDist cauchyDist ∧ ¬ IsRapidDecayDist cauchyDist) ∧
      ¬ IsAlgDecayDist (MeasureTheory.volume.toTemperedDistribution (E := ℝ))) ∧
    (IsAlgDecayDist invSqrtDist ∧
      ¬ IsAlgDecayDist
        (TemperedDistribution.smulLeftCLM ℂ (fun t : ℝ => (t : ℂ)) invSqrtDist)) ∧
    (∀ (k : ℕ) (α C : ℝ) (g : ℝ → ℂ),
      (k : ℝ) + 1 < α →
      Continuous g →
      (∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t| ^ α)) →
      ContDiff ℝ (k : ℕ∞) (𝓕 g) ∧
        (∃ M : ℝ, ∀ ξ : ℝ, ‖𝓕 g ξ‖ ≤ M) ∧
        Filter.Tendsto (𝓕 g) (Filter.cocompact ℝ) (nhds 0)) ∧
    ((∀ ξ : ℝ, 𝓕 cauchyFun ξ = ↑(Real.pi * Real.exp (-2 * Real.pi * |ξ|))) ∧
      (∀ f : 𝓢(ℝ, ℂ),
        (𝓕 cauchyDist) f = ∫ ξ : ℝ, f ξ * ↑(Real.pi * Real.exp (-2 * Real.pi * |ξ|))) ∧
      (Continuous (𝓕 cauchyFun) ∧ ¬ DifferentiableAt ℝ (𝓕 cauchyFun) 0)) := by
  sorry

end OMA.S_mo_168193
