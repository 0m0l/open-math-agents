import Mathlib

/-!
# Normed space between H^{0+} and L^2

Source: https://mathoverflow.net/questions/230285
Credit: @Andyi955

Consider a function `f ∈ L^2(ℝ^3)` and the integrability condition `(*)` on its Fourier transform:

`∫_{ℝ^3} |𝓕 f(ξ)| / (1 + ‖ξ‖^{3/2}) dξ < ∞`.

Every function in the fractional Sobolev space `H^s(ℝ^3)` for `s > 0` satisfies `(*)`.
MathOverflow #230285 asks whether there exists a Banach space `X ⊆ L^2(ℝ^3)` such that:
1. Every `f ∈ X` satisfies condition `(*)`.
2. `H^s(ℝ^3) ⊆ X` for every `s > 0`.
3. One can interpolate between `X` and `L^1(ℝ^3)`.

## Encoding

* `R3` is `EuclideanSpace ℝ (Fin 3)` equipped with Lebesgue measure `MeasureTheory.volume`,
  and `L2R3`, `L1R3` are the complex Lebesgue spaces `Lp ℂ 2 volume` and `Lp ℂ 1 volume` on `R3`.
* `FourierTransform.fourier` on `L2R3` is Mathlib's Plancherel `L^2` Fourier transform
  `MeasureTheory.Lp.fourierTransformₗᵢ` (normalized with `exp(-2πi ⟪x, ξ⟫)`; rescaling the
  frequency variable changes `1 + ‖ξ‖^{3/2}` and `(1 + ‖ξ‖^2)^{s/2}` only up to positive constants,
  leaving both `(*)` and `H^s(ℝ^3)` unchanged).
* `SatisfiesStar f` asserts integrability of `ξ ↦ ‖(𝓕 f) ξ‖ / (1 + ‖ξ‖^(3/2))` on `ℝ^3`,
  which for nonnegative measurable functions is equivalent to finiteness of the integral `(*)`.
* `InSobolevH s f` expresses membership in `H^s(ℝ^3)` via square-integrability of
  `ξ ↦ (1 + ‖ξ‖^2)^(s/2) • (𝓕 f) ξ` (coinciding with `TemperedDistribution.MemSobolev s 2`).
* A Banach space `X ⊆ L^2(ℝ^3)` is encoded as a complex Banach space `X` together with a continuous
  injective `ℂ`-linear embedding `ι : X →L[ℂ] L2R3`.
* Condition (3), interpolation compatibility between `X` and `L^1(ℝ^3)`, is encoded by the standard
  Bergh-Löfström definition of a compatible Banach couple: there exist a Hausdorff topological
  `ℂ`-vector space `V` and continuous injective `ℂ`-linear embeddings `jX : X →L[ℂ] V` and
  `j1 : L1R3 →L[ℂ] V` that agree on the intersection `X ∩ L^1(ℝ^3)` (whenever `ι x` and `g` agree
  almost everywhere on `ℝ^3`, `jX x = j1 g`).
-/

namespace OMA.S_mo_230285

open MeasureTheory

/-- Three-dimensional Euclidean space `ℝ^3`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Complex `L^2(ℝ^3)` with respect to Lebesgue measure. -/
noncomputable abbrev L2R3 : Type := Lp (α := R3) ℂ 2 volume

/-- Complex `L^1(ℝ^3)` with respect to Lebesgue measure. -/
noncomputable abbrev L1R3 : Type := Lp (α := R3) ℂ 1 volume

/-- Condition `(*)` from MathOverflow #230285: `∫_{ℝ^3} |𝓕 f(ξ)| / (1 + ‖ξ‖^{3/2}) dξ < ∞`. -/
def SatisfiesStar (f : L2R3) : Prop :=
  Integrable
    (fun ξ : R3 => ‖(FourierTransform.fourier f : R3 → ℂ) ξ‖ / (1 + ‖ξ‖ ^ ((3 : ℝ) / 2)))
    volume

/-- Membership in the fractional Sobolev space `H^s(ℝ^3)` for `f ∈ L^2(ℝ^3)`:
`ξ ↦ (1 + ‖ξ‖^2)^{s/2} • (𝓕 f)(ξ)` lies in `L^2(ℝ^3)`. -/
def InSobolevH (s : ℝ) (f : L2R3) : Prop :=
  MemLp
    (fun ξ : R3 => ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • (FourierTransform.fourier f : R3 → ℂ) ξ)
    2 volume

/-- **MathOverflow #230285**: There exists a complex Banach space `X` continuously embedded into
`L^2(ℝ^3)` such that every element of `X` satisfies condition `(*)`, every Sobolev space `H^s(ℝ^3)`
(`s > 0`) is contained in `X`, and `(X, L^1(ℝ^3))` forms a compatible Banach couple inside a
Hausdorff topological `ℂ`-vector space (allowing real and complex interpolation between `X` and
`L^1(ℝ^3)`). -/
theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (ι : X →L[ℂ] L2R3),
      Function.Injective ι ∧
      (∀ x : X, SatisfiesStar (ι x)) ∧
      (∀ s : ℝ, 0 < s → ∀ f : L2R3, InSobolevH s f → f ∈ Set.range ι) ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : TopologicalSpace V)
        (_ : T2Space V) (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul ℂ V)
        (jX : X →L[ℂ] V) (j1 : L1R3 →L[ℂ] V),
        Function.Injective jX ∧
        Function.Injective j1 ∧
        (∀ (x : X) (g : L1R3), (ι x : R3 → ℂ) =ᵐ[volume] (g : R3 → ℂ) → jX x = j1 g) := by
  sorry

end OMA.S_mo_230285
