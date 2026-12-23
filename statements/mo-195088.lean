import Mathlib

/-!
Source: https://mathoverflow.net/questions/195088/density-of-restrictions-of-p-harmonic-functions-on-a-hypersurface

For bounded smooth domains `ω, Ω ⊂ ℝⁿ` with `n ≥ 2` and `closure ω ⊂ Ω`, and for
`1 < p < ∞`, are the traces on `∂ω` of weakly p-harmonic functions in `W^{1,p}(Ω)`
dense in `W^{1,p}(ω) / W^{1,p}_0(ω)`?

A finite-dimensional real inner product space represents Euclidean space in its dimension.
A Sobolev function is represented by a pair of representatives of the function and its weak
gradient. Restricted volume makes values outside the domain irrelevant. The last two inequalities
express approximation in the quotient norm: the correction ranges over smooth functions compactly
supported in `ω`, whose Sobolev closure is `W^{1,p}_0(ω)`.
-/

namespace OMA.S_mo_195088

open Set MeasureTheory Filter
open scoped Topology Gradient InnerProductSpace ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def SmoothDomain (U : Set E) : Prop :=
  IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
    ∀ x ∈ frontier U, ∃ f : E → ℝ,
      ContDiffAt ℝ (⊤ : ℕ∞) f x ∧ f x = 0 ∧ fderiv ℝ f x ≠ 0 ∧
        ∀ᶠ y in 𝓝 x, (y ∈ U ↔ f y < 0)

def Test (U : Set E) (φ : E → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

def Sobolev (p : ℝ) (U : Set E) (u : E → ℝ) (g : E → E) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict U) ∧
  MemLp g (ENNReal.ofReal p) (volume.restrict U) ∧
    ∀ (φ : E → ℝ), Test U φ → ∀ v : E,
      (∫ x in U, u x * fderiv ℝ φ x v) =
        -(∫ x in U, ⟪g x, v⟫_ℝ * φ x)

def WeakPHarmonic (p : ℝ) (U : Set E) (g : E → E) : Prop :=
  ∀ φ : E → ℝ, Test U φ →
    (∫ x in U, ⟪‖g x‖ ^ (p - 2) • g x, gradient φ x⟫_ℝ) = 0

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      2 ≤ Module.finrank ℝ E →
      ∀ (ω Ω : Set E), SmoothDomain ω → SmoothDomain Ω → closure ω ⊆ Ω →
      ∀ p : ℝ, 1 < p →
      ∀ (v : E → ℝ) (h : E → E), Sobolev p ω v h →
      ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (u : E → ℝ) (g : E → E) (φ : E → ℝ),
        Sobolev p Ω u g ∧ WeakPHarmonic p Ω g ∧ Test ω φ ∧
        eLpNorm (fun x => v x - u x - φ x) (ENNReal.ofReal p) (volume.restrict ω) < ε ∧
        eLpNorm (fun x => h x - g x - gradient φ x) (ENNReal.ofReal p)
          (volume.restrict ω) < ε := by
  sorry

end OMA.S_mo_195088
