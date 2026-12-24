import Mathlib

/-!
# Characterising functions of bounded variation by their modulus of continuity

Source: https://mathoverflow.net/questions/331926
Companion details: https://justpaste.it/7eltw

Given an a.e. finite measurable function `f : ℝⁿ → ℝ`, its essential modulus of continuity
`M(f) : ℝⁿ × (0, ∞) → [0, ∞]` is defined by
`M(f)(x, e) = sup_{m(A) = 0} { d ≥ 0 | f(B_d(x) \ A) ⊆ [f(x) - e, f(x) + e] }`.

Question: Can we characterise functions of bounded variation on `ℝⁿ` by the behaviour of `M`?
That is, letting `S` be the set of measurable functions `ℝⁿ → ℝ`, does there exist a subset `V`
of functions `ℝⁿ × (0, ∞) → [0, ∞]` such that every measurable `f : ℝⁿ → ℝ` has bounded variation
if and only if `M(f) ∈ V`?

Conventions:
- `ℝⁿ` is formalized as `EuclideanSpace ℝ (Fin n)` with Lebesgue `MeasureTheory.volume`.
- `HasBoundedVariation` uses the standard distributional total variation on `ℝⁿ` (locally integrable
  functions with finite total variation `|Df|(ℝⁿ) = sup { |∫ f div φ| : φ ∈ C_c¹(ℝⁿ, ℝⁿ), ‖φ‖ ≤ 1 }`).
  Note that constant shifts do not leave this space, ruling out trivial `L¹`-shift counterexamples.
-/

open MeasureTheory

namespace OMA.S_mo_331926

/-- The essential modulus of continuity `M(f)(x, e) ∈ [0, ∞]` of `f : ℝⁿ → ℝ` at `x` and `e > 0`:
`sup { d ≥ 0 | ∃ A, volume A = 0 ∧ f(B_d(x) \ A) ⊆ [f(x) - e, f(x) + e] }`. -/
noncomputable def essModulus {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (e : ℝ) : ENNReal :=
  ⨆ (d : ℝ) (_ : 0 ≤ d)
    (_ : ∃ A : Set (EuclideanSpace ℝ (Fin n)), volume A = 0 ∧
      ∀ y ∈ Metric.ball x d \ A, f y ∈ Set.Icc (f x - e) (f x + e)),
    ENNReal.ofReal d

/-- A function `f : ℝⁿ → ℝ` has bounded variation (finite distributional total variation) if it is
locally integrable and there exists `C : ℝ` such that `|∫ f div φ| ≤ C` for every compactly
supported `C¹` vector field `φ : ℝⁿ → ℝⁿ` satisfying `‖φ(x)‖ ≤ 1` everywhere. -/
def HasBoundedVariation {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable f volume ∧
  ∃ C : ℝ, ∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, ‖φ x‖ ≤ 1) →
    |∫ x, f x * (∑ k : Fin n, fderiv ℝ (fun y => φ y k) x (EuclideanSpace.single k 1))| ≤ C

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ V : Set (EuclideanSpace ℝ (Fin n) × {e : ℝ // 0 < e} → ENNReal),
        ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Measurable f →
          (HasBoundedVariation f ↔ (fun p => essModulus f p.1 p.2.1) ∈ V) := by
  sorry

end OMA.S_mo_331926
