import Mathlib

/-!
# Interchanging integrals and continuous linear forms in RKHS

Source: https://mathoverflow.net/questions/231729
Credit: @marcusbuffett
-/

namespace OMA.S_mo_231729

open scoped BigOperators

open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace

/-- The signed Bochner integral defined using the two positive Jordan parts. -/
noncomputable def signedIntegral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : SignedMeasure X) (f : X → E) : E :=
  (∫ x, f x ∂μ.toJordanDecomposition.posPart) -
    (∫ x, f x ∂μ.toJordanDecomposition.negPart)

/-- Integration against the signed product, expanded in the two Jordan decompositions. -/
noncomputable def signedProductIntegral {X : Type*} [MeasurableSpace X]
    (μ ν : SignedMeasure X) (f : X × X → ℝ) : ℝ :=
  (∫ x, f x ∂(μ.toJordanDecomposition.posPart.prod ν.toJordanDecomposition.posPart)) -
    (∫ x, f x ∂(μ.toJordanDecomposition.posPart.prod ν.toJordanDecomposition.negPart)) -
    ((∫ x, f x ∂(μ.toJordanDecomposition.negPart.prod ν.toJordanDecomposition.posPart)) -
    (∫ x, f x ∂(μ.toJordanDecomposition.negPart.prod ν.toJordanDecomposition.negPart)))

/-- Kernel sections span a dense subspace in the reproducing-kernel Hilbert space.
The real kernel is represented as the inner product of its sections. -/
theorem main : ∀ {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (sectionAt : X → E)
    (hspan : Dense (Submodule.span ℝ (Set.range sectionAt) : Set E))
    (K : X × X → ℝ) (hK : ∀ x y, K (x, y) = ⟪sectionAt x, sectionAt y⟫),
    Measurable K → (∃ M : ℝ, ∀ p, |K p| ≤ M) →
    (∀ (μ : SignedMeasure X), Integrable sectionAt μ.toJordanDecomposition.posPart ∧
      Integrable sectionAt μ.toJordanDecomposition.negPart) ∧
    (∀ (μ ν : SignedMeasure X),
      ⟪signedIntegral μ sectionAt, signedIntegral ν sectionAt⟫ =
        signedIntegral μ (fun x => signedIntegral ν (fun y => K (x, y))) ∧
      signedIntegral μ (fun x => signedIntegral ν (fun y => K (x, y))) =
        signedProductIntegral μ ν K) := by
  sorry

end OMA.S_mo_231729
