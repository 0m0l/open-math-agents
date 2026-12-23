import Mathlib

/-!
# Stabilizing a three-term elliptic complex by its cohomology

Source: https://mathoverflow.net/questions/311640
Credit: @marcusbuffett

A three-term complex of the topological vector spaces used for
elliptic complexes, with closed images and finite-dimensional
cohomology, admits a continuous exact extension by finite-dimensional
spaces. Add the middle cohomology to the first term and
the two end cohomology spaces to the middle term. The extended maps
retain the original maps as their corresponding blocks. The first
extended map is injective and the second is surjective.
-/

namespace OMA.S_mo_311640

open LinearMap

theorem main :
    ∀ (E F G : Type) [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
      [Module ℝ E] [Module ℝ F] [Module ℝ G]
      [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
      [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] [IsTopologicalAddGroup G]
      [ContinuousSMul ℝ E] [ContinuousSMul ℝ F] [ContinuousSMul ℝ G]
      [T2Space E] [T2Space F] [T2Space G] [PolynormableSpace ℝ E]
      (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] G),
      Continuous f → Continuous g → IsClosed (range f : Set F) → IsClosed (range g : Set G) →
      (∀ x, g (f x) = 0) →
      let H₀ := ker f
      let H₁ := (ker g) ⧸ (range f).comap (ker g).subtype
      let H₂ := G ⧸ range g
      FiniteDimensional ℝ H₀ → FiniteDimensional ℝ H₁ → FiniteDimensional ℝ H₂ →
        ∃ (d₁ : E × H₁ →ₗ[ℝ] F × (H₀ × H₂)) (d₂ : F × (H₀ × H₂) →ₗ[ℝ] G),
          (∀ x, (d₁ (x, 0)).1 = f x) ∧ (∀ y, d₂ (y, 0) = g y) ∧
          Function.Injective d₁ ∧ Function.Exact d₁ d₂ ∧ Function.Surjective d₂ ∧
          Continuous d₁ ∧ Continuous d₂ := by
  sorry

end OMA.S_mo_311640
