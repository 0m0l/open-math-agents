import Mathlib

/-!
Source: https://mathoverflow.net/questions/439285
Credit: @Kay0k1

Abstract Hodge theory and ellipticity characterization for a 3-term cochain complex
  V0 --d0--> V1 --d1--> V2
of finite-dimensional real inner product spaces with d1 ∘ d0 = 0.
This captures the symbol/Hilbert-complex core underlying generalizations of elliptic
chain complexes (Atiyah-Bott symbol exactness and Bruning-Lesch Hilbert complexes):
defining the Hodge Laplacian Delta1 = d0 ∘ d0* + d1* ∘ d1 on V1, we prove:
1. Harmonic elements satisfy ker Delta1 = ker d1 ⊓ ker d0*.
2. Orthogonal Hodge decomposition: V1 = ker Delta1 ⊔ range d0 ⊔ range d1*, with all three
   summands pairwise orthogonal.
3. Ellipticity equivalence: the symbol complex is exact at V1 (ker d1 = range d0) if and
   only if the Hodge Laplacian Delta1 is injective (equivalently, strictly positive definite).
-/

namespace OMA.S_mo_439285

/-- The Hodge Laplacian at the middle term of a 3-term inner-product cochain complex. -/
noncomputable def hodgeLaplacian
    {V0 V1 V2 : Type*}
    [NormedAddCommGroup V0] [InnerProductSpace ℝ V0] [FiniteDimensional ℝ V0]
    [NormedAddCommGroup V1] [InnerProductSpace ℝ V1] [FiniteDimensional ℝ V1]
    [NormedAddCommGroup V2] [InnerProductSpace ℝ V2] [FiniteDimensional ℝ V2]
    (d0 : V0 →ₗ[ℝ] V1) (d1 : V1 →ₗ[ℝ] V2) : V1 →ₗ[ℝ] V1 :=
  d0.comp (LinearMap.adjoint d0) + (LinearMap.adjoint d1).comp d1

theorem main :
    ∀ {V0 V1 V2 : Type*}
      [NormedAddCommGroup V0] [InnerProductSpace ℝ V0] [FiniteDimensional ℝ V0]
      [NormedAddCommGroup V1] [InnerProductSpace ℝ V1] [FiniteDimensional ℝ V1]
      [NormedAddCommGroup V2] [InnerProductSpace ℝ V2] [FiniteDimensional ℝ V2]
      (d0 : V0 →ₗ[ℝ] V1) (d1 : V1 →ₗ[ℝ] V2),
      d1.comp d0 = 0 →
      let Δ := hodgeLaplacian d0 d1
      (LinearMap.ker Δ = LinearMap.ker d1 ⊓ LinearMap.ker (LinearMap.adjoint d0)) ∧
      (∀ u ∈ LinearMap.ker Δ, ∀ v ∈ LinearMap.range d0, inner ℝ u v = 0) ∧
      (∀ u ∈ LinearMap.ker Δ, ∀ w ∈ LinearMap.range (LinearMap.adjoint d1), inner ℝ u w = 0) ∧
      (∀ v ∈ LinearMap.range d0, ∀ w ∈ LinearMap.range (LinearMap.adjoint d1), inner ℝ v w = 0) ∧
      (LinearMap.ker Δ ⊔ LinearMap.range d0 ⊔ LinearMap.range (LinearMap.adjoint d1) = ⊤) ∧
      (LinearMap.ker d1 = LinearMap.range d0 ↔ Function.Injective Δ) := by
  sorry

end OMA.S_mo_439285
