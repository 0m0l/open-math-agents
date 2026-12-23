import Mathlib

/-!
# Effective operator H_f for the resolvent function: a variational characterization
Source: https://mathoverflow.net/questions/483720

`H` is a densely defined, nonnegative, self-adjoint operator on a complex Hilbert space `E`, given as a
`LinearPMap` with: dense domain, symmetric, nonnegative, and `1 + H` surjective from the domain onto `E`
(for a nonnegative symmetric operator this is equivalent to self-adjointness).  `B` is the resolvent
`(1 + H)⁻¹` (it is determined by the hypothesis `hB`).  `K` is a finite-dimensional subspace with
orthogonal projection `P`, not assumed to lie in the domain of `H`.

For `f(λ) = (1+λ)⁻¹` the effective operator is `H_f = f⁻¹(P f(H) P) = (P B P)⁻¹ - 1` on `K`.
The theorem says: `P B P` is bijective on `K`; with `y = (1 + H_f) u` (the unique `y ∈ K` with
`P B y = u`), the number `Re ⟨u, (1+H_f) u⟩ = Re ⟨u, y⟩` is the MINIMUM of the form
`x ↦ Re ⟨x, x + H x⟩` over all `x` in the domain of `H` with `P x = u`, and the minimum is attained at
`x = B y`.  Thus `1 + H_f` is the Schur-complement / minimal-energy ("Dirichlet principle") form of `1 + H`
on `K`.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_483720

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : E →ₗ.[ℂ] E), Dense (H.domain : Set E) →
    (∀ x y : H.domain, inner ℂ (H x) (y : E) = inner ℂ (x : E) (H y)) →
    (∀ x : H.domain, 0 ≤ (inner ℂ (x : E) (H x)).re) →
    (∀ v : E, ∃ x : H.domain, (x : E) + H x = v) →
    ∀ (B : E →L[ℂ] E), (∀ v : E, ∃ hv : B v ∈ H.domain, B v + H ⟨B v, hv⟩ = v) →
    ∀ (K : Submodule ℂ E) [FiniteDimensional ℂ K],
    ∀ u ∈ K, ∃ y ∈ K,
      (∀ y' ∈ K, K.starProjection (B y') = u → y' = y) ∧
      K.starProjection (B y) = u ∧
      (∃ x : H.domain, K.starProjection (x : E) = u ∧
        (inner ℂ (x : E) ((x : E) + H x)).re = (inner ℂ u y).re) ∧
      (∀ x : H.domain, K.starProjection (x : E) = u →
        (inner ℂ u y).re ≤ (inner ℂ (x : E) ((x : E) + H x)).re) := by
  sorry

end OMA.S_mo_483720
