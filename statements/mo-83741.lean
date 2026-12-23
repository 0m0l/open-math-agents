import Mathlib

/-!
# Positive presentation deficiency over split square-zero local rings

Source: https://mathoverflow.net/questions/83741/modules-with-first-betti-number-bigger-than-the-second-betti-number

The post asks for equivalent conditions for the number of minimal generators
to exceed the number of minimal relations. In the last author comment it
explicitly permits extra assumptions on the local ring. We treat every
finite-dimensional commutative local algebra over its residue field with
square-zero maximal ideal. The augmentation ε expresses the residue map
over that field. Its kernel is the maximal ideal, since ε is split and
its kernel is square-zero.

Here β₁ and β₂ have the indexing of the source. The maps q and d form
a minimal free presentation: q is onto, range d = ker q, and the kernels
of both free covers lie in the maximal ideal times their free modules
(the coordinatewise residue vanishes). The characterization depends only
on the length of M, the number of generators of M, and the embedding
dimension. For these algebras that length is the dimension over k, and
the embedding dimension is dimₖ ker ε since the maximal ideal squares to
zero.
-/

namespace OMA.S_mo_83741

theorem main : ∀ (k R M : Type) [Field k] [CommRing R] [Algebra k R]
    [FiniteDimensional k R] [AddCommGroup M] [Module R M] [Module k M]
    [IsScalarTower k R M] [FiniteDimensional k M]
    (ε : R →ₐ[k] k)
    (hSquare : ∀ a b : R, ε a = 0 → ε b = 0 → a * b = 0)
    (β₁ β₂ : ℕ) (q : (Fin β₁ → R) →ₗ[R] M)
    (d : (Fin β₂ → R) →ₗ[R] (Fin β₁ → R))
    (hq : Function.Surjective q) (hExact : LinearMap.range d = LinearMap.ker q)
    (hMin₁ : ∀ x, q x = 0 → ∀ i, ε (x i) = 0)
    (hMin₂ : ∀ x, d x = 0 → ∀ i, ε (x i) = 0),
    β₂ < β₁ ↔ Module.finrank k (LinearMap.ker ε.toLinearMap) * β₁ <
      Module.finrank k M := by
  sorry

end OMA.S_mo_83741
