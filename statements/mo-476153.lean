import Mathlib

namespace OMA.S_mo_476153

/--
MathOverflow 476153, "A C*-algebra with the bidual B(H)"
(https://mathoverflow.net/questions/476153).

Let `H` be a separable Hilbert space and let `A` be a non-unital C*-subalgebra of `B(H)`
such that the second dual `A**` is isomorphic to `B(H)`. Does `A` coincide with the ideal
`K(H)` of compact operators?

Reading choices:
* `A` is a closed non-unital star subalgebra of `H →L[ℂ] H` (`NonUnitalStarSubalgebra`).
* The second dual is written as the Banach double dual `(A →L[ℂ] ℂ) →L[ℂ] ℂ`.
* Mathlib has no C*-algebra structure on that double dual, so the source's `A** ≡ B(H)`
  is read as an isometric isomorphism of Banach spaces (`≃ₗᵢ[ℂ]`). This is the strongest
  reading: a comment on the source notes that even a Banach isometry implies that the
  two von Neumann algebras are isomorphic.
* `K(H)` is `{K : H →L[ℂ] H | IsCompactOperator K}`, and `coincide` is read literally as
  equality of the underlying subsets of `B(H)`.
-/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
      (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)),
      IsClosed (A : Set (H →L[ℂ] H)) →
      (letI : SeminormedAddCommGroup (A →L[ℂ] ℂ) := inferInstance
       letI : NormedSpace ℂ (A →L[ℂ] ℂ) := inferInstance
       Nonempty (((A →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H))) →
      (A : Set (H →L[ℂ] H)) = {K : H →L[ℂ] H | IsCompactOperator K} := by
  sorry

end OMA.S_mo_476153
