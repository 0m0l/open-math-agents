import Mathlib

/-!
# A projection meeting every nonzero projection without commuting with proper ones

Source: https://mathoverflow.net/questions/263449

The question asks whether a projection outside a type II or III von Neumann algebra can
meet all its nonzero projections while commuting with no nonzero proper projection.
The author asks whether the proposed construction works when the algebra has a separating
vector. The candidate is the orthogonal projection onto the complement of its span.

`main` states that this candidate has all the required properties. A disproof would
give an algebra with a separating vector where the proposed construction fails.

Formalization notes

* A Hilbert basis indexed by the naturals expresses countably infinite Hilbert dimension.
  The bounded operators have composition as multiplication and adjoint as star.
* Mathlib models a von Neumann algebra as a unital star subalgebra equal to its
  bicommutant. The type condition
  uses absence of nonzero abelian projections and either finite subprojections of
  nonzero central projections in type II or absence of nonzero finite projections
  in type III.
* A vector is separating when evaluation at it is injective on the algebra. Its
  nonvanishing is implicit for a unital algebra acting on a nonzero space.
* Two projections meet when their ranges have a common nonzero vector.
  The identity is allowed to commute with the candidate and is the only projection in
  the algebra allowed to contain the candidate range.
-/

namespace OMA.S_mo_263449

open Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finiteness of a projection by Murray-von Neumann equivalence. -/
def IsFiniteProjection (R : VonNeumannAlgebra H) (e : H →L[ℂ] H) : Prop :=
  ∀ v ∈ R, star v * v = e → e * (v * star v) = v * star v → v * star v = e

/-- The projection conditions for a von Neumann algebra of type II or of type III. -/
def IsTypeIIorIII (R : VonNeumannAlgebra H) : Prop :=
  (∀ e ∈ R, IsStarProjection e → e ≠ 0 →
    ∃ a ∈ R, ∃ b ∈ R, ¬ Commute (e * a * e) (e * b * e)) ∧
  ((∀ e ∈ R, IsStarProjection e → e ≠ 0 → (∀ a ∈ R, Commute e a) →
    ∃ f ∈ R, IsStarProjection f ∧ f ≠ 0 ∧ e * f = f ∧ IsFiniteProjection R f) ∨
  (∀ e ∈ R, IsStarProjection e → e ≠ 0 → ¬ IsFiniteProjection R e))

theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    Nonempty (HilbertBasis ℕ ℂ H) → ∀ (R : VonNeumannAlgebra H),
    IsTypeIIorIII R → ∀ η : H, Function.Injective (fun a : R => (a : H →L[ℂ] H) η) →
    let p := (ℂ ∙ η)ᗮ.starProjection
    IsStarProjection p ∧ p ∉ R ∧
      (∀ q ∈ R, IsStarProjection q → p.range ≤ q.range → q = 1) ∧
      (∀ q ∈ R, IsStarProjection q → q ≠ 0 →
        ∃ x : H, x ≠ 0 ∧ x ∈ p.range ∧ x ∈ q.range) ∧
      (∀ q ∈ R, IsStarProjection q → q ≠ 0 → q ≠ 1 → ¬ Commute p q) := by
  sorry

end OMA.S_mo_263449
