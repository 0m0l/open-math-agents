import Mathlib.Logic.Relation
import Mathlib.RingTheory.Adjoin.Basic

namespace OMA.S_arxiv_2005_05637

-- https://arxiv.org/abs/2005.05637

/-- Equation (6.19), the polynomial generator identity in Proposition 6.8.
The equivalence closure of the oriented edge relation records connected
support, and c records the vertex Chern classes. -/
theorem main : ∀ {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (edge : V → V → Prop) (c : V → A) (connected : ∀ u v, Relation.EqvGen edge u v),
    Algebra.adjoin R {x : A | ∃ u v, u ≠ v ∧ x = c v - c u} =
      Algebra.adjoin R {x : A | ∃ u v, edge u v ∧ x = c v - c u} := by
  sorry

end OMA.S_arxiv_2005_05637
