import Mathlib

namespace OMA.S_mo_257489

open scoped Manifold
namespace MO257489

abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev S := Metric.sphere (0 : E) 1

/-- Orbit relation of the free isometric action of {I, -I} on the unit 3-sphere.
Its quotient with the quotient topology is the spherical space form RP³. -/
def antipodal : Setoid S where
  r x y := x = y ∨ (y : E) = -(x : E)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (by rw [h, neg_neg])
    · rintro x y z (rfl | h) k
      · exact k
      · rcases k with rfl | k
        · exact Or.inr h
        · exact Or.inl (Subtype.ext (by rw [k, h, neg_neg]))

/-- A convex hypersurface maps onto B. No fiber is a singleton, and all
chords joining points of one fiber lie on lines through a common interior
point (chosen as the coordinate origin). No symmetry of K is required. -/
def ChordCondition (B : Type) [TopologicalSpace B] : Prop :=
  ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ (0 : E) ∈ interior K ∧
    ∃ p : ↥(frontier K) → B, Continuous p ∧ Function.Surjective p ∧
      (∀ x, ∃ y, x ≠ y ∧ p x = p y) ∧
      ∀ x y, p x = p y → ∃ t : ℝ, (y : E) = t • (x : E)

end MO257489

open MO257489

/-- An alternative sufficient condition for ellipticity in MO 257489.
It works for every compact topological four-manifold with boundary, even
without the restrictions on the ambient fundamental group or boundary
prime factors. The conclusion identifies the particular space form. -/
theorem main : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M],
    ChordCondition ↥((𝓡∂ 4).boundary M) →
    Nonempty (↥((𝓡∂ 4).boundary M) ≃ₜ Quotient antipodal) := by sorry

end OMA.S_mo_257489
