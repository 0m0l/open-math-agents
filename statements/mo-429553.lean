import Mathlib

/-!
# Length metrics on covering spaces

Source: https://mathoverflow.net/questions/429553 (Sangrok Oh, CC BY-SA).
Credit: @shingokmg

Bridson and Haefliger, *Metric Spaces of Non-Positive Curvature*, I.3.28 and I.3.30(2).
The question asks for a counterexample to the covering criterion when the continuous dependence
of geodesics on their endpoints is dropped, even when the base is locally contractible.

The length of a path is its extended variation. The length-space condition uses approximation
from above, since the distance is already a lower bound for the length of every joining path.
Local unique geodesicity follows Definition I.3.26: there is a ball in which any two points
have a unique ambient geodesic, and its image stays in the ball. The paths in the definition
have been linearly reparameterized onto the unit interval.
-/

namespace OMA.S_mo_429553

/-- The distance between two points can be approached by lengths of paths joining them. -/
def IsLengthSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ γ : Path x y,
    eVariationOn (γ : unitInterval → X) Set.univ ≤ ENNReal.ofReal (dist x y + ε)

/-- A geodesic reparameterized at constant speed on the unit interval. -/
def IsGeodesic {X : Type*} [MetricSpace X] {x y : X} (γ : Path x y) : Prop :=
  ∀ s t : unitInterval, dist (γ s) (γ t) = dist x y * dist s t

/-- Definition I.3.26, with uniqueness among geodesics in the ambient space. -/
def LocallyUniquelyGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ r : ℝ, 0 < r ∧
    ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      ∃ γ : Path y z, IsGeodesic γ ∧ (∀ t, γ t ∈ Metric.ball x r) ∧
        ∀ δ : Path y z, IsGeodesic δ → δ = γ

theorem main :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : MetricSpace Y) (p : Y → X),
      IsLengthSpace X ∧ IsLengthSpace Y ∧ ConnectedSpace X ∧
      LocallyContractibleSpace X ∧ LocallyUniquelyGeodesic X ∧ CompleteSpace Y ∧
      IsLocalHomeomorph p ∧
      (∀ (a b : Y) (γ : Path a b),
        eVariationOn (γ : unitInterval → Y) Set.univ ≤
          eVariationOn (p ∘ (γ : unitInterval → Y)) Set.univ) ∧
      ¬ IsCoveringMap p := by
  sorry

end OMA.S_mo_429553
