import Mathlib

/-!
# A metric surface with nongroup tangents everywhere

Source: https://mathoverflow.net/questions/32955
Marius Buliga, MathOverflow (2010), CC BY-SA.
Credit: @EHRobinson

Use the compact metric profile convention: the closed radius-r ball,
with distances divided by r and center marked, converges as r tends to
zero to the pointed compact tangent. Compare its underlying metric space
with the closed unit ball about the identity of any left-invariant metric group.
-/

namespace OMA.S_mo_32955

/-- Pointed Gromov–Hausdorff convergence of the rescaled small balls,
expressed using surjective correspondences of arbitrarily small distortion. -/
def TangentProfile {X T : Type} [MetricSpace X] [MetricSpace T]
    (x : X) (o : T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ) (hr : 0 < r), r < δ →
    ∃ R : Metric.closedBall x r → T → Prop,
      R ⟨x, Metric.mem_closedBall_self (le_of_lt hr)⟩ o ∧
      (∀ u, ∃ v, R u v) ∧ (∀ v, ∃ u, R u v) ∧
      ∀ u u' v v', R u v → R u' v' → |dist u u' / r - dist v v'| < ε

def IsGroupUnitBall (T : Type) [MetricSpace T] : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : MetricSpace G),
    (∀ a b c : G, dist (a * b) (a * c) = dist b c) ∧
    Nonempty (T ≃ᵢ Metric.closedBall (1 : G) 1)

theorem main :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nonempty X) (_ : CompleteSpace X)
      (_ : LocallyCompactSpace X) (_ : SecondCountableTopology X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X),
      ∀ x : X, ∃ (T : Type) (_ : MetricSpace T) (_ : CompactSpace T) (o : T),
        TangentProfile x o ∧ ¬ IsGroupUnitBall T := by
  sorry

end OMA.S_mo_32955
