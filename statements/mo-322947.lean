import Mathlib

/-!
# Homogeneous metric spaces as inverse limits

Source <https://mathoverflow.net/questions/322947>

This states the final question about dropping connectedness and sigma compactness
from the inverse limit assertion. Transitivity means that each pair of points
is related by a surjective isometry. The space is nonempty.

A homogeneous manifold is the quotient of a finite-dimensional Hausdorff
second-countable smooth real Lie group by a closed subgroup, with the quotient
topology. The inverse system is a diagram of spaces and continuous maps indexed
by the opposite of a nonempty directed partial order. Its limit is taken in
`TopCat` and identified with the metric space by a homeomorphism.
-/

open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace OMA.S_mo_322947

universe u

def IsHomogeneousManifold {X : Type u} [TopologicalSpace X] : Prop :=
  ∃ (d : ℕ) (L : Type u) (groupL : Group L) (topologyL : TopologicalSpace L),
    letI := groupL
    letI := topologyL
    ∃ charts : ChartedSpace (EuclideanSpace ℝ (Fin d)) L,
      letI := charts
      let model := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      T2Space L ∧ SecondCountableTopology L ∧ IsManifold model ∞ L ∧ LieGroup model ∞ L ∧
        ∃ K : Subgroup L, IsClosed (K : Set L) ∧ Nonempty (X ≃ₜ (L ⧸ K))

theorem main :
    ∀ (X : Type u) [MetricSpace X] [LocallyCompactSpace X]
      [TopologicalSpace.SeparableSpace X] [Nonempty X],
      (∀ x y : X, ∃ e : X ≃ᵢ X, e x = y) →
      ∃ (J : Type u) (orderJ : PartialOrder J),
        letI := orderJ
        Nonempty J ∧ IsDirectedOrder J ∧
          ∃ F : Jᵒᵖ ⥤ TopCat.{u},
            (∀ j, IsHomogeneousManifold (X := F.obj j)) ∧
            Nonempty (X ≃ₜ (limit F : TopCat.{u})) := by sorry

end OMA.S_mo_322947
