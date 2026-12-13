import Mathlib

/-!
# Ergodic actions with co-finite stabilizers

Source: https://mathoverflow.net/questions/141131 (Vladimir, 2013-09-03; CC BY-SA).
Credit: @Toolbloxindex

Let a locally compact, second countable group $G$ act measurably on a standard probability space $(X,\nu)$, and assume that $\nu$ is $G$-invariant. Suppose that for $\nu$-almost every $x$, the coset space $G/G_x$ of the stabilizer $G_x$ admits a $G$-invariant probability measure. Does it follow that if $\nu$ is ergodic then it is supported on a $G$-orbit?

Conventions: The group is Hausdorff and carries its Borel σ-algebra. The space is a Mathlib `StandardBorelSpace` with a probability measure, and `MeasurableSMul₂` requires the action to be jointly measurable. Cofiniteness uses the space of left cosets of the Mathlib stabilizer, with its quotient topology, Borel σ-algebra, and left translation action. Invariance and ergodicity use `SMulInvariantMeasure` and `ErgodicSMul`. Supported on an orbit means that almost every point lies in the same `MulAction.orbit`.

Not stated here: The discussion of discrete and Lie groups in the question and the amenable-group observation in the comment.
-/

namespace OMA.S_mo_141131

open MeasureTheory

universe u v

/-- A subgroup is cofinite if its left-coset space admits an invariant Borel probability measure. -/
def IsCofinite {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  letI : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  ∃ ρ : Measure (G ⧸ H), IsProbabilityMeasure ρ ∧ SMulInvariantMeasure G (G ⧸ H) ρ

theorem main :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [SecondCountableTopology G],
      letI : MeasurableSpace G := borel G
      ∀ (X : Type v) [MeasurableSpace X] [StandardBorelSpace X]
        (ν : Measure X) [IsProbabilityMeasure ν] [MulAction G X] [MeasurableSMul₂ G X],
        (SMulInvariantMeasure G X ν →
          ((∀ᵐ x ∂ν, IsCofinite (MulAction.stabilizer G x)) →
            (ErgodicSMul G X ν → ∃ x : X, ∀ᵐ y ∂ν, y ∈ MulAction.orbit G x))) := by
  sorry

end OMA.S_mo_141131
