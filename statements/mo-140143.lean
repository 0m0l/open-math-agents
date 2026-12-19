import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Torsion
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Uniquely geodesic models for groups of type F

Source: https://mathoverflow.net/questions/140143
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We take the version in the post where the group has a finite classifying CW complex.
Such a complex has a contractible universal cover. The conclusion
asks for a properly discontinuous, cocompact isometric action on a uniquely geodesic space.
-/

namespace OMA.S_mo_140143

universe u

/-- The group has a classifying CW complex with finitely many cells. -/
def HasFiniteClassifyingSpace (G : Type u) [Group G] : Prop :=
  ∃ (B : Type u) (_ : TopologicalSpace B) (_ : T2Space B) (_ : PathConnectedSpace B)
      (_ : Topology.CWComplex (Set.univ : Set B))
      (_ : Topology.CWComplex.Finite (Set.univ : Set B))
      (b : B) (E : Type u) (_ : TopologicalSpace E) (_ : ContractibleSpace E) (p : E → B),
    IsCoveringMap p ∧ Nonempty (FundamentalGroup B b ≃* G)

/-- There is a unique unit-speed geodesic for each ordered pair of points. -/
def UniquelyGeodesic (X : Type u) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃! γ : Set.Icc (0 : ℝ) (dist x y) → X,
    Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧ γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y

/-- A proper action of a discrete group with a compact set of orbit representatives. -/
def ProperCocompact {G X : Type u} [Group G] [MetricSpace X] (ρ : G →* (X ≃ᵢ X)) : Prop :=
  (∀ K : Set X, IsCompact K → {g : G | (ρ g '' K ∩ K).Nonempty}.Finite) ∧
    ∃ K : Set X, IsCompact K ∧ ⋃ g : G, ρ g '' K = Set.univ

theorem main : ∀ (G : Type u) [Group G] [IsMulTorsionFree G],
    HasFiniteClassifyingSpace G →
    ∃ (X : Type u) (_ : MetricSpace X) (ρ : G →* (X ≃ᵢ X)),
      Nonempty X ∧ UniquelyGeodesic X ∧ ProperCocompact ρ := by
  sorry

end OMA.S_mo_140143
