import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Separating compact sets by sublattices of nilpotent Lie groups

MathOverflow question 471912
https://mathoverflow.net/questions/471912/lattice-in-a-simply-connected-nilpotent-lie-group
Credit: @deepqntm
-/

namespace OMA.S_mo_471912

open scoped ContDiff Manifold

/-- Can a normal sublattice of a lattice in a simply connected nilpotent Lie
group avoid the nonidentity elements in a compact set? The finite-index
condition interprets the requested subgroup as a sublattice, as in the scaling
example in the source. We use the compact-set formulation from the discussion,
reading the metric as a left-invariant Riemannian distance. Such distances are
proper and can be rescaled to put any compact set in the open unit ball.
Lattices in these Lie groups are discrete and cocompact. -/
theorem main :
    ∀ (n : ℕ) (N : Type*) [Group N] [TopologicalSpace N] [T2Space N]
      [SecondCountableTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
      [LieGroup (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ N]
      [SimplyConnectedSpace N] [Group.IsNilpotent N]
      (Γ : Subgroup N) [DiscreteTopology Γ] [CompactSpace (N ⧸ Γ)]
      (K : Set N), IsCompact K →
        ∃ Γ' : Subgroup Γ, Γ'.Normal ∧ Γ'.FiniteIndex ∧
          ∀ γ : Γ, γ ∈ Γ' → (γ : N) ∈ K → γ = 1 := by
  sorry

end OMA.S_mo_471912
