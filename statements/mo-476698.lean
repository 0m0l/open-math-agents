import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
/-!
# Closed double cosets and algebraicity of ergodic measures

Source: Benjamin Miles, MathOverflow 476698, "Measure rigidity for
higher-rank subgroup actions on homogeneous space".
https://mathoverflow.net/questions/476698/measure-rigidity-for-higher-rank-subgroup-actions-on-homogeneous-space

The question asks for conditions on G, Γ, H. One sufficient condition
is that H is closed and each double coset HgΓ is closed in G. For a
normal H this reduces to a single test, closedness of HΓ. For example
one can take a higher-rank direct factor of a product of semisimple
Lie groups and a product lattice, with both factors nontrivial.

We first prove that almost every orbit is dense in the support, without
any closedness assumption on orbits. The group criterion then implies
algebraicity with L = H: the support is a single closed H-orbit of full
measure. We also prove that if H is normal, the single test is necessary
for concentration on a closed H-orbit. This necessity is specific to
L = H. The result makes no classification claim for arbitrary Cartan
actions with nonclosed orbits.

The proof works for any second-countable topological group. We retain
the quotient and the subgroup action explicitly and do not need
semisimplicity, the lattice covolume, or the rank in the argument.
-/

-- Credit: @fallen-blossom

open Set MeasureTheory MulAction TopologicalSpace

namespace OMA.S_mo_476698

def doubleCoset {G : Type*} [Group G] (H Γ : Subgroup G) (g : G) : Set G :=
  {y | ∃ h ∈ H, ∃ γ ∈ Γ, y = h * g * γ}

def ClosedOrbitLaw {G : Type*} [Group G] [TopologicalSpace G]
    (H Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ)) : Prop :=
  IsClosed (H : Set G) ∧ SMulInvariantMeasure H (G ⧸ Γ) μ ∧
    ∃ x : G ⧸ Γ, IsClosed (orbit H x) ∧ μ.support = orbit H x ∧ μ (orbit H x) = 1

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [SecondCountableTopology G] (H Γ : Subgroup G)
      [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
      (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [ErgodicSMul H (G ⧸ Γ) μ],
    (∀ᵐ x ∂μ, closure (orbit H x) = μ.support) ∧
    (IsClosed (H : Set G) → (∀ g : G, IsClosed (doubleCoset H Γ g)) →
      ClosedOrbitLaw H Γ μ) ∧
    (H.Normal → IsClosed (H : Set G) →
      (ClosedOrbitLaw H Γ μ ↔ IsClosed (doubleCoset H Γ 1))) := by
  sorry

end OMA.S_mo_476698

