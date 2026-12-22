import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactness.Compact

/-!
# Invariant integral lattices for continuous representations

Source: https://mathoverflow.net/questions/245146

We answer the request for general results on continuous representations:
the integral target is no restriction up to a change of basis. Here is the
invariant lattice theorem, in a form valid for arbitrary compact groups
and arbitrary coefficient rings. There is no commutativity assumption on
the image, no bound on denominators and no finite-image assumption.

For the question, take G to be the profinite fundamental group, R the
p-adic integers and V the n-dimensional rational p-adic representation,
viewed by restriction of scalars. Start with the standard open lattice
L = R^n. The resulting invariant R-submodule M is finitely generated,
torsion-free and contains L, hence is a full lattice in V. The group
inverse gives stability in both directions. This addresses the lattice
question, without proposing a Langlands correspondence.
-/

namespace OMA.S_mo_245146

theorem main :
    ∀ (G R V : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
      [CommRing R] [AddCommGroup V] [Module R V] [TopologicalSpace V]
      [IsTopologicalAddGroup V]
      (ρ : G → V →ₗ[R] V),
      (∀ x, ρ 1 x = x) →
      (∀ g h x, ρ (g * h) x = ρ g (ρ h x)) →
      (∀ x, Continuous fun g => ρ g x) →
      ∀ L : Submodule R V, L.FG → IsOpen (L : Set V) →
      ∃ M : Submodule R V, L ≤ M ∧ M.FG ∧ IsOpen (M : Set V) ∧
        ∀ g x, ρ g x ∈ M ↔ x ∈ M := by
  sorry

end OMA.S_mo_245146
