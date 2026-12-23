import Mathlib

/-!
# Separation by conjugation-invariant neighborhoods
Source: https://mathoverflow.net/questions/176075

The asker asks whether the set `K` of elements not invariantly separated from
one can contain a nonidentity element while one is isolated in `K`. Yes, even
in a locally compact Hausdorff topological group. The example is a semidirect
product of a compact binary sequence group with a discrete group of shears.

`invariantCore` is the intersection of all closed conjugation-invariant
identity neighborhoods, the equivalent description of `K` in the post. The
statement gives a nonidentity member of that intersection and an identity
neighborhood meeting it in exactly one point. The supplied post has no answers.
-/

namespace OMA.S_mo_176075

open scoped Topology

def invariantCore (G : Type) [Group G] [TopologicalSpace G] : Set G :=
  {x | ∀ S : Set G, IsClosed S → S ∈ 𝓝 (1 : G) →
    (∀ g y : G, y ∈ S → g * y * g⁻¹ ∈ S) → x ∈ S}

theorem main :
    ∃ (G : Type) (groupG : Group G) (topologyG : TopologicalSpace G),
      letI := groupG
      letI := topologyG
      T2Space G ∧ IsTopologicalGroup G ∧ LocallyCompactSpace G ∧
        (∃ x ∈ invariantCore G, x ≠ 1) ∧
        ∃ U : Set G, U ∈ 𝓝 (1 : G) ∧ invariantCore G ∩ U = {1} := by
  sorry

end OMA.S_mo_176075
