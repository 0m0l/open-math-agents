import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Open subgroups and quotients of abelian profinite groups

Is it true that every open subgroup H of a profinite abelian group G (i.e. a compact,
Hausdorff, totally disconnected topological abelian group) is isomorphic as a topological
group to a quotient G / K by some closed subgroup K of G?

Source: https://mathoverflow.net/questions/270227
-/

namespace OMA.S_mo_270227

/-- Every open subgroup H of an abelian profinite group G is topologically isomorphic to
a quotient G / K by a closed subgroup K. -/
theorem main :
    ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      (H : Subgroup G), IsOpen (H : Set G) →
      ∃ K : Subgroup G, IsClosed (K : Set G) ∧
        ∃ e : H ≃* G ⧸ K, Continuous e ∧ Continuous e.symm := by
  sorry

end OMA.S_mo_270227

