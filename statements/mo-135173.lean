import Mathlib

/-!
# A compact discrete space is finite

Source: https://mathoverflow.net/questions/135173
Credit: @vince-gonzalez

The post asks whether one can prove that there are only countably many isomorphism classes of
compact Lie groups without going through the classification of simple Lie algebras, noting that
the usual proof reduces first to the connected case and then to the simply connected case.

Formalized here is the finiteness fact that the first of those reductions uses: a compact space
carrying the discrete topology is finite. The group of connected components of a compact Lie group
is compact and discrete, so it is finite, which is what lets the count be reduced to the connected
case.

NOT captured: Lie groups, Lie algebras, connectedness and simply connected covers, Tannaka duality,
categories of representations, the counting of isomorphism classes, and whether the classification
of simple Lie algebras can be avoided.
-/

namespace OMA.S_mo_135173

theorem main : ∀ (G : Type) [TopologicalSpace G] [CompactSpace G] [DiscreteTopology G],
    Finite G := by
  sorry

end OMA.S_mo_135173
