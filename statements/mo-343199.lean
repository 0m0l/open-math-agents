import Mathlib

/-!
Source: https://mathoverflow.net/questions/343199
Credit: @Kay0k1

Dimension zero mapping sets only. Between discrete manifolds open embeddings are exactly injections, giving the underlying morphisms for the trivial rank zero tangential structure. No infinity categorical pullback assertion.
-/

namespace OMA.S_mo_343199

theorem main :
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology X] [DiscreteTopology Y] (f : X → Y),
    Topology.IsOpenEmbedding f ↔ Function.Injective f := by
  sorry

end OMA.S_mo_343199
