import Mathlib

namespace OMA.S_mo_472495

/-- If a locally compact, σ-compact Hausdorff topological group `G` acts continuously
on a Hausdorff space `V` and the orbit of `x : V` is locally compact, then the natural
map `G ⧸ Stab_G(x) → Orb_G(x)` is a homeomorphism. -/
theorem main :
    ∀ {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G]
      [TopologicalSpace V] [T2Space V] [MulAction G V] [ContinuousSMul G V]
      (x : V) [LocallyCompactSpace (MulAction.orbit G x)],
      IsHomeomorph (MulAction.orbitEquivQuotientStabilizer G x).symm := by
  sorry

end OMA.S_mo_472495
