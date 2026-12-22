import Mathlib

namespace OMA.S_mo_297463

theorem main :
    ∀ {G Ghat : Type*} [Group G] [Group Ghat]
      [TopologicalSpace G] [TopologicalSpace Ghat]
      [IsTopologicalGroup G] [IsTopologicalGroup Ghat]
      (f : G →* Ghat),
      Topology.IsInducing f →
      (∀ H : Subgroup G, IsClosed (H : Set G) →
        (H.map f).topologicalClosure.comap f = H) ∧
      (∀ K : Subgroup Ghat, IsClosed (K : Set Ghat) →
        ((K.comap f).map f).topologicalClosure ≤ K) ∧
      (∀ (H : Subgroup G) (K : Subgroup Ghat), IsClosed (K : Set Ghat) →
        ((H.map f).topologicalClosure ≤ K ↔ H ≤ K.comap f)) := by
  sorry

end OMA.S_mo_297463
