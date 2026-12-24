import Mathlib

namespace OMA.S_mo_219890

open Filter Topology Manifold
open scoped ContDiff

abbrev Cosets {G : Type*} [Group G] (H : Subgroup G) := Quotient (QuotientGroup.rightRel H)

def coset {G : Type*} [Group G] (H : Subgroup G) (g : G) : Cosets H :=
  Quotient.mk _ g

abbrev EquivariantMaps {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (Y : Type*) [TopologicalSpace Y] [MulAction H Y] :=
  {f : C(G, Y) // ∀ (h : H) (g : G), f (h.val * g) = h • f g}

theorem main : ∀ (n : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
    [CompactSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
    [IsManifold (𝓡 n) ∞ G] [LieGroup (𝓡 n) ∞ G]
    (H : Subgroup G) (_ : IsClosed (H : Set G))
    (Y : Type*) [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y]
    (b : Cosets H → G) (_ : ∀ q, coset H (b q) = q),
    (∀ y : Cosets H → Y,
      (∃! f : EquivariantMaps H Y, ∀ q, f.val (b q) = y q) ↔
      ∀ U : Set Y, IsOpen U →
        IsOpen {g : G | ∃ (q : Cosets H) (h : H), g = h.val * b q ∧ h • y q ∈ U}) ∧
    (∀ (T : Type*) (l : Filter T) (F : T → EquivariantMaps H Y) (f : EquivariantMaps H Y),
      Tendsto F l (𝓝 f) ↔ ∀ K : Set G, IsCompact K → ∀ U : Set Y, IsOpen U →
        (∀ (q : Cosets H) (h : H), h.val * b q ∈ K → h • f.val (b q) ∈ U) →
        ∀ᶠ t in l, ∀ (q : Cosets H) (h : H), h.val * b q ∈ K → h • (F t).val (b q) ∈ U) := by
  sorry

end OMA.S_mo_219890
