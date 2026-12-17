import Mathlib

namespace OMA.S_mo_401325

open scoped Manifold ContDiff

abbrev V := EuclideanSpace ℂ (Fin 2)
abbrev E := ℂ × V
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev O₂ := Plane ≃ₗᵢ[ℝ] Plane
abbrev U₂ := V ≃ₗᵢ[ℂ] V

-- A centered foliation chart with the transverse holonomy in linear coordinates.
def LeafChart {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
    (q : M → B) (x : M) (e : OpenPartialHomeomorph M E) (H : Subgroup U₂) : Prop :=
  e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω M ∧ x ∈ e.source ∧ e x = 0 ∧
  (∃ r : ℝ, 0 < r ∧ e.target = Metric.ball 0 r) ∧
  ∀ a ∈ e.source, ∀ b ∈ e.source,
    q a = q b ↔ ∃ g : H, g.val (e a).2 = (e b).2

-- The product is abstract. Its faithful transverse representation is H.
def LocalGroup (H : Subgroup U₂) : Prop :=
  Finite H ∧ ∃ S T : Subgroup O₂, Nat.card S = Nat.card T ∧ Nonempty (H ≃* (S × T))

-- The quotient projection locally agrees with the projection of a transversal.
def Good {M B : Type} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B]
    (q : M → B) : Prop :=
  ∃ (Y G : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : SecondCountableTopology Y)
    (_ : ChartedSpace V Y) (_ : SimplyConnectedSpace Y)
    (_ : Group G) (_ : TopologicalSpace G) (_ : DiscreteTopology G)
    (_ : MulAction G Y) (_ : ProperSMul G Y) (p : Y → B),
    (∀ g : G, ∀ U : Set Y, IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1) ∧
    Topology.IsQuotientMap p ∧ (∀ y z, p y = p z ↔ ∃ g : G, g • y = z) ∧
    ∀ x : M, ∃ e H, LeafChart q x e H ∧
      ∃ f : OpenPartialHomeomorph V Y, 0 ∈ f.source ∧
        ∀ v ∈ f.source, (0, v) ∈ e.target ∧ p (f v) = q (e.symm (0, v))

-- M is taken connected. The orbifold in question is the leaf space B.
-- Fibers are compact by compactness of M and Hausdorffness of B.
theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
      (B : Type) [TopologicalSpace B] [T2Space B] (q : M → B),
      Continuous q → IsOpenMap q → Function.Surjective q →
      (∀ b, IsConnected (q ⁻¹' {b})) →
      (∃ F : Set B, F.Finite ∧ ∀ x : M, ∃ e H,
        LeafChart q x e H ∧ LocalGroup H ∧ (q x ∈ F ↔ H ≠ ⊥)) →
      Good q := by sorry

end OMA.S_mo_401325
