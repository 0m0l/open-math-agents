import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Order.Filter.Cofinite

/-! Source: https://mathoverflow.net/questions/445103 -/

namespace OMA.S_mo_445103

open Filter Topology

/-- A finite-subset inverse limit has the topology induced by the product of its stages. -/
abbrev Limit {X : Type*} {P : Finset X → Type*} [∀ s, Group (P s)]
    (r : ∀ s t : Finset X, s ⊆ t → P t →* P s) :=
  {a : ∀ s, P s // ∀ s t (h : s ⊆ t), r s t h (a t) = a s}

/-- In the finite-subset inverse-limit construction, omitting the convergence requirement
on assignments to generators fails even for a constant assignment to a nonidentity element
of a discrete target group. -/
theorem main :
    ∀ (X : Type*) [Infinite X] (P : Finset X → Type*)
      [∀ s, Group (P s)] [∀ s, TopologicalSpace (P s)]
      (r : ∀ s t : Finset X, s ⊆ t → P t →* P s)
      (g : X → Limit r),
      (∀ x s, x ∉ s → (g x).val s = 1) →
      let e : Limit r := ⟨fun _ => 1, fun _ _ _ => map_one _⟩
      Tendsto g cofinite (𝓝 e) ∧
        ∀ (H : Type*) [Group H] [TopologicalSpace H] [DiscreteTopology H] (h : H),
          h ≠ 1 →
          ¬ ∃ φ : Limit r → H, Continuous φ ∧ φ e = 1 ∧ ∀ x, φ (g x) = h := by sorry

end OMA.S_mo_445103
