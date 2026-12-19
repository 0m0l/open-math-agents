import Mathlib

namespace OMA.S_mo_54637

abbrev Graph := (V : Type) × SimpleGraph V

structure Invariant where
  val : Graph → ℝ
  iso_eq : ∀ (H J : Graph), (H.2 ≃g J.2) → val H = val J

noncomputable def vertices (H : Graph) : ℕ := Nat.card H.1
noncomputable def edges (H : Graph) : ℕ := Nat.card H.2.edgeSet

def mass {A : Type} [Fintype A] (p : ℝ) (s : Finset A) : ℝ :=
  (1 - p) ^ s.card * p ^ (Fintype.card A - s.card)

noncomputable def acceptedMass {A : Type} [Fintype A]
    (p : ℝ) (draw : Finset A → Graph) (s : Finset A) : ℝ := by
  classical
  exact if (draw s).2.Connected then mass p s else 0

def conditioning {A : Type} [Fintype A] (p : ℝ) (draw : Finset A → Graph)
    (I : Invariant) (f g : ℕ → ℝ) : Prop :=
  let w := acceptedMass p draw
  let Z := ∑ s, w s
  (Z = 0 → ∀ s, (draw s).2.Connected → mass p s = 0) ∧
  (0 < Z →
    (∑ s, w s / Z) = 1 ∧
    (∀ s, 0 < w s / Z → (draw s).2.Connected) ∧
    (∑ s, w s / Z * f (vertices (draw s))) + (∑ s, w s / Z * g (edges (draw s))) ≤
      ∑ s, w s / Z * I.val (draw s))

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : ℝ), 0 ≤ p → p ≤ 1 →
    ∀ (I : Invariant) (f g : ℕ → ℝ),
    (∀ (H : Graph), Finite H.1 → H.2.Connected → f (vertices H) + g (edges H) ≤ I.val H) →
    conditioning p (fun s : Finset V => ⟨s, G.induce (s : Set V)⟩) I f g ∧
    conditioning p (fun s : Finset G.edgeSet =>
      ⟨V, SimpleGraph.fromEdgeSet (Subtype.val '' (s : Set G.edgeSet))⟩) I f g := by
  sorry

end OMA.S_mo_54637
