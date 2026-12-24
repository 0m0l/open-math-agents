import Mathlib

/-!
# Isomorphism of rooted directed acyclic graphs

Source: https://mathoverflow.net/questions/324223

The incidence construction reduces ordinary graph isomorphism to rooted DAG
isomorphism. Its vertices are a fresh root, the original vertices, and one node
per ordered adjacent pair. It has at most `1 + n + n²` vertices, and every vertex
is reachable from the distinguished root in at most two steps.
-/

namespace OMA.S_mo_324223

abbrev Vertex {V : Type} (G : SimpleGraph V) :=
  Option (V ⊕ {p : V × V // G.Adj p.1 p.2})

def arc {V : Type} (G : SimpleGraph V) : Vertex G → Vertex G → Prop
  | none, some (.inl _) => True
  | some (.inl u), some (.inr p) => u = p.1.1 ∨ u = p.1.2
  | _, _ => False

def level {V : Type} {G : SimpleGraph V} : Vertex G → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr _) => 2

theorem main :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ x y, arc G x y → level x < level y) ∧
      (∀ x, x = none ∨ arc G none x ∨ ∃ y, arc G none y ∧ arc G y x) ∧
      Fintype.card (Vertex G) ≤ 1 + Fintype.card V + Fintype.card V ^ 2) ∧
    (∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W),
      Nonempty (G ≃g H) ↔ ∃ e : Vertex G ≃ Vertex H,
        e none = none ∧ ∀ x y, arc G x y ↔ arc H (e x) (e y)) := by
  sorry

end OMA.S_mo_324223
