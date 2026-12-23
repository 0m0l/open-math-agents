import Mathlib

/-!
# High local clustering does not imply positive Euler characteristic for every subgraph

Source: https://mathoverflow.net/questions/302344
Credit: @kent234535

This answers the last question, about inferring the positive Euler characteristic
property from high clustering. The example has at least m+2 neighbors per vertex,
with at most four missing ordered edges between distinct neighbors at each vertex.
The usual local clustering coefficient is therefore at least
1 - 4 / ((m+2)(m+1)). The connected subgraph of Euler characteristic zero is induced.
-/

namespace OMA.S_mo_302344

abbrev Core := Fin 2 × Fin 2
abbrev Vertex (m : ℕ) := Core ⊕ Fin (m + 2)

def euler {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℤ :=
  ∑ s ∈ (Finset.univ : Finset V).powerset,
    if s.Nonempty ∧ (∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b) then
      (-1 : ℤ) ^ (s.card - 1) else 0

def Linked {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x y, Relation.ReflTransGen G.Adj x y

def Induced (m : ℕ) (G : SimpleGraph (Vertex m))
    (H : SimpleGraph Core) : Prop :=
  ∀ a b, H.Adj a b ↔ G.Adj (Sum.inl a) (Sum.inl b)

theorem main : ∀ m : ℕ,
    ∃ (G : SimpleGraph (Vertex m)) (H : SimpleGraph Core)
      (_ : DecidableRel H.Adj),
      Linked G ∧ Linked H ∧ Induced m G H ∧ euler H = 0 ∧
      ∀ v : Vertex m,
        m + 2 ≤ Nat.card {u // G.Adj v u} ∧
        Nat.card {p : Vertex m × Vertex m //
          G.Adj v p.1 ∧ G.Adj v p.2 ∧ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2} ≤ 4 := by
  sorry

end OMA.S_mo_302344
