import Mathlib

/-!
# The coarse Halin grid question

Source: https://arxiv.org/abs/2305.07456
Credit: @marcusbuffett

Problem 7.2 in the graph formulation, using graph distance as in Section 1.
The question asks whether an asymptotic minor consisting of countably many
disjoint rays forces an asymptotic half-grid minor in a one-ended graph.

A fat model uses a connected set for each vertex and each edge. An edge set
meets its endpoint sets and is separated from every other part except its
endpoints. If needed an edge set can be replaced by a shortest path between
its endpoint sets inside that edge set. Integer radii suffice for graph
distance. The definition of one-endedness uses equivalence of rays after
deletion of finite vertex sets.
-/

open SimpleGraph

namespace OMA.S_arxiv_2305_07456

def Within {V : Type} (G : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  ∃ w : G.Walk u v, ∀ x ∈ w.support, x ∈ S

def Ray {V : Type} (G : SimpleGraph V) :=
  { r : ℕ → V // Function.Injective r ∧ ∀ i, G.Adj (r i) (r (i+1)) }

def OneEnded {V : Type} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ Nonempty (Ray G) ∧
    ∀ (r s : Ray G) (F : Finset V) (N : ℕ),
      ∃ i ≥ N, ∃ j ≥ N, Within G (F : Set V)ᶜ (r.val i) (s.val j)

structure Pattern where
  Vertex : Type
  Edge : Type
  startVertex : Edge → Vertex
  endVertex : Edge → Vertex

def Pattern.Incident (H : Pattern) : Sum H.Vertex H.Edge → Sum H.Vertex H.Edge → Prop
  | .inl v, .inr e => v = H.startVertex e ∨ v = H.endVertex e
  | .inr e, .inl v => v = H.startVertex e ∨ v = H.endVertex e
  | _, _ => False

structure FatModel {V : Type} (G : SimpleGraph V) (H : Pattern) (k : ℕ) where
  part : Sum H.Vertex H.Edge → Set V
  nonempty : ∀ a, (part a).Nonempty
  connected : ∀ a ⦃x y⦄, x ∈ part a → y ∈ part a → Within G (part a) x y
  source : ∀ e, (part (.inr e) ∩ part (.inl (H.startVertex e))).Nonempty
  target : ∀ e, (part (.inr e) ∩ part (.inl (H.endVertex e))).Nonempty
  separated : ∀ a b, a ≠ b → ¬H.Incident a b →
    ∀ ⦃x y⦄, x ∈ part a → y ∈ part b → ∀ p : G.Walk x y, k ≤ p.length

def AsymptoticMinor {V : Type} (G : SimpleGraph V) (H : Pattern) :=
  ∀ k : ℕ, 0 < k → Nonempty (FatModel G H k)

def Rays : Pattern where
  Vertex := ℕ × ℕ
  Edge := ℕ × ℕ
  startVertex v := v
  endVertex v := (v.1,v.2+1)

def HalfGrid : Pattern where
  Vertex := ℕ × ℕ
  Edge := Bool × ℕ × ℕ
  startVertex e := e.2
  endVertex e := if e.1 then (e.2.1+1,e.2.2) else (e.2.1,e.2.2+1)

theorem main :
  ∀ (V : Type) (G : SimpleGraph V), OneEnded G →
    AsymptoticMinor G Rays → AsymptoticMinor G HalfGrid := by sorry

end OMA.S_arxiv_2305_07456
