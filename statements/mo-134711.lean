import Mathlib

/-!
# Barnette's conjecture

Source: https://en.wikipedia.org/wiki/Barnette%27s_conjecture · conjectured by D. Barnette (1969);
discussed on MathOverflow (mo-134711).

Conjecture: every 3-connected cubic bipartite planar graph has a Hamiltonian cycle.

Mathlib has no planarity predicate, so `IsPlanar` below is defined as the classical geometric
condition: the graph admits a straight-line drawing in the plane in which distinct edges meet only at
a shared endpoint, and no vertex lies in the relative interior of a non-incident edge.

Credit: @jazspid
-/

namespace OMA.S_mo_134711

open SimpleGraph

/-- A straight-line planar drawing: distinct edges are disjoint except at shared endpoints, and no
vertex lies in the relative interior of a non-incident edge. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ p : V → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
    (∀ (u v : V) (_ : G.Adj u v) (z : EuclideanSpace ℝ (Fin 2)),
      z ∈ openSegment ℝ (p u) (p v) → ∀ w : V, p w ≠ z) ∧
      ∀ (u v x y : V) (_ : G.Adj u v) (_ : G.Adj x y), s(u, v) ≠ s(x, y) →
        ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ openSegment ℝ (p u) (p v) →
          z ∈ openSegment ℝ (p x) (p y) → False

/-- `G` is `k`-vertex-connected: deleting fewer than `k` vertices leaves a preconnected graph (or
the empty graph). -/
def IsKVertexConnected {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card < k →
    (G.induce {v : V | v ∉ (S : Set V)}).Preconnected ∨
      Fintype.card {v : V // v ∉ (S : Set V)} ≤ 1

/-- Barnette's conjecture. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsPlanar G → (∀ v : V, G.degree v = 3) → G.IsBipartite → IsKVertexConnected G 3 →
        ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ p.IsHamiltonian := by
  sorry

end OMA.S_mo_134711
