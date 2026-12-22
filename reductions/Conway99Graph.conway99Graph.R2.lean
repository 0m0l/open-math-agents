import FormalConjectures.Wikipedia.Conway99Graph
import Mathlib.Tactic

-- Reduction Conway99Graph.conway99Graph.R2 of Conway's 99-graph problem
-- Credit: @zxcipo753

/-!
# Locally-matching upper-bound reduction for Conway's 99-graph problem

Reduces existence of a 99-vertex graph with `λ = 1` and `μ = 2` to:

* `H1`: existence of a 14-regular simple graph on `Fin 99` in which every edge lies in a unique
  triangle (every open neighbourhood is a disjoint union of 7 edges) and every non-adjacent pair
  has at most 2 common neighbours.
* `H2`: the extremal double-counting tightness lemma (`14 * 12 = 84 * 2`): any such graph is
  locally linear and achieves equality (exactly 2 common neighbours) on every non-edge.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R2

open SimpleGraph Conway99Graph

/-- Existence of a 14-regular graph on `Fin 99` with unique common neighbour on every edge
and at most two common neighbours on every non-edge. -/
def H1 : Prop :=
  ∃ G : SimpleGraph (Fin 99),
    (∀ v : Fin 99, (G.neighborSet v).ncard = 14) ∧
    (∀ u v : Fin 99, G.Adj u v → (G.neighborSet u ∩ G.neighborSet v).ncard = 1) ∧
    (∀ u v : Fin 99, u ≠ v → ¬ G.Adj u v → (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 2)

/-- Double-counting tightness: every 14-regular graph on `Fin 99` with `λ = 1` and `μ ≤ 2`
is locally linear and satisfies `μ = 2` on every non-edge. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 99),
    (∀ v : Fin 99, (G.neighborSet v).ncard = 14) →
    (∀ u v : Fin 99, G.Adj u v → (G.neighborSet u ∩ G.neighborSet v).ncard = 1) →
    (∀ u v : Fin 99, u ≠ v → ¬ G.Adj u v → (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 2) →
    G.LocallyLinear ∧ NonEdgesAreDiagonals G

theorem main : H1 → H2 → type_of% @Conway99Graph.conway99Graph := by
  rintro ⟨G, hreg, hlam, hmu⟩ htight
  exact ⟨G, htight G hreg hlam hmu⟩

end OMA.R_Conway99Graph_conway99Graph_R2
