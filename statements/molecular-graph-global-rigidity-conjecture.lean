import Mathlib

/-!
# The Molecular Global Rigidity Conjecture

Source: T. Jordán and S. Tanigawa, Globally rigid powers of graphs, EGRES TR-2021-05, Section 5,
Conjecture 4, https://egres.elte.hu/tr/egres-21-05.pdf

For a graph G on at least five vertices with minimum degree at least two, the square of G is
globally rigid in R^3 if and only if the square is 4-connected and G is highly 6/5-tree-connected.
Global rigidity of a graph means global rigidity of every generic realisation (Section 2.1).
Highly 6/5-tree-connected means 6|P| - 6 - 5 e(P) ≤ -1 for every partition P of the vertices into
at least two parts (Section 4).
-/

namespace OMA.S_molecular_graph_global_rigidity_conjecture

variable {n : ℕ}

/-- The square of a graph: distinct vertices that are adjacent or have a common neighbour. -/
def square (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v

/-- A realisation in R^3 is generic if its coordinates are algebraically independent over ℚ. -/
def IsGeneric (p : Fin n → EuclideanSpace ℝ (Fin 3)) : Prop :=
  AlgebraicIndependent ℚ fun c : Fin n × Fin 3 => p c.1 c.2

/-- Every realisation with the same edge lengths as a generic one is congruent to it. -/
def IsGloballyRigid (G : SimpleGraph (Fin n)) : Prop :=
  ∀ p q : Fin n → EuclideanSpace ℝ (Fin 3), IsGeneric p →
    (∀ u v, G.Adj u v → dist (q u) (q v) = dist (p u) (p v)) →
    ∀ u v, dist (q u) (q v) = dist (p u) (p v)

/-- At least five vertices, and deleting any three or fewer leaves a connected graph. -/
def IsFourConnected (G : SimpleGraph (Fin n)) : Prop :=
  5 ≤ n ∧ ∀ S : Finset (Fin n), S.card ≤ 3 → (G.induce ((↑S : Set (Fin n))ᶜ)).Connected

open scoped Classical in
/-- The number of edges of `G` that join two different parts of the partition `P`. -/
noncomputable def crossingEdges (G : SimpleGraph (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  (G.edgeFinset.filter fun e => ¬ ∃ X ∈ P.parts, ∀ v ∈ e, v ∈ X).card

/-- Highly 6/5-tree-connected: `5 e(P) ≥ 6 |P| - 5` for every partition with `|P| ≥ 2`. -/
def IsHighlyTreeConnected (G : SimpleGraph (Fin n)) : Prop :=
  ∀ P : Finpartition (Finset.univ : Finset (Fin n)), 2 ≤ P.parts.card →
    6 * P.parts.card ≤ 5 * crossingEdges G P + 5

open scoped Classical in
/-- Molecular Global Rigidity Conjecture. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → (∀ v, 2 ≤ G.degree v) →
      (IsGloballyRigid (square G) ↔
        IsFourConnected (square G) ∧ IsHighlyTreeConnected G) := by
  sorry

end OMA.S_molecular_graph_global_rigidity_conjecture
