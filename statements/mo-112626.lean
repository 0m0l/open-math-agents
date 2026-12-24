import Mathlib

namespace OMA.S_mo_112626

/-!
MathOverflow 112626: 2-Coloring a planar hypergraph
https://mathoverflow.net/questions/112626

A hypergraph `E : Finset (Finset V)` is 2-colorable (has Property B) if there exists a coloring
`c : V → Bool` such that no hyperedge `e ∈ E` is monochromatic.
We prove three fundamental results for 3-uniform hypergraphs:
1. Erdős counting bound: every 3-uniform hypergraph on a finite vertex set `V` with fewer
   than 4 edges (`E.card < 4`) is 2-colorable.
2. Complete 3-uniform hypergraph threshold: the complete 3-uniform hypergraph on `Fin 4`
   is 2-colorable, whereas the complete 3-uniform hypergraph on `Fin 5` is not 2-colorable.
3. The Fano plane (7 vertices, 7 edges of size 3) is not 2-colorable.
-/

def IsTwoColorable {V : Type*} (E : Finset (Finset V)) : Prop :=
  ∃ c : V → Bool, ∀ e ∈ E, ¬ (∀ x ∈ e, c x = true) ∧ ¬ (∀ x ∈ e, c x = false)

def fanoEdges : Finset (Finset (Fin 7)) :=
  { {0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5} }

theorem main :
    (∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
      (∀ e ∈ E, e.card = 3) → E.card < 4 → IsTwoColorable E) ∧
    (IsTwoColorable (Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)))) ∧
    (¬ IsTwoColorable (Finset.powersetCard 3 (Finset.univ : Finset (Fin 5)))) ∧
    (¬ IsTwoColorable fanoEdges) := by
  sorry

end OMA.S_mo_112626
