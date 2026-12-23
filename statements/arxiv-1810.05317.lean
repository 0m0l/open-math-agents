import Mathlib

/-!
# Independence equivalence classes of even paths can be arbitrarily large

Source: https://arxiv.org/abs/1810.05317
Credit: @JeremyDevs

The abstract states: "The independence polynomial of a graph is the generating polynomial for the
number of independent sets of each size. Two graphs are said to be independence equivalent if
they have equivalent independence polynomials. We extend previous work by showing that
independence equivalence class of every odd path has size 1, while the class can contain
arbitrarily many graphs for even paths."

This file formalizes the second half of that sentence: for every m there is an even n such that
the independence equivalence class of the path P_n contains at least m pairwise non-isomorphic
graphs. The statements about odd paths (class of size 1), even cycles (classes of size 2, and 3
for C_6) and the cycles C_{p^n} are not part of this statement.

Conventions:
* `indepPoly G` is the independence polynomial: the sum of X^|S| over all independent sets S of G
  (S independent: no two vertices of S are adjacent), with natural number coefficients.
* The path P_n is Mathlib's `SimpleGraph.pathGraph n` on `Fin n`. Independence equivalent graphs
  have the same number of vertices (the coefficient of X), so the graphs of the class are taken
  on the vertex type `Fin n`.
* Pairwise non-isomorphic: there is no graph isomorphism `G i ≃g G j` for i ≠ j.
-/

namespace OMA.S_arxiv_1810_05317

open Polynomial

open Classical in
/-- The independence polynomial of a finite simple graph. -/
noncomputable def indepPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ[X] :=
  ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v),
    X ^ S.card

/-- For every m there is an even n and m pairwise non-isomorphic graphs on n vertices, each
independence equivalent to the path P_n. -/
theorem main : ∀ m : ℕ, ∃ n : ℕ, Even n ∧ ∃ G : Fin m → SimpleGraph (Fin n),
    (∀ i, indepPoly (G i) = indepPoly (SimpleGraph.pathGraph n)) ∧
    ∀ i j, i ≠ j → IsEmpty (G i ≃g G j) := by
  sorry

end OMA.S_arxiv_1810_05317
