import OMAStatements.S_mse_4740065
import Mathlib

/-!
# Conway's 99-graph problem: reduction to a strongly regular graph `srg(99, 14, 1, 2)`

Conway's problem asks for a graph on `99` vertices in which every edge lies in a unique triangle
(Mathlib's `SimpleGraph.LocallyLinear`) and every two non-adjacent vertices have exactly two common
neighbours.

The two conditions are exactly the "`ℓ = 1`" and "`μ = 2`" conditions of a strongly regular graph
with parameters `(99, 14, 1, 2)` (Mathlib's `SimpleGraph.IsSRGWith`).  Conversely, such a graph
automatically satisfies the two stated conditions.

* `H1` is this classical translation, in the direction needed here: every `srg(99, 14, 1, 2)`
  is locally linear, and any two distinct non-adjacent vertices have exactly two common neighbours.
  (Two triangles sharing an edge `ab` would give two common neighbours of the adjacent pair
  `a, b`, contradicting `ℓ = 1`; and `ℓ = 1` gives at least one triangle on every edge.)
* `H2` is the genuinely open core: the existence of a strongly regular graph with parameters
  `(99, 14, 1, 2)`, now in the standard, parameter-explicit form.

The proof of `main` picks the graph given by `H2` and applies `H1` to it.
-/

-- Credit: @longvvy

namespace OMA.R_mse_4740065_R1

open SimpleGraph

/-- A strongly regular graph with parameters `(99, 14, 1, 2)` is locally linear, and any two
distinct non-adjacent vertices have exactly two common neighbours. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 99)) [DecidableRel G.Adj], G.IsSRGWith 99 14 1 2 →
    G.LocallyLinear ∧
      Pairwise fun i j => ¬ G.Adj i j → (G.neighborSet i ∩ G.neighborSet j).ncard = 2

/-- Conway's 99-graph problem in its standard form: there is a strongly regular graph with
parameters `(99, 14, 1, 2)`. -/
def H2 : Prop :=
  ∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), G.IsSRGWith 99 14 1 2

theorem main : H1 → H2 → type_of% @OMA.S_mse_4740065.main := by
  intro h1 h2
  obtain ⟨G, inst, hG⟩ := h2
  exact ⟨G, @h1 G inst hG⟩

end OMA.R_mse_4740065_R1
