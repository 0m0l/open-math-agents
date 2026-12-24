import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

/-!
# Chromatic index of uniform hypergraphs: the greedy bound

Source: https://mathoverflow.net/questions/408829
Credit: @yhay81

The question recalls that for a `k`-uniform hypergraph `H` with maximum degree `Δ(H)` one has
`χ'(H) ≤ k (Δ(H) - 1) + 1` by greedily colouring the edges, and asks for better bounds.

Stated here: that greedy bound. A hypergraph is a finite set `H` of edges (finite sets of
vertices), every edge has exactly `k` vertices, and every vertex lies in at most `D` edges
(so `D` is any upper bound for the maximum degree). Then there is a colouring of the edges
with `k * (D - 1) + 1` colours in which any two distinct edges that share a vertex get
different colours.

Not stated here: the question itself (better bounds, Vizing-type results).
-/

namespace OMA.S_mo_408829

/-- A `k`-uniform hypergraph whose vertex degrees are at most `D` has a proper edge colouring
with `k * (D - 1) + 1` colours. -/
theorem main : ∀ (V : Type) [DecidableEq V] (k D : ℕ) (H : Finset (Finset V)),
    (∀ e ∈ H, e.card = k) → (∀ v : V, (H.filter (fun e => v ∈ e)).card ≤ D) →
    ∃ c : Finset V → Fin (k * (D - 1) + 1),
      ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).Nonempty → c e ≠ c f := by
  sorry

end OMA.S_mo_408829
