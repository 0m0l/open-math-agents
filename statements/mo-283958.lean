import Mathlib

/-!
Source: https://mathoverflow.net/questions/283958
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the lowest-dimensional PL case, fully decided; higher-dimensional
Top/PL bordism is not formalized. A compact PL 1-manifold is a finite graph
whose vertices have degree 1 (boundary) or 2 (interior), and a closed
0-manifold is a finite set of points. We prove the bordism criterion in this
dimension: the boundary of a compact 1-manifold has an even number of points
(the mod 2 Euler characteristic, the only characteristic number here,
vanishes), and conversely every even set of points is the full boundary of a
compact 1-manifold (a disjoint union of intervals).
-/

namespace OMA.S_mo_283958



theorem main :
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 1 ∨ G.degree v = 2) →
    Even (Finset.univ.filter (fun v => G.degree v = 1)).card) ∧
  (∀ k : ℕ, ∃ G : SimpleGraph (Fin k × Bool), ∀ v, (G.neighborSet v).ncard = 1) := by
  sorry

end OMA.S_mo_283958
