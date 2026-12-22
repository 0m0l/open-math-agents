import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Conditional expectation of the degree-correlation ratio in a random graph

Source — https://mathoverflow.net/questions/182290

The three sixfold sums factor into sums over vertex degrees and ordered
edges. A graph with `e` edges has probability `p ^ e * (1 - p) ^ (n.choose 2 - e)`.
The conditional expectation sums only over graphs with nonzero denominator.
The restriction `0 < p < 1` makes the conditioning event possible.
-/

namespace OMA.S_mo_182290

open Filter
open scoped Classical Topology

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

noncomputable def weight {n : ℕ} (p : ℝ) (G : Graph n) : ℝ :=
  p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card)

noncomputable def degree {n : ℕ} (G : Graph n) (i : Fin n) : ℝ :=
  G.degree i

noncomputable def numerator {n : ℕ} (G : Graph n) : ℝ :=
  let d := degree G
  let edgeTerm := ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then d i * d j else 0
  (∑ i : Fin n, d i) * edgeTerm - (∑ i : Fin n, d i ^ 2) ^ 2

noncomputable def denominator {n : ℕ} (G : Graph n) : ℝ :=
  let d := degree G
  (∑ i : Fin n, d i) * (∑ i : Fin n, d i ^ 3) - (∑ i : Fin n, d i ^ 2) ^ 2

noncomputable def expected (n : ℕ) (p : ℝ) (f : Graph n → ℝ) : ℝ :=
  ∑ G : Graph n, weight p G * f G

noncomputable def conditionalRatio (n : ℕ) (p : ℝ) : ℝ :=
  expected n p (fun G => if denominator G ≠ 0 then numerator G / denominator G else 0) /
    expected n p (fun G => if denominator G ≠ 0 then 1 else 0)

theorem main :
    ∀ p : ℝ, 0 < p → p < 1 →
      Tendsto (fun n : ℕ => conditionalRatio n p - expected n p numerator / expected n p denominator)
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_182290
