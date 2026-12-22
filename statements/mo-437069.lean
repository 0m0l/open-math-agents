import Mathlib

/-!
# Proportion of edges within a fraction of the diameter

Source: https://mathoverflow.net/questions/437069
Credit: @marcusbuffett

The precise reachability question in the post samples a vertex uniformly
and uses graph distance from a fixed vertex. An integer radius covers any
fraction of the diameter by rounding down. The second bound applies when
the number of vertices is `M² * p` and the allowed radius is at most
the base-`l` logarithm of `M`.
-/

namespace OMA.S_mo_437069

open scoped BigOperators

noncomputable def reachedVertices {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w => G.dist v w ≤ r)

theorem main :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ∀ (d : ℕ), G.IsRegularOfDegree d → ∀ (v : V) (r : ℕ),
        (reachedVertices G v r).card ≤ 1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i ∧
        ∀ l M p : ℕ, 2 ≤ l → d = l + 1 → l ^ r ≤ M → Fintype.card V = M ^ 2 * p →
          ((reachedVertices G v r).card : ℝ) / Fintype.card V ≤ 3 / ((M : ℝ) * p) := by
  sorry

end OMA.S_mo_437069
