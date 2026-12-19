import Mathlib

/-!
# The Turán problem for graphs with given chromatic number

Source: https://mathoverflow.net/questions/145451
Credit: @bufoproover

For `r ≥ 2` and `t ≥ r + 1`, the source asks for the largest number of
edges in a `K_{r+1}`-free graph on `n` vertices with chromatic number
exactly `t`. Its yes-or-no question is whether the sharp result for `r = 2`
and `t = 3` extends to every `r ≥ 3` for some choice of `t ≥ r + 1`.
([mathoverflow.net](https://mathoverflow.net/questions/145451/the-tur%C3%A1n-problem-for-graphs-with-given-chromatic-number))

The affirmative extension is witnessed by `t = r + 1`. Writing `T_r(n)`
for the complete `r`-partite graph on `n` vertices whose part sizes differ
by at most one, the sharp bound is `e(T_r(n)) - ⌊n/r⌋ + 1` if
`n ≥ 2r + 1`, and `e(T_r(n)) - 2` if `r + 3 ≤ n ≤ 2r`. There are no
admissible graphs for `n < r + 3`. ([arxiv.org](https://arxiv.org/pdf/1409.8665))

Vertices are labeled `0` through `n - 1`. Graphs are simple and undirected,
and each unordered edge is counted once. Freeness means that there is no
clique on `r + 1` vertices. The quotient `n / r` is rounded down. A bound
is sharp if every admissible graph satisfies it and some admissible graph
attains it for the same `r`, `t`, and `n`.
-/

namespace OMA.S_mo_145451

def IsSharpEdgeBound (r t n m : ℕ) : Prop :=
  (∀ G : SimpleGraph (Fin n),
    G.CliqueFree (r + 1) → G.chromaticNumber = (t : ENat) → G.edgeSet.ncard ≤ m) ∧
  (∃ G : SimpleGraph (Fin n),
    G.CliqueFree (r + 1) ∧ G.chromaticNumber = (t : ENat) ∧ G.edgeSet.ncard = m)

theorem main : ∀ r : ℕ, 3 ≤ r →
    ∃ t : ℕ, r + 1 ≤ t ∧
      (∀ n : ℕ, 2 * r + 1 ≤ n →
        IsSharpEdgeBound r t n ((SimpleGraph.turanGraph n r).edgeSet.ncard - n / r + 1)) ∧
      (∀ n : ℕ, r + 3 ≤ n → n ≤ 2 * r →
        IsSharpEdgeBound r t n ((SimpleGraph.turanGraph n r).edgeSet.ncard - 2)) := by
  sorry

end OMA.S_mo_145451
