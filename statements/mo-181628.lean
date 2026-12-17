import Mathlib

/-!
# Drift of a random graph $G(n,p)$ with $p=\alpha\ln n/n$

Source: https://mathoverflow.net/questions/181628
Credit: @bufoproover

For every sufficiently large fixed real constant $\alpha$, let $G$ have the
$G(n,p)$ law with $p=\alpha\ln n/n$: the vertices are labelled $0$ through
$n-1$, and each unordered pair of distinct vertices is an edge independently
with probability $p$.

Does the probability tend to one, as the natural number $n$ tends to infinity,
that $G$ is connected and that, simultaneously for every ordered pair of
vertices $(u,v)$ with $2d_G(u,v)\le\operatorname{diam}(G)$, all but at most a
constant number of neighbours of $u$ are at least as far from $v$ as $u$ is?
Here $d_G$ is shortest-path distance and the diameter is the maximum of that
distance. The statement uses the proposed half-diameter cutoff, with equality
included, rather than the fallback of a smaller fraction. The exception bound
may depend on $\alpha$ but not on $n$, the graph, or the pair; the source
suggests 10 as an example rather than requiring that particular bound.

To define the sequence at every natural number, the edge parameter is clipped
to $[0,1]$ using Lean's total real logarithm and division. For each fixed
positive $\alpha$ this leaves the parameter unchanged for all sufficiently
large $n$.
-/

namespace OMA.S_mo_181628

theorem main :
    ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α → ∃ C : ℕ,
      Filter.Tendsto
        (fun n : ℕ =>
          (SimpleGraph.binomialRandom (Fin n)
            (Set.projIcc (0 : ℝ) 1 (by norm_num) (α * Real.log (n : ℝ) / (n : ℝ))))
            {G : SimpleGraph (Fin n) |
              G.Connected ∧
                ∀ u v : Fin n, 2 * G.dist u v ≤ G.diam →
                  Set.ncard {w : Fin n | G.Adj u w ∧ G.dist w v < G.dist u v} ≤ C})
        Filter.atTop (nhds (1 : ENNReal)) := by
  sorry

end OMA.S_mo_181628
