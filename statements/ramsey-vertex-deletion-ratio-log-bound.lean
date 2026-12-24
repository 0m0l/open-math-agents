import Mathlib

/-!
# Ramsey number ratios under vertex deletion: is f(n) = O(log n)?

Source: https://arxiv.org/abs/2612.21986 (v1, Section 5, Conjecture 3, f(n) = Θ(log n): its open
upper-bound half, which is the question of the Left to Solve proposal
https://lefttosolve.com/p/ramsey-vertex-deletion-ratio-log-bound)

From Jialin Li and Shuchao Li, Ramsey number ratios under vertex deletion (Section 1 and Section 5):
all graphs are finite and simple, and copies of graphs need not be induced. For a graph `G`, `r(G)`
is its two-colour Ramsey number: the least integer `N` such that every red-blue colouring of the
edges of the complete graph `K_N` contains a monochromatic copy of `G`. For each integer `n ≥ 1`,

  `f(n) = max { r(G) / r(G - v) : |V(G)| = n + 1, v ∈ V(G) }`,

where `G - v` is the graph obtained from `G` by deleting the vertex `v` and all edges incident to
`v`. Problem: determine the asymptotic growth of `f(n)`. In particular, is there an absolute
constant `C > 0` such that `f(n) ≤ C log n` for all sufficiently large `n`? Equivalently, does
deleting a single vertex from an `(n + 1)`-vertex graph decrease its Ramsey number by at most a
multiplicative factor of order `log n` in the worst case? The paper proves
`f(n) = O(log n log log n)` (Theorem 1.1), Wigderson proved `f(n) = Ω(log n)`, and the paper
conjectures `f(n) = Θ(log n)` (Conjecture 3). `main` states the conjectured affirmative answer:
some `C > 0` and `N₀` have `f(n) ≤ C log n` for all `n ≥ N₀`.

Conventions:
- The yes/no question is stated in the affirmative, the answer the paper conjectures (Conjecture 3
  implies it); a disproof of `main` would answer it in the negative.
- A red-blue colouring of the edges of `K_N` is given by its red graph `red : SimpleGraph (Fin N)`;
  its blue edges are those of the complement `redᶜ` (`SimpleGraph.compl_adj`: distinct and not
  red). Every 2-colouring of the edges of `K_N` arises from exactly one such `red`.
- A monochromatic copy of `G` is a not necessarily induced copy of `G` in `red` or in `redᶜ`:
  Mathlib's `SimpleGraph.IsContained`, a `SimpleGraph.Copy` (an injective graph homomorphism).
- `ramseyNumber G` is the `sInf` in `ℕ` of the set of such `N`. By Ramsey's theorem this set is
  nonempty for every finite `G`, so `sInf` is its least element; the junk value `sInf ∅ = 0` does
  not arise for the finite graphs used here.
- Graphs with `n + 1` vertices are taken on the vertex type `Fin (n + 1)`; `r` is invariant under
  graph isomorphism, so this covers every `(n + 1)`-vertex graph. `G - v` is `G.induce {v}ᶜ`, the
  induced subgraph on the other `n` vertices.
- `f n` is the supremum in `ℝ` (`iSup`) of the ratios over the finite, nonempty family of pairs
  `(G, v)`, that is, their maximum. The ratio is real division of the cast Ramsey numbers; for
  `n ≥ 1` the denominator is at least `n ≥ 1` (a copy of `G - v` needs `n` vertices), so no
  division by zero occurs. The value `f 0`, which the source leaves undefined, plays no role.
- `log` is `Real.log`, the natural logarithm. The paper takes logarithms to base 2; the two differ
  by the constant factor `Real.log 2`, which is absorbed into the existential constant `C`.
- For all sufficiently large `n` is `∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ...`.

Not stated here: the lower bound `f(n) = Ω(log n)` (Wigderson's theorem, already known), so only
the open upper-bound half of the Θ form of Conjecture 3 is part of `main`.

Credit: @cenyejinxi
-/

namespace OMA.S_ramsey_vertex_deletion_ratio_log_bound

/-- The two-colour Ramsey number `r(G)`: the least `N` such that for every red-blue colouring of
the edges of `K_N`, given by its red graph `red` on `Fin N` (the blue graph being `redᶜ`), there is
a copy of `G` (not necessarily induced) in `red` or in `redᶜ`. -/
noncomputable def ramseyNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {N : ℕ | ∀ red : SimpleGraph (Fin N), G.IsContained red ∨ G.IsContained redᶜ}

/-- `f n = max { r(G) / r(G - v) : |V(G)| = n + 1, v ∈ V(G) }`, over all graphs `G` on the vertex
type `Fin (n + 1)` and all vertices `v`, where `G - v` is `G.induce {v}ᶜ`. -/
noncomputable def f (n : ℕ) : ℝ :=
  ⨆ (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)),
    (ramseyNumber G : ℝ) / (ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n + 1)))) : ℝ)

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → f n ≤ C * Real.log (n : ℝ) := by
  sorry

end OMA.S_ramsey_vertex_deletion_ratio_log_bound
