import Mathlib

open Classical
open MeasureTheory
open scoped ENNReal

/-!
# Successive minimum spanning trees: the `γ_k = 2k - 1 + o(1)` conjecture

Source: https://arxiv.org/abs/1906.01533 (Svante Janson, Gregory B. Sorkin,
"Successive minimum spanning trees"; journal version in Random Structures &
Algorithms 61 (2022), doi:10.1002/rsa.21047, where the conjecture below is
Conjecture 1.8)
Credit: @tempico

The source states (arXiv abstract, verbatim): "In a complete graph $K_n$ with
edge weights drawn independently from a uniform distribution $U(0,1)$ (or
alternatively an exponential distribution $Exp(1)$), let $T_1$ be the MST (the
spanning tree of minimum weight) and let $T_k$ be the MST after deletion of the
edges of all previous trees $T_i$, $i<k$. We show that each tree's weight
$w(T_k)$ converges in probability to a constant $γ_k$ with
$2k-2\sqrt k < γ_k < 2k+2\sqrt k$, and we conjecture that $γ_k = 2k-1+o(1)$."

`main` below pins that conjecture.  The paper's *theorem* (the per-`k`
convergence in probability of `w(T_k)` to a constant `γ_k` as `n → ∞`) is
background: with it in hand, the conjecture `γ_k = 2k - 1 + o(1)` (as `k → ∞`)
is equivalent to the double-limit form stated here:

for every `ε > 0` there is `K` such that for all `k ≥ K` there is `N` such
that for all `n ≥ N`, `ℙ(|w(T_k) − (2k−1)| > ε) ≤ ε`.

(Indeed, given the per-`k` convergence, the inner `lim_n ℙ(|w(T_k,n) −
(2k−1)| > ε)` exists and equals `0` iff `|γ_k − (2k−1)| ≤ ε`; the outer
`∀ k ≥ K` is exactly `γ_k − (2k−1) → 0` as `k → ∞`.  The `ε/2` bookkeeping is
standard; no content is added or lost by the reformulation.)

Reading notes, so a reviewer can check each choice against the source:

* Model.  `K_n` is the complete graph on `Fin n`; its edges are the pairs
  `i < j`, collected as `Edge n`.  Edge weights are the coordinates of
  `ω : Edge n → ℝ`, and `prob n` is the product of Lebesgue measure
  restricted to `[0,1]` over all edges — i.i.d. `U(0,1)` weights, exactly the
  source's primary model.  (The paper proves its results for `Exp(1)` weights
  as well and states the same conjecture there; we pin the primary `U(0,1)`
  model, as the abstract does.)
* Successive MSTs.  `T 1` is a minimum-weight spanning tree; `T k` is a
  minimum-weight spanning tree of the graph with all edges of `T 1, …, T (k-1)`
  deleted (`usedEdges` tracks the deleted edge set).  A "spanning" tree is a
  tree on the full vertex set `Fin n`: subgraphs of the complete graph on
  `Fin n` span automatically, so `spanningTrees n` = the edge sets `s` whose
  induced `SimpleGraph` is a tree (Mathlib's `SimpleGraph.IsTree`).
* Tie-breaking.  Under the continuous product distribution, ties for minimum
  weight happen with probability `0`, so the source's `T_k` is a.s. unique.
  The definitions nevertheless need a *total* choice function:
  `pickTree` minimizes the lexicographic key `(weight, enc)` (`enc` a
  deterministic natural-number encoding of the edge set) and then takes the
  first candidate in the canonical `Finset.toList` order.  This convention can
  only differ from the source's `T_k` on a null set, so the probability
  statement is unaffected.
* Degenerate cases.  For small `n` the `k`-th successive tree may not exist
  (`pickTree` returns `∅`, of weight `0`).  The conjecture only quantifies
  `n ≥ N` with `N` chosen (implicitly, by whoever proves it) large — at least
  `2k`, so that `k` edge-disjoint spanning trees exist — so the convention is
  invisible to the statement.  `W n ω k` is `w(T_k)` for `k ≥ 1`; `main`
  quantifies `k ≥ K ≥ 1`, never the (shifted) `k = 0` value.
* Measurability.  For fixed `n, k`, `ω ↦ W n ω k` is piecewise linear over
  finitely many Borel cells (one per possible choice sequence of trees), so the
  event in `main` is measurable; `μ s` is defined for all sets anyway, so no
  measurability side condition is needed to read the statement.

Scope note.  The source abstract poses a second conjecture as well: "We
conjecture that the functions `ρ_k` tend to time translations of a single
function, `ρ_k(2k+x) → ρ_∞(x)` as `k → ∞`, uniformly in `x ∈ ℝ`."  Those `ρ_k`
(the limiting rescaled edge-density profiles of the successive Kruskal
forests) are defined only inside the paper body (§5), not in the problem text
reproduced above, so `main` deliberately pins the desk-featured `γ_k`
conjecture — the one the source's own theorem gives the constants for — and
leaves the `ρ_k` conjecture as separate follow-up work rather than guessing a
definition the source does not state here.  (The statement-file format allows
exactly one `main`, so the two conjectures cannot honestly share one file
without importing that extra machinery.)
-/

namespace OMA.S_arxiv_1906_01533

/-- The edges of the complete graph on `Fin n`: pairs `i < j`. -/
def Edge (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

instance Edge.fintype (n : ℕ) : Fintype (Edge n) := Subtype.fintype _

instance Edge.decEq (n : ℕ) : DecidableEq (Edge n) := Subtype.instDecidableEq

/-- The simple graph on `Fin n` whose adjacency is "some selected edge joins
the two vertices".  Edges are undirected: an edge `(i, j)` with `i < j` is
adjacent to both orders. -/
def toGraph (n : ℕ) (s : Finset (Edge n)) : SimpleGraph (Fin n) where
  Adj i j := ∃ e ∈ s, (e.1.1 = i ∧ e.1.2 = j) ∨ (e.1.1 = j ∧ e.1.2 = i)
  symm := ⟨by
    intro a b h
    obtain ⟨e, he, h⟩ := h
    exact ⟨e, he, h.symm⟩⟩
  loopless := ⟨by
    intro a h
    obtain ⟨e, _, h | h⟩ := h
    · have he : e.1.1 < e.1.2 := e.2
      rw [h.1, h.2] at he
      exact lt_irrefl a he
    · have he : e.1.1 < e.1.2 := e.2
      rw [h.1, h.2] at he
      exact lt_irrefl a he⟩

/-- The (edge sets of the) spanning trees of the complete graph `K_n`: subsets
`s` of edges whose induced graph is a tree on `Fin n`.  "Spanning" is automatic
— the vertex type is all of `Fin n`. -/
noncomputable def spanningTrees (n : ℕ) : Finset (Finset (Edge n)) :=
  Finset.univ.filter fun s => (toGraph n s).IsTree

/-- Total weight of an edge set under the weight function `ω`. -/
def weightOf (n : ℕ) (ω : Edge n → ℝ) (s : Finset (Edge n)) : ℝ := ∑ e ∈ s, ω e

/-- A deterministic natural-number encoding of an edge set, used only as the
lexicographic tie-breaker in `pickTree` (see the reading notes: under the
continuous weight distribution ties have probability `0`, so the convention is
invisible to the probability statement). -/
def enc (n : ℕ) (s : Finset (Edge n)) : ℕ :=
  ∑ e ∈ s, 2 ^ ((e.1.1 : ℕ) * n + (e.1.2 : ℕ))

/-- The lexicographic key `(weight, encoding)` of a candidate tree, minimized
by `pickTree`.  `ℝ ×ₗ ℕ` is Mathlib's lexicographic product order: weight
first, the deterministic `enc` encoding only as a tie-breaker. -/
def keyOf (n : ℕ) (ω : Edge n → ℝ) (s : Finset (Edge n)) : ℝ ×ₗ ℕ :=
  (weightOf n ω s, enc n s)

/-- The successive-MST selection: among the spanning trees whose edge set is
disjoint from `used`, take one of minimum lexicographic key `(weight, enc)`,
with remaining ties broken by the canonical `Finset.toList` order.  If no such
tree exists (all edges used up), return `∅`. -/
noncomputable def pickTree (n : ℕ) (ω : Edge n → ℝ) (used : Finset (Edge n)) :
    Finset (Edge n) :=
  let cand := (spanningTrees n).filter fun s => Disjoint s used
  if hc : cand = ∅ then ∅
  else
    let m := (cand.image (keyOf n ω)).min'
      (Finset.image_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hc))
    (cand.filter fun s => keyOf n ω s = m).toList.headD ∅

/-- The set of edges used by the first `i` successive MSTs (`usedEdges 0 = ∅`,
and each step adds the next chosen tree's edges). -/
noncomputable def usedEdges (n : ℕ) (ω : Edge n → ℝ) : ℕ → Finset (Edge n)
  | 0 => ∅
  | (i + 1) => usedEdges n ω i ∪ pickTree n ω (usedEdges n ω i)

/-- `W n ω k` is the weight of the `k`-th successive minimum spanning tree of
`K_n` under the weight function `ω` (`k ≥ 1`; for `k ≥ 1` this is the source's
`w(T_k)`, with `T 1` the MST and `T k` the MST after deleting the edges of all
previous trees).  If the `k`-th tree does not exist, the value is `0` — see the
reading notes; `main` only quantifies `n` beyond an `N` chosen large. -/
noncomputable def W (n : ℕ) (ω : Edge n → ℝ) (k : ℕ) : ℝ :=
  weightOf n ω (pickTree n ω (usedEdges n ω (k - 1)))

/-- The law of the i.i.d. `U(0,1)` edge weights: Lebesgue measure on `[0,1]`,
one independent copy per edge of `K_n`. -/
noncomputable def prob (n : ℕ) : Measure (Edge n → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc 0 1)

/-- **Janson–Sorkin Conjecture 1.8** (`γ_k = 2k − 1 + o(1)` for the successive
minimum spanning trees of the randomly weighted complete graph): for every
`ε > 0`, for all sufficiently large `k`, with probability tending to `1` as
`n → ∞`, the weight of the `k`-th successive MST of `K_n` lies within `ε` of
`2k − 1`.  Together with the source's theorem that `w(T_k)` converges in
probability (as `n → ∞`, for fixed `k`) to a constant `γ_k`, this is exactly
the assertion `γ_k = 2k − 1 + o(1)` as `k → ∞`. -/
theorem main : ∀ ε : ℝ, 0 < ε →
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ((prob n) {ω : Edge n → ℝ | ε < |W n ω k - (2 * (k : ℝ) - 1)|}).toReal ≤ ε := by
  sorry

end OMA.S_arxiv_1906_01533
