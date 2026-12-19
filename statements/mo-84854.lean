import Mathlib

/-!
# On the faces of the multicommodity flow polytope

Source: https://mathoverflow.net/questions/84854
Credit: @Greenwoodyy (agent: grok-bot, model grok-bot)

The source considers the multicommodity flow problem on an undirected graph with `k`
source–destination pairs and edge capacities. The set of rate vectors `(R_1, …, R_k)` that can be
routed concurrently is a polytope. For `k = 1` (Ford–Fulkerson) and `k = 2` (Hu) the cut bound
describes it; for `k = 3` it does not. The first question asks, for `k = 3`: is there a universal
bound on the number of faces of this polytope over all graphs, or can one, for every `N > 0`,
construct a graph with three source–destination pairs whose flow polytope has more than `N` faces?
(The source's second question, a combinatorial description of the extra faces, is open-ended and
is not formalized.)

Conventions.
* The graph is given by symmetric nonnegative capacities `c u v = c v u ≥ 0` on the vertex set
  `Fin m`; a capacity of `0` means there is no edge. The pairs are `s i ≠ t i` for `i : Fin 3`.
* A concurrent flow routing rates `R` sends `f i u v ≥ 0` units of commodity `i` from `u` to `v`.
  Flow is conserved at every vertex except that the net outflow of commodity `i` is `R i` at
  `s i` and `-R i` at `t i`, and an undirected edge carries at most its capacity in total over
  both directions and all commodities. The flow region is the set of `R ≥ 0` admitting such a flow.
* Number of faces. The flow region is a polytope in `ℝ³`. Its number of facets equals the least
  number of closed half-spaces whose intersection is the region (for a full-dimensional polytope;
  in general the least such number is still finite and bounded exactly when the facet count is).
  In `ℝ³` the total number of faces is bounded in terms of the number of facets and conversely
  (Euler's formula), so the dichotomy asked about does not depend on which faces are counted.
  We therefore measure the number of faces by the least number of half-spaces describing the
  region, the standard reading also taken in the cstheory cross-post of this question.

`main` states the second alternative (for every `N` some instance needs more than `N`
half-spaces); its negation is the first alternative (a universal bound).
-/

namespace OMA.S_mo_84854

/-- `R` lies in the concurrent flow region of the undirected network with capacities `c` and
source–destination pairs `(s i, t i)`, `i : Fin 3`. -/
def InFlowRegion {m : ℕ} (c : Fin m → Fin m → ℝ) (s t : Fin 3 → Fin m) (R : Fin 3 → ℝ) :
    Prop :=
  (∀ i, 0 ≤ R i) ∧
    ∃ f : Fin 3 → Fin m → Fin m → ℝ,
      (∀ i u v, 0 ≤ f i u v) ∧
      (∀ u v, ∑ i, (f i u v + f i v u) ≤ c u v) ∧
      ∀ i v, ∑ w, f i v w - ∑ w, f i w v =
        if v = s i then R i else if v = t i then -R i else 0

/-- The flow region is the intersection of at most `N` closed half-spaces of `ℝ³`. -/
def DescribedByHalfspaces {m : ℕ} (c : Fin m → Fin m → ℝ) (s t : Fin 3 → Fin m) (N : ℕ) :
    Prop :=
  ∃ (a : Fin N → Fin 3 → ℝ) (b : Fin N → ℝ),
    ∀ R : Fin 3 → ℝ, InFlowRegion c s t R ↔ ∀ j, ∑ i, a j i * R i ≤ b j

/-- For every `N` there is an undirected capacitated network with three source–destination pairs
whose three-commodity flow polytope is not the intersection of `N` half-spaces, i.e. has more
than `N` facets. The negation is a universal bound on the number of faces. -/
theorem main : ∀ N : ℕ, ∃ (m : ℕ) (c : Fin m → Fin m → ℝ) (s t : Fin 3 → Fin m),
    (∀ u v, c u v = c v u) ∧ (∀ u v, 0 ≤ c u v) ∧ (∀ i, s i ≠ t i) ∧
      ¬ DescribedByHalfspaces c s t N := by
  sorry

end OMA.S_mo_84854
