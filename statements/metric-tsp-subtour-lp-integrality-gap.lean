import Mathlib

/-!
# The 4/3 conjecture for the subtour-elimination LP of metric TSP

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/75a.md (the constant C_75 and
the conjecture C_75 = 4/3 stated there)

In the symmetric metric traveling salesman problem one is given a complete graph `K_n = (V, E)` with a
nonnegative symmetric cost function `c : E → ℝ≥0` satisfying the triangle inequality. For `S ⊆ V`,
`δ(S)` is the set of edges with exactly one endpoint in `S`, and `δ(v) := δ({v})`. `TSP(c)` is the
minimum cost of a Hamiltonian cycle in `K_n`. The subtour-elimination linear program has optimum value
`SEP(c) := min ∑_{e ∈ E} c_e x_e` subject to
`∑_{e ∈ δ(v)} x_e = 2` for all `v ∈ V`, `∑_{e ∈ δ(S)} x_e ≥ 2` for all `∅ ⊊ S ⊊ V`, and `x_e ≥ 0` for
all `e ∈ E`. The constant `C_75 := sup TSP(c) / SEP(c)`, the supremum over all finite metric TSP
instances, is the worst-case integrality gap of this LP. The source records the best established
range `4/3 ≤ C_75 ≤ 3/2 - 2.18 · 10^(-34)` and the long-standing conjecture `C_75 = 4/3`. The Left to
Solve statement of the problem (which adds `n ≥ 3` and restricts the supremum to instances with
`SEP(c) > 0`) asks to determine the exact value of `C_75`, in particular whether `C_75 = 4/3`.

Conventions:
- The question asks to determine `C_75`; `main` states the value the source conjectures,
  `C_75 = 4/3`, as `IsLUB gapRatios (4 / 3)`: `4/3` is the least upper bound of the set of ratios
  `TSP(c) / SEP(c)`. Its first half is the open bound `TSP(c) ≤ (4/3) SEP(c)` for every instance,
  its second half the known lower bound `C_75 ≥ 4/3` (a family of instances with ratios tending to
  `4/3`, Hougardy 2014).
  `IsLUB` is used instead of `sSup` to avoid the junk value `0` that `sSup` gives unbounded sets.
- Vertices are `Fin n` with `n ≥ 3`, as in the Left to Solve statement of the problem; every finite
  instance is isomorphic to one of these. `E` is the edge set of the complete graph
  `⊤ : SimpleGraph (Fin n)`, the unordered pairs `s(u, v)` with `u ≠ v`.
- Costs `c` and LP variables `x` are functions `Sym2 (Fin n) → ℝ`, so symmetry is built in; only their
  values on `E` are constrained or used (a diagonal pair `s(v, v)` is not an edge and enters no sum).
  `c : E → ℝ≥0` is the hypothesis `0 ≤ c e` for `e ∈ E`; the triangle inequality is
  `c s(u, w) ≤ c s(u, v) + c s(v, w)` for pairwise distinct `u, v, w` (with `c s(v, v) = 0` this is a
  pseudometric on `Fin n`; distinct vertices at cost `0` are allowed, as in the source).
- `δ(S)` is `cut n S`, the edges `e` of `K_n` with exactly one vertex of `S` in `e`; `δ(v)` is
  `cut n {v}`. The condition `∅ ⊊ S ⊊ V` is `S.Nonempty ∧ S ≠ Finset.univ`.
- A Hamiltonian cycle is Mathlib's `SimpleGraph.Walk.IsHamiltonianCycle` in `⊤ : SimpleGraph (Fin n)`,
  at any base vertex; its cost is the sum of `c` over its list of edges (a cycle repeats no edge).
- `TSP(c)` and `SEP(c)` are `sInf` of the tour costs and of the LP objective values of feasible `x`.
  For `n ≥ 3` and a metric `c` both sets are nonempty (a Hamiltonian cycle and its incidence vector)
  and bounded below by `0`, and both minima are attained (finitely many tours; the LP optimum over the
  nonempty bounded feasible polytope), so `sInf` is the minimum of the source.
- Instances with `SEP(c) = 0` are excluded from the supremum, as in the Left to Solve statement.

Credit: @cenyejinxi
-/

namespace OMA.S_metric_tsp_subtour_lp_integrality_gap

/-- The edge set `E` of the complete graph `K_n` on `Fin n`: the unordered pairs of distinct
vertices. -/
abbrev completeEdges (n : ℕ) : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset

/-- `δ(S)`: the edges of `K_n` with exactly one endpoint in `S`. -/
def cut (n : ℕ) (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (completeEdges n).filter fun e => (S.filter fun v => v ∈ e).card = 1

/-- A metric cost on `K_n`: nonnegative on every edge and satisfying the triangle inequality.
Symmetry is built in, since `c` is a function of unordered pairs. -/
def IsMetricCost (n : ℕ) (c : Sym2 (Fin n) → ℝ) : Prop :=
  (∀ e ∈ completeEdges n, 0 ≤ c e) ∧
    ∀ u v w : Fin n, u ≠ v → v ≠ w → u ≠ w → c s(u, w) ≤ c s(u, v) + c s(v, w)

/-- `x` is a feasible point of the subtour-elimination LP of `K_n`: `x(δ(v)) = 2` for every vertex
`v`, `x(δ(S)) ≥ 2` for every `∅ ⊊ S ⊊ V`, and `x_e ≥ 0` for every edge `e`. -/
def IsSubtourFeasible (n : ℕ) (x : Sym2 (Fin n) → ℝ) : Prop :=
  (∀ v : Fin n, ∑ e ∈ cut n {v}, x e = 2) ∧
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ ∑ e ∈ cut n S, x e) ∧
    ∀ e ∈ completeEdges n, 0 ≤ x e

/-- `TSP(c)`: the minimum cost of a Hamiltonian cycle in `K_n`, the cost of a cycle being the sum of
the costs of its edges. -/
noncomputable def tsp (n : ℕ) (c : Sym2 (Fin n) → ℝ) : ℝ :=
  sInf {t : ℝ | ∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
    p.IsHamiltonianCycle ∧ t = (p.edges.map c).sum}

/-- `SEP(c)`: the optimum value of the subtour-elimination LP, the minimum of `∑_{e ∈ E} c_e x_e`
over its feasible points `x`. -/
noncomputable def sep (n : ℕ) (c : Sym2 (Fin n) → ℝ) : ℝ :=
  sInf {s : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsSubtourFeasible n x ∧
    s = ∑ e ∈ completeEdges n, c e * x e}

/-- The integrality ratios `TSP(c) / SEP(c)` of all finite metric TSP instances (`K_n` with `n ≥ 3`
and a metric cost `c`) with `SEP(c) > 0`; `C_75` is their supremum. -/
def gapRatios : Set ℝ :=
  {r : ℝ | ∃ n : ℕ, 3 ≤ n ∧ ∃ c : Sym2 (Fin n) → ℝ, IsMetricCost n c ∧ 0 < sep n c ∧
    r = tsp n c / sep n c}

/-- The 4/3 conjecture: `C_75 = 4/3`, i.e. `4/3` is the least upper bound of `gapRatios`. -/
theorem main : IsLUB gapRatios (4 / 3) := by
  sorry

end OMA.S_metric_tsp_subtour_lp_integrality_gap
