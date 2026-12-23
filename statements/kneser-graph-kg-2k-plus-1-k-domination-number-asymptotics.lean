import Mathlib

/-!
# Asymptotics of the domination number of the Kneser graph KG(2k+1, k)

Source: https://arxiv.org/abs/2612.24373 (Yang Huang, Star-complemented families: From local
covers to unions of stars, v1, Question 8.4)

For `k ≥ 1` let `KG(2k+1, k)` be the Kneser graph: its vertices are the `k`-element subsets of
`[2k+1] = {1, …, 2k+1}`, and two of them are adjacent when they are disjoint. A dominating set
of a graph `G` is a set `S` of vertices such that every vertex outside `S` has a neighbour in
`S`, and the domination number `γ(G)` is the minimum size of a dominating set. Put
`γ_k = γ(KG(2k+1, k))`: the least size of a family `𝒟` of `k`-subsets of `[2k+1]` such that
every `k`-subset either belongs to `𝒟` or is disjoint from some member of `𝒟`.

A family `ℱ` of `k`-subsets of `[n]` is star-complemented if, for each `E ∈ ℱ`, the members of
`ℱ` disjoint from `E` are either none or have a common point. For `n = 2k+1` the paper notes
(Observation 7.1 and Section 8) that `ℱ` is star-complemented exactly when the missing `k`-sets,
those not in `ℱ`, dominate `KG(2k+1, k)`; so the minimum number of missing `k`-sets of a
star-complemented family is `γ_k`. Every closed neighbourhood has `k+2` vertices, so
`γ_k ≥ C(2k+1, k)/(k+2)`, with equality if and only if a Steiner system `S(k-1, k, 2k+1)`
exists (Proposition 1.4); the paper also proves `γ_k ≤ 4 C(2k+1, k)/(k+2)`.

**Question 8.4.** Is the minimum number of missing `k`-sets asymptotic to `C(2k+1, k)/(k+2)` as
`k → ∞`, even for values of `k` for which no Steiner system `S(k-1, k, 2k+1)` exists?

In terms of `γ_k`, and in the ratio form used on the problem page: does `(k+2) γ_k / C(2k+1, k)`
tend to `1` as `k → ∞`?

Conventions:
- The source asks a yes/no question and conjectures neither answer; `main` states the
  affirmative answer (a proof of its negation would answer no).
- `[2k+1]` is modelled as `Fin (2 * k + 1) = {0, …, 2k}`; relabelling the ground set does not
  change `γ_k`.
- `kneserGraph n k` has vertex type `{s : Finset (Fin n) // s.card = k}` (the `k`-subsets), and
  `s`, `t` are adjacent iff `s ≠ t` and `Disjoint s.1 t.1`. For `k ≥ 1` disjoint `k`-sets are
  automatically distinct; the clause `s ≠ t` only makes the graph loopless at `k = 0`, and it
  never matters for domination (a vertex outside `S` differs from every member of `S`).
- `IsDominatingSet G S` (for a `Finset S` of vertices) is the paper's definition: every vertex
  not in `S` is adjacent to some vertex of `S`. `dominationNumber G` is the `sInf` of the sizes
  of dominating sets. Here the vertex type is finite and the full vertex set dominates, so the
  set of sizes is nonempty and `sInf` is its minimum (no `sInf ∅ = 0` junk value).
- The paper's `γ_k ∼ C(2k+1, k)/(k+2)` (asymptotic to) is stated in the equivalent ratio form
  used on the problem page, `(k+2) γ_k / C(2k+1, k) → 1`: `Filter.Tendsto` along
  `Filter.atTop` on `ℕ` to `nhds 1`, computed in `ℝ`. Since `C(2k+1, k) ≥ 1` there is no
  division by zero, and this is equivalent to `Asymptotics.IsEquivalent Filter.atTop`.
- `k` ranges over all of `ℕ`, so the limit is over every `k`, including the values for which no
  Steiner system `S(k-1, k, 2k+1)` exists, as the question requires. Where such a system exists
  and `k ≥ 3`, the ratio is exactly `1` (Proposition 1.4), so this is also the same as the limit
  along the `k` with no such system, which include every even `k ≥ 2`. The value at `k = 0`,
  outside the source's range `k ≥ 1`, does not affect the limit.

Not stated here: the proven bounds `C(2k+1, k)/(k+2) ≤ γ_k ≤ 4 C(2k+1, k)/(k+2)`, the
Steiner-system characterization of equality, and Pikhurko's related Turán-system question,
which the source gives as context for the question.

Credit: @cenyejinxi
-/

namespace OMA.S_kneser_graph_kg_2k_plus_1_k_domination_number_asymptotics

/-- The Kneser graph `KG(n, k)`: its vertices are the `k`-element subsets of `Fin n`, and two of
them are adjacent when they are disjoint (and distinct, which is automatic for `k ≥ 1`). -/
def kneserGraph (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} where
  Adj s t := s ≠ t ∧ Disjoint s.1 t.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `S` is a dominating set of `G`: every vertex outside `S` has a neighbour in `S`. -/
def IsDominatingSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∉ S → ∃ u ∈ S, G.Adj v u

/-- The domination number `γ(G)`: the minimum size of a dominating set of `G`. -/
noncomputable def dominationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset V, IsDominatingSet G S ∧ S.card = m}

/-- **Question 8.4 of Huang (arXiv:2612.24373)**, affirmative form: the domination number
`γ_k` of `KG(2k+1, k)` satisfies `(k+2) γ_k / C(2k+1, k) → 1` as `k → ∞`. -/
theorem main :
    Filter.Tendsto
      (fun k : ℕ => ((k : ℝ) + 2) * (dominationNumber (kneserGraph (2 * k + 1) k) : ℝ) /
        ((2 * k + 1).choose k : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_kneser_graph_kg_2k_plus_1_k_domination_number_asymptotics
