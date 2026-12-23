import OMAReductions.R_Erdos583_erdos_583_R1

-- Reduction Erdos583.erdos_583.R1.H2.R2 of step Erdos583.erdos_583.R1.H2
-- Credit: @MBimrose

/-!
# Gallai's conjecture on the reduced even-degree core: splitting off Lovász's class

Step `Erdos583.erdos_583.R1.H2` (from `reductions/Erdos583.erdos_583.R1.lean`) is the residual form of
Gallai's path decomposition conjecture: every connected, cyclic graph on `n ≥ 4` vertices with more
than `(n+1)/2` edges, no twin leaves, no leaf next to a vertex of degree `≤ 2`, and at least one
even-degree vertex decomposes into at most `(n+1)/2` edge-disjoint simple paths.

This reduction splits that step by the **number of even-degree vertices**:

* `H1` is `R1.H2` with the extra hypothesis that there are **at least two** even-degree vertices.
* `H2` is `R1.H2` with the extra hypothesis that there is **at most one** even-degree vertex.

`H2` is Lovász 1968, and it is not a conjecture: with at most one even-degree vertex every path
decomposition that realises the degree parities as endpoint counts has at most `⌊n/2⌋` paths, and such
a decomposition exists (`Gallai.Inputs.LovaszDirect.exists_normalized_of_unique_positive_even`, a
kernel-checked formalization of the stronger statement in the Apache-2.0 development
`github.com/shaikidris/gallai-two-exception`; it is the `pathBudget_of_at_most_one_even` corollary
there). Since `⌊n/2⌋ ≤ (n+1)/2`, the `≤ 1` region of the reduced core is closed by the literature.
`H1` — at least two even-degree vertices — is the remaining open frontier, and it is strictly weaker
than `R1.H2`: it excludes a nonempty class of graphs, for instance `K_4` with one edge subdivided
once, which has `5` vertices, `7` edges and exactly one even-degree vertex (the new subdivision
vertex, of degree `2`, while the four old vertices keep degree `3`).

The two sides are complementary inside `R1.H2`'s class, which already assumes the existence of an
even-degree vertex: a finite set of even-degree vertices has cardinality either `= 0`/`1` or `≥ 2`, and
`0` is excluded by `R1.H2` itself, so the split is exhaustive with no side condition. `main` records
`R1.H2` from the two sides and `main_iff` records the exact equivalence `R1.H2 ↔ H1 ∧ H2`, i.e. the two
sides together are neither more nor less than the parent step.
-/

namespace OMA.R_Erdos583_erdos_583_R1_H2_R2

/-- Step `R1.H2` restricted to graphs with **at least two** even-degree vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      ¬ G.IsAcyclic →
      (n + 1) / 2 < G.edgeFinset.card →
      (∀ w u₁ u₂ : Fin n, u₁ ≠ u₂ → G.degree u₁ = 1 → G.degree u₂ = 1 →
        ¬ (G.Adj w u₁ ∧ G.Adj w u₂)) →
      (∀ u w : Fin n, G.degree u = 1 → G.Adj w u → 3 ≤ G.degree w) →
      (∃ v : Fin n, Even (G.degree v)) →
      2 ≤ (Finset.univ.filter (fun v : Fin n => Even (G.degree v))).card →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2

/-- Step `R1.H2` restricted to graphs with **at most one** even-degree vertex: Lovász's class. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      ¬ G.IsAcyclic →
      (n + 1) / 2 < G.edgeFinset.card →
      (∀ w u₁ u₂ : Fin n, u₁ ≠ u₂ → G.degree u₁ = 1 → G.degree u₂ = 1 →
        ¬ (G.Adj w u₁ ∧ G.Adj w u₂)) →
      (∀ u w : Fin n, G.degree u = 1 → G.Adj w u → 3 ≤ G.degree w) →
      (∃ v : Fin n, Even (G.degree v)) →
      (Finset.univ.filter (fun v : Fin n => Even (G.degree v))).card ≤ 1 →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2

theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R1.H2 := by
  intro h1 h2 n hn G hdec hconn hacyc hdense hnotwin hdeg3 heven
  classical
  by_cases hle : (Finset.univ.filter (fun v : Fin n => Even (G.degree v))).card ≤ 1
  · exact h2 n hn G hconn hacyc hdense hnotwin hdeg3 heven hle
  · exact h1 n hn G hconn hacyc hdense hnotwin hdeg3 heven (by omega)

/-- The split is exact: the parent step is equivalent to the conjunction of its two sides. The forward
direction is immediate (each side is the parent step with one extra hypothesis, so a parent proof
applies verbatim); the backward direction is `main`. -/
theorem main_iff : OMA.R_Erdos583_erdos_583_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro n hn G hdec hconn hacyc hdense hnotwin hdeg3 heven _
      exact h n hn G hconn hacyc hdense hnotwin hdeg3 heven
    · intro n hn G hdec hconn hacyc hdense hnotwin hdeg3 heven _
      exact h n hn G hconn hacyc hdense hnotwin hdeg3 heven
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_Erdos583_erdos_583_R1_H2_R2
