import OMAReductions.R_Erdos583_erdos_583_R1

-- Reduction Erdos583.erdos_583.R1.H2.R1 of step Erdos583.erdos_583.R1.H2
-- Credit: @MBimrose

/-!
# Gallai's conjecture on the reduced even-degree core: splitting off the E-degree exceptions

Step `Erdos583.erdos_583.R1.H2` (from `reductions/Erdos583.erdos_583.R1.lean`) is the residual
form of Gallai's path decomposition conjecture: every connected, cyclic graph on `n ≥ 4` vertices
with more than `(n+1)/2` edges, no twin leaves, no leaf next to a vertex of degree `≤ 2`, and at
least one even-degree vertex decomposes into at most `(n+1)/2` edge-disjoint simple paths.

This reduction splits that step along the **E-degree exceptions**: an even-degree vertex `v` is an
exception when it has at least four even-degree neighbours, i.e. when its E-degree (its degree in
the subgraph induced by the even-degree vertices) is at least `4`.

* `H1` is step `R1.H2` with the extra hypothesis that there are **at least three** exceptions.
* `H2` is step `R1.H2` with the extra hypothesis that there are **at most two** exceptions.

`H2` is a published theorem, not a guess: it is Corollary 1.2 of Idris Ali Shaik, *Gallai's
conjecture with two exceptional even vertices* (Zenodo 10.5281/zenodo.23134427, 2026), whose
Apache-2.0 Lean 4 development `github.com/shaikidris/gallai-two-exception`
(`Gallai.Submission.ceiling_bound`) proves that every connected finite graph in which at most two
even-degree vertices have E-degree greater than three has an edge partition into at most
`ceil(n/2)` nonempty simple paths, with no bound on the ordinary degrees. So after this reduction
the whole `≤ 2` region of the reduced core is closed by the literature, and `H1` — three or more
exceptions — is the remaining open frontier. `H1` is strictly weaker than `R1.H2`: it excludes a
nonempty class of graphs, namely every graph in the parent step whose even-degree vertices have
E-degree at most `3`. A concrete in-domain witness is `K_4` minus one edge: `n = 4`, `5` edges
`> (4+1)/2 = 2`, connected, cyclic (it contains triangles), with no leaves; its two degree-`2`
vertices are the only even-degree vertices, and both of their neighbours have odd degree `3`, so it
has **zero** exceptions and therefore lies in `H2`, not in `H1`.

Note the two sides are complementary: an integer is either `≤ 2` or `≥ 3`, so the split needs no
side condition.
-/

namespace OMA.R_Erdos583_erdos_583_R1_H2_R1

/-- Step `R1.H2` restricted to graphs with **at least three** E-degree exceptions: at least three
even-degree vertices that have at least four even-degree neighbours. -/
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
      3 ≤ (Finset.univ.filter (fun v : Fin n =>
        Even (G.degree v) ∧
          4 ≤ (Finset.univ.filter (fun u : Fin n => Even (G.degree u) ∧ G.Adj v u)).card)).card →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2

/-- Step `R1.H2` restricted to graphs with **at most two** E-degree exceptions: at most two
even-degree vertices have at least four even-degree neighbours. This is Shaik's two-exception
theorem specialised to the reduced core. -/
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
      (Finset.univ.filter (fun v : Fin n =>
        Even (G.degree v) ∧
          4 ≤ (Finset.univ.filter (fun u : Fin n => Even (G.degree u) ∧ G.Adj v u)).card)).card ≤ 2 →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2

theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R1.H2 := by
  intro h1 h2 n hn G hdec hconn hacyc hdense hnotwin hdeg3 heven
  classical
  by_cases hle : (Finset.univ.filter (fun v : Fin n =>
      Even (G.degree v) ∧
        4 ≤ (Finset.univ.filter (fun u : Fin n => Even (G.degree u) ∧ G.Adj v u)).card)).card ≤ 2
  · exact h2 n hn G hconn hacyc hdense hnotwin hdeg3 heven hle
  · exact h1 n hn G hconn hacyc hdense hnotwin hdeg3 heven (by omega)

end OMA.R_Erdos583_erdos_583_R1_H2_R1
