import OMAReductions.R_Erdos583_erdos_583_R3

-- Reduction Erdos583.erdos_583.R3.H2.R1 of step Erdos583.erdos_583.R3.H2
-- Credit: @MBimrose

/-!
# Gallai's even-order core: splitting off the finite base and the `Δ ≤ 2` class

Step `Erdos583.erdos_583.R3.H2` (from `reductions/Erdos583.erdos_583.R3.lean`) is the residual form of
Gallai's path decomposition conjecture produced by the cyclic-complement reduction: for even `n`, every
connected graph on `Fin n` in which every cyclic ordering of the vertices has a cyclic-distance-one
non-edge (equivalently: `G` has no Hamilton cycle) decomposes into at most `⌈n/2⌉ = n/2` edge-disjoint
path subgraphs.

This reduction splits that step by two structural conditions that are cheap to discharge, leaving a
strictly weaker residue:

* `H1` is the parent step restricted to `n ≤ 6`. The finite cases `n ≤ 6` are finite and can be
  checked by enumeration.
* `H2` is the parent step restricted to `n > 6` and maximum degree `≤ 2`. A connected graph of maximum
  degree `≤ 2` is a path or a cycle; a cycle is a Hamilton cycle, which the parent's chord hypothesis
  forbids, and a path is itself a single path subgraph, so this class is closed without any conjecture.
* `H3` is the parent step restricted to `n > 6` and maximum degree at least `3`: the remaining
  frontier. It is strictly weaker than the parent step: it excludes every graph on `n ≤ 6` vertices and
  every graph of maximum degree `≤ 2`, e.g. `C_8` (which needs `2 ≤ 4` paths and is provable outright).

The two side conditions are exhaustive inside the parent's class (`n ≤ 6`, or `n > 6` and either
`Δ ≤ 2` or `Δ ≥ 3`), so `main` records the parent step from the three sides with no side condition
beyond the parent's own hypotheses. None of the three sides restates the parent: each adds a genuine
hypothesis, and `H1`, `H2` are decidable/combinatorial rather than conjecture-strength.
-/

namespace OMA.R_Erdos583_erdos_583_R3_H2_R1
open SimpleGraph Erdos583

/-- Step `R3.H2` restricted to at most six vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 6 →
    ∀ (G : SimpleGraph (Fin n)), G.Connected → Even n →
      (∀ (m : ℕ), 0 < m → ∀ e : Fin n ≃ Fin (2 * m), ∃ x y : Fin n,
        x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
        (e x).val + (2 * m - 1) = (e y).val ∨ (e y).val + (2 * m - 1) = (e x).val) ∧ ¬ G.Adj x y) →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(n : ℚ) / 2⌉₊

/-- Step `R3.H2` restricted to more than six vertices and maximum degree at most two. -/
def H2 : Prop :=
  ∀ (n : ℕ), 6 < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → Even n →
      (∀ (m : ℕ), 0 < m → ∀ e : Fin n ≃ Fin (2 * m), ∃ x y : Fin n,
        x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
        (e x).val + (2 * m - 1) = (e y).val ∨ (e y).val + (2 * m - 1) = (e x).val) ∧ ¬ G.Adj x y) →
      (∀ v : Fin n, G.degree v ≤ 2) →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(n : ℚ) / 2⌉₊

/-- Step `R3.H2` restricted to more than six vertices and maximum degree at least three: the residue. -/
def H3 : Prop :=
  ∀ (n : ℕ), 6 < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → Even n →
      (∀ (m : ℕ), 0 < m → ∀ e : Fin n ≃ Fin (2 * m), ∃ x y : Fin n,
        x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
        (e x).val + (2 * m - 1) = (e y).val ∨ (e y).val + (2 * m - 1) = (e x).val) ∧ ¬ G.Adj x y) →
      (∃ v : Fin n, 3 ≤ G.degree v) →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(n : ℚ) / 2⌉₊

theorem main : H1 → H2 → H3 → OMA.R_Erdos583_erdos_583_R3.H2 := by
  intro h1 h2 h3 n G hG hEven hP
  classical
  by_cases hn : n ≤ 6
  · exact h1 n hn G hG hEven hP
  · by_cases hd : ∀ v : Fin n, G.degree v ≤ 2
    · exact h2 n (by omega) G hG hEven hP hd
    · have hmax : ∃ v : Fin n, 3 ≤ G.degree v := by
        push Not at hd
        obtain ⟨v, hv⟩ := hd
        exact ⟨v, by omega⟩
      exact h3 n (by omega) G hG hEven hP hmax

end OMA.R_Erdos583_erdos_583_R3_H2_R1
