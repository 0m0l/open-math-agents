import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1
import Mathlib

-- Reduction Erdos128.erdos_128.R1.H2.R3.H1.R1.H2.R2 of step Erdos128.erdos_128.R1.H2.R3.H1.R1.H2
-- Credit: @faddat

/-!
# Bipartite halves, then the C4 split

A 2-colorable graph has an independent set of size at least half the vertices:
the larger color class. That set spans no edges, so it is a sparse half with no
density hypothesis. The leaf is therefore reduced to graphs that are not
2-colorable.

Among those, Razborov (Sb. Math. 2022) proves every triangle-free graph of girth
at least 5 has a sparse half, and the degree bound in this leaf is the same
bound his argument assumes. H1 is that C4-free case. H2 is the remaining case,
a graph that contains a 4-cycle. Neither hypothesis is the leaf: each adds
non-2-colorability and a condition on 4-cycles.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2

open Finset

/-- Triangle-free, not 2-colorable, bounded degree, middle density, and no 4-cycle. -/
def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → ¬ G.Colorable 2 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d) →
    ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
      25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

/-- The same numerical hypotheses, and a 4-cycle. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → ¬ G.Colorable 2 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ a ≠ c ∧ b ≠ d) →
    ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
      25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

variable {V : Type} [Fintype V] [DecidableEq V]

lemma sum_zero_of_indep (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    ∑ v ∈ S, (S.filter (G.Adj v)).card = 0 := by
  refine Finset.sum_eq_zero ?_
  intro v hv
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy hxy
  exact hS v hv y hy hxy

lemma colorable_half (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Colorable 2) :
    ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
      ∑ v ∈ S, (S.filter (G.Adj v)).card = 0 := by
  obtain ⟨C⟩ := h
  let S0 : Finset V := univ.filter fun v => C v = 0
  let S1 : Finset V := univ.filter fun v => C v = 1
  have indep (i : Fin 2) :
      ∀ x ∈ univ.filter fun v => C v = i, ∀ y ∈ univ.filter fun v => C v = i, ¬ G.Adj x y := by
    intro x hx y hy hxy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    exact C.valid hxy (hx.trans hy.symm)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [S0, S1, mem_filter, mem_univ, true_and] at hv0 hv1
    exact Fin.zero_ne_one (hv0.symm.trans hv1)
  have hunion : S0 ∪ S1 = univ := by
    ext v
    simp only [mem_union, mem_univ, iff_true, S0, S1, mem_filter, true_and]
    have hlt : (C v).val < 2 := (C v).isLt
    have hval : (C v).val = 0 ∨ (C v).val = 1 := by omega
    rcases hval with hv | hv
    · left
      exact Fin.ext hv
    · right
      exact Fin.ext hv
  have hcard : S0.card + S1.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  by_cases hle : S0.card ≤ S1.card
  · refine ⟨S1, ?_, sum_zero_of_indep G (indep 1)⟩
    omega
  · refine ⟨S0, ?_, sum_zero_of_indep G (indep 0)⟩
    omega

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1.H2 := by
  classical
  intro hFree hCycle V _ G hTri hDeg hLow hHigh
  by_cases hCol : G.Colorable 2
  · obtain ⟨S, hS, hZ⟩ := colorable_half G hCol
    refine ⟨S, hS, ?_⟩
    rw [hZ]
    exact Nat.zero_le _
  · by_cases hC4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d
    · exact hFree V G hTri hCol hDeg hLow hHigh hC4
    · push_neg at hC4
      exact hCycle V G hTri hCol hDeg hLow hHigh hC4

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2
