import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1
import Mathlib

/-!
# Bipartite graphs already have an empty half

A 2-colorable graph has a color class of size at least half the vertices.
That class is an independent set, so the induced filter-sum is zero and the
sparse-half bound holds. Only graphs that are not 2-colorable remain, split
at the Petersen density `3 * n ^ 2 / 20`.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R5

open Finset
open scoped Classical

/-- Not 2-colorable, from just above `2 * n ^ 2 / 25` through the Petersen density. -/
def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ G.Colorable 2 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

/-- Not 2-colorable, between the Petersen density and `n ^ 2 / 5`. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ G.Colorable 2 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

lemma independentHalf {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (hcard : Fintype.card V ≤ 2 * S.card) :
    ∃ T : Finset V, 2 * T.card + 1 ≥ Fintype.card V ∧
      25 * (∑ v ∈ T, (T.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2 := by
  refine ⟨S, ?_, ?_⟩
  · omega
  · have hzero : ∀ v ∈ S, (S.filter (G.Adj v)).card = 0 := by
      intro v hv
      rw [card_eq_zero, filter_eq_empty_iff]
      intro y hy hadj
      exact hind v hv y hy hadj
    rw [sum_eq_zero hzero]
    simp

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1.H2 := by
  classical
  intro hLow hHigh V _ G hTri hCap hLower hUpper
  by_cases hBip : G.Colorable 2
  · obtain ⟨C⟩ := hBip
    let S0 : Finset V := univ.filter fun v => C v = 0
    let S1 : Finset V := univ.filter fun v => C v = 1
    have hmem0 : ∀ x : V, x ∈ S0 ↔ C x = 0 := by
      intro x
      simp [S0]
    have hmem1 : ∀ x : V, x ∈ S1 ↔ C x = 1 := by
      intro x
      simp [S1]
    have hdisj : Disjoint S0 S1 := by
      rw [disjoint_left]
      intro x hx0 hx1
      have h0 := (hmem0 x).1 hx0
      have h1 := (hmem1 x).1 hx1
      have : (0 : Fin 2) = 1 := h0.symm.trans h1
      exact absurd this (by decide : (0 : Fin 2) ≠ 1)
    have hunion : S0 ∪ S1 = univ := by
      ext x
      simp only [mem_union, mem_univ, iff_true]
      have hval : (C x).val = 0 ∨ (C x).val = 1 := by
        have hlt : (C x).val < 2 := (C x).isLt
        omega
      rcases hval with hval | hval
      · exact Or.inl ((hmem0 x).2 (Fin.ext hval))
      · exact Or.inr ((hmem1 x).2 (Fin.ext hval))
    have hcards : S0.card + S1.card = Fintype.card V := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ]
    have hindep0 : ∀ x ∈ S0, ∀ y ∈ S0, ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact C.not_adj_of_mem_colorClass
        (by simpa [SimpleGraph.Coloring.colorClass] using (hmem0 x).1 hx)
        (by simpa [SimpleGraph.Coloring.colorClass] using (hmem0 y).1 hy) hxy
    have hindep1 : ∀ x ∈ S1, ∀ y ∈ S1, ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact C.not_adj_of_mem_colorClass
        (by simpa [SimpleGraph.Coloring.colorClass] using (hmem1 x).1 hx)
        (by simpa [SimpleGraph.Coloring.colorClass] using (hmem1 y).1 hy) hxy
    by_cases hle : S1.card ≤ S0.card
    · exact independentHalf G S0 hindep0 (by omega)
    · exact independentHalf G S1 hindep1 (by omega)
  · by_cases hDense : 3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard
    · exact hHigh V G hTri hBip hCap hDense hUpper
    · exact hLow V G hTri hBip hCap hLower (by omega)

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R5
