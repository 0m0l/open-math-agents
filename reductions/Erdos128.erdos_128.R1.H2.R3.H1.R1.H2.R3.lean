import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1
import Mathlib

/-!
# High-degree vertices already give a sparse half

In a triangle-free graph every neighborhood is an independent set. If some
vertex `v` has degree `d` with `11 * n ≤ 24 * d` and `2 * d + 1 < n`, add any
`t = n / 2 - d` vertices from outside `{v} ∪ N(v)`. The resulting set has size
`n / 2`, and its internal degree sum is at most `t * (2 * d + t - 1)`. That
quantity is at most `n ^ 2 / 25`.

Every remaining graph has all degrees strictly below `11 * n / 24`. Those
graphs are split at the Petersen density `3 * n ^ 2 / 20`. The band
`2 * n ^ 2 / 25 < e` through `20 * e ≤ 3 * n ^ 2` stays in the first
hypothesis, so the glue does not depend on an unmerged sparse-half argument.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R3

open Finset
open scoped Classical

lemma numBound (n d : ℕ) (hdeg : 2 * d + 1 < n) (hbig : 11 * n ≤ 24 * d) :
    25 * (n / 2 - d) * (2 * d + (n / 2 - d) - 1) ≤ n ^ 2 := by
  rw [Nat.pow_two]
  set m := n / 2
  have hdle : d ≤ m := by omega
  set t := m - d
  have h12 : 12 * t ≤ m := by omega
  set s := m - 12 * t
  have hms : m = 12 * t + s := by omega
  have ht1 : 1 ≤ t := by omega
  have hone : 1 ≤ 23 * t + 2 * s := by omega
  have hform : 2 * d + t - 1 = 23 * t + 2 * s - 1 := by omega
  have hpoly :
      (4 : ℤ) * (12 * (t : ℤ) + s) * (12 * t + s) -
        25 * t * (23 * t + 2 * s - 1) =
      (t : ℤ) * t + 46 * t * s + 4 * s * s + 25 * t := by
    ring
  have hnn : (0 : ℤ) ≤ (t : ℤ) * t + 46 * t * s + 4 * s * s + 25 * t := by
    positivity
  have h4Z : (25 : ℤ) * t * (23 * t + 2 * s - 1) ≤ 4 * (12 * (t : ℤ) + s) * (12 * t + s) := by
    linarith
  have h4 : 25 * t * (23 * t + 2 * s - 1) ≤ 4 * m * m := by
    rw [hms]
    exact_mod_cast h4Z
  have hsq : (2 * m) * (2 * m) = 4 * m * m := by ring
  have h4sq : 25 * t * (23 * t + 2 * s - 1) ≤ (2 * m) * (2 * m) := by
    rw [hsq]
    exact h4
  have hsplit : n = 2 * m ∨ n = 2 * m + 1 := by omega
  rcases hsplit with hsplit | hsplit
  · rw [hsplit, hform]
    exact h4sq
  · have hbase : (2 * m) * (2 * m) ≤ n * n := by
      rw [hsplit]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    rw [hform]
    exact le_trans h4sq hbase

lemma degreeSumBound {V : Type} (G : SimpleGraph V) (N U : Finset V)
    (hdisj : Disjoint N U) (hind : ∀ x ∈ N, ∀ y ∈ N, ¬ G.Adj x y) (ht : 1 ≤ U.card) :
    ∑ x ∈ N ∪ U, ((N ∪ U).filter (G.Adj x)).card ≤
      U.card * (2 * N.card + U.card - 1) := by
  have hNside : ∀ x ∈ N, ((N ∪ U).filter (G.Adj x)).card ≤ U.card := by
    intro x hx
    refine card_le_card ?_
    intro y hy
    rcases mem_union.mp (mem_filter.mp hy).1 with hyN | hyU
    · exact (hind x hx y hyN (mem_filter.mp hy).2).elim
    · exact hyU
  have hUside : ∀ x ∈ U, ((N ∪ U).filter (G.Adj x)).card ≤ N.card + (U.card - 1) := by
    intro x hx
    have hsub : (N ∪ U).filter (G.Adj x) ⊆ N ∪ U.erase x := by
      intro y hy
      rcases mem_union.mp (mem_filter.mp hy).1 with hyN | hyU
      · exact mem_union.mpr (Or.inl hyN)
      · exact mem_union.mpr (Or.inr (mem_erase.mpr ⟨(mem_filter.mp hy).2.ne', hyU⟩))
    have hdisjU : Disjoint N (U.erase x) := by
      rw [disjoint_left] at hdisj ⊢
      intro a ha hUa
      exact hdisj ha (mem_of_mem_erase hUa)
    have hcard : (N ∪ U.erase x).card = N.card + (U.card - 1) := by
      rw [card_union_of_disjoint hdisjU, card_erase_of_mem hx]
    exact (card_le_card hsub).trans (le_of_eq hcard)
  have hsum :
      ∑ x ∈ N ∪ U, ((N ∪ U).filter (G.Adj x)).card ≤
        ∑ x ∈ N, U.card + ∑ x ∈ U, (N.card + (U.card - 1)) := by
    rw [sum_union hdisj]
    exact Nat.add_le_add (sum_le_sum hNside) (sum_le_sum hUside)
  have hconst1 : ∑ x ∈ N, U.card = N.card * U.card := sum_const_nat (fun _ _ => rfl)
  have hconst2 : ∑ x ∈ U, (N.card + (U.card - 1)) =
      U.card * (N.card + (U.card - 1)) := sum_const_nat (fun _ _ => rfl)
  have halg : N.card * U.card + U.card * (N.card + (U.card - 1)) =
      U.card * (2 * N.card + U.card - 1) := by
    have hcomm : N.card * U.card = U.card * N.card := Nat.mul_comm _ _
    have hadd : U.card * N.card + U.card * (N.card + (U.card - 1)) =
        U.card * (N.card + (N.card + (U.card - 1))) := by
      rw [← Nat.mul_add]
    have htwo : N.card + (N.card + (U.card - 1)) = 2 * N.card + (U.card - 1) := by omega
    have hsub : 2 * N.card + (U.card - 1) = 2 * N.card + U.card - 1 := by omega
    rw [hcomm, hadd, htwo, hsub]
  rw [hconst1, hconst2] at hsum
  exact hsum.trans (le_of_eq halg)

/-- Low degree, from just above `2 * n ^ 2 / 25` through the Petersen density. -/
def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    (∀ v : V, 24 * (G.neighborFinset v).card < 11 * Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

/-- Low degree, between the Petersen density and `n ^ 2 / 5`. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    (∀ v : V, 24 * (G.neighborFinset v).card < 11 * Fintype.card V) →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1.H2 := by
  classical
  intro hLow hHigh V _ G hTri hCap hLower hUpper
  by_cases hDeg : ∀ v : V, 24 * (G.neighborFinset v).card < 11 * Fintype.card V
  · by_cases hDense : 3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard
    · exact hHigh V G hTri hCap hDeg hDense hUpper
    · exact hLow V G hTri hCap hDeg hLower (by omega)
  · push Not at hDeg
    obtain ⟨v, hv⟩ := hDeg
    set N := G.neighborFinset v
    have hcapv : 2 * N.card + 1 < Fintype.card V := hCap v
    have hvDeg : 11 * Fintype.card V ≤ 24 * N.card := hv
    have hNsub : N ⊆ univ.erase v := by
      intro x hx
      have hvx : G.Adj v x := by
        simpa using (show x ∈ G.neighborFinset v from hx)
      exact mem_erase.mpr ⟨hvx.ne', mem_univ x⟩
    have hW : Fintype.card V / 2 - N.card ≤ ((univ.erase v) \ N).card := by
      rw [card_sdiff_of_subset hNsub, card_erase_of_mem (mem_univ v), card_univ]
      omega
    obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq hW
    have hdisj : Disjoint N U := by
      rw [disjoint_left]
      intro x hxN hxU
      exact (mem_sdiff.mp (hUsub hxU)).2 hxN
    have hind : ∀ x ∈ N, ∀ y ∈ N, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have hvx : G.Adj v x := by
        simpa using (show x ∈ G.neighborFinset v from hx)
      have hvy : G.Adj v y := by
        simpa using (show y ∈ G.neighborFinset v from hy)
      exact hTri {v, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hvx, hvy, hxy⟩)
    have ht1 : 1 ≤ U.card := by
      have hlt : N.card < Fintype.card V / 2 := by omega
      rw [hUcard]
      omega
    have hsumle := degreeSumBound G N U hdisj hind ht1
    have hnum := numBound (Fintype.card V) N.card hcapv hvDeg
    rw [← hUcard] at hnum
    have hScard : (N ∪ U).card = Fintype.card V / 2 := by
      rw [card_union_of_disjoint hdisj, hUcard]
      omega
    refine ⟨N ∪ U, ?_, ?_⟩
    · rw [hScard]
      omega
    · have hassoc : 25 * (U.card * (2 * N.card + U.card - 1)) =
          25 * U.card * (2 * N.card + U.card - 1) := by ring
      refine le_trans (Nat.mul_le_mul_left 25 hsumle) ?_
      rw [hassoc]
      exact hnum

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R3
