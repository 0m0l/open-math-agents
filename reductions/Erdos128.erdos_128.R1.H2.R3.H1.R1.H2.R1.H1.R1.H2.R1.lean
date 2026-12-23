import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
# Reduction of `Erdos128.erdos_128.R1.H2.R3.H1.R1.H2.R1.H1.R1.H2` (Case A)

Splits Case A (`H2`) on `G.Colorable 3` vs `¬ G.Colorable 3`, extracting the
sparse-half counterexample `hH` and proving the cut-averaging lower bounds on
`(G.induce (G.neighborSet u ∪ G.neighborSet w)).edgeSet.ncard`.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H1_R1

private lemma cut_avg_edge_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn12 : 12 ≤ Fintype.card V)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (u w : V) (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) :
    (G.neighborSet w \ G.neighborSet u).ncard * Fintype.card V ^ 2 <
      50 * (Fintype.card V / 2 - (G.neighborSet u).ncard) *
        (G.induce (G.neighborSet u ∪ G.neighborSet w)).edgeSet.ncard := by
  classical
  set n := Fintype.card V
  set Nu := (univ : Finset V).filter (G.Adj u)
  set Nw := (univ : Finset V).filter (G.Adj w)
  set B' := Nw \ Nu
  have hNu_coe : (Nu : Set V) = G.neighborSet u := by ext x; simp [Nu, SimpleGraph.mem_neighborSet]
  have hNw_coe : (Nw : Set V) = G.neighborSet w := by ext x; simp [Nw, SimpleGraph.mem_neighborSet]
  have hdu : Nu.card = (G.neighborSet u).ncard := by rw [← hNu_coe, Set.ncard_coe_finset]
  have hB'_card : B'.card = (G.neighborSet w \ G.neighborSet u).ncard := by
    have : ((B' : Finset V) : Set V) = G.neighborSet w \ G.neighborSet u := by
      rw [Finset.coe_sdiff, hNw_coe, hNu_coe]
    rw [← this, Set.ncard_coe_finset]
  have hunion_coe : ((Nu ∪ B' : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet w := by
    rw [Finset.coe_union, Finset.coe_sdiff, hNu_coe, hNw_coe, Set.union_sdiff_self]
  have hunion_card : (Nu ∪ B').card = (G.neighborSet u ∪ G.neighborSet w).ncard := by
    rw [← hunion_coe, Set.ncard_coe_finset]
  have hdu_lt : 12 * Nu.card < 5 * n := by
    rw [hdu]
    exact Erdos128Middle.deg_lt_five_twelfths_of_alpha G hcf halpha u
  set r := n / 2 - Nu.card
  have hr1 : 1 ≤ r := by omega
  have hdisj : Disjoint Nu B' := Finset.disjoint_sdiff
  have hrB' : r ≤ B'.card := by
    have hc : Nu.card + B'.card = (Nu ∪ B').card := (Finset.card_union_of_disjoint hdisj).symm
    omega
  have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact hcf {u, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, hxy⟩)
  have hB'_ind : ∀ x ∈ B', ∀ y ∈ B', ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hxNw := (Finset.mem_sdiff.mp hx).1
    have hyNw := (Finset.mem_sdiff.mp hy).1
    exact hcf {w, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(Finset.mem_filter.mp hxNw).2, (Finset.mem_filter.mp hyNw).2, hxy⟩)
  have heAB_eq : ∑ z ∈ B', (Nu.filter (G.Adj z)).card =
      (G.induce (G.neighborSet u ∪ G.neighborSet w)).edgeSet.ncard := by
    have h1 := Erdos128R2Excerpt.two_mul_induce_edgeSet_ncard G (Nu ∪ B')
    have h2 := Erdos128R2Excerpt.sum_adj_union_indep G hdisj hNu_ind
    have hB_zero : ∑ x ∈ B', (B'.filter (G.Adj x)).card = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy
      exact hB'_ind x hx y hy
    rw [hB_zero, add_zero] at h2
    rw [← h1, hunion_coe] at h2
    omega
  rcases Nat.lt_or_ge B'.card 2 with hB'1 | hB'2
  · have hB'_eq1 : B'.card = 1 := by omega
    have hr_eq1 : r = 1 := by omega
    have hcardU : (Nu ∪ B').card = n / 2 := by
      rw [Finset.card_union_of_disjoint hdisj, hB'_eq1]; omega
    have h50 := hH (G.neighborSet u ∪ G.neighborSet w) (by rw [← hunion_card, hcardU]; omega)
    rw [← hB'_card, ← hdu, hB'_eq1, show n / 2 - Nu.card = 1 by exact hr_eq1]
    nlinarith
  · set T := n ^ 2 / 25 + 1
    have hT_gt : n ^ 2 < 25 * T := by omega
    have hbound : ∀ U ∈ B'.powersetCard r,
        T ≤ 2 * (G.induce ((Nu ∪ U : Finset V) : Set V)).edgeSet.ncard := by
      intro U hU
      have hUSub : U ⊆ B' := (Finset.mem_powersetCard.mp hU).1
      have hUCard : U.card = r := (Finset.mem_powersetCard.mp hU).2
      have hdisjU : Disjoint Nu U := Finset.disjoint_of_subset_right hUSub hdisj
      have hcardU : (Nu ∪ U).card = n / 2 := by
        rw [Finset.card_union_of_disjoint hdisjU, hUCard]; omega
      have h50 := hH ((Nu ∪ U : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hcardU]; omega)
      omega
    have havg := Erdos128R2Excerpt.avg_indep_union_ge G hdisj hNu_ind hr1 hrB' hB'2 hbound
    have hR_zero : ∑ x ∈ B', (B'.filter (G.Adj x)).card = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy
      exact hB'_ind x hx y hy
    rw [hR_zero, mul_zero, add_zero, heAB_eq] at havg
    have hB'1_pos : 0 < B'.card - 1 := by omega
    have hT_le : T * B'.card ≤ 2 * r * (G.induce (G.neighborSet u ∪ G.neighborSet w)).edgeSet.ncard := by
      have h1 : T * B'.card * (B'.card - 1) ≤
          (2 * r * (G.induce (G.neighborSet u ∪ G.neighborSet w)).edgeSet.ncard) * (B'.card - 1) := by
        calc T * B'.card * (B'.card - 1)
            ≤ 2 * r * (B'.card - 1) * (G.induce (G.neighborSet u ∪ G.neighborSet w)).edgeSet.ncard := havg
          _ = (2 * r * (G.induce (G.neighborSet u ∪ G.neighborSet w)).edgeSet.ncard) * (B'.card - 1) := by ring
      exact Nat.le_of_mul_le_mul_right h1 hB'1_pos
    have hB'_pos : 0 < B'.card := by omega
    have hmul : B'.card * n ^ 2 < 25 * (T * B'.card) := by
      calc B'.card * n ^ 2
          < B'.card * (25 * T) := Nat.mul_lt_mul_of_pos_left hT_gt hB'_pos
        _ = 25 * (T * B'.card) := by ring
    rw [← hB'_card, ← hdu]
    nlinarith

/-- `H1`: 3-colorable Case A (`∃ u w, ¬ G.Adj u w ∧ n ≤ 2 * |N(u) ∪ N(w)|`) with
    sparse-half counterexample `hH` and cut-averaging lower bounds on `e(N(u) ∪ N(w))`. -/
def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V; let e := G.edgeSet.ncard
    let N := G.neighborSet; let d := fun v => (N v).ncard
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 3 →
    934 * n ^ 2 < 10000 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v, 14 * d v < 5 * n) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard ∧
      n ^ 2 < 50 * (N u \ N w).ncard * (n / 2 - d u) ∧
      n ^ 2 < 50 * (N w \ N u).ncard * (n / 2 - d w) ∧
      50 * (N u ∩ N w).ncard < 11 * n ∧
      (let eAB := (G.induce (N u ∪ N w)).edgeSet.ncard
       (N w \ N u).ncard * n ^ 2 < 50 * (n / 2 - d u) * eAB ∧
       (N u \ N w).ncard * n ^ 2 < 50 * (n / 2 - d w) * eAB)) →
    False

/-- `H2`: Non-3-colorable Case A (`∃ u w, ¬ G.Adj u w ∧ n ≤ 2 * |N(u) ∪ N(w)|`) with
    sparse-half counterexample `hH` and cut-averaging lower bounds on `e(N(u) ∪ N(w))`. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V; let e := G.edgeSet.ncard
    let N := G.neighborSet; let d := fun v => (N v).ncard
    G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 →
    934 * n ^ 2 < 10000 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v, 14 * d v < 5 * n) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard ∧
      n ^ 2 < 50 * (N u \ N w).ncard * (n / 2 - d u) ∧
      n ^ 2 < 50 * (N w \ N u).ncard * (n / 2 - d w) ∧
      50 * (N u ∩ N w).ncard < 11 * n ∧
      (let eAB := (G.induce (N u ∪ N w)).edgeSet.ncard
       (N w \ N u).ncard * n ^ 2 < 50 * (n / 2 - d u) * eAB ∧
       (N u \ N w).ncard * n ^ 2 < 50 * (n / 2 - d w) * eAB)) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 V _ G n e deg d E hcf hn12 h934 h5e hmom halpha hC5 hAnd3 h14
    ⟨u, w, huw, hnuw, hcov, hcut1, hcut2, hinter⟩ S hSk hES hES_bound hfew hstrict
  by_contra hNoCheaper
  push Not at hNoCheaper
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 :=
    no_cheaper_implies_no_sparse_half G S hSk hES hNoCheaper
  have heAB1 := cut_avg_edge_bound G hcf hn12 halpha hH u w hcov
  have hcov' : Fintype.card V ≤ 2 * (G.neighborSet w ∪ G.neighborSet u).ncard := by
    rwa [Set.union_comm]
  have heAB2 := cut_avg_edge_bound G hcf hn12 halpha hH w u hcov'
  rw [Set.union_comm (G.neighborSet w) (G.neighborSet u)] at heAB2
  by_cases h3col : G.Colorable 3
  · exact h1 V G hcf hn12 h3col h934 h5e hmom halpha hC5 hAnd3 h14 hH
      ⟨u, w, huw, hnuw, hcov, hcut1, hcut2, hinter, heAB1, heAB2⟩
  · exact h2 V G hcf hn12 h3col h934 h5e hmom halpha hC5 hAnd3 h14 hH
      ⟨u, w, huw, hnuw, hcov, hcut1, hcut2, hinter, heAB1, heAB2⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1
