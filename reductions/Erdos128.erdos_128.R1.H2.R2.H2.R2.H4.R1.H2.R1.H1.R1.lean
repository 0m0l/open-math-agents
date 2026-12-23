import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H2.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H2.R1.H1

/-!
# Reduction of `Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H2.R1.H1` (4-Colorable Sliver)

1. Proves the exact recursive 4-colorable subset floor `four_color_subset_Q0`:
   for every 4-colorable subset `W` with `2 * #W ≥ n`,
   `50 * e(G[W]) > 8 * #W^2 - 4 * #W * n + n^2`.
2. Sharpens the global 4-colorable density floor to `11196 * n^2 < 100000 * e`,
   eliminates Case 4B (`a_1 + a_2 ≤ 1/2`), and proves `20 * α < 7 * n`.
3. Runs 5 exact finite-`n` integer-certified 79-state 2-rooted flag algebra bounds using `Q0`:
   * `100000 * e < 11335 * n^2`
   * `10000 * (|A| + |B|) < 5068 * n`
   * `10000 * (|A| - |B|)^2 < 39 * n^2`
   * `100000 * (2 * e + e(V\A) + e(V\B)) + 20000 * n * (|A| + |B|) < 43235 * n^2`
   * `100000 * (e + e(V\A) + e(V\B)) + 30000 * n * (|A| + |B|) < 36950 * n^2`
4. Restricts the sorted 4-coloring `C_0 ≥ C_1 ≥ C_2 ≥ C_3` to `78n < 1000|C_3| < 186n` and
   `23n < 100|C_i| < 34n` (`i ≠ 3`), and splits cleanly into:
   * `H1`: Case 1 (`u, v` both in big color classes, `c u ≠ 3 ∧ c v ≠ 3`)
   * `H2`: Case 2 (`u` in small color class `C_3`, `v` in big color class, `c u = 3 ∧ c v ≠ 3`).
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H1_R1

/-- `H1`: 4-colorable heavy-edge sliver, Case 1 (`u` and `v` both in big color classes `c u ≠ 3, c v ≠ 3`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 23 ≤ n → ¬ G.Colorable 3 →
    11196 * n ^ 2 < 100000 * e → 100000 * e < 11335 * n ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 20 * I.ncard < 7 * n) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) →
    (∃ (col : G.Coloring (Fin 4)) (u v : V),
      let C : Fin 4 → Set V := fun i => {w : V | col w = i}
      let A := G.neighborSet u
      let B := G.neighborSet v
      let VA := Set.univ \ A
      let VB := Set.univ \ B
      let R := Set.univ \ (A ∪ B)
      G.Adj u v ∧
      col u ≠ 3 ∧ col v ≠ 3 ∧
      (∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ A.ncard + B.ncard) ∧
      n < 2 * (A.ncard + B.ncard) ∧
      10000 * (A.ncard + B.ncard) < 5068 * n ∧
      10000 * ((A.ncard : ℤ) - (B.ncard : ℤ)) ^ 2 < 39 * (n : ℤ) ^ 2 ∧
      100000 * (2 * e + (G.induce VA).edgeSet.ncard + (G.induce VB).edgeSet.ncard) +
        20000 * n * (A.ncard + B.ncard) < 43235 * n ^ 2 ∧
      (C 3).ncard ≤ (C 2).ncard ∧ (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      n < 2 * ((C 1).ncard + (C 2).ncard) ∧
      78 * n < 1000 * (C 3).ncard ∧ 1000 * (C 3).ncard < 186 * n ∧
      (∀ i : Fin 4, i ≠ 3 → 23 * n < 100 * (C i).ncard ∧ 100 * (C i).ncard < 34 * n) ∧
      17 * n ^ 2 < 1000 * (G.induce R).edgeSet.ncard ∧
      1000 * (G.induce R).edgeSet.ncard < 22 * n ^ 2 ∧
      ¬ (G.induce R).Colorable 2) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H2`: 4-colorable heavy-edge sliver, Case 2 (`u` in small color class `C_3`, `v` in big color class). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 23 ≤ n → ¬ G.Colorable 3 →
    11196 * n ^ 2 < 100000 * e → 100000 * e < 11335 * n ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 20 * I.ncard < 7 * n) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) →
    (∃ (col : G.Coloring (Fin 4)) (u v : V),
      let C : Fin 4 → Set V := fun i => {w : V | col w = i}
      let A := G.neighborSet u
      let B := G.neighborSet v
      let VA := Set.univ \ A
      let VB := Set.univ \ B
      let R := Set.univ \ (A ∪ B)
      G.Adj u v ∧
      col u = 3 ∧ col v ≠ 3 ∧
      (∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ A.ncard + B.ncard) ∧
      n < 2 * (A.ncard + B.ncard) ∧
      10000 * (A.ncard + B.ncard) < 5068 * n ∧
      10000 * ((A.ncard : ℤ) - (B.ncard : ℤ)) ^ 2 < 39 * (n : ℤ) ^ 2 ∧
      100000 * (2 * e + (G.induce VA).edgeSet.ncard + (G.induce VB).edgeSet.ncard) +
        20000 * n * (A.ncard + B.ncard) < 43235 * n ^ 2 ∧
      (C 3).ncard ≤ (C 2).ncard ∧ (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      n < 2 * ((C 1).ncard + (C 2).ncard) ∧
      78 * n < 1000 * (C 3).ncard ∧ 1000 * (C 3).ncard < 186 * n ∧
      (∀ i : Fin 4, i ≠ 3 → 23 * n < 100 * (C i).ncard ∧ 100 * (C i).ncard < 34 * n) ∧
      17 * n ^ 2 < 1000 * (G.induce R).edgeSet.ncard ∧
      1000 * (G.induce R).edgeSet.ncard < 22 * n ^ 2 ∧
      ¬ (G.induce R).Colorable 2) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

section Helpers

/- ## Section 1: Elementary graph and fractional-cut helpers -/

private lemma not_adj_of_common_nbr {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
  not_adj_of_cliqueFree_three hTF hab.symm hac

private lemma sum_ite_int_eq_card {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (∑ x : V, if p x then (1 : ℤ) else 0) = (#(Finset.univ.filter p) : ℤ) := by
  rw [Finset.card_filter]; push_cast; rfl

private lemma sum_ite_mem_int_eq_card {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    (∑ x : V, if x ∈ S then (1 : ℤ) else 0) = (#S : ℤ) := by
  rw [sum_ite_int_eq_card, Finset.filter_mem_eq_inter, Finset.univ_inter]

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [crossEdges, Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    crossEdges G S S = 2 * (G.induce (S : Set V)).edgeSet.ncard := by
  exact (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_univ_eq_two_mul {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossEdges G Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard G]
  dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hAB : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  simp only [crossEdges, Finset.sum_union hAB]

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hBC : Disjoint B C) :
    crossEdges G A (B ∪ C) = crossEdges G A B + crossEdges G A C := by
  rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]

private lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    crossEdges G S S = 0 := by
  rw [crossEdges_eq_sum_ite]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  simp [hS x hx y hy]

private lemma crossEdges_bipartite_eq_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    crossEdges G A B = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard := by
  have h1 := crossEdges_self_eq_two_mul_induce G (A ∪ B)
  rw [crossEdges_union_left G hAB, crossEdges_union_right G hAB, crossEdges_union_right G hAB,
    crossEdges_indep_self G hA, crossEdges_indep_self G hB, crossEdges_comm G B A] at h1
  omega

/-- Unified fractional cut for an independent set `I` and disjoint `S` with `2*|S| < n` and
`n ≤ 2*(|I| + |S|)`: forces `2 * |I| * n^2 ≤ 50 * e(I, S) * (n - 2*|S|) + 50 * (2*e(G[S])) * |I|`. -/
private lemma indep_bipartite_cut_R1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I S : Finset V)
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hS_lt : 2 * #S < Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#I + #S)) :
    2 * (#I : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤
      50 * (crossEdges G I S : ℤ) * ((Fintype.card V : ℤ) - 2 * (#S : ℤ)) +
      50 * (crossEdges G S S : ℤ) * (#I : ℤ) := by
  set n := Fintype.card V
  by_cases hI0 : #I = 0
  · have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI0
    subst hI_empty
    simp [crossEdges]
  · have hI_pos : 0 < #I := Nat.pos_of_ne_zero hI0
    have hIq_pos : (0 : ℚ) < (#I : ℚ) := by exact_mod_cast hI_pos
    have hS_lt_q : 2 * (#S : ℚ) < (n : ℚ) := by exact_mod_cast hS_lt
    have hcov_q : (n : ℚ) ≤ 2 * ((#I : ℚ) + (#S : ℚ)) := by exact_mod_cast hcov
    let w : ℚ := ((n : ℚ) - 2 * (#S : ℚ)) / (2 * (#I : ℚ))
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
    have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let x : V → ℚ := fun v => if v ∈ S then 1 else if v ∈ I then w else 0
    have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by
      intro v; dsimp only [x]
      split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
      have hsub : S ∪ I ⊆ Finset.univ := Finset.subset_univ _
      have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ S ∪ I → x v = 0 := by
        intro v _ hv
        simp only [Finset.mem_union, not_or] at hv
        simp [x, hv.1, hv.2]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj.symm]
      have h1 : ∑ v ∈ S, x v = (#S : ℚ) := by
        trans ∑ _v ∈ S, (1 : ℚ)
        · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
        · simp
      have h2 : ∑ v ∈ I, x v = (#I : ℚ) * w := by
        trans ∑ _v ∈ I, w
        · exact Finset.sum_congr rfl fun v hv => by
            have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
            simp [x, hv, hvS]
        · simp
      rw [h1, h2]
      dsimp only [w]
      field_simp [ne_of_gt hIq_pos]
      linarith
    have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
      by_contra hle
      push Not at hle
      obtain ⟨V', hV'1, hV'2⟩ := fractional_sparse_half_half G x hbox hsum hle
      exact absurd hV'2 (not_le.mpr (hH V' hV'1))
    have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        (crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ) := by
      have hsub : S ∪ I ⊆ Finset.univ := Finset.subset_univ _
      have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
          ∑ u ∈ S ∪ I, ∑ v ∈ S ∪ I, if G.Adj u v then x u * x v else 0 := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_subset hsub]
          intro v _ hv
          simp only [Finset.mem_union, not_or] at hv
          simp [x, hv.1, hv.2]
        · intro u _ hu
          simp only [Finset.mem_union, not_or] at hu
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [x, hu.1, hu.2]
      rw [houter, Finset.sum_union hdisj.symm]
      simp_rw [Finset.sum_union hdisj.symm]
      have hSS : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = (crossEdges G S S : ℚ) := by
        rw [crossEdges_eq_sum_ite]; push_cast
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        simp [x, hu, hv]
      have hSI : (∑ u ∈ S, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
        rw [crossEdges_comm G I S, crossEdges_eq_sum_ite]; push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
        simp only [x, hu, hv, hvS, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
      have hIS : (∑ u ∈ I, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
        rw [crossEdges_eq_sum_ite]; push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have huS : u ∉ S := Finset.disjoint_left.mp hdisj hu
        simp only [x, hu, hv, huS, ↓reduceIte, mul_one, mul_ite, mul_zero]
      have hII : (∑ u ∈ I, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
        simp [hI u hu v hv]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSS, hSI, hIS, hII]
      ring
    rw [hquad] at hedge_gt
    have hmul : 2 * (#I : ℚ) * (n : ℚ) ^ 2 <
        2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) := by
      nlinarith
    have hsimp : 2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) =
        50 * (crossEdges G I S : ℚ) * ((n : ℚ) - 2 * (#S : ℚ)) +
        50 * (crossEdges G S S : ℚ) * (#I : ℚ) := by
      dsimp only [w]
      field_simp [ne_of_gt hIq_pos]
      ring
    rw [hsimp] at hmul
    exact_mod_cast le_of_lt hmul

/-- Fractional cut `fcut_10R`: weight `1` on indep `A` and `(n - 2|A|)/(2|R|)` on disjoint `R`. -/


/- ## Section 2: Pillar 1 — Recursive 4-colorable subset floor `Q0` and sharpened `V`-level bounds -/

private lemma k_color_subset_Q0 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ∀ (k : ℕ), k ≤ 4 →
    ∀ (W : Finset V) (col : V → Fin k),
      (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → col x ≠ col y) →
      Fintype.card V ≤ 2 * #W →
      8 * (#W : ℚ) ^ 2 - 4 * (#W : ℚ) * (Fintype.card V : ℚ) + (Fintype.card V : ℚ) ^ 2 <
        50 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  intro k
  induction k with
  | zero =>
    intro _ W col _ hW
    have hpos : 0 < #W := by omega
    obtain ⟨w, _⟩ := Finset.card_pos.mp hpos
    exact Fin.elim0 (col w)
  | succ k ih =>
    intro hk W col hcol hW
    by_cases hk0 : k = 0
    · subst hk0
      have hind : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := fun u hu v hv huv =>
        hcol u hu v hv huv (Fin.ext (by have := (col u).isLt; have := (col v).isLt; omega))
      obtain ⟨V', hV1, hV2⟩ := sparse_of_indep_ge_half G W hind (by omega)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    by_cases hWeq : 2 * #W = n
    · have h1 := hH (W : Set V) (by rw [Set.ncard_coe_finset]; omega)
      have h1q : ((n : ℚ) ^ 2) < 50 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ) := by
        exact_mod_cast h1
      have hWq : 2 * (#W : ℚ) = (n : ℚ) := by exact_mod_cast hWeq
      nlinarith
    have hWgt : n < 2 * #W := by omega
    let M : ℚ := (#W : ℚ) / (n : ℚ)
    let t : ℚ := M - 1 / 2
    have ht_pos : 0 < t := by
      dsimp [t, M]
      rw [sub_pos, lt_div_iff₀ hn_pos]
      have : (n : ℚ) < 2 * (#W : ℚ) := by exact_mod_cast hWgt
      linarith
    have hM_le1 : M ≤ 1 := by
      dsimp [M]; rw [div_le_one hn_pos]
      exact_mod_cast Finset.card_le_univ W
    have ht_le_half : t ≤ 1 / 2 := by dsimp [t]; linarith
    let C : Fin (k + 1) → Finset V := fun i => W.filter (fun v => col v = i)
    let s : Fin (k + 1) → ℚ := fun i => (#(C i) : ℚ) / (n : ℚ)
    let d : Fin (k + 1) → ℚ := fun i => max 0 (t - s i)
    let E : ℚ := ((G.induce (W : Set V)).edgeSet.ncard : ℚ)
    let degC : Fin (k + 1) → ℚ := fun i => (crossEdges G (C i) (W \ C i) : ℚ)
    have hC_ind : ∀ i : Fin (k + 1), ∀ u ∈ C i, ∀ v ∈ C i, ¬ G.Adj u v := by
      intro i u hu v hv huv
      have hu' := Finset.mem_filter.mp hu
      have hv' := Finset.mem_filter.mp hv
      exact hcol u hu'.1 v hv'.1 huv (hu'.2.trans hv'.2.symm)
    have hs_lt_half : ∀ i : Fin (k + 1), s i < 1 / 2 := by
      intro i; by_contra hge; push Not at hge
      have h2 : (n : ℚ) ≤ 2 * (#(C i) : ℚ) := by
        dsimp [s] at hge; rw [le_div_iff₀ hn_pos] at hge; linarith
      have h2n : n ≤ 2 * #(C i) := by exact_mod_cast h2
      obtain ⟨V', hV1, hV2⟩ := sparse_of_indep_ge_half G (C i) (hC_ind i) (by omega)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    have hsum_card : (∑ i : Fin (k + 1), #(C i)) = #W := by
      have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin (k + 1)))) (t := C) (by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro v h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have hunion : (Finset.univ : Finset (Fin (k + 1))).biUnion C = W := by
        ext v; simp [C]
      rw [hunion] at h; exact h.symm
    have hsum_s : (∑ i : Fin (k + 1), s i) = 1 / 2 + t := by
      dsimp [s, t, M]
      rw [← Finset.sum_div]
      have hq : (∑ i : Fin (k + 1), (#(C i) : ℚ)) = (#W : ℚ) := by exact_mod_cast hsum_card
      rw [hq]; ring
    have hsum_deg : (∑ i : Fin (k + 1), degC i) = 2 * E := by
      have hnat : (∑ i : Fin (k + 1), crossEdges G (C i) (W \ C i)) = crossEdges G W W := by
        have hpart : ∀ i : Fin (k + 1), crossEdges G (C i) (W \ C i) = crossEdges G (C i) W := by
          intro i
          have hsub : C i ⊆ W := Finset.filter_subset _ W
          have hunion : (W \ C i) ∪ C i = W := Finset.sdiff_union_of_subset hsub
          have hdisj : Disjoint (W \ C i) (C i) := Finset.sdiff_disjoint
          conv_rhs => rw [← hunion]
          rw [crossEdges_union_right G hdisj, crossEdges_indep_self G (hC_ind i), add_zero]
        simp_rw [hpart, crossEdges_eq_sum_ite]
        rw [← Finset.sum_biUnion (by
          intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro v h1 h2
          exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        have hunion : (Finset.univ : Finset (Fin (k + 1))).biUnion C = W := by ext v; simp [C]
        rw [hunion]
      rw [crossEdges_self_eq_two_mul_induce] at hnat
      dsimp [degC, E]; exact_mod_cast hnat
    -- Per-color inequality:
    have hper : ∀ i : Fin (k + 1),
        (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2) <
          50 * ((s i + d i) * E - t * degC i) := by
      intro i
      let U : Finset V := W \ C i
      have hCsub : C i ⊆ W := Finset.filter_subset _ W
      have hdisjCU : Disjoint (C i) U := Finset.disjoint_sdiff
      have hCU_union : C i ∪ U = W := Finset.union_sdiff_of_subset hCsub
      have hcardCU : #(C i) + #U = #W := by
        rw [← Finset.card_union_of_disjoint hdisjCU, hCU_union]
      have hedgeU : ((G.induce (U : Set V)).edgeSet.ncard : ℚ) = E - degC i := by
        have h1 : crossEdges G W W = crossEdges G U U + 2 * crossEdges G (C i) U := by
          rw [← hCU_union, crossEdges_union_left G hdisjCU, crossEdges_union_right G hdisjCU,
              crossEdges_union_right G hdisjCU, crossEdges_indep_self G (hC_ind i),
              crossEdges_comm G U (C i)]
          omega
        rw [crossEdges_self_eq_two_mul_induce, crossEdges_self_eq_two_mul_induce] at h1
        have hq : 2 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ) =
            2 * ((G.induce (U : Set V)).edgeSet.ncard : ℚ) + 2 * (crossEdges G (C i) U : ℚ) := by
          exact_mod_cast h1
        dsimp [E, degC, U] at hq ⊢; linarith
      by_cases hst : t ≤ s i
      · -- Branch 1: M - s i <= 1/2, put x = 1 on U and x = (s i - t) / s i on C i
        have hdi : d i = 0 := max_eq_left (by linarith)
        have hsi_pos : 0 < s i := lt_of_lt_of_le ht_pos hst
        let r : ℚ := (s i - t) / s i
        have hr0 : 0 ≤ r := div_nonneg (by linarith) hsi_pos.le
        have hr1 : r ≤ 1 := (div_le_one hsi_pos).mpr (by linarith)
        let x : V → ℚ := fun v => if v ∈ U then 1 else if v ∈ C i then r else 0
        have hbox : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1 := fun v => by
          dsimp [x]; split_ifs <;> constructor <;> linarith
        have hsum_x : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
          have h1 : ∀ v : V, x v = (if v ∈ U then (1 : ℚ) else 0) + (if v ∈ C i then r else 0) := by
            intro v; dsimp [x]
            by_cases hU : v ∈ U
            · have hC : v ∉ C i := Finset.disjoint_right.mp hdisjCU hU
              simp [hU, hC]
            · simp [hU]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
          have hUq : (#U : ℚ) = (#W : ℚ) - (#(C i) : ℚ) := by
            have : (#(C i) : ℚ) + (#U : ℚ) = (#W : ℚ) := by exact_mod_cast hcardCU
            linarith
          have hCiq : (#(C i) : ℚ) = s i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
          have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
            dsimp [t, M]; field_simp [hn_pos.ne']; ring
          rw [hUq, hWq, hCiq]; dsimp [r]; field_simp [hsi_pos.ne']; linarith
        have hquad_x : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
            2 * ((E - degC i) + r * degC i) := by
          have hsplit : ∀ u : V, (∑ v : V, if G.Adj u v then x u * x v else 0) =
              x u * ((∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) +
                     r * (∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0)) := by
            intro u
            have h2 : ∀ v : V, (if G.Adj u v then x u * x v else 0) =
                (if v ∈ U then (if G.Adj u v then x u else 0) else 0) +
                (if v ∈ C i then (if G.Adj u v then x u * r else 0) else 0) := by
              intro v; dsimp [x]
              by_cases hU : v ∈ U
              · have hC : v ∉ C i := Finset.disjoint_right.mp hdisjCU hU
                by_cases hadj : G.Adj u v <;> simp [hU, hC, hadj]
              · by_cases hC : v ∈ C i <;> by_cases hadj : G.Adj u v <;> simp [hU, hC, hadj]
            simp_rw [h2, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
            have ha : (∑ v ∈ U, if G.Adj u v then x u else 0) = x u * (∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            have hb : (∑ v ∈ C i, if G.Adj u v then x u * r else 0) =
                x u * r * (∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            rw [ha, hb]; ring
          simp_rw [hsplit]
          have houter : ∀ f : V → ℚ, (∑ u : V, x u * f u) = (∑ u ∈ U, f u) + r * (∑ u ∈ C i, f u) := by
            intro f
            have h3 : ∀ u : V, x u * f u =
                (if u ∈ U then f u else 0) + (if u ∈ C i then r * f u else 0) := by
              intro u; dsimp [x]
              by_cases hU : u ∈ U
              · have hC : u ∉ C i := Finset.disjoint_right.mp hdisjCU hU
                simp [hU, hC]
              · by_cases hC : u ∈ C i <;> simp [hU, hC]
            simp_rw [h3, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
          rw [houter]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hUU : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) = 2 * (E - degC i) := by
            rw [← hedgeU]
            have h1 : (crossEdges G U U : ℚ) = 2 * ((G.induce (U : Set V)).edgeSet.ncard : ℚ) := by
              rw [crossEdges_self_eq_two_mul_induce]; push_cast; rfl
            rw [← h1, crossEdges_eq_sum_ite]; push_cast; rfl
          have hUC : (∑ u ∈ U, ∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0) = degC i := by
            dsimp [degC, U]; rw [crossEdges_comm, crossEdges_eq_sum_ite]; push_cast; rfl
          have hCU : (∑ u ∈ C i, ∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) = degC i := by
            dsimp [degC, U]; rw [crossEdges_eq_sum_ite]; push_cast; rfl
          have hCC : (∑ u ∈ C i, ∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0) = 0 := by
            have : crossEdges G (C i) (C i) = 0 := crossEdges_indep_self G (hC_ind i)
            rw [crossEdges_eq_sum_ite] at this; exact_mod_cast this
          rw [hUU, hUC, hCU, hCC]; ring
        have hgt : (n : ℚ) ^ 2 < 25 * (2 * ((E - degC i) + r * degC i)) := by
          by_contra hle; push Not at hle
          obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum_x
            (by rw [hquad_x]; exact hle)
          exact absurd hV2 (not_le.mpr (hH V' hV1))
        have hmul := mul_lt_mul_of_pos_right hgt hsi_pos
        rw [hdi]
        have hR : 25 * (2 * ((E - degC i) + r * degC i)) * s i = 50 * ((s i + 0) * E - t * degC i) := by
          dsimp [r]; field_simp [hsi_pos.ne']; ring
        linarith
      · -- Branch 2: s i < t, so U = W \ C i has size > n/2 and is k-colorable!
        push Not at hst
        have hdi : d i = t - s i := max_eq_right (by linarith)
        have hU_ge : n ≤ 2 * #U := by
          have hUq : (#U : ℚ) = (1 / 2 + d i) * (n : ℚ) := by
            have h1 : (#(C i) : ℚ) + (#U : ℚ) = (#W : ℚ) := by exact_mod_cast hcardCU
            have hCiq : (#(C i) : ℚ) = s i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
            have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
              dsimp [t, M]; field_simp [hn_pos.ne']; ring
            rw [hdi]; linarith
          have hdi_pos : 0 < d i := by rw [hdi]; linarith
          have : (n : ℚ) ≤ 2 * (#U : ℚ) := by rw [hUq]; nlinarith
          exact_mod_cast this
        -- Construct k-coloring on U by removing color i!
        let colU : V → Fin k := fun v =>
          if hlt : (col v).val < i.val then ⟨(col v).val, by omega⟩
          else if hgt : i.val < (col v).val then ⟨(col v).val - 1, by omega⟩
          else ⟨0, by omega⟩
        have hcolU : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → colU x ≠ colU y := by
          intro x hx y hy hxy heq
          have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
          have hyW : y ∈ W := (Finset.mem_sdiff.mp hy).1
          have hxi : col x ≠ i := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxW, h⟩)
          have hyi : col y ≠ i := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyW, h⟩)
          have hxyne : col x ≠ col y := hcol x hxW y hyW hxy
          have hval := congrArg Fin.val heq
          dsimp [colU] at hval
          have hxne : (col x).val ≠ i.val := fun h => hxi (Fin.ext h)
          have hyne : (col y).val ≠ i.val := fun h => hyi (Fin.ext h)
          by_cases hxi_lt : (col x).val < i.val <;> by_cases hyi_lt : (col y).val < i.val
          · simp only [hxi_lt, hyi_lt, ↓reduceDIte] at hval; exact hxyne (Fin.ext hval)
          · have hgt_y : i.val < (col y).val := by omega
            simp only [hxi_lt, hyi_lt, hgt_y, ↓reduceDIte] at hval; omega
          · have hgt_x : i.val < (col x).val := by omega
            simp only [hxi_lt, hyi_lt, hgt_x, ↓reduceDIte] at hval; omega
          · have hgt_x : i.val < (col x).val := by omega
            have hgt_y : i.val < (col y).val := by omega
            simp only [hxi_lt, hyi_lt, hgt_x, hgt_y, ↓reduceDIte] at hval
            exact hxyne (Fin.ext (by omega))
        have hih := ih (by omega) U colU hcolU hU_ge
        rw [hedgeU] at hih
        have hUq : (#U : ℚ) = (1 / 2 + d i) * (n : ℚ) := by
          have h1 : (#(C i) : ℚ) + (#U : ℚ) = (#W : ℚ) := by exact_mod_cast hcardCU
          have hCiq : (#(C i) : ℚ) = s i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
          have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
            dsimp [t, M]; field_simp [hn_pos.ne']; ring
          rw [hdi]; linarith
        have hih' : (n : ℚ) ^ 2 * (1 + 4 * d i + 8 * d i ^ 2) < 50 * (E - degC i) := by
          rw [hUq] at hih; linarith
        have hmul := mul_lt_mul_of_pos_right hih' ht_pos
        have hsidi : s i + d i = t := by rw [hdi]; ring
        have hL : (n : ℚ) ^ 2 * (1 + 4 * d i + 8 * d i ^ 2) * t =
            (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2) := by
          rw [← hsidi]; ring
        have hR : 50 * (E - degC i) * t = 50 * ((s i + d i) * E - t * degC i) := by
          rw [hsidi]; ring
        linarith
    -- Sum hper over all i : Fin (k + 1)!
    have hsum_per : (∑ i : Fin (k + 1), (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2)) <
        ∑ i : Fin (k + 1), 50 * ((s i + d i) * E - t * degC i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hper i)
    let Dsum : ℚ := ∑ i : Fin (k + 1), d i
    have hDsum_nn : 0 ≤ Dsum := Finset.sum_nonneg fun i _ => le_max_left _ _
    have hLHS_simp : (∑ i : Fin (k + 1), 50 * ((s i + d i) * E - t * degC i)) =
        50 * ((1 / 2 - t + Dsum) * E) := by
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, hsum_s, hsum_deg]
      dsimp [Dsum]; ring
    have hden_pos : 0 < 1 / 2 - t + Dsum := by
      by_cases hth : t < 1 / 2
      · linarith
      · have hteq : t = 1 / 2 := le_antisymm ht_le_half (not_lt.mp hth)
        have h0 : 0 < d ⟨0, Nat.succ_pos k⟩ := by
          dsimp [d]; rw [lt_max_iff]; right
          have hlt := hs_lt_half ⟨0, Nat.succ_pos k⟩
          change 0 < t - s ⟨0, Nat.succ_pos k⟩
          linarith
        have hle : d ⟨0, Nat.succ_pos k⟩ ≤ Dsum :=
          Finset.single_le_sum (f := d) (fun i _ => le_max_left _ _) (Finset.mem_univ _)
        linarith
    have hsq_sum : 0 ≤ ∑ i : Fin (k + 1), (d i - t / 2) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsq_exp : (∑ i : Fin (k + 1), (d i - t / 2) ^ 2) =
        (∑ i : Fin (k + 1), d i ^ 2) - t * Dsum + ((k + 1 : ℕ) : ℚ) * (t ^ 2 / 4) := by
      have h1 : ∀ i : Fin (k + 1), (d i - t / 2) ^ 2 = d i ^ 2 - t * d i + t ^ 2 / 4 := fun i => by ring
      dsimp [Dsum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hRHS_ge : (1 + 4 * t + 8 * t ^ 2) * (1 / 2 - t + Dsum) ≤
        (1 / 2 + t) + Dsum + 4 * t * Dsum + 8 * t * (∑ i : Fin (k + 1), d i ^ 2) := by
      have hk4 : ((k + 1 : ℕ) : ℚ) ≤ 4 := by exact_mod_cast hk
      have hdiff : ((1 / 2 + t) + Dsum + 4 * t * Dsum + 8 * t * (∑ i : Fin (k + 1), d i ^ 2)) -
          (1 + 4 * t + 8 * t ^ 2) * (1 / 2 - t + Dsum) =
          (4 - ((k + 1 : ℕ) : ℚ)) * (2 * t ^ 3) + 8 * t * (∑ i : Fin (k + 1), (d i - t / 2) ^ 2) := by
        rw [hsq_exp]; ring
      have ht3 : 0 ≤ (4 - ((k + 1 : ℕ) : ℚ)) * (2 * t ^ 3) := by positivity
      have ht8 : 0 ≤ 8 * t * (∑ i : Fin (k + 1), (d i - t / 2) ^ 2) := by positivity
      linarith
    have hRHS_eq : (∑ i : Fin (k + 1), (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2)) =
        (n : ℚ) ^ 2 * ((1 / 2 + t) + Dsum + 4 * t * Dsum + 8 * t * (∑ i : Fin (k + 1), d i ^ 2)) := by
      dsimp [Dsum]
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_s]
    rw [hRHS_eq, hLHS_simp] at hsum_per
    have hcomb : (n : ℚ) ^ 2 * (1 + 4 * t + 8 * t ^ 2) * (1 / 2 - t + Dsum) <
        (50 * E) * (1 / 2 - t + Dsum) := by
      have hn2 : 0 ≤ (n : ℚ) ^ 2 := sq_nonneg _
      nlinarith only [hsum_per, hRHS_ge, hn2]
    have hdiv := lt_of_mul_lt_mul_right hcomb hden_pos.le
    have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
      dsimp [t, M]; field_simp [hn_pos.ne']; ring
    rw [hWq]; dsimp [E] at hdiv
    have hpoly : 8 * ((1 / 2 + t) * (n : ℚ)) ^ 2 - 4 * ((1 / 2 + t) * (n : ℚ)) * (n : ℚ) + (n : ℚ) ^ 2 =
        (n : ℚ) ^ 2 * (1 + 4 * t + 8 * t ^ 2) := by ring
    rw [hpoly]; exact hdiv

private lemma four_color_subset_Q0 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h4 : G.Colorable 4) (W : Finset V) (hW : Fintype.card V ≤ 2 * #W) :
    8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
      25 * (crossEdges G W W : ℤ) := by
  obtain ⟨c⟩ := h4
  have hq := k_color_subset_Q0 G hn hH 4 (le_refl 4) W c (fun _ _ _ _ huv => c.valid huv) hW
  rw [crossEdges_self_eq_two_mul_induce]
  have hq' : ((8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 : ℤ) : ℚ) <
      ((25 * (2 * (G.induce (W : Set V)).edgeSet.ncard : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc 8 * (#W : ℚ) ^ 2 - 4 * (#W : ℚ) * (Fintype.card V : ℚ) + (Fintype.card V : ℚ) ^ 2
        < 50 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ) := hq
      _ = 25 * (2 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ)) := by ring
  exact_mod_cast hq'

/- Color-class pair/triple bounds and sharpened 4-colorable floor -/
private lemma col_sum_weight {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : V → Fin k) (w : Fin k → ℚ) :
    (∑ v : V, w (c v)) = ∑ i : Fin k, w i * (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) := by
  have hpart : (∑ v : V, w (c v)) = ∑ i : Fin k, ∑ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) = w i :=
    fun v hv => congrArg w (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma col_quad_sum {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin k)) (w : Fin k → ℚ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ i : Fin k, ∑ j : Fin k, w i * w j *
        (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                      ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => c u) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
      (∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ j : Fin k, w i * w j *
        (#(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)) : ℚ) := by
    intro u hu
    have hcu : c u = i := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => c v) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = j),
        (if G.Adj u v then w (c u) * w (c v) else 0) =
        if G.Adj u v then w i * w j else 0 := fun v hv => by rw [hcu, (Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]; congr 1
  dsimp [crossEdges]; push_cast; rfl

private lemma col_pair_cut {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k)) (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j : Fin k} (hij : i ≠ j)
    (hai : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) < 1 / 2)
    (haj : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ))
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ)) *
      (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                    ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun p => (Finset.univ : Finset V).filter (fun v => c v = p)
  let a : Fin k → ℚ := fun p => (#(C p) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun p q => (crossEdges G (C p) (C q) : ℚ)
  let r : ℚ := (1 / 2 - a i) / a j
  have hr0 : 0 ≤ r := div_nonneg (by linarith) haj.le
  have hr1 : r ≤ 1 := (div_le_one haj).mpr (by linarith)
  let w : Fin k → ℚ := fun p => if p = i then 1 else if p = j then r else 0
  have hbox : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [col_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ p : Fin k, w p * (#(C p) : ℚ)
    have h1 : ∀ p : Fin k, w p * (#(C p) : ℚ) =
        (if p = i then (#(C p) : ℚ) else 0) + (if p = j then r * (#(C p) : ℚ) else 0) := by
      intro p; dsimp [w]; by_cases hpi : p = i
      · subst hpi; simp [hij]
      · by_cases hpj : p = j <;> simp [hpi, hpj, hij.symm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have haj' : a j ≠ 0 := haj.ne'
    rw [hCi, hCj]; dsimp [r]; field_simp [haj']; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) = 2 * r * E i j := by
    rw [col_quad_sum G c w]
    change (∑ p1 : Fin k, ∑ p2 : Fin k, w p1 * w p2 * E p1 p2) = 2 * r * E i j
    have hsym : ∀ p q : Fin k, E p q = E q p := fun p q => by
      dsimp [E]; exact_mod_cast crossEdges_comm G (C p) (C q)
    have hdiag : ∀ p : Fin k, E p p = 0 := fun p => by
      dsimp [E]
      have : crossEdges G (C p) (C p) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
        c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      exact_mod_cast this
    have hout : ∀ p1 : Fin k, (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
        (if p1 = i then r * E i j else 0) + (if p1 = j then r * E j i else 0) := by
      intro p1
      have hin : ∀ c1 : ℚ, w p1 = c1 → (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
          c1 * (E p1 i + r * E p1 j) := by
        intro c1 hc1
        have h2 : ∀ p2 : Fin k, w p1 * w p2 * E p1 p2 =
            (if p2 = i then c1 * E p1 p2 else 0) + (if p2 = j then c1 * r * E p1 p2 else 0) := by
          intro p2; rw [hc1]; dsimp [w]; by_cases h2i : p2 = i
          · subst h2i; simp [hij]
          · by_cases h2j : p2 = j <;> simp [h2i, h2j, hij.symm]
        simp_rw [h2, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      by_cases h1i : p1 = i
      · subst h1i; rw [hin 1 (by dsimp [w]; simp), hdiag p1]; simp [hij]
      · by_cases h1j : p1 = j
        · subst h1j; rw [hin r (by dsimp [w]; simp [h1i]), hdiag p1]; simp [h1i]
        · rw [hin 0 (by dsimp [w]; simp [h1i, h1j])]; simp [h1i, h1j]
    simp_rw [hout, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym j i]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * r * E i j) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hbox hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt haj
  have haj' : a j ≠ 0 := haj.ne'
  have hs : 25 * (2 * r * E i j) * a j = 50 * (1 / 2 - a i) * E i j := by
    dsimp [r]; field_simp [haj']; ring
  change (n : ℚ) ^ 2 * a j < 50 * (1 / 2 - a i) * E i j
  rw [← hs]; exact hmul

private lemma col_triple_cut {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k)) (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j t : Fin k} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (hat : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ))
    (hle : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) ≤ 1 / 2)
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) *
        (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                      ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) +
      (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) -
        (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) *
        ((crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                       ((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) +
         (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = j))
                       ((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ))) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun p => (Finset.univ : Finset V).filter (fun v => c v = p)
  let a : Fin k → ℚ := fun p => (#(C p) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun p q => (crossEdges G (C p) (C q) : ℚ)
  let r : ℚ := (1 / 2 - a i - a j) / a t
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hat.le
  have hr1 : r ≤ 1 := (div_le_one hat).mpr (by linarith)
  let w : Fin k → ℚ := fun p => if p = i ∨ p = j then 1 else if p = t then r else 0
  have hbox : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [col_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ p : Fin k, w p * (#(C p) : ℚ)
    have h1 : ∀ p : Fin k, w p * (#(C p) : ℚ) =
        (if p = i then (#(C p) : ℚ) else 0) + (if p = j then (#(C p) : ℚ) else 0) +
        (if p = t then r * (#(C p) : ℚ) else 0) := by
      intro p; dsimp [w]; by_cases hpi : p = i
      · subst hpi; simp [hij, hit]
      · by_cases hpj : p = j
        · subst hpj; simp [hpi, hjt]
        · by_cases hpt : p = t <;> simp [hpi, hpj, hpt, hit.symm, hjt.symm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCt : (#(C t) : ℚ) = a t * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hat' : a t ≠ 0 := hat.ne'
    rw [hCi, hCj, hCt]; dsimp [r]; field_simp [hat']; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      2 * (E i j + r * (E i t + E j t)) := by
    rw [col_quad_sum G c w]
    change (∑ p1 : Fin k, ∑ p2 : Fin k, w p1 * w p2 * E p1 p2) = 2 * (E i j + r * (E i t + E j t))
    have hsym : ∀ p q : Fin k, E p q = E q p := fun p q => by
      dsimp [E]; exact_mod_cast crossEdges_comm G (C p) (C q)
    have hdiag : ∀ p : Fin k, E p p = 0 := fun p => by
      dsimp [E]
      have : crossEdges G (C p) (C p) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
        c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      exact_mod_cast this
    have hout : ∀ p1 : Fin k, (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
        (if p1 = i then E i j + r * E i t else 0) +
        (if p1 = j then E j i + r * E j t else 0) +
        (if p1 = t then r * E t i + r * E t j else 0) := by
      intro p1
      have hin : ∀ c1 : ℚ, w p1 = c1 → (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
          c1 * (E p1 i + E p1 j + r * E p1 t) := by
        intro c1 hc1
        have h2 : ∀ p2 : Fin k, w p1 * w p2 * E p1 p2 =
            (if p2 = i then c1 * E p1 p2 else 0) + (if p2 = j then c1 * E p1 p2 else 0) +
            (if p2 = t then c1 * r * E p1 p2 else 0) := by
          intro p2; rw [hc1]; dsimp [w]; by_cases h2i : p2 = i
          · subst h2i; simp [hij, hit]
          · by_cases h2j : p2 = j
            · subst h2j; simp [h2i, hjt]
            · by_cases h2t : p2 = t <;> simp [h2i, h2j, h2t, hit.symm, hjt.symm]
        simp_rw [h2, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      by_cases h1i : p1 = i
      · subst h1i; rw [hin 1 (by dsimp [w]; simp), hdiag p1]; simp [hij, hit]
      · by_cases h1j : p1 = j
        · subst h1j; rw [hin 1 (by dsimp [w]; simp [h1i]), hdiag p1]; simp [h1i, hjt]
        · by_cases h1t : p1 = t
          · subst h1t; rw [hin r (by dsimp [w]; simp [h1i, h1j]), hdiag p1]; simp [h1i, h1j]; ring
          · rw [hin 0 (by dsimp [w]; simp [h1i, h1j, h1t])]; simp [h1i, h1j, h1t]
    simp_rw [hout, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym j i, hsym t i, hsym t j]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * (E i j + r * (E i t + E j t))) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hbox hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt hat
  have hat' : a t ≠ 0 := hat.ne'
  have hs : 25 * (2 * (E i j + r * (E i t + E j t))) * a t =
      50 * (a t * E i j + (1 / 2 - a i - a j) * (E i t + E j t)) := by
    dsimp [r]; field_simp [hat']; ring
  change (n : ℚ) ^ 2 * a t < 50 * (a t * E i j + (1 / 2 - a i - a j) * (E i t + E j t))
  rw [← hs]; exact hmul

private lemma titu_two {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    4 / (x + y) ≤ 1 / x + 1 / y := by
  have hsum : 0 < x + y := by linarith
  rw [div_le_iff₀ hsum]
  have hid : (1 / x + 1 / y) * (x + y) - 4 = (x - y) ^ 2 / (x * y) := by
    field_simp [hx.ne', hy.ne']; ring
  have hnn : 0 ≤ (x - y) ^ 2 / (x * y) := by positivity
  linarith

private lemma titu_three' {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    9 / (x + y + z) ≤ 1 / x + 1 / y + 1 / z := by
  have hsum : 0 < x + y + z := by linarith
  rw [div_le_iff₀ hsum]
  have hid : (1 / x + 1 / y + 1 / z) * (x + y + z) - 9 =
      (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    field_simp [hx.ne', hy.ne', hz.ne']; ring
  have hnn : 0 ≤ (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    positivity
  linarith

set_option maxHeartbeats 800000 in
/-- Sorted 4-coloring structural theorem: eliminates Case 4B (under `250 * e < 29 * n^2`),
proves `11196 * n^2 < 100000 * e`, and yields the exact `1/x0 + 1/x1 + 1/x2` inequality. -/
private lemma sorted_four_coloring_bounds {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h4 : G.Colorable 4) (hnot3 : ¬ G.Colorable 3)
    (he29 : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2) :
    ∃ c : G.Coloring (Fin 4),
      let C : Fin 4 → Finset V := fun i => Finset.univ.filter (fun v => c v = i);
      let n := Fintype.card V;
      let a : Fin 4 → ℚ := fun i => (#(C i) : ℚ) / (n : ℚ);
      #(C 3) ≤ #(C 2) ∧ #(C 2) ≤ #(C 1) ∧ #(C 1) ≤ #(C 0) ∧
      0 < #(C 3) ∧ n < 2 * (#(C 1) + #(C 2)) ∧
      (∀ i : Fin 4, 2 * #(C i) < n) ∧
      11196 * n ^ 2 < 100000 * G.edgeSet.ncard ∧
      (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) < 50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) ∧
      (n : ℚ) ^ 2 * ((9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 *
        (1 / (1 / 2 - a 0) + 1 / (1 / 2 - a 1) + 1 / (1 / 2 - a 2))) <
        50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) := by
  obtain ⟨c0⟩ := h4
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  let sz0 : Fin 4 → ℕ := fun i => #((Finset.univ : Finset V).filter (fun v => c0 v = i))
  let ord : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => OrderDual.toDual (sz0 i))
  let c : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun v => ord.symm (c0 v))
    (fun {u v} huv h => c0.valid huv (ord.symm.injective h))
  let C : Fin 4 → Finset V := fun i => (Finset.univ : Finset V).filter (fun v => c v = i)
  have hC_card : ∀ i : Fin 4, #(C i) = sz0 (ord i) := by
    intro i; dsimp [C, sz0]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ord.symm (c0 v) = i ↔ c0 v = ord i
    exact Equiv.symm_apply_eq ord
  have hmono : ∀ i j : Fin 4, i ≤ j → #(C j) ≤ #(C i) := fun i j hij => by
    rw [hC_card i, hC_card j]
    exact Tuple.monotone_sort (fun t : Fin 4 => OrderDual.toDual (sz0 t)) hij
  have hC3_pos : 0 < #(C 3) := by
    by_contra h0; push Not at h0
    apply hnot3
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v).val, ?_⟩) ?_⟩
    · have hne3 : c v ≠ 3 := fun hv3 => by
        have hmem : v ∈ C 3 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩
        have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
      have := (c v).isLt; omega
    · intro u v huv heq; exact c.valid huv (Fin.ext (Fin.mk.inj heq))
  let a : Fin 4 → ℚ := fun i => (#(C i) : ℚ) / (n : ℚ)
  have ha_mono : a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 := ⟨
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 2 3 (by decide)) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 1 2 (by decide)) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 0 1 (by decide)) hn_pos.le⟩
  have ha3_pos : 0 < a 3 := div_pos (by exact_mod_cast hC3_pos) hn_pos
  have ha2_pos : 0 < a 2 := lt_of_lt_of_le ha3_pos ha_mono.1
  have ha1_pos : 0 < a 1 := lt_of_lt_of_le ha2_pos ha_mono.2.1
  have ha0_pos : 0 < a 0 := lt_of_lt_of_le ha1_pos ha_mono.2.2
  have hC_lt_half : ∀ i : Fin 4, 2 * #(C i) < n := by
    intro i; by_contra hge; push Not at hge
    obtain ⟨V', hV1, hV2⟩ := sparse_of_indep_ge_half G (C i)
      (fun u hu v hv huv => c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      (by omega)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have ha_lt_half : ∀ i : Fin 4, a i < 1 / 2 := fun i => by
    dsimp [a]; rw [div_lt_iff₀ hn_pos]
    have : (2 * #(C i) : ℚ) < (n : ℚ) := by exact_mod_cast hC_lt_half i
    linarith
  have hsum_a : a 0 + a 1 + a 2 + a 3 = 1 := by
    have hcard : #(C 0) + #(C 1) + #(C 2) + #(C 3) = n := by
      have h := col_sum_weight (fun v => c v) (fun _ => (1 : ℚ))
      simp only [Fin.sum_univ_four, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
      have : ((#(C 0) + #(C 1) + #(C 2) + #(C 3) : ℕ) : ℚ) = (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    dsimp [a]; field_simp [hn_pos.ne']
    have : (#(C 0) : ℚ) + (#(C 1) : ℚ) + (#(C 2) : ℚ) + (#(C 3) : ℚ) = (n : ℚ) := by exact_mod_cast hcard
    linarith
  let E : Fin 4 → Fin 4 → ℚ := fun i j => (crossEdges G (C i) (C j) : ℚ)
  have hE_symm : ∀ i j : Fin 4, E i j = E j i := fun i j => by
    dsimp [E]; exact_mod_cast crossEdges_comm G (C i) (C j)
  have hE_diag : ∀ i : Fin 4, E i i = 0 := fun i => by
    dsimp [E]
    have : crossEdges G (C i) (C i) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
      c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
    exact_mod_cast this
  have htotE : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = (G.edgeSet.ncard : ℚ) := by
    have hq := col_quad_sum G c (fun _ => (1 : ℚ))
    simp only [one_mul, Fin.sum_univ_four] at hq
    have hL : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0) = 2 * (G.edgeSet.ncard : ℚ) := by
      have hnat : (∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0) = 2 * G.edgeSet.ncard := by
        rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
      exact_mod_cast hnat
    rw [hL] at hq
    change 2 * (G.edgeSet.ncard : ℚ) =
      (E 0 0 + E 0 1 + E 0 2 + E 0 3) + (E 1 0 + E 1 1 + E 1 2 + E 1 3) +
      (E 2 0 + E 2 1 + E 2 2 + E 2 3) + (E 3 0 + E 3 1 + E 3 2 + E 3 3) at hq
    rw [hE_diag 0, hE_diag 1, hE_diag 2, hE_diag 3,
      hE_symm 1 0, hE_symm 2 0, hE_symm 2 1, hE_symm 3 0, hE_symm 3 1, hE_symm 3 2] at hq
    linarith
  have hdiv_step : ∀ {p q r : ℚ}, 0 < q → (n : ℚ) ^ 2 * p < 50 * q * r → (n : ℚ) ^ 2 * (p / q) < 50 * r := by
    intro p q r hq hlt
    have h1 : (n : ℚ) ^ 2 * p / q < 50 * r := (div_lt_iff₀ hq).mpr (by linarith)
    linarith [mul_div_assoc ((n : ℚ) ^ 2) p q]
  -- Eliminate Case 4B (`a 1 + a 2 <= 1/2`): gives 250 * e > 29 * n^2!
  have h4A_strict : 1 / 2 < a 1 + a 2 := by
    by_contra h4B; push Not at h4B
    have h03 : 1 / 2 ≤ a 0 + a 3 := by linarith
    have h02 : 1 / 2 ≤ a 0 + a 2 := by linarith [ha_mono.1]
    have h01 : 1 / 2 ≤ a 0 + a 1 := by linarith [ha_mono.2.1]
    have hp01 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide) (ha_lt_half 0) ha1_pos h01
    have hp02 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide) (ha_lt_half 0) ha2_pos h02
    have hp03 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (ha_lt_half 0) ha3_pos h03
    have h123 : 1 / 2 ≤ a 1 + a 2 + a 3 := by linarith [ha_lt_half 0]
    have ht3 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide) (by decide) (by decide) ha3_pos h4B h123
    have ht2 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos (by linarith [ha_mono.1]) (by linarith)
    have ht1 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos (by linarith [ha_mono.1, ha_mono.2.1]) (by linarith)
    change (n : ℚ) ^ 2 * a 1 < 50 * (1 / 2 - a 0) * E 0 1 at hp01
    change (n : ℚ) ^ 2 * a 2 < 50 * (1 / 2 - a 0) * E 0 2 at hp02
    change (n : ℚ) ^ 2 * a 3 < 50 * (1 / 2 - a 0) * E 0 3 at hp03
    change (n : ℚ) ^ 2 * a 3 < 50 * (a 3 * E 1 2 + (1 / 2 - a 1 - a 2) * (E 1 3 + E 2 3)) at ht3
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) at ht2
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) at ht1
    rw [hE_symm 3 2] at ht2; rw [hE_symm 2 1, hE_symm 3 1] at ht1
    have hx0 : 0 < 1 / 2 - a 0 := by linarith [ha_lt_half 0]
    have hsum0 : (n : ℚ) ^ 2 * (1 - a 0) < 50 * (1 / 2 - a 0) * (E 0 1 + E 0 2 + E 0 3) := by
      have h123' : a 1 + a 2 + a 3 = 1 - a 0 := by linarith
      nlinarith only [hp01, hp02, hp03, h123']
    have hsum1 : (n : ℚ) ^ 2 * (1 - a 0) < 50 * a 0 * (E 1 2 + E 1 3 + E 2 3) := by
      have ha1_eq : a 1 = 1 - a 0 - a 2 - a 3 := by linarith
      have hL : (n : ℚ) ^ 2 * a 3 + (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 1 = (n : ℚ) ^ 2 * (1 - a 0) := by rw [ha1_eq]; ring
      have hR : (a 3 * E 1 2 + (1 / 2 - a 1 - a 2) * (E 1 3 + E 2 3)) +
          (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 2 3)) +
          (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 1 2 + E 1 3)) =
          a 0 * (E 1 2 + E 1 3 + E 2 3) := by rw [ha1_eq]; ring
      linarith
    have hdiv0 := hdiv_step hx0 hsum0
    have hdiv1 := hdiv_step ha0_pos hsum1
    have hsum_all : (n : ℚ) ^ 2 * ((1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0) < 50 * (G.edgeSet.ncard : ℚ) := by
      rw [← htotE]; linarith
    have hcoeff : (29 / 5 : ℚ) ≤ (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 := by
      have hden : 0 < 2 * a 0 * (1 / 2 - a 0) := mul_pos (mul_pos two_pos ha0_pos) hx0
      have hid : (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 = (1 - a 0) / (2 * a 0 * (1 / 2 - a 0)) := by
        have h1 : (1 - a 0) / (1 / 2 - a 0) * (1 / 2 - a 0) = 1 - a 0 := div_mul_cancel₀ _ hx0.ne'
        have h2 : (1 - a 0) / a 0 * a 0 = 1 - a 0 := div_mul_cancel₀ _ ha0_pos.ne'
        rw [eq_div_iff hden.ne']
        linear_combination 2 * a 0 * h1 + 2 * (1 / 2 - a 0) * h2
      rw [hid, le_div_iff₀ hden]
      nlinarith only [sq_nonneg (58 * a 0 - 17)]
    have he29q : 250 * (G.edgeSet.ncard : ℚ) < 29 * (n : ℚ) ^ 2 := by exact_mod_cast he29
    have hn2 : 0 < (n : ℚ) ^ 2 := sq_pos_of_pos hn_pos
    nlinarith only [hsum_all, hcoeff, he29q, hn2]
  -- Now Case 4A (`1/2 < a 1 + a 2`): derive the exact `1/x0 + 1/x1 + 1/x2` and `3*(1-a3)/(1/2+a3)` bounds!
  have h12_nat : n < 2 * (#(C 1) + #(C 2)) := by
    have : (n : ℚ) < 2 * ((#(C 1) : ℚ) + (#(C 2) : ℚ)) := by
      dsimp [a] at h4A_strict; rw [← add_div, lt_div_iff₀ hn_pos] at h4A_strict; linarith
    exact_mod_cast this
  have h03 : a 0 + a 3 ≤ 1 / 2 := by linarith
  have h13 : a 1 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.2]
  have h23 : a 2 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.1]
  have ht01 := col_triple_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos h03 (by linarith [ha_lt_half 2])
  have ht02 := col_triple_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos h03 (by linarith [ha_lt_half 1])
  have ht10 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha0_pos h13 (by linarith [ha_lt_half 2])
  have ht12 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos h13 (by linarith [ha_lt_half 0])
  have ht20 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha0_pos h23 (by linarith [ha_lt_half 1])
  have ht21 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos h23 (by linarith [ha_lt_half 0])
  change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 3 1)) at ht01
  change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 3 2)) at ht02
  change (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 0 + E 3 0)) at ht10
  change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) at ht12
  change (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 0 + E 3 0)) at ht20
  change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) at ht21
  rw [hE_symm 3 1] at ht01 ht21; rw [hE_symm 3 2] at ht02 ht12; rw [hE_symm 3 0] at ht10 ht20
  rw [hE_symm 1 0] at ht10; rw [hE_symm 2 0] at ht20; rw [hE_symm 2 1] at ht21
  let x0 : ℚ := 1 / 2 - a 0; let x1 : ℚ := 1 / 2 - a 1; let x2 : ℚ := 1 / 2 - a 2
  have hx0 : 0 < x0 := by dsimp [x0]; linarith [ha_lt_half 0]
  have hx1 : 0 < x1 := by dsimp [x1]; linarith [ha_lt_half 1]
  have hx2 : 0 < x2 := by dsimp [x2]; linarith [ha_lt_half 2]
  have hp01_1 := hdiv_step hx0 (col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide) (ha_lt_half 0) ha1_pos (by linarith [ha_mono.2.1, ha_mono.2.2]))
  have hp01_2 := hdiv_step hx1 (col_pair_cut G hH c hn_pos (show (1 : Fin 4) ≠ 0 by decide) (ha_lt_half 1) ha0_pos (by linarith [ha_mono.2.1, ha_mono.2.2]))
  have hp02_1 := hdiv_step hx0 (col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide) (ha_lt_half 0) ha2_pos (by linarith [ha_mono.2.2]))
  have hp02_2 := hdiv_step hx2 (col_pair_cut G hH c hn_pos (show (2 : Fin 4) ≠ 0 by decide) (ha_lt_half 2) ha0_pos (by linarith [ha_mono.2.2]))
  have hp12_1 := hdiv_step hx1 (col_pair_cut G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide) (ha_lt_half 1) ha2_pos h4A_strict.le)
  have hp12_2 := hdiv_step hx2 (col_pair_cut G hH c hn_pos (show (2 : Fin 4) ≠ 1 by decide) (ha_lt_half 2) ha1_pos (by linarith))
  change (n : ℚ) ^ 2 * (a 1 / x0) < 50 * E 0 1 at hp01_1
  change (n : ℚ) ^ 2 * (a 0 / x1) < 50 * E 1 0 at hp01_2
  change (n : ℚ) ^ 2 * (a 2 / x0) < 50 * E 0 2 at hp02_1
  change (n : ℚ) ^ 2 * (a 0 / x2) < 50 * E 2 0 at hp02_2
  change (n : ℚ) ^ 2 * (a 2 / x1) < 50 * E 1 2 at hp12_1
  change (n : ℚ) ^ 2 * (a 1 / x2) < 50 * E 2 1 at hp12_2
  rw [hE_symm 1 0] at hp01_2; rw [hE_symm 2 0] at hp02_2; rw [hE_symm 2 1] at hp12_2
  have ha0_eq : a 0 = 1 - a 1 - a 2 - a 3 := by linarith
  have htri_sum : 2 * (1 - a 3) * (n : ℚ) ^ 2 <
      50 * ((1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
        (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2) := by
    have hL : (n : ℚ) ^ 2 * a 1 + (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 0 +
        (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 0 + (n : ℚ) ^ 2 * a 1 = 2 * (1 - a 3) * (n : ℚ) ^ 2 := by
      rw [ha0_eq]; ring
    have hR : (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 1 3)) +
        (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 2 3)) +
        (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 0 1 + E 0 3)) +
        (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 2 3)) +
        (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 0 2 + E 0 3)) +
        (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 1 2 + E 1 3)) =
        (1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
        (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2 := by rw [ha0_eq]; ring
    linarith
  have hp01 : (n : ℚ) ^ 2 * ((a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2) < 50 * ((a 0 + a 1) * E 0 1) := by
    have hp : 0 < a 0 + a 1 := by linarith
    nlinarith only [hp01_1, hp01_2, hp]
  have hp02 : (n : ℚ) ^ 2 * ((a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2) < 50 * ((a 0 + a 2) * E 0 2) := by
    have hp : 0 < a 0 + a 2 := by linarith
    nlinarith only [hp02_1, hp02_2, hp]
  have hp12 : (n : ℚ) ^ 2 * ((a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2) < 50 * ((a 1 + a 2) * E 1 2) := by
    have hp : 0 < a 1 + a 2 := by linarith
    nlinarith only [hp12_1, hp12_2, hp]
  let s : ℚ := a 0 + a 1 + a 2
  have hs_eq : s = 1 - a 3 := by dsimp [s]; linarith
  have hcomb : (n : ℚ) ^ 2 * (2 * s +
      ((a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
       (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
       (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2)) <
      50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) := by
    have hR : ((1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
        (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2) +
        (a 0 + a 1) * E 0 1 + (a 0 + a 2) * E 0 2 + (a 1 + a 2) * E 1 2 =
        (1 - 2 * a 3) * (E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3) := by rw [ha0_eq]; ring
    rw [← htotE, hs_eq]; linarith
  have hN0 : (s ^ 2 - a 0 ^ 2) / 4 ≤ ((a 0 + a 1) * a 1 + (a 0 + a 2) * a 2) / 2 := by
    dsimp [s]; nlinarith only [sq_nonneg (a 1 - a 2)]
  have hN1 : (s ^ 2 - a 1 ^ 2) / 4 ≤ ((a 0 + a 1) * a 0 + (a 1 + a 2) * a 2) / 2 := by
    dsimp [s]; nlinarith only [sq_nonneg (a 0 - a 2)]
  have hN2 : (s ^ 2 - a 2 ^ 2) / 4 ≤ ((a 0 + a 2) * a 0 + (a 1 + a 2) * a 1) / 2 := by
    dsimp [s]; nlinarith only [sq_nonneg (a 0 - a 1)]
  have hSp_ge : ((s ^ 2 - a 0 ^ 2) / x0 + (s ^ 2 - a 1 ^ 2) / x1 + (s ^ 2 - a 2 ^ 2) / x2) / 4 ≤
      (a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
      (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
      (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2 := by
    have h0 := div_le_div_of_nonneg_right hN0 hx0.le
    have h1 := div_le_div_of_nonneg_right hN1 hx1.le
    have h2 := div_le_div_of_nonneg_right hN2 hx2.le
    have hid : ((a 0 + a 1) * a 1 + (a 0 + a 2) * a 2) / 2 / x0 +
        ((a 0 + a 1) * a 0 + (a 1 + a 2) * a 2) / 2 / x1 +
        ((a 0 + a 2) * a 0 + (a 1 + a 2) * a 1) / 2 / x2 =
        (a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
        (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
        (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2 := by
      field_simp [hx0.ne', hx1.ne', hx2.ne']; ring
    have hdiv4 : ∀ u v : ℚ, u / 4 / v = (u / v) / 4 := fun _ _ => by ring
    rw [hdiv4] at h0 h1 h2; linarith
  have hdecomp : ∀ t x : ℚ, x = 1 / 2 - t → 0 < x → (s ^ 2 - t ^ 2) / x = (t + 1 / 2) + (s ^ 2 - 1 / 4) / x := by
    intro t x hxt hx; rw [div_eq_iff hx.ne', add_mul, div_mul_cancel₀ _ hx.ne', hxt]; ring
  have hSp_eq : 2 * s + ((s ^ 2 - a 0 ^ 2) / x0 + (s ^ 2 - a 1 ^ 2) / x1 + (s ^ 2 - a 2 ^ 2) / x2) / 4 =
      (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (1 / x0 + 1 / x1 + 1 / x2) := by
    rw [hdecomp (a 0) x0 rfl hx0, hdecomp (a 1) x1 rfl hx1, hdecomp (a 2) x2 rfl hx2, hs_eq]
    have h0eq : a 0 = 1 - a 3 - a 1 - a 2 := by linarith
    rw [h0eq]
    simp only [div_eq_mul_inv]
    ring
  have hinv_lt : (n : ℚ) ^ 2 * ((9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 *
      (1 / x0 + 1 / x1 + 1 / x2)) < 50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) := by
    have hn2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
    rw [← hSp_eq]; nlinarith only [hcomb, hSp_ge, hn2]
  have hxs : x0 + x1 + x2 = 1 / 2 + a 3 := by dsimp [x0, x1, x2]; linarith
  have hxsum_pos : 0 < 1 / 2 + a 3 := by linarith
  have hs2_nn : 0 ≤ (1 - a 3) ^ 2 - 1 / 4 := by nlinarith only [ha_lt_half 3]
  have htitu := titu_three' hx0 hx1 hx2
  rw [hxs] at htitu
  have hmain_lt : (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) <
      50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) := by
    have hstep1 : 3 * (1 - a 3) / (1 / 2 + a 3) =
        (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (9 / (1 / 2 + a 3)) := by
      have h1 : (9 / (1 / 2 + a 3) : ℚ) * (1 / 2 + a 3) = 9 := div_mul_cancel₀ 9 hxsum_pos.ne'
      rw [div_eq_iff hxsum_pos.ne']
      linear_combination -(((1 - a 3) ^ 2 - 1 / 4) / 4) * h1
    have h1 : 3 * (1 - a 3) / (1 / 2 + a 3) ≤
        (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (1 / x0 + 1 / x1 + 1 / x2) := by
      rw [hstep1]; nlinarith only [htitu, hs2_nn]
    have hn2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
    nlinarith only [hinv_lt, h1, hn2]
  -- Deduce 11196 * n^2 < 100000 * e:
  have he11196 : 11196 * n ^ 2 < 100000 * G.edgeSet.ncard := by
    have hmul := mul_lt_mul_of_pos_right hmain_lt hxsum_pos
    have hcancel : (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) =
        (n : ℚ) ^ 2 * (3 * (1 - a 3)) := by
      have h1 : (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) = 3 * (1 - a 3) :=
        div_mul_cancel₀ _ hxsum_pos.ne'
      linear_combination (n : ℚ) ^ 2 * h1
    rw [hcancel] at hmul
    have hpoly : (2799 / 500 : ℚ) * (1 / 2 + a 3) * (1 - 2 * a 3) < 3 * (1 - a 3) := by
      nlinarith only [sq_nonneg (5598 * a 3 - 750)]
    have he_nn : (0 : ℚ) ≤ (G.edgeSet.ncard : ℚ) := Nat.cast_nonneg _
    have h1m : 0 < 1 - a 3 := by linarith [ha_lt_half 3]
    have hq : (11196 : ℚ) * (n : ℚ) ^ 2 < 100000 * (G.edgeSet.ncard : ℚ) := by
      have h1 : (n : ℚ) ^ 2 * (3 * (1 - a 3)) <
          (50 * (G.edgeSet.ncard : ℚ)) * ((1 / 2 + a 3) * (1 - 2 * a 3)) := by linarith
      have h2 : (50 * (G.edgeSet.ncard : ℚ)) * ((1 / 2 + a 3) * (1 - 2 * a 3)) ≤
          (50 * (G.edgeSet.ncard : ℚ)) * (3 * (1 - a 3) / (2799 / 500)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      have h3 : (n : ℚ) ^ 2 * (3 * (1 - a 3)) <
          (50 * (G.edgeSet.ncard : ℚ) / (2799 / 500)) * (3 * (1 - a 3)) := by linarith
      have h4 := lt_of_mul_lt_mul_right h3 (by linarith)
      linarith
    have hcast : ((11196 * n ^ 2 : ℕ) : ℚ) < ((100000 * G.edgeSet.ncard : ℕ) : ℚ) := by
      push_cast; exact hq
    exact_mod_cast hcast
  refine ⟨c, hmono 2 3 (by decide), hmono 1 2 (by decide), hmono 0 1 (by decide),
    hC3_pos, h12_nat, hC_lt_half, he11196, hmain_lt, hinv_lt⟩

/-- Once `100000 * e < 11335 * n^2`, tighten `a_3 ∈ (78/1000, 186/1000)` and `a_i ∈ (23/100, 34/100)` (`i ≠ 3`). -/
private lemma tighten_color_classes {n e : ℕ} (hn : 0 < n) (he : 100000 * e < 11335 * n ^ 2)
    {a0 a1 a2 a3 : ℚ} (ha3_pos : 0 < a3) (h0lt : a0 < 1 / 2) (h1lt : a1 < 1 / 2) (h2lt : a2 < 1 / 2) (h3lt : a3 < 1 / 2)
    (hsum : a0 + a1 + a2 + a3 = 1)
    (hmain : (n : ℚ) ^ 2 * (3 * (1 - a3) / (1 / 2 + a3)) < 50 * (1 - 2 * a3) * (e : ℚ))
    (hinv : (n : ℚ) ^ 2 * ((9 * (1 - a3) + 3 / 2) / 4 + ((1 - a3) ^ 2 - 1 / 4) / 4 *
      (1 / (1 / 2 - a0) + 1 / (1 / 2 - a1) + 1 / (1 / 2 - a2))) < 50 * (1 - 2 * a3) * (e : ℚ)) :
    78 / 1000 < a3 ∧ a3 < 186 / 1000 ∧
    (23 / 100 < a0 ∧ a0 < 34 / 100) ∧ (23 / 100 < a1 ∧ a1 < 34 / 100) ∧ (23 / 100 < a2 ∧ a2 < 34 / 100) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hn2_pos : 0 < (n : ℚ) ^ 2 := sq_pos_of_pos hn_pos
  have heq : 50 * (e : ℚ) < (2267 / 400 : ℚ) * (n : ℚ) ^ 2 := by
    have : 100000 * (e : ℚ) < 11335 * (n : ℚ) ^ 2 := by exact_mod_cast he
    linarith
  have h1m2 : 0 < 1 - 2 * a3 := by linarith
  have h50 : 50 * (1 - 2 * a3) * (e : ℚ) < (2267 / 400 : ℚ) * (1 - 2 * a3) * (n : ℚ) ^ 2 := by
    nlinarith
  have hmain_r : 3 * (1 - a3) / (1 / 2 + a3) < (2267 / 400 : ℚ) * (1 - 2 * a3) := by
    have : (n : ℚ) ^ 2 * (3 * (1 - a3) / (1 / 2 + a3)) < (n : ℚ) ^ 2 * ((2267 / 400 : ℚ) * (1 - 2 * a3)) := by
      linarith
    exact lt_of_mul_lt_mul_left this hn2_pos.le
  have hden : 0 < 1 / 2 + a3 := by linarith
  have ha3_quad : 3 * (1 - a3) < (2267 / 400 : ℚ) * (1 - 2 * a3) * (1 / 2 + a3) := by
    rwa [div_lt_iff₀ hden] at hmain_r
  have ha3_lo : 78 / 1000 < a3 := by
    by_contra hle; push Not at hle
    have : (186 / 1000 - a3) * (78 / 1000 - a3) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have ha3_hi : a3 < 186 / 1000 := by
    by_contra hge; push Not at hge
    have : (a3 - 186 / 1000) * (a3 - 78 / 1000) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hinv_r : (9 * (1 - a3) + 3 / 2) / 4 + ((1 - a3) ^ 2 - 1 / 4) / 4 *
      (1 / (1 / 2 - a0) + 1 / (1 / 2 - a1) + 1 / (1 / 2 - a2)) < (2267 / 400 : ℚ) * (1 - 2 * a3) := by
    have : (n : ℚ) ^ 2 * ((9 * (1 - a3) + 3 / 2) / 4 + ((1 - a3) ^ 2 - 1 / 4) / 4 *
        (1 / (1 / 2 - a0) + 1 / (1 / 2 - a1) + 1 / (1 / 2 - a2))) <
        (n : ℚ) ^ 2 * ((2267 / 400 : ℚ) * (1 - 2 * a3)) := by linarith
    exact lt_of_mul_lt_mul_left this hn2_pos.le
  have hsingle : ∀ u v w : ℚ, u + v + w + a3 = 1 → u < 1 / 2 → v < 1 / 2 → w < 1 / 2 →
      (9 * (1 - a3) + 3 / 2) / 4 + ((1 - a3) ^ 2 - 1 / 4) / 4 *
        (1 / (1 / 2 - u) + 1 / (1 / 2 - v) + 1 / (1 / 2 - w)) < (2267 / 400 : ℚ) * (1 - 2 * a3) →
      23 / 100 < u ∧ u < 34 / 100 := by
    intro u v w hsu hu hv hw hlt
    have hxu : 0 < 1 / 2 - u := by linarith
    have hxv : 0 < 1 / 2 - v := by linarith
    have hxw : 0 < 1 / 2 - w := by linarith
    have hvw_sum : (1 / 2 - v) + (1 / 2 - w) = a3 + u := by linarith
    have hvw_pos : 0 < a3 + u := by linarith
    have ht2 := titu_two hxv hxw
    rw [hvw_sum] at ht2
    have hs2_nn : 0 ≤ (1 - a3) ^ 2 - 1 / 4 := by nlinarith only [h3lt]
    have h2v : (9 * (1 - a3) + 3 / 2) / 4 + ((1 - a3) ^ 2 - 1 / 4) / 4 *
        (1 / (1 / 2 - u) + 4 / (a3 + u)) < (2267 / 400 : ℚ) * (1 - 2 * a3) := by
      nlinarith only [hlt, ht2, hs2_nn]
    have hden2 : 0 < 400 * (1 / 2 - u) * (a3 + u) := by positivity
    have hQ : 400 * (1 / 2 - u) * (a3 + u) * ((9 * (1 - a3) + 3 / 2) / 4 - (2267 / 400 : ℚ) * (1 - 2 * a3)) +
        100 * ((1 - a3) ^ 2 - 1 / 4) * ((a3 + u) + 4 * (1 / 2 - u)) < 0 := by
      have hmul := mul_lt_mul_of_pos_right (show (9 * (1 - a3) + 3 / 2) / 4 +
        ((1 - a3) ^ 2 - 1 / 4) / 4 * (1 / (1 / 2 - u) + 4 / (a3 + u)) - (2267 / 400 : ℚ) * (1 - 2 * a3) < 0 by linarith) hden2
      have hxu2 : (1 - 2 * u : ℚ) ≠ 0 := by linarith
      have hid : ((9 * (1 - a3) + 3 / 2) / 4 + ((1 - a3) ^ 2 - 1 / 4) / 4 * (1 / (1 / 2 - u) + 4 / (a3 + u)) -
          (2267 / 400 : ℚ) * (1 - 2 * a3)) * (400 * (1 / 2 - u) * (a3 + u)) =
          400 * (1 / 2 - u) * (a3 + u) * ((9 * (1 - a3) + 3 / 2) / 4 - (2267 / 400 : ℚ) * (1 - 2 * a3)) +
          100 * ((1 - a3) ^ 2 - 1 / 4) * ((a3 + u) + 4 * (1 / 2 - u)) := by
        have h1 : (1 / (1 / 2 - u) : ℚ) * (1 / 2 - u) = 1 := one_div_mul_cancel hxu.ne'
        have h2 : (4 / (a3 + u) : ℚ) * (a3 + u) = 4 := div_mul_cancel₀ 4 hvw_pos.ne'
        linear_combination 100 * ((1 - a3) ^ 2 - 1 / 4) * (a3 + u) * h1 +
          100 * ((1 - a3) ^ 2 - 1 / 4) * (1 / 2 - u) * h2
      linarith only [hmul, hid]
    have hLC : 0 < 1217 - 3634 * a3 := by linarith
    constructor
    · by_contra hle; push Not at hle
      have hq23 : 0 < 100 * a3 ^ 3 + 45609 / 50 * a3 ^ 2 - 1449593 / 5000 * a3 + 226743 / 10000 := by
        have hid : 100 * a3 ^ 3 + 45609 / 50 * a3 ^ 2 - 1449593 / 5000 * a3 + 226743 / 10000 =
            100 * a3 * (a3 - 3 / 20) ^ 2 + (47109 / 50 : ℚ) * (a3 - 1460843 / 9421800) ^ 2 + 2264926751 / 94218000000 := by ring
        rw [hid]; positivity
      have hd23 : -3934 * a3 ^ 2 + 49059 / 25 * a3 - 6842 / 25 < 0 := by
        have hid : -(-3934 * a3 ^ 2 + 49059 / 25 * a3 - 6842 / 25) =
            3934 * (a3 - 49059 / 196700) ^ 2 + 284857319 / 9835000 := by ring
        have hpos : 0 < 3934 * (a3 - 49059 / 196700) ^ 2 + 284857319 / 9835000 := by positivity
        linarith only [hid, hpos]
      have hexp : 400 * (1 / 2 - u) * (a3 + u) * ((9 * (1 - a3) + 3 / 2) / 4 - (2267 / 400 : ℚ) * (1 - 2 * a3)) +
          100 * ((1 - a3) ^ 2 - 1 / 4) * ((a3 + u) + 4 * (1 / 2 - u)) =
          (100 * a3 ^ 3 + 45609 / 50 * a3 ^ 2 - 1449593 / 5000 * a3 + 226743 / 10000) +
          (u - 23 / 100) * (-3934 * a3 ^ 2 + 49059 / 25 * a3 - 6842 / 25) +
          (1217 - 3634 * a3) * (u - 23 / 100) ^ 2 := by ring
      have ht1 : 0 ≤ (u - 23 / 100) * (-3934 * a3 ^ 2 + 49059 / 25 * a3 - 6842 / 25) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith only [hle]) hd23.le
      have ht2 : 0 ≤ (1217 - 3634 * a3) * (u - 23 / 100) ^ 2 := by positivity
      linarith only [hQ, hexp, hq23, ht1, ht2]
    · by_contra hge; push Not at hge
      have hq34 : 0 < 100 * a3 ^ 3 + 11986 / 25 * a3 ^ 2 - 73769 / 625 * a3 + 9119 / 1250 := by
        have hid : 100 * a3 ^ 3 + 11986 / 25 * a3 ^ 2 - 73769 / 625 * a3 + 9119 / 1250 =
            100 * a3 * (a3 - 1 / 10) ^ 2 + (12486 / 25 : ℚ) * (a3 - 12399 / 104050) ^ 2 + 6605186 / 32515625 := by ring
        rw [hid]; positivity
      have hd34 : 0 < -3934 * a3 ^ 2 + 29072 / 25 * a3 - 297 / 50 := by
        have hid : -3934 * a3 ^ 2 + 29072 / 25 * a3 - 297 / 50 =
            3934 * (a3 - 78 / 1000) * (186 / 1000 - a3) + 15538 / 125 * a3 + 6391809 / 125000 := by ring
        have hp : 0 ≤ 3934 * (a3 - 78 / 1000) * (186 / 1000 - a3) := by
          have h1 : 0 ≤ a3 - 78 / 1000 := by linarith only [ha3_lo]
          have h2 : 0 ≤ 186 / 1000 - a3 := by linarith only [ha3_hi]
          positivity
        linarith only [hid, hp, ha3_pos]
      have hexp : 400 * (1 / 2 - u) * (a3 + u) * ((9 * (1 - a3) + 3 / 2) / 4 - (2267 / 400 : ℚ) * (1 - 2 * a3)) +
          100 * ((1 - a3) ^ 2 - 1 / 4) * ((a3 + u) + 4 * (1 / 2 - u)) =
          (100 * a3 ^ 3 + 11986 / 25 * a3 ^ 2 - 73769 / 625 * a3 + 9119 / 1250) +
          (u - 34 / 100) * (-3934 * a3 ^ 2 + 29072 / 25 * a3 - 297 / 50) +
          (1217 - 3634 * a3) * (u - 34 / 100) ^ 2 := by ring
      have ht1 : 0 ≤ (u - 34 / 100) * (-3934 * a3 ^ 2 + 29072 / 25 * a3 - 297 / 50) :=
        mul_nonneg (by linarith only [hge]) hd34.le
      have ht2 : 0 ≤ (1217 - 3634 * a3) * (u - 34 / 100) ^ 2 := by positivity
      linarith only [hQ, hexp, hq34, ht1, ht2]
  refine ⟨ha3_lo, ha3_hi,
    hsingle a0 a1 a2 hsum h0lt h1lt h2lt hinv_r,
    hsingle a1 a0 a2 (by linarith) h1lt h0lt h2lt (by linarith),
    hsingle a2 a0 a1 (by linarith) h2lt h0lt h1lt (by linarith)⟩

set_option maxHeartbeats 800000 in
/-- From `four_color_subset_Q0` and `100000 * e < 11335 * n^2`, every independent set has `20 * |I| < 7 * n`. -/
private lemma alpha_lt_7_20 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h4 : G.Colorable 4)
    (hα358 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * Fintype.card V)
    (he : 100000 * G.edgeSet.ncard < 11335 * Fintype.card V ^ 2)
    (I : Set V) (hI : G.IsIndepSet I) :
    20 * I.ncard < 7 * Fintype.card V := by
  classical
  by_contra hge; push Not at hge
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  let If : Finset V := I.toFinset
  let Wf : Finset V := Finset.univ \ If
  have hIf_eq : I = (If : Set V) := by ext v; simp [If]
  have hi : I.ncard = #If := by rw [hIf_eq, Set.ncard_coe_finset]
  have hdisj : Disjoint If Wf := Finset.disjoint_sdiff
  have hunion : If ∪ Wf = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ If)
  have hcard : #If + #Wf = n := by rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have h358 : 1000 * #If < 358 * n := by rw [← hi]; exact hα358 I hI
  have hIf_ind : ∀ u ∈ If, ∀ v ∈ If, ¬ G.Adj u v := fun u hu v hv huv =>
    hI (by simpa [If] using hu) (by simpa [If] using hv) (G.ne_of_adj huv) huv
  let x : ℚ := (#If : ℚ) / (n : ℚ)
  let u : ℚ := 1 / 2 - x
  have hx_ge : 7 / 20 ≤ x := by
    dsimp [x]; rw [le_div_iff₀ hn_pos]
    have : 7 * (n : ℚ) ≤ 20 * (#If : ℚ) := by rw [← hi]; exact_mod_cast hge
    linarith
  have hu_pos : 0 < u := by
    dsimp [u, x]; rw [sub_pos, div_lt_iff₀ hn_pos]
    have : 1000 * (#If : ℚ) < 358 * (n : ℚ) := by exact_mod_cast h358
    linarith
  have hu_le : u ≤ 3 / 20 := by dsimp [u]; linarith
  let M : ℚ := 1 - x
  have hM_eq : M = 1 / 2 + u := by dsimp [M, u]; ring
  have hM_pos : 0 < M := by linarith
  have hW_ge : n ≤ 2 * #Wf := by omega
  have hQ0 := four_color_subset_Q0 G hn hH h4 Wf hW_ge
  have hQ0q : (n : ℚ) ^ 2 * (8 * M ^ 2 - 4 * M + 1) < 25 * (crossEdges G Wf Wf : ℚ) := by
    have hq : 8 * (#Wf : ℚ) ^ 2 - 4 * (#Wf : ℚ) * (n : ℚ) + (n : ℚ) ^ 2 < 25 * (crossEdges G Wf Wf : ℚ) := by
      exact_mod_cast hQ0
    have hWq : (#Wf : ℚ) = M * (n : ℚ) := by
      have h1 : (#If : ℚ) + (#Wf : ℚ) = (n : ℚ) := by exact_mod_cast hcard
      dsimp [M, x]; field_simp [hn_pos.ne']; linarith
    rw [hWq] at hq; linarith
  -- Fractional cut: weight 1 on If, weight r = u / M on Wf
  let r : ℚ := u / M
  have hr0 : 0 ≤ r := div_nonneg hu_pos.le hM_pos.le
  have hr1 : r ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
  let wt : V → ℚ := fun v => if v ∈ If then 1 else r
  have hbox : ∀ v : V, 0 ≤ wt v ∧ wt v ≤ 1 := fun v => by
    dsimp [wt]; split_ifs <;> constructor <;> linarith
  have hsum_w : (n : ℚ) / 2 ≤ ∑ v : V, wt v := by
    have h1 : ∀ v : V, wt v = (if v ∈ If then (1 : ℚ) else 0) + (if v ∈ Wf then r else 0) := by
      intro v; dsimp [wt]
      by_cases h1 : v ∈ If
      · have h2 : v ∉ Wf := Finset.disjoint_left.mp hdisj h1
        simp [h1, h2]
      · have h2 : v ∈ Wf := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h1⟩
        simp [h1, h2]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hIfq : (#If : ℚ) = x * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hWfq : (#Wf : ℚ) = M * (n : ℚ) := by
      have h1 : (#If : ℚ) + (#Wf : ℚ) = (n : ℚ) := by exact_mod_cast hcard
      dsimp [M, x]; field_simp [hn_pos.ne']; linarith
    rw [hIfq, hWfq]; dsimp [r, u]; field_simp [hM_pos.ne']; linarith
  have hquad_w : (∑ a : V, ∑ b : V, if G.Adj a b then wt a * wt b else 0) =
      2 * r * (G.edgeSet.ncard : ℚ) - r * (1 - r) * (crossEdges G Wf Wf : ℚ) := by
    have hsplit : ∀ a : V, (∑ b : V, if G.Adj a b then wt a * wt b else 0) =
        wt a * ((∑ b ∈ If, if G.Adj a b then (1 : ℚ) else 0) +
                r * (∑ b ∈ Wf, if G.Adj a b then (1 : ℚ) else 0)) := by
      intro a
      have h2 : ∀ b : V, (if G.Adj a b then wt a * wt b else 0) =
          (if b ∈ If then (if G.Adj a b then wt a else 0) else 0) +
          (if b ∈ Wf then (if G.Adj a b then wt a * r else 0) else 0) := by
        intro b; dsimp [wt]
        by_cases h1 : b ∈ If
        · have h2 : b ∉ Wf := Finset.disjoint_left.mp hdisj h1
          by_cases ha : G.Adj a b <;> simp [h1, h2, ha]
        · have h2 : b ∈ Wf := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, h1⟩
          by_cases ha : G.Adj a b <;> simp [h1, h2, ha]
      simp_rw [h2, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      have ha : (∑ b ∈ If, if G.Adj a b then wt a else 0) = wt a * (∑ b ∈ If, if G.Adj a b then (1 : ℚ) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      have hb : (∑ b ∈ Wf, if G.Adj a b then wt a * r else 0) =
          wt a * r * (∑ b ∈ Wf, if G.Adj a b then (1 : ℚ) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [ha, hb]; ring
    simp_rw [hsplit]
    have hout : ∀ f : V → ℚ, (∑ a : V, wt a * f a) = (∑ a ∈ If, f a) + r * (∑ a ∈ Wf, f a) := by
      intro f
      have h3 : ∀ a : V, wt a * f a = (if a ∈ If then f a else 0) + (if a ∈ Wf then r * f a else 0) := by
        intro a; dsimp [wt]
        by_cases h1 : a ∈ If
        · have h2 : a ∉ Wf := Finset.disjoint_left.mp hdisj h1
          simp [h1, h2]
        · have h2 : a ∈ Wf := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h1⟩
          simp [h1, h2]
      simp_rw [h3, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    rw [hout]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hII : (∑ a ∈ If, ∑ b ∈ If, if G.Adj a b then (1 : ℚ) else 0) = 0 := by
      have : crossEdges G If If = 0 := crossEdges_indep_self G hIf_ind
      rw [crossEdges_eq_sum_ite] at this; exact_mod_cast this
    have hIW : (∑ a ∈ If, ∑ b ∈ Wf, if G.Adj a b then (1 : ℚ) else 0) = (crossEdges G If Wf : ℚ) := by
      rw [crossEdges_eq_sum_ite]; push_cast; rfl
    have hWI : (∑ a ∈ Wf, ∑ b ∈ If, if G.Adj a b then (1 : ℚ) else 0) = (crossEdges G If Wf : ℚ) := by
      rw [crossEdges_comm, crossEdges_eq_sum_ite]; push_cast; rfl
    have hWW : (∑ a ∈ Wf, ∑ b ∈ Wf, if G.Adj a b then (1 : ℚ) else 0) = (crossEdges G Wf Wf : ℚ) := by
      rw [crossEdges_eq_sum_ite]; push_cast; rfl
    have htot : 2 * (G.edgeSet.ncard : ℚ) = 2 * (crossEdges G If Wf : ℚ) + (crossEdges G Wf Wf : ℚ) := by
      have h1 : crossEdges G Finset.univ Finset.univ = 2 * crossEdges G If Wf + crossEdges G Wf Wf := by
        rw [← hunion, crossEdges_union_left G hdisj, crossEdges_union_right G hdisj,
            crossEdges_union_right G hdisj, crossEdges_indep_self G hIf_ind,
            crossEdges_comm G Wf If]
        omega
      rw [crossEdges_univ_eq_two_mul] at h1; exact_mod_cast h1
    rw [hII, hIW, hWI, hWW]
    have hIW2 : 2 * (crossEdges G If Wf : ℚ) = 2 * (G.edgeSet.ncard : ℚ) - (crossEdges G Wf Wf : ℚ) := by
      linarith only [htot]
    have hrew : (0 : ℚ) + r * (crossEdges G If Wf : ℚ) +
        r * ((crossEdges G If Wf : ℚ) + r * (crossEdges G Wf Wf : ℚ)) =
        r * (2 * (crossEdges G If Wf : ℚ)) + r ^ 2 * (crossEdges G Wf Wf : ℚ) := by ring
    rw [hrew, hIW2]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * r * (G.edgeSet.ncard : ℚ) - r * (1 - r) * (crossEdges G Wf Wf : ℚ)) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G wt hbox hsum_w (by rw [hquad_w]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt (mul_pos hM_pos hM_pos)
  have hsimp : 25 * (2 * r * (G.edgeSet.ncard : ℚ) - r * (1 - r) * (crossEdges G Wf Wf : ℚ)) * (M * M) =
      50 * u * M * (G.edgeSet.ncard : ℚ) - (u / 2) * (25 * (crossEdges G Wf Wf : ℚ)) := by
    dsimp [r]; rw [hM_eq]; field_simp [hM_pos.ne']; ring
  rw [hsimp] at hmul
  have heq : 50 * (G.edgeSet.ncard : ℚ) < (2267 / 400 : ℚ) * (n : ℚ) ^ 2 := by
    have : 100000 * (G.edgeSet.ncard : ℚ) < 11335 * (n : ℚ) ^ 2 := by exact_mod_cast he
    linarith
  have hcomb : (n : ℚ) ^ 2 * (800 * M ^ 2 + 400 * u * (8 * M ^ 2 - 4 * M + 1) - 4534 * u * M) < 0 := by
    have h1 : (n : ℚ) ^ 2 * (M * M) + (u / 2) * ((n : ℚ) ^ 2 * (8 * M ^ 2 - 4 * M + 1)) <
        u * M * ((2267 / 400 : ℚ) * (n : ℚ) ^ 2) := by nlinarith [mul_pos hu_pos hM_pos]
    linarith
  have hneg : 800 * M ^ 2 + 400 * u * (8 * M ^ 2 - 4 * M + 1) - 4534 * u * M < 0 := by
    rw [← mul_zero ((n : ℚ) ^ 2)] at hcomb
    exact lt_of_mul_lt_mul_left hcomb (sq_nonneg _)
  let v : ℚ := 3 / 20 - u
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : v < 3 / 20 := by dsimp [v]; linarith
  have hPv : 800 * M ^ 2 + 400 * u * (8 * M ^ 2 - 4 * M + 1) - 4534 * u * M =
      547 / 200 + v * (7456 / 5 - 694 * v - 3200 * v ^ 2) := by
    rw [hM_eq]; dsimp [v]; ring
  have hpos_v : 0 < 7456 / 5 - 694 * v - 3200 * v ^ 2 := by nlinarith
  nlinarith

/- ## Section 3: Exact finite-`n` 79-state 2-rooted 4-free-vertex flag algebra (`R4`) -/

private inductive C3 where | a | b | r
private def C3.beq : C3 → C3 → Bool
  | .a, .a | .b, .b | .r, .r => true
  | _, _ => false
private lemma C3.beq_eq_true (x y : C3) : C3.beq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [C3.beq]
private def C3.swap : C3 → C3 | .a => .b | .b => .a | .r => .r
private lemma C3.swap_swap (x : C3) : x.swap.swap = x := by cases x <;> rfl
private def C3.toNat : C3 → Nat | .a => 0 | .b => 1 | .r => 2

private inductive I4 where | i0 | i1 | i2 | i3
private def I4.beq : I4 → I4 → Bool
  | .i0, .i0 | .i1, .i1 | .i2, .i2 | .i3, .i3 => true
  | _, _ => false
private lemma I4.beq_eq_true (x y : I4) : I4.beq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [I4.beq]
private def I4.toFin : I4 → Fin 4 | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3
private def I4.ofFin : Fin 4 → I4 | ⟨0, _⟩ => .i0 | ⟨1, _⟩ => .i1 | ⟨2, _⟩ => .i2 | ⟨3, _⟩ => .i3
private lemma I4.toFin_ofFin (i : Fin 4) : (I4.ofFin i).toFin = i := by fin_cases i <;> rfl

private structure R4 where
  c0 : C3
  c1 : C3
  c2 : C3
  c3 : C3
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e12 : Bool
  e13 : Bool
  e23 : Bool

private def R4.beq (x y : R4) : Bool :=
  C3.beq x.c0 y.c0 && C3.beq x.c1 y.c1 && C3.beq x.c2 y.c2 && C3.beq x.c3 y.c3 &&
  (x.e01 == y.e01) && (x.e02 == y.e02) && (x.e03 == y.e03) &&
  (x.e12 == y.e12) && (x.e13 == y.e13) && (x.e23 == y.e23)

private lemma R4.eq_of_beq {x y : R4} (h : R4.beq x y = true) : x = y := by
  rcases x with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  rcases y with ⟨d0, d1, d2, d3, f01, f02, f03, f12, f13, f23⟩
  simp only [R4.beq, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  subst h1; subst h2; subst h3; subst h4; subst h5
  subst h6; subst h7; subst h8; subst h9; subst h10; rfl

private def col4 (g : R4) : I4 → C3
  | .i0 => g.c0 | .i1 => g.c1 | .i2 => g.c2 | .i3 => g.c3

private def edge4 (g : R4) : I4 → I4 → Bool
  | .i0, .i1 | .i1, .i0 => g.e01
  | .i0, .i2 | .i2, .i0 => g.e02
  | .i0, .i3 | .i3, .i0 => g.e03
  | .i1, .i2 | .i2, .i1 => g.e12
  | .i1, .i3 | .i3, .i1 => g.e13
  | .i2, .i3 | .i3, .i2 => g.e23
  | _, _ => false

private def isTF4 (g : R4) : Bool :=
  !(g.e01 && ((C3.beq g.c0 .a && C3.beq g.c1 .a) || (C3.beq g.c0 .b && C3.beq g.c1 .b))) &&
  !(g.e02 && ((C3.beq g.c0 .a && C3.beq g.c2 .a) || (C3.beq g.c0 .b && C3.beq g.c2 .b))) &&
  !(g.e03 && ((C3.beq g.c0 .a && C3.beq g.c3 .a) || (C3.beq g.c0 .b && C3.beq g.c3 .b))) &&
  !(g.e12 && ((C3.beq g.c1 .a && C3.beq g.c2 .a) || (C3.beq g.c1 .b && C3.beq g.c2 .b))) &&
  !(g.e13 && ((C3.beq g.c1 .a && C3.beq g.c3 .a) || (C3.beq g.c1 .b && C3.beq g.c3 .b))) &&
  !(g.e23 && ((C3.beq g.c2 .a && C3.beq g.c3 .a) || (C3.beq g.c2 .b && C3.beq g.c3 .b))) &&
  !(g.e01 && g.e02 && g.e12) &&
  !(g.e01 && g.e03 && g.e13) &&
  !(g.e02 && g.e03 && g.e23) &&
  !(g.e12 && g.e13 && g.e23)

private structure Perm4 where
  p0 : I4
  p1 : I4
  p2 : I4
  p3 : I4

private def Perm4.beq (x y : Perm4) : Bool :=
  I4.beq x.p0 y.p0 && I4.beq x.p1 y.p1 && I4.beq x.p2 y.p2 && I4.beq x.p3 y.p3

private def Perm4.isBij (p : Perm4) : Bool :=
  !I4.beq p.p0 p.p1 && !I4.beq p.p0 p.p2 && !I4.beq p.p0 p.p3 &&
  !I4.beq p.p1 p.p2 && !I4.beq p.p1 p.p3 && !I4.beq p.p2 p.p3

private def Perm4.applyFin (p : Perm4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => p.p0.toFin | ⟨1, _⟩ => p.p1.toFin | ⟨2, _⟩ => p.p2.toFin | ⟨3, _⟩ => p.p3.toFin

private def Perm4.ofEquiv (σ : Equiv.Perm (Fin 4)) : Perm4 :=
  ⟨I4.ofFin (σ 0), I4.ofFin (σ 1), I4.ofFin (σ 2), I4.ofFin (σ 3)⟩

private def permR4 (p : Perm4) (g : R4) : R4 :=
  ⟨col4 g p.p0, col4 g p.p1, col4 g p.p2, col4 g p.p3,
   edge4 g p.p0 p.p1, edge4 g p.p0 p.p2, edge4 g p.p0 p.p3,
   edge4 g p.p1 p.p2, edge4 g p.p1 p.p3, edge4 g p.p2 p.p3⟩

private def swapUV (g : R4) : R4 :=
  ⟨g.c0.swap, g.c1.swap, g.c2.swap, g.c3.swap, g.e01, g.e02, g.e03, g.e12, g.e13, g.e23⟩

private def sortColors (c0 c1 c2 c3 : C3) : Perm4 × Bool :=
  match c0, c1, c2, c3 with
  | .a, .a, .a, .a => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .a, .a, .b => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .a, .a, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .a, .b, .a => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false)
  | .a, .a, .b, .b => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .a, .b, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .a, .r, .a => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false)
  | .a, .a, .r, .b => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false)
  | .a, .a, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .b, .a, .a => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false)
  | .a, .b, .a, .b => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false)
  | .a, .b, .a, .r => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false)
  | .a, .b, .b, .a => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false)
  | .a, .b, .b, .b => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, true)
  | .a, .b, .b, .r => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, true)
  | .a, .b, .r, .a => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false)
  | .a, .b, .r, .b => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, true)
  | .a, .b, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .r, .a, .a => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false)
  | .a, .r, .a, .b => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false)
  | .a, .r, .a, .r => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false)
  | .a, .r, .b, .a => (⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, false)
  | .a, .r, .b, .b => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, true)
  | .a, .r, .b, .r => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false)
  | .a, .r, .r, .a => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false)
  | .a, .r, .r, .b => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false)
  | .a, .r, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .b, .a, .a, .a => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, false)
  | .b, .a, .a, .b => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false)
  | .b, .a, .a, .r => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false)
  | .b, .a, .b, .a => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false)
  | .b, .a, .b, .b => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, true)
  | .b, .a, .b, .r => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, true)
  | .b, .a, .r, .a => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false)
  | .b, .a, .r, .b => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, true)
  | .b, .a, .r, .r => (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false)
  | .b, .b, .a, .a => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false)
  | .b, .b, .a, .b => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, true)
  | .b, .b, .a, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .b, .b, .b, .a => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .b, .b, .b, .b => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .b, .b, .b, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .b, .b, .r, .a => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, true)
  | .b, .b, .r, .b => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, true)
  | .b, .b, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .b, .r, .a, .a => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false)
  | .b, .r, .a, .b => (⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, true)
  | .b, .r, .a, .r => (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false)
  | .b, .r, .b, .a => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, true)
  | .b, .r, .b, .b => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, true)
  | .b, .r, .b, .r => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, true)
  | .b, .r, .r, .a => (⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, false)
  | .b, .r, .r, .b => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, true)
  | .b, .r, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .r, .a, .a, .a => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, false)
  | .r, .a, .a, .b => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, false)
  | .r, .a, .a, .r => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false)
  | .r, .a, .b, .a => (⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, false)
  | .r, .a, .b, .b => (⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, true)
  | .r, .a, .b, .r => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false)
  | .r, .a, .r, .a => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false)
  | .r, .a, .r, .b => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false)
  | .r, .a, .r, .r => (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false)
  | .r, .b, .a, .a => (⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, false)
  | .r, .b, .a, .b => (⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, true)
  | .r, .b, .a, .r => (⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, false)
  | .r, .b, .b, .a => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, true)
  | .r, .b, .b, .b => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, true)
  | .r, .b, .b, .r => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, true)
  | .r, .b, .r, .a => (⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, false)
  | .r, .b, .r, .b => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, true)
  | .r, .b, .r, .r => (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, true)
  | .r, .r, .a, .a => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false)
  | .r, .r, .a, .b => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false)
  | .r, .r, .a, .r => (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false)
  | .r, .r, .b, .a => (⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, false)
  | .r, .r, .b, .b => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, true)
  | .r, .r, .b, .r => (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, true)
  | .r, .r, .r, .a => (⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, false)
  | .r, .r, .r, .b => (⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, true)
  | .r, .r, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)

private def isProfile (c0 c1 c2 c3 : C3) : Bool :=
  match c0, c1, c2, c3 with
  | .a, .a, .a, .a | .a, .a, .a, .b | .a, .a, .a, .r
  | .a, .a, .b, .b | .a, .a, .b, .r | .a, .a, .r, .r
  | .a, .b, .r, .r | .a, .r, .r, .r | .r, .r, .r, .r => true
  | _, _, _, _ => false

private def allC3 : List C3 := [.a, .b, .r]
private def allBool : List Bool := [false, true]

private def checkSortColors : Bool :=
  allC3.all fun c0 => allC3.all fun c1 => allC3.all fun c2 => allC3.all fun c3 =>
    let info := sortColors c0 c1 c2 c3
    let g := permR4 info.1 (if info.2 then swapUV ⟨c0,c1,c2,c3,false,false,false,false,false,false⟩ else ⟨c0,c1,c2,c3,false,false,false,false,false,false⟩)
    info.1.isBij && isProfile g.c0 g.c1 g.c2 g.c3

private theorem checkSortColors_ok : checkSortColors = true := by decide +kernel

private def profilePerms (c0 c1 c2 c3 : C3) : List (Perm4 × Bool) :=
  match c0, c1, c2, c3 with
  | .a, .a, .a, .a => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false), (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false), (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false), (⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, false), (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false), (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, false), (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false), (⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, false), (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false), (⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, false), (⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, false), (⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, false), (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false), (⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, false), (⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, false), (⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, false), (⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, false), (⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, false), (⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, false), (⟨I4.i3, I4.i2, I4.i1, I4.i0⟩, false)]
  | .a, .a, .a, .b => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false), (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false), (⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, false)]
  | .a, .a, .a, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false), (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false), (⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, false)]
  | .a, .a, .b, .b => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, false), (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, true), (⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, true), (⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, true), (⟨I4.i3, I4.i2, I4.i1, I4.i0⟩, true)]
  | .a, .a, .b, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false)]
  | .a, .a, .r, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, false)]
  | .a, .b, .r, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, true), (⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, true)]
  | .a, .r, .r, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false), (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false), (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false), (⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, false)]
  | .r, .r, .r, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false), (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false), (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false), (⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, false), (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false), (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, false), (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false), (⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, false), (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false), (⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, false), (⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, false), (⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, false), (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false), (⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, false), (⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, false), (⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, false), (⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, false), (⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, false), (⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, false), (⟨I4.i3, I4.i2, I4.i1, I4.i0⟩, false)]
  | _, _, _, _ => []

private def R4.key (g : R4) : Nat :=
  ((((((((g.c0.toNat * 3 + g.c1.toNat) * 3 + g.c2.toNat) * 3 + g.c3.toNat) * 2 +
    (if g.e01 then 1 else 0)) * 2 + (if g.e02 then 1 else 0)) * 2 + (if g.e03 then 1 else 0)) * 2 +
    (if g.e12 then 1 else 0)) * 2 + (if g.e13 then 1 else 0)) * 2 + (if g.e23 then 1 else 0)

private def canonR4 (k : Nat) : R4 := (if k <= 39 then (if k <= 19 then (if k <= 9 then (if k <= 4 then (if k <= 2 then (if k <= 1 then (if k <= 0 then ⟨C3.a, C3.a, C3.a, C3.a, false, false, false, false, false, false⟩ else ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, false, false⟩) else ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, false, true⟩) else (if k <= 3 then ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, true, true⟩ else ⟨C3.a, C3.a, C3.a, C3.b, false, false, true, false, true, true⟩)) else (if k <= 7 then (if k <= 6 then (if k <= 5 then ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, false, false⟩ else ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, false, true⟩) else ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, true, true⟩) else (if k <= 8 then ⟨C3.a, C3.a, C3.a, C3.r, false, false, true, false, true, true⟩ else ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, false, false, false⟩))) else (if k <= 14 then (if k <= 12 then (if k <= 11 then (if k <= 10 then ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, false, true, false⟩ else ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, true, true, false⟩) else ⟨C3.a, C3.a, C3.b, C3.b, false, false, true, true, false, false⟩) else (if k <= 13 then ⟨C3.a, C3.a, C3.b, C3.b, false, false, true, true, true, false⟩ else ⟨C3.a, C3.a, C3.b, C3.b, false, true, true, true, true, false⟩)) else (if k <= 17 then (if k <= 16 then (if k <= 15 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, false⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, true⟩) else ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, true, false⟩) else (if k <= 18 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, true, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, false, false⟩)))) else (if k <= 29 then (if k <= 24 then (if k <= 22 then (if k <= 21 then (if k <= 20 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, false, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, true, false⟩) else ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, false⟩) else (if k <= 23 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, false⟩)) else (if k <= 27 then (if k <= 26 then (if k <= 25 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, true, false⟩) else ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, false⟩) else (if k <= 28 then ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, true, false⟩))) else (if k <= 34 then (if k <= 32 then (if k <= 31 then (if k <= 30 then ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, true, true, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, false⟩) else ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, true⟩) else (if k <= 33 then ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, true, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, true, true⟩)) else (if k <= 37 then (if k <= 36 then (if k <= 35 then ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, true, true, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, false, true, false⟩) else ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, false, true, true⟩) else (if k <= 38 then ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, true⟩))))) else (if k <= 59 then (if k <= 49 then (if k <= 44 then (if k <= 42 then (if k <= 41 then (if k <= 40 then ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, true, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, true, true, true, true, false⟩) else ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, false⟩) else (if k <= 43 then ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, true, false⟩)) else (if k <= 47 then (if k <= 46 then (if k <= 45 then ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, true, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, true, true, false⟩) else ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, false, true, false⟩) else (if k <= 48 then ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, false, true, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, false⟩))) else (if k <= 54 then (if k <= 52 then (if k <= 51 then (if k <= 50 then ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, true, false⟩) else ⟨C3.a, C3.b, C3.r, C3.r, false, true, true, true, true, false⟩) else (if k <= 53 then ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, true⟩)) else (if k <= 57 then (if k <= 56 then (if k <= 55 then ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, true, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, true, true⟩) else ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, true, true, false⟩) else (if k <= 58 then ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, true⟩)))) else (if k <= 69 then (if k <= 64 then (if k <= 62 then (if k <= 61 then (if k <= 60 then ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, false, true⟩) else ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, true, true⟩) else (if k <= 63 then ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, false, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, false, true⟩)) else (if k <= 67 then (if k <= 66 then (if k <= 65 then ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, true, true⟩ else ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩) else ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, true, false, true⟩) else (if k <= 68 then ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, false, false, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, false, true, false⟩))) else (if k <= 74 then (if k <= 72 then (if k <= 71 then (if k <= 70 then ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, true, true, true, false, false, false⟩) else ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩) else (if k <= 73 then ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, false, true⟩ else ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, true, true⟩)) else (if k <= 76 then (if k <= 75 then ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, false, true, true⟩ else ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩) else (if k <= 77 then ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, true, false, true⟩ else ⟨C3.r, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩))))))
private def allCanons : List R4 := [
  ⟨C3.a, C3.a, C3.a, C3.a, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, false, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, true, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, true, true, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, false, true, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, false, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, true, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, false, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, false, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, false, true, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, true, true, true, false, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩
]
private def keyToCanonIdx (x : Nat) : Nat := (if x == 525 then 39 else if x < 525 then (if x == 324 then 19 else if x < 324 then (if x == 256 then 9 else if x < 256 then (if x == 75 then 4 else if x < 75 then (if x == 65 then 2 else if x < 65 then (if x == 64 then 1 else if x < 64 then (if x == 0 then 0 else 79) else 79) else (if x == 67 then 3 else 79)) else (if x == 131 then 7 else if x < 131 then (if x == 129 then 6 else if x < 129 then (if x == 128 then 5 else 79) else 79) else (if x == 139 then 8 else 79))) else (if x == 286 then 14 else if x < 286 then (if x == 268 then 12 else if x < 268 then (if x == 262 then 11 else if x < 262 then (if x == 258 then 10 else 79) else 79) else (if x == 270 then 13 else 79)) else (if x == 322 then 17 else if x < 322 then (if x == 321 then 16 else if x < 321 then (if x == 320 then 15 else 79) else 79) else (if x == 323 then 18 else 79)))) else (if x == 342 then 29 else if x < 342 then (if x == 332 then 24 else if x < 332 then (if x == 330 then 22 else if x < 330 then (if x == 326 then 21 else if x < 326 then (if x == 325 then 20 else 79) else 79) else (if x == 331 then 23 else 79)) else (if x == 340 then 27 else if x < 340 then (if x == 334 then 26 else if x < 334 then (if x == 333 then 25 else 79) else 79) else (if x == 341 then 28 else 79))) else (if x == 515 then 34 else if x < 515 then (if x == 513 then 32 else if x < 513 then (if x == 512 then 31 else if x < 512 then (if x == 350 then 30 else 79) else 79) else (if x == 514 then 33 else 79)) else (if x == 523 then 37 else if x < 523 then (if x == 522 then 36 else if x < 522 then (if x == 518 then 35 else 79) else 79) else (if x == 524 then 38 else 79))))) else (if x == 1133 then 59 else if x < 1133 then (if x == 1100 then 49 else if x < 1100 then (if x == 1090 then 44 else if x < 1090 then (if x == 1088 then 42 else if x < 1088 then (if x == 542 then 41 else if x < 542 then (if x == 526 then 40 else 79) else 79) else (if x == 1089 then 43 else 79)) else (if x == 1098 then 47 else if x < 1098 then (if x == 1094 then 46 else if x < 1094 then (if x == 1091 then 45 else 79) else 79) else (if x == 1099 then 48 else 79))) else (if x == 1121 then 54 else if x < 1121 then (if x == 1118 then 52 else if x < 1118 then (if x == 1102 then 51 else if x < 1102 then (if x == 1101 then 50 else 79) else 79) else (if x == 1120 then 53 else 79)) else (if x == 1126 then 57 else if x < 1126 then (if x == 1123 then 56 else if x < 1123 then (if x == 1122 then 55 else 79) else 79) else (if x == 1132 then 58 else 79)))) else (if x == 1690 then 69 else if x < 1690 then (if x == 1673 then 64 else if x < 1673 then (if x == 1667 then 62 else if x < 1667 then (if x == 1665 then 61 else if x < 1665 then (if x == 1664 then 60 else 79) else 79) else (if x == 1672 then 63 else 79)) else (if x == 1677 then 67 else if x < 1677 then (if x == 1676 then 66 else if x < 1676 then (if x == 1675 then 65 else 79) else 79) else (if x == 1688 then 68 else 79))) else (if x == 5123 then 74 else if x < 5123 then (if x == 5120 then 72 else if x < 5120 then (if x == 1720 then 71 else if x < 1720 then (if x == 1694 then 70 else 79) else 79) else (if x == 5121 then 73 else 79)) else (if x == 5133 then 77 else if x < 5133 then (if x == 5132 then 76 else if x < 5132 then (if x == 5131 then 75 else 79) else 79) else (if x == 5150 then 78 else 79))))))

private def findProfPerm (g : R4) : Perm4 × Bool :=
  let step := fun (best : Nat × Perm4 × Bool) (ps : Perm4 × Bool) =>
    let k1 := (permR4 ps.1 (if ps.2 then swapUV g else g)).key
    if k1 < best.1 then (k1, ps.1, ps.2) else best
  ((profilePerms g.c0 g.c1 g.c2 g.c3).foldl step (100000, ⟨.i0, .i1, .i2, .i3⟩, false)).2

private def canonProfiles : List (C3 × C3 × C3 × C3) :=
  [(.a,.a,.a,.a), (.a,.a,.a,.b), (.a,.a,.a,.r),
   (.a,.a,.b,.b), (.a,.a,.b,.r), (.a,.a,.r,.r),
   (.a,.b,.r,.r), (.a,.r,.r,.r), (.r,.r,.r,.r)]

private def checkOneProf (g : R4) : Bool :=
  !isTF4 g ||
    let info := findProfPerm g
    let g' := permR4 info.1 (if info.2 then swapUV g else g)
    let k := keyToCanonIdx g'.key
    info.1.isBij && k < 79 && R4.beq g' (canonR4 k)

private def checkAllProf : Bool :=
  canonProfiles.all fun c =>
    allBool.all fun e01 => allBool.all fun e02 => allBool.all fun e03 =>
    allBool.all fun e12 => allBool.all fun e13 => allBool.all fun e23 =>
      checkOneProf ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, e01, e02, e03, e12, e13, e23⟩

set_option maxHeartbeats 1600000 in
private theorem checkAllProf_ok : checkAllProf = true := by decide +kernel

private def allPerms4 : List Perm4 := [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, ⟨I4.i3, I4.i2, I4.i1, I4.i0⟩]

private def symEval (F : R4 → ℤ) (g : R4) : ℤ :=
  (allPerms4.map (fun p => F (permR4 p g))).sum +
  (allPerms4.map (fun p => F (permR4 p (swapUV g)))).sum

private def isNegInt : ℤ → Bool
  | Int.negSucc _ => true
  | Int.ofNat _ => false

private lemma lt_zero_of_isNegInt {x : ℤ} (h : isNegInt x = true) : x < 0 := by
  cases x with
  | ofNat n => simp [isNegInt] at h
  | negSucc n => exact Int.negSucc_lt_zero n

private def vcol {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) : C3 :=
  if G.Adj u x then .a else if G.Adj v x then .b else .r

private def mkR4 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x0 x1 x2 x3 : V) : R4 :=
  ⟨vcol G u v x0, vcol G u v x1, vcol G u v x2, vcol G u v x3,
   decide (G.Adj x0 x1), decide (G.Adj x0 x2), decide (G.Adj x0 x3),
   decide (G.Adj x1 x2), decide (G.Adj x1 x3), decide (G.Adj x2 x3)⟩

private def ofVerts {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (f : Fin 4 → V) : R4 :=
  mkR4 G u v (f 0) (f 1) (f 2) (f 3)

private lemma vcol_swap {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v) (x : V) :
    (vcol G u v x).swap = vcol G v u x := by
  dsimp only [vcol]
  by_cases hux : G.Adj u x
  · have hvx : ¬ G.Adj v x := fun hvx => not_adj_of_common_nbr hTF hux.symm hvx.symm huv
    simp [hux, hvx, C3.swap]
  · by_cases hvx : G.Adj v x <;> simp [hux, hvx, C3.swap]

private lemma swapUV_ofVerts {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v) (f : Fin 4 → V) :
    swapUV (ofVerts G u v f) = ofVerts G v u f := by
  simp only [swapUV, ofVerts, mkR4, vcol_swap G hTF u v huv]

private lemma ofVerts_isTF4 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (_huv : G.Adj u v) (f : Fin 4 → V) :
    isTF4 (ofVerts G u v f) = true := by
  have hpair : ∀ x y : V,
      (!(decide (G.Adj x y) &&
        ((C3.beq (vcol G u v x) .a && C3.beq (vcol G u v y) .a) ||
         (C3.beq (vcol G u v x) .b && C3.beq (vcol G u v y) .b)))) = true := by
    intro x y
    by_cases hxy : G.Adj x y
    · dsimp only [vcol]
      by_cases hux : G.Adj u x
      · have huy : ¬ G.Adj u y := fun huy => not_adj_of_common_nbr hTF hux huy hxy
        by_cases hvy : G.Adj v y <;> simp [hxy, hux, huy, hvy, C3.beq]
      · by_cases hvx : G.Adj v x
        · have hvy : ¬ G.Adj v y := fun hvy => not_adj_of_common_nbr hTF hvx hvy hxy
          by_cases huy : G.Adj u y <;> simp [hxy, hux, hvx, huy, hvy, C3.beq]
        · by_cases huy : G.Adj u y <;> by_cases hvy : G.Adj v y <;> simp [hxy, hux, hvx, huy, hvy, C3.beq]
    · simp [hxy]
  have htri : ∀ x y z : V, (!(decide (G.Adj x y) && decide (G.Adj x z) && decide (G.Adj y z))) = true := by
    intro x y z
    by_cases hxy : G.Adj x y
    · by_cases hxz : G.Adj x z
      · have hyz : ¬ G.Adj y z := not_adj_of_common_nbr hTF hxy hxz
        simp [hxy, hxz, hyz]
      · simp [hxy, hxz]
    · simp [hxy]
  dsimp only [isTF4, ofVerts, mkR4]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpair _ _, hpair _ _⟩, hpair _ _⟩, hpair _ _⟩, hpair _ _⟩, hpair _ _⟩,
    htri _ _ _⟩, htri _ _ _⟩, htri _ _ _⟩, htri _ _ _⟩

private lemma permR4_ofVerts {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (f : Fin 4 → V) (p : Perm4) :
    permR4 p (ofVerts G u v f) = ofVerts G u v (f ∘ p.applyFin) := by
  have hcol : ∀ i : I4, col4 (ofVerts G u v f) i = vcol G u v (f i.toFin) := by
    intro i; cases i <;> rfl
  have hedge : ∀ i j : I4, edge4 (ofVerts G u v f) i j = decide (G.Adj (f i.toFin) (f j.toFin)) := by
    intro i j
    cases i <;> cases j <;> simp only [edge4, ofVerts, mkR4, I4.toFin]
    all_goals first
      | rfl
      | exact (decide_eq_false_iff_not.mpr G.irrefl).symm
      | exact decide_eq_decide.mpr (G.adj_comm _ _)
  dsimp only [permR4]
  rw [hcol p.p0, hcol p.p1, hcol p.p2, hcol p.p3,
      hedge p.p0 p.p1, hedge p.p0 p.p2, hedge p.p0 p.p3,
      hedge p.p1 p.p2, hedge p.p1 p.p3, hedge p.p2 p.p3]
  rfl

private lemma perm4_applyFin_inj (p : Perm4) (hp : p.isBij = true) :
    Function.Injective p.applyFin := by
  rcases p with ⟨p0, p1, p2, p3⟩
  simp only [Perm4.isBij, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    I4.beq_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  have htoFin_inj : Function.Injective I4.toFin := by
    intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd hab (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Perm4.applyFin] at hij
  all_goals first
    | rfl
    | exact absurd (htoFin_inj hij) h01 | exact absurd (htoFin_inj hij).symm h01
    | exact absurd (htoFin_inj hij) h02 | exact absurd (htoFin_inj hij).symm h02
    | exact absurd (htoFin_inj hij) h03 | exact absurd (htoFin_inj hij).symm h03
    | exact absurd (htoFin_inj hij) h12 | exact absurd (htoFin_inj hij).symm h12
    | exact absurd (htoFin_inj hij) h13 | exact absurd (htoFin_inj hij).symm h13
    | exact absurd (htoFin_inj hij) h23 | exact absurd (htoFin_inj hij).symm h23

private lemma perm4_applyFin_bij (p : Perm4) (hp : p.isBij = true) :
    Function.Bijective p.applyFin :=
  Finite.injective_iff_bijective.mp (perm4_applyFin_inj p hp)

private lemma Perm4.ofEquiv_applyFin (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (Perm4.ofEquiv σ).applyFin i = σ i := by
  fin_cases i <;> simp [Perm4.ofEquiv, Perm4.applyFin, I4.toFin_ofFin]

private lemma Perm4.ofEquiv_inj : Function.Injective Perm4.ofEquiv := by
  intro σ τ h
  apply Equiv.ext; intro i
  have h1 := congrArg (fun p => p.applyFin i) h
  simpa only [Perm4.ofEquiv_applyFin] using h1

private lemma perm4_ext {p q : Perm4} (h : ∀ i : Fin 4, p.applyFin i = q.applyFin i) : p = q := by
  have htoFin_inj : Function.Injective I4.toFin := by
    intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd hab (by decide)
  cases p; cases q
  have h0 := htoFin_inj (h 0); have h1 := htoFin_inj (h 1)
  have h2 := htoFin_inj (h 2); have h3 := htoFin_inj (h 3)
  subst h0; subst h1; subst h2; subst h3; rfl

private lemma allPerms4_map_sum (f : Perm4 → ℤ) :
    (allPerms4.map f).sum = ∑ σ : Equiv.Perm (Fin 4), f (Perm4.ofEquiv σ) := by
  classical
  have hnodup : allPerms4.Nodup := by
    have h : (allPerms4.Pairwise (fun x y => Perm4.beq x y = false)) := by decide +kernel
    refine h.imp (fun {x y} hxy heq => ?_)
    subst heq
    cases x with | mk p0 p1 p2 p3 =>
      cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> simp [Perm4.beq, I4.beq] at hxy
  have hbij_all : ∀ p ∈ allPerms4, p.isBij = true := by
    have h : allPerms4.all Perm4.isBij = true := by decide +kernel
    exact fun p hp => List.all_eq_true.mp h p hp
  have hlen : allPerms4.length = 24 := rfl
  have hset : allPerms4.toFinset = (Finset.univ : Finset (Equiv.Perm (Fin 4))).image Perm4.ofEquiv := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      have hbij := perm4_applyFin_bij p (hbij_all p (List.mem_toFinset.mp hp))
      refine Finset.mem_image.mpr ⟨Equiv.ofBijective p.applyFin hbij, Finset.mem_univ _, ?_⟩
      apply perm4_ext; intro i
      simp [Perm4.ofEquiv_applyFin]
    · rw [Finset.card_image_of_injective _ Perm4.ofEquiv_inj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, List.toFinset_card_of_nodup hnodup, hlen]
      decide
  rw [← List.sum_toFinset _ hnodup, hset, Finset.sum_image (fun a _ b _ h => Perm4.ofEquiv_inj h)]

private lemma symEval_eq_sum_equiv (F : R4 → ℤ) (g : R4) :
    symEval F g =
      (∑ σ : Equiv.Perm (Fin 4), F (permR4 (Perm4.ofEquiv σ) g)) +
      (∑ σ : Equiv.Perm (Fin 4), F (permR4 (Perm4.ofEquiv σ) (swapUV g))) := by
  dsimp only [symEval]
  rw [allPerms4_map_sum, allPerms4_map_sum]

private lemma symEval_swapUV (F : R4 → ℤ) (g : R4) :
    symEval F (swapUV g) = symEval F g := by
  have hss : swapUV (swapUV g) = g := by
    cases g; simp [swapUV, C3.swap_swap]
  dsimp only [symEval]
  rw [hss, add_comm]

private lemma symEval_perm_ofVerts {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v)
    (F : R4 → ℤ) (f : Fin 4 → V) (q : Perm4) (hq : q.isBij = true) :
    symEval F (permR4 q (ofVerts G u v f)) = symEval F (ofVerts G u v f) := by
  rw [symEval_eq_sum_equiv, symEval_eq_sum_equiv]
  let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective q.applyFin (perm4_applyFin_bij q hq)
  have h1 : ∀ u' v' : V, G.Adj u' v' →
      (∑ σ : Equiv.Perm (Fin 4), F (permR4 (Perm4.ofEquiv σ) (permR4 q (ofVerts G u' v' f)))) =
      ∑ σ : Equiv.Perm (Fin 4), F (permR4 (Perm4.ofEquiv σ) (ofVerts G u' v' f)) := by
    intro u' v' _
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
    rw [permR4_ofVerts, permR4_ofVerts, permR4_ofVerts]
    exact congrArg (fun h => F (ofVerts G u' v' h)) (funext fun i => by
      simp only [Function.comp_apply, Perm4.ofEquiv_applyFin]; rfl)
  have hcomm : swapUV (permR4 q (ofVerts G u v f)) = permR4 q (ofVerts G v u f) := by
    rw [permR4_ofVerts, swapUV_ofVerts G hTF u v huv, permR4_ofVerts]
  rw [hcomm, swapUV_ofVerts G hTF u v huv, h1 u v huv, h1 v u huv.symm]

private lemma sum_symEval {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v) (F : R4 → ℤ) :
    (∑ f : Fin 4 → V, symEval F (ofVerts G u v f)) =
      24 * (∑ f : Fin 4 → V, F (ofVerts G u v f)) +
      24 * (∑ f : Fin 4 → V, F (ofVerts G v u f)) := by
  simp_rw [symEval_eq_sum_equiv, swapUV_ofVerts G hTF u v huv, Finset.sum_add_distrib]
  have hperm : ∀ (u' v' : V),
      (∑ f : Fin 4 → V, ∑ σ : Equiv.Perm (Fin 4), F (permR4 (Perm4.ofEquiv σ) (ofVerts G u' v' f))) =
      24 * ∑ f : Fin 4 → V, F (ofVerts G u' v' f) := by
    intro u' v'
    rw [Finset.sum_comm]
    have h2 : ∀ σ : Equiv.Perm (Fin 4),
        (∑ f : Fin 4 → V, F (permR4 (Perm4.ofEquiv σ) (ofVerts G u' v' f))) =
        ∑ f : Fin 4 → V, F (ofVerts G u' v' f) := by
      intro σ
      let eFun : (Fin 4 → V) ≃ (Fin 4 → V) := Equiv.arrowCongr σ.symm (Equiv.refl V)
      refine Fintype.sum_equiv eFun _ _ (fun f => ?_)
      rw [permR4_ofVerts]
      exact congrArg (fun h => F (ofVerts G u' v' h)) (funext fun i => by
        simp only [Function.comp_apply, Perm4.ofEquiv_applyFin, eFun, Equiv.arrowCongr_apply,
          Equiv.refl_apply, Equiv.symm_symm])
    simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
    norm_num
  rw [hperm u v, hperm v u]

private lemma sortColors_spec (c0 c1 c2 c3 : C3) :
    let info := sortColors c0 c1 c2 c3
    info.1.isBij = true ∧
    ∀ e01 e02 e03 e12 e13 e23 : Bool,
      let g1 := permR4 info.1 (if info.2 then swapUV ⟨c0,c1,c2,c3,e01,e02,e03,e12,e13,e23⟩
                               else ⟨c0,c1,c2,c3,e01,e02,e03,e12,e13,e23⟩)
      isProfile g1.c0 g1.c1 g1.c2 g1.c3 = true := by
  have h := checkSortColors_ok
  dsimp only [checkSortColors] at h
  have hc0 : c0 ∈ allC3 := by cases c0 <;> simp [allC3]
  have hc1 : c1 ∈ allC3 := by cases c1 <;> simp [allC3]
  have hc2 : c2 ∈ allC3 := by cases c2 <;> simp [allC3]
  have hc3 : c3 ∈ allC3 := by cases c3 <;> simp [allC3]
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h c0 hc0) c1 hc1) c2 hc2) c3 hc3
  simp only [Bool.and_eq_true] at h1
  refine ⟨h1.1, fun e01 e02 e03 e12 e13 e23 => ?_⟩
  have hcol : ∀ (p : Perm4) (sw : Bool) (g g' : R4),
      g.c0 = g'.c0 → g.c1 = g'.c1 → g.c2 = g'.c2 → g.c3 = g'.c3 →
      (permR4 p (if sw then swapUV g else g)).c0 = (permR4 p (if sw then swapUV g' else g')).c0 ∧
      (permR4 p (if sw then swapUV g else g)).c1 = (permR4 p (if sw then swapUV g' else g')).c1 ∧
      (permR4 p (if sw then swapUV g else g)).c2 = (permR4 p (if sw then swapUV g' else g')).c2 ∧
      (permR4 p (if sw then swapUV g else g)).c3 = (permR4 p (if sw then swapUV g' else g')).c3 := by
    intro p sw g g' h0 h1' h2 h3
    have hci : ∀ i : I4, col4 (if sw then swapUV g else g) i = col4 (if sw then swapUV g' else g') i := by
      intro i; cases sw <;> cases i <;> simp [col4, swapUV, h0, h1', h2, h3]
    exact ⟨hci p.p0, hci p.p1, hci p.p2, hci p.p3⟩
  have hceq := hcol (sortColors c0 c1 c2 c3).1 (sortColors c0 c1 c2 c3).2
    ⟨c0,c1,c2,c3,e01,e02,e03,e12,e13,e23⟩ ⟨c0,c1,c2,c3,false,false,false,false,false,false⟩ rfl rfl rfl rfl
  dsimp only
  rw [hceq.1, hceq.2.1, hceq.2.2.1, hceq.2.2.2]
  exact h1.2

private lemma checkProf_spec (g : R4) (hprof : isProfile g.c0 g.c1 g.c2 g.c3 = true)
    (htf : isTF4 g = true) :
    let info := findProfPerm g
    let g' := permR4 info.1 (if info.2 then swapUV g else g)
    let k := keyToCanonIdx g'.key
    info.1.isBij = true ∧ k < 79 ∧ g' = canonR4 k := by
  rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  have hmem : (c0, c1, c2, c3) ∈ canonProfiles := by
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp [isProfile] at hprof <;> simp [canonProfiles]
  have hb : ∀ b : Bool, b ∈ allBool := fun b => by cases b <;> simp [allBool]
  have h := checkAllProf_ok
  dsimp only [checkAllProf] at h
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h (c0, c1, c2, c3) hmem) e01 (hb _)) e02 (hb _)) e03 (hb _))
      e12 (hb _)) e13 (hb _)) e23 (hb _)
  dsimp only [checkOneProf] at h1
  rw [htf] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, R4.eq_of_beq h1.2⟩

private lemma canonR4_mem_allCanons (k : Nat) (hk : k < 79) : canonR4 k ∈ allCanons := by
  have hall : (List.range 79).all (fun i => allCanons.any (fun c => R4.beq c (canonR4 i))) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
  obtain ⟨c, hc, hbeq⟩ := List.any_eq_true.mp h1
  rwa [← R4.eq_of_beq hbeq]

/-- Master finite-`n` 79-state 2-rooted 4-free-vertex flag algebra refutation theorem. -/
private theorem flagR4_refute {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (u v : V) (huv : G.Adj u v)
    (F : R4 → ℤ)
    (hsum_uv : 0 ≤ ∑ f : Fin 4 → V, F (ofVerts G u v f))
    (hsum_vu : 0 ≤ ∑ f : Fin 4 → V, F (ofVerts G v u f))
    (hcanons : allCanons.all (fun g => isNegInt (symEval F g)) = true) : False := by
  have hne : (Finset.univ : Finset (Fin 4 → V)).Nonempty := by
    obtain ⟨v0, _⟩ := Finset.card_pos.mp (show 0 < #(Finset.univ : Finset V) by simpa using hn)
    exact ⟨fun _ => v0, Finset.mem_univ _⟩
  have hlt : (∑ f : Fin 4 → V, symEval F (ofVerts G u v f)) < ∑ _f : Fin 4 → V, (0 : ℤ) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro f _
    set g := ofVerts G u v f
    have hsort := sortColors_spec g.c0 g.c1 g.c2 g.c3
    rcases hsc : sortColors g.c0 g.c1 g.c2 g.c3 with ⟨p1, sw1⟩
    rw [hsc] at hsort
    dsimp only at hsort
    let u1 : V := if sw1 then v else u
    let v1 : V := if sw1 then u else v
    have huv1 : G.Adj u1 v1 := by cases sw1 <;> simp [u1, v1, huv, huv.symm]
    have hg1_eq : permR4 p1 (if sw1 then swapUV g else g) = ofVerts G u1 v1 (f ∘ p1.applyFin) := by
      cases sw1
      · simp only [u1, v1, Bool.false_eq_true, ↓reduceIte, g]
        exact permR4_ofVerts G u v f p1
      · simp only [u1, v1, ↓reduceIte, g]
        rw [swapUV_ofVerts G hTF u v huv]
        exact permR4_ofVerts G v u f p1
    have hsym1 : symEval F (ofVerts G u1 v1 (f ∘ p1.applyFin)) = symEval F g := by
      rw [← hg1_eq]
      cases sw1
      · simp only [Bool.false_eq_true, ↓reduceIte, g]
        exact symEval_perm_ofVerts G hTF u v huv F f p1 hsort.1
      · simp only [↓reduceIte, g]
        rw [swapUV_ofVerts G hTF u v huv, symEval_perm_ofVerts G hTF v u huv.symm F f p1 hsort.1,
            ← swapUV_ofVerts G hTF u v huv, symEval_swapUV]
    set g1 := ofVerts G u1 v1 (f ∘ p1.applyFin)
    have hprof1 : isProfile g1.c0 g1.c1 g1.c2 g1.c3 = true := by
      have h2 := hsort.2 g.e01 g.e02 g.e03 g.e12 g.e13 g.e23
      rw [← hg1_eq]
      exact h2
    have htf1 : isTF4 g1 = true := ofVerts_isTF4 G hTF u1 v1 huv1 (f ∘ p1.applyFin)
    have hprof := checkProf_spec g1 hprof1 htf1
    rcases hfp : findProfPerm g1 with ⟨p2, sw2⟩
    rw [hfp] at hprof
    dsimp only at hprof
    have hsym2 : symEval F (permR4 p2 (if sw2 then swapUV g1 else g1)) = symEval F g1 := by
      cases sw2
      · simp only [Bool.false_eq_true, ↓reduceIte, g1]
        exact symEval_perm_ofVerts G hTF u1 v1 huv1 F (f ∘ p1.applyFin) p2 hprof.1
      · simp only [↓reduceIte, g1]
        rw [swapUV_ofVerts G hTF u1 v1 huv1,
            symEval_perm_ofVerts G hTF v1 u1 huv1.symm F (f ∘ p1.applyFin) p2 hprof.1,
            ← swapUV_ofVerts G hTF u1 v1 huv1, symEval_swapUV]
    rw [← hsym1, ← hsym2, hprof.2.2]
    exact lt_zero_of_isNegInt (List.all_eq_true.mp hcanons _ (canonR4_mem_allCanons _ hprof.2.1))
  simp only [Finset.sum_const_zero] at hlt
  rw [sum_symEval G hTF u v huv F] at hlt
  linarith

private lemma sum_fin4_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (F : R4 → ℤ) :
    (∑ f : Fin 4 → V, F (ofVerts G u v f)) =
      ∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, F (mkR4 G u v x0 x1 x2 x3) := by
  let e4 : (Fin 4 → V) ≃ V × V × V × V :=
    { toFun := fun f => (f 0, f 1, f 2, f 3),
      invFun := fun t i => match i.val with
        | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2,
      left_inv := fun f => by funext i; fin_cases i <;> rfl,
      right_inv := fun ⟨a, b, c, d⟩ => rfl }
  rw [Fintype.sum_equiv e4 (fun f => F (ofVerts G u v f))
    (fun t => F (mkR4 G u v t.1 t.2.1 t.2.2.1 t.2.2.2)) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

private lemma sum4_add_nonneg {V : Type} [Fintype V] {f1 f2 : (Fin 4 → V) → ℤ}
    (h1 : 0 ≤ ∑ f : Fin 4 → V, f1 f) (h2 : 0 ≤ ∑ f : Fin 4 → V, f2 f) :
    0 ≤ ∑ f : Fin 4 → V, (f1 f + f2 f) := by
  rw [Finset.sum_add_distrib]; linarith

private lemma ite_and_mul_int (k : ℤ) (b1 b2 : Bool) :
    (if b1 && b2 then k else 0) = k * (if b1 then 1 else 0) * (if b2 then 1 else 0) := by
  cases b1 <;> cases b2 <;> simp

private lemma ite_and_sign_int (k : ℤ) (b1 b2 b3 : Bool) :
    (if b1 && b2 then (if b3 then -k else k) else 0) =
      (k * (if b2 then (1 : ℤ) else 0) * (if b3 then (-1 : ℤ) else 1)) * (if b1 then 1 else 0) := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp

private lemma ite_sign_mul_sign_int (k : ℤ) (b1 b2 b3 : Bool) :
    (if b1 then (if b2 then (-1 : ℤ) else 1) * (if b3 then -k else k) else 0) =
      (k * (if b2 then (-1 : ℤ) else 1) * (if b3 then (-1 : ℤ) else 1)) * (if b1 then 1 else 0) := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp

private lemma ite_sign_pos_int (k : ℤ) (b1 b2 : Bool) :
    (if b1 then (if b2 then k else -k) else 0) =
      (k * (if b2 then (1 : ℤ) else -1)) * (if b1 then 1 else 0) := by
  cases b1 <;> cases b2 <;> simp

private lemma ite_sign_neg_int (k : ℤ) (b1 b2 : Bool) :
    (if b1 then (if b2 then -k else k) else 0) =
      (k * (if b2 then (-1 : ℤ) else 1)) * (if b1 then 1 else 0) := by
  cases b1 <;> cases b2 <;> simp

private lemma ite_and_right_int (k : ℤ) (b1 b2 : Bool) :
    (if b1 && b2 then k else 0) = (k * (if b2 then (1 : ℤ) else 0)) * (if b1 then 1 else 0) := by
  cases b1 <;> cases b2 <;> simp


/- ## Section 4: Reusable `R4` term definitions and exact non-negativity lemmas -/

private def ptIdx : C3 → C3 → Bool → Nat
  | .a, .a, false => 0 | .a, .b, false => 1 | .a, .b, true => 2
  | .a, .r, false => 3 | .a, .r, true => 4 | .b, .a, false => 5
  | .b, .a, true => 6 | .b, .b, false => 7 | .b, .r, false => 8
  | .b, .r, true => 9 | .r, .a, false => 10 | .r, .a, true => 11
  | .r, .b, false => 12 | .r, .b, true => 13 | .r, .r, false => 14
  | .r, .r, true => 15 | _, _, _ => 0

private lemma ptIdx_lt (c0 c1 : C3) (e : Bool) : ptIdx c0 c1 e < 16 := by
  cases c0 <;> cases c1 <;> cases e <;> decide

private def feat2 : C3 → Bool → Bool → Nat
  | .a, false, false => 0 | .a, false, true => 1 | .a, true, false => 2 | .a, true, true => 3
  | .b, false, false => 4 | .b, false, true => 5 | .b, true, false => 6 | .b, true, true => 7
  | .r, false, false => 8 | .r, false, true => 9 | .r, true, false => 10 | .r, true, true => 11

private lemma feat2_lt (c : C3) (e1 e2 : Bool) : feat2 c e1 e2 < 12 := by
  cases c <;> cases e1 <;> cases e2 <;> decide

private def feat1 : C3 → Bool → Nat
  | .a, false => 0 | .a, true => 1
  | .b, false => 2 | .b, true => 3
  | .r, false => 4 | .r, true => 5

private lemma feat1_lt (c : C3) (e : Bool) : feat1 c e < 6 := by
  cases c <;> cases e <;> decide

private def matchTri (g : R4) (t0 t1 t2 : C3) (e01 e02 e12 : Bool) : Bool :=
  C3.beq g.c0 t0 && C3.beq g.c1 t1 && C3.beq g.c2 t2 &&
  (g.e01 == e01) && (g.e02 == e02) && (g.e12 == e12)

private def matchPair (g : R4) (t0 t1 : C3) (e01 : Bool) : Bool :=
  C3.beq g.c0 t0 && C3.beq g.c1 t1 && (g.e01 == e01)

private lemma vcol_eq_a {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    vcol G u v x = .a ↔ G.Adj u x := by
  dsimp only [vcol]; by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj v x <;> simp [h1, h2]

private lemma vcol_eq_b {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v) (x : V) :
    vcol G u v x = .b ↔ G.Adj v x := by
  dsimp only [vcol]
  by_cases h1 : G.Adj u x
  · have h2 : ¬ G.Adj v x := fun h2 => not_adj_of_common_nbr hTF h1.symm h2.symm huv
    simp [h1, h2]
  · by_cases h2 : G.Adj v x <;> simp [h1, h2]

private lemma vcol_eq_r {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    vcol G u v x = .r ↔ ¬ G.Adj u x ∧ ¬ G.Adj v x := by
  dsimp only [vcol]; by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj v x <;> simp [h1, h2]

private lemma vcol_ne_r {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    (!C3.beq (vcol G u v x) .r) = true ↔ G.Adj u x ∨ G.Adj v x := by
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, C3.beq_eq_true, vcol_eq_r]
  tauto

private lemma sum_vcol_ne_r {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v) :
    (∑ x : V, if !C3.beq (vcol G u v x) .r then (1 : ℤ) else 0) =
      ((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ) := by
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nv : Finset V := Finset.univ.filter (G.Adj v)
  have hdisj : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact not_adj_of_common_nbr hTF (Finset.mem_filter.mp h1).2.symm (Finset.mem_filter.mp h2).2.symm huv
  have hfilt : Finset.univ.filter (fun x : V => (!C3.beq (vcol G u v x) .r) = true) = Nu ∪ Nv := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Nu, Nv, vcol_ne_r]
  rw [sum_ite_int_eq_card, hfilt, Finset.card_union_of_disjoint hdisj, Nat.cast_add,
      ncard_neighborSet_eq_card_filter G u, ncard_neighborSet_eq_card_filter G v]

-- 1. term_he_c
private def term_he_c (c : ℤ) (t0 t1 t2 : C3) (e01 e02 e12 : Bool) (g : R4) : ℤ :=
  if matchTri g t0 t1 t2 e01 e02 e12 then (if !C3.beq g.c3 .r then c else -c) else 0

private lemma sum_term_he_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (c : ℤ) (hc : 0 ≤ c) (t0 t1 t2 : C3) (e01 e02 e12 : Bool) :
    0 ≤ ∑ f : Fin 4 → V, term_he_c c t0 t1 t2 e01 e02 e12 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => ?_
  by_cases hm : matchTri (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 e01 e02 e12 = true
  · have hsum : (∑ x3 : V, term_he_c c t0 t1 t2 e01 e02 e12 (mkR4 G u v x0 x1 x2 x3)) =
        c * (2 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) - (Fintype.card V : ℤ)) := by
      have hrew : ∀ x3 : V, term_he_c c t0 t1 t2 e01 e02 e12 (mkR4 G u v x0 x1 x2 x3) =
          c * (2 * (if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else 0) - 1) := by
        intro x3
        have hm3 : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 e01 e02 e12 = true := hm
        dsimp only [term_he_c]
        rw [hm3]; dsimp only [if_true, mkR4]
        by_cases h : (!C3.beq (vcol G u v x3) .r) = true <;> simp [h]
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_vcol_ne_r G hTF u v huv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hcovz : (Fintype.card V : ℤ) < 2 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by
      exact_mod_cast hcov
    nlinarith
  · have hzero : ∀ x3 : V, term_he_c c t0 t1 t2 e01 e02 e12 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x3; dsimp only [term_he_c]
      have : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 e01 e02 e12 = false := by
        cases h : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 e01 e02 e12
        · rfl
        · exact absurd h hm
      simp [this]
    simp [hzero]

-- 2. term_maxedge_c (requires e01 = true)
private def term_maxedge_c (c : ℤ) (t0 t1 t2 : C3) (e02 e12 : Bool) (g : R4) : ℤ :=
  if matchTri g t0 t1 t2 true e02 e12 then
    (if !C3.beq g.c3 .r then c else 0) - (if g.e03 then c else 0) - (if g.e13 then c else 0)
  else 0

private lemma sum_term_maxedge_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v)
    (hmax : ∀ x y : V, G.Adj x y →
      (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (c : ℤ) (hc : 0 ≤ c) (t0 t1 t2 : C3) (e02 e12 : Bool) :
    0 ≤ ∑ f : Fin 4 → V, term_maxedge_c c t0 t1 t2 e02 e12 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => ?_
  by_cases hm : matchTri (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 true e02 e12 = true
  · have hx01 : G.Adj x0 x1 := by
      simp only [matchTri, mkR4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      exact hm.1.1.2
    have hsum : (∑ x3 : V, term_maxedge_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3)) =
        c * ((((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) -
             (((G.neighborSet x0).ncard : ℤ) + ((G.neighborSet x1).ncard : ℤ))) := by
      have hrew : ∀ x3 : V, term_maxedge_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3) =
          c * ((if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else 0) -
               (if G.Adj x0 x3 then 1 else 0) - (if G.Adj x1 x3 then 1 else 0)) := by
        intro x3
        have hm3 : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 true e02 e12 = true := hm
        dsimp only [term_maxedge_c]
        rw [hm3]; dsimp only [if_true, mkR4]
        by_cases h1 : (!C3.beq (vcol G u v x3) .r) = true <;>
          by_cases h2 : G.Adj x0 x3 <;> by_cases h3 : G.Adj x1 x3 <;> (simp [h1, h2, h3]; try ring)
      have hd0 : (∑ x3 : V, if G.Adj x0 x3 then (1 : ℤ) else 0) = ((G.neighborSet x0).ncard : ℤ) := by
        rw [ncard_neighborSet_eq_card_filter G x0, sum_ite_int_eq_card]
      have hd1 : (∑ x3 : V, if G.Adj x1 x3 then (1 : ℤ) else 0) = ((G.neighborSet x1).ncard : ℤ) := by
        rw [ncard_neighborSet_eq_card_filter G x1, sum_ite_int_eq_card]
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_vcol_ne_r G hTF u v huv, hd0, hd1]
      ring
    rw [hsum]
    have hmz : ((G.neighborSet x0).ncard : ℤ) + ((G.neighborSet x1).ncard : ℤ) ≤
        ((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ) := by exact_mod_cast hmax x0 x1 hx01
    nlinarith
  · have hzero : ∀ x3 : V, term_maxedge_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x3; dsimp only [term_maxedge_c]
      have : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 true e02 e12 = false := by
        cases h : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 true e02 e12
        · rfl
        · exact absurd h hm
      simp [this]
    simp [hzero]

-- 3. term_hcut_c

-- 5. term_fcut_xR1_A_c
private def term_fcut_xR1_A_c (c : ℤ) (c0 : C3) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    (if C3.beq g.c2 .a && C3.beq g.c3 .r && g.e23 then (if !C3.beq g.c1 .r then 50 * c else -(50 * c)) else 0) +
    (if C3.beq g.c2 .r && C3.beq g.c3 .r && g.e23 && C3.beq g.c1 .a then 50 * c else 0) -
    (if C3.beq g.c1 .a then 2 * c else 0)
  else 0

private lemma sum_term_fcut_xR1_A_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (c : ℤ) (hc : 0 ≤ c) (c0 : C3) :
    0 ≤ ∑ f : Fin 4 → V, term_fcut_xR1_A_c c c0 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  set n := Fintype.card V
  let A : Finset V := Finset.univ.filter (G.Adj u)
  let B : Finset V := Finset.univ.filter (G.Adj v)
  let R : Finset V := Finset.univ \ (A ∪ B)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact not_adj_of_common_nbr hTF (Finset.mem_filter.mp h1).2.symm (Finset.mem_filter.mp h2).2.symm huv
  have hdisjAR : Disjoint A R := Finset.disjoint_of_subset_left Finset.subset_union_left Finset.disjoint_sdiff
  have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hB_lt : 2 * #B < n := by
    have := deg_lt_two_fifths_of_alpha G hTF hα v
    rw [ncard_neighborSet_eq_card_filter G v] at this; change 5 * #B < 2 * n at this; omega
  have hcard : #A + #B + #R = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdisjAB] at h1
    change #R + (#A + #B) = n at h1; omega
  have hR_lt : 2 * #R < n := by
    rw [ncard_neighborSet_eq_card_filter G u, ncard_neighborSet_eq_card_filter G v] at hcov
    change n < 2 * (#A + #B) at hcov; omega
  have hineq := indep_bipartite_cut_R1 G hH A R hdisjAR hA_ind hR_lt (by omega)
  have hmemA : ∀ x : V, C3.beq (vcol G u v x) .a = true ↔ x ∈ A := fun x => by
    simp [A, C3.beq_eq_true, vcol_eq_a]
  have hmemR : ∀ x : V, C3.beq (vcol G u v x) .r = true ↔ x ∈ R := fun x => by
    simp [R, A, B, C3.beq_eq_true, vcol_eq_r]
  have hsumA_cnt : (∑ x : V, if C3.beq (vcol G u v x) .a then (1 : ℤ) else 0) = (#A : ℤ) := by
    have h1 : ∀ x : V, (if C3.beq (vcol G u v x) .a then (1 : ℤ) else 0) =
        if x ∈ A then (1 : ℤ) else 0 := by
      intro x; by_cases h : x ∈ A
      · simp [h, (hmemA x).mpr h]
      · simp [h, Bool.eq_false_iff.mpr (mt (hmemA x).mp h)]
    simp_rw [h1, sum_ite_mem_int_eq_card]
  have hsumR_sign : (∑ x : V, if !C3.beq (vcol G u v x) .r then (1 : ℤ) else -1) = (n : ℤ) - 2 * (#R : ℤ) := by
    have h1 : ∀ x : V, (if !C3.beq (vcol G u v x) .r then (1 : ℤ) else -1) =
        1 - 2 * (if x ∈ R then (1 : ℤ) else 0) := by
      intro x; by_cases h : x ∈ R
      · simp [h, (hmemR x).mpr h]
      · simp [h, Bool.eq_false_iff.mpr (mt (hmemR x).mp h)]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, sum_ite_mem_int_eq_card]
    rfl
  have hsumAR : (∑ x2 : V, ∑ x3 : V,
      if C3.beq (vcol G u v x2) .a && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then (1 : ℤ) else 0) =
      (crossEdges G A R : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · refine Finset.sum_congr rfl fun x3 hx3 => ?_
        simp [(hmemA x2).mpr hx2, (hmemR x3).mpr hx3]
      · intro x3 _ hx3; simp [Bool.eq_false_iff.mpr (mt (hmemR x3).mp hx3)]
    · intro x2 _ hx2
      refine Finset.sum_eq_zero fun x3 _ => ?_
      simp [Bool.eq_false_iff.mpr (mt (hmemA x2).mp hx2)]
  have hsumRR : (∑ x2 : V, ∑ x3 : V,
      if C3.beq (vcol G u v x2) .r && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then (1 : ℤ) else 0) =
      (crossEdges G R R : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ R)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · refine Finset.sum_congr rfl fun x3 hx3 => ?_
        simp [(hmemR x2).mpr hx2, (hmemR x3).mpr hx3]
      · intro x3 _ hx3; simp [Bool.eq_false_iff.mpr (mt (hmemR x3).mp hx3)]
    · intro x2 _ hx2
      refine Finset.sum_eq_zero fun x3 _ => ?_
      simp [Bool.eq_false_iff.mpr (mt (hmemR x2).mp hx2)]
  refine Finset.sum_nonneg fun x0 _ => ?_
  by_cases hx0 : C3.beq (vcol G u v x0) c0 = true
  · have htot : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, term_fcut_xR1_A_c c c0 (mkR4 G u v x0 x1 x2 x3)) =
        c * (50 * (crossEdges G A R : ℤ) * ((n : ℤ) - 2 * (#R : ℤ)) +
             50 * (crossEdges G R R : ℤ) * (#A : ℤ) -
             2 * (#A : ℤ) * (n : ℤ) ^ 2) := by
      have hrew : ∀ x1 x2 x3 : V, term_fcut_xR1_A_c c c0 (mkR4 G u v x0 x1 x2 x3) =
          (50 * c * (if !C3.beq (vcol G u v x1) .r then (1 : ℤ) else -1)) *
            (if C3.beq (vcol G u v x2) .a && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then 1 else 0) +
          (50 * c * (if C3.beq (vcol G u v x1) .a then (1 : ℤ) else 0)) *
            (if C3.beq (vcol G u v x2) .r && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then 1 else 0) -
          2 * c * (if C3.beq (vcol G u v x1) .a then (1 : ℤ) else 0) := by
        intro x1 x2 x3; dsimp only [term_fcut_xR1_A_c, mkR4]
        rw [hx0]; simp only [↓reduceIte]
        rw [ite_sign_pos_int (50 * c), ite_and_right_int (50 * c)]
        have h3 : ∀ b : Bool, (if b then 2 * c else 0) = 2 * c * (if b then (1 : ℤ) else 0) :=
          fun b => by cases b <;> simp
        rw [h3]
      simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsumAR, hsumRR, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, hsumR_sign, hsumA_cnt]
      ring
    rw [htot]; nlinarith
  · have hzero : ∀ x1 x2 x3 : V, term_fcut_xR1_A_c c c0 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x1 x2 x3; dsimp only [term_fcut_xR1_A_c, mkR4]
      simp [Bool.eq_false_iff.mpr hx0]
    simp [hzero]

-- 6. term_fcut_ARx_c (requires c0 != .b)

-- 7. term_cb3_012_c
private def term_cb3_012_c (c : ℤ) (t0 t1 t2 : C3) (g : R4) : ℤ :=
  if matchTri g t0 t1 t2 false false false then (if g.e03 || g.e13 || g.e23 then -c else c) else 0

private lemma sum_term_cb3_012_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (u v : V) (c : ℤ) (hc : 0 ≤ c) (t0 t1 t2 : C3) :
    0 ≤ ∑ f : Fin 4 → V, term_cb3_012_c c t0 t1 t2 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => ?_
  by_cases hm : matchTri (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 false false false = true
  · have hna : ¬ G.Adj x0 x1 ∧ ¬ G.Adj x0 x2 ∧ ¬ G.Adj x1 x2 := by
      simp only [matchTri, mkR4, Bool.and_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm
      exact ⟨hm.1.1.2, hm.1.2, hm.2⟩
    let U : Finset V := Finset.univ.filter (fun x => G.Adj x0 x ∨ G.Adj x1 x ∨ G.Adj x2 x)
    have hU_set : (U : Set V) = G.neighborSet x0 ∪ G.neighborSet x1 ∪ G.neighborSet x2 := by
      ext x; simp [U, SimpleGraph.mem_neighborSet, or_assoc]
    have h2U : 2 * #U < Fintype.card V := by
      have := hB3 x0 x1 x2 hna.1 hna.2.1 hna.2.2
      rwa [← hU_set, Set.ncard_coe_finset] at this
    have hsum : (∑ x3 : V, term_cb3_012_c c t0 t1 t2 (mkR4 G u v x0 x1 x2 x3)) =
        c * ((Fintype.card V : ℤ) - 2 * (#U : ℤ)) := by
      have hrew : ∀ x3 : V, term_cb3_012_c c t0 t1 t2 (mkR4 G u v x0 x1 x2 x3) =
          c * (1 - 2 * (if x3 ∈ U then (1 : ℤ) else 0)) := by
        intro x3
        have hm3 : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false false false = true := hm
        dsimp only [term_cb3_012_c]; rw [hm3]; dsimp only [if_true, mkR4]
        have hmem : (decide (G.Adj x0 x3) || decide (G.Adj x1 x3) || decide (G.Adj x2 x3)) = true ↔ x3 ∈ U := by
          simp [U, or_assoc]
        by_cases h : x3 ∈ U
        · simp [h, hmem.mpr h]
        · simp [h, Bool.eq_false_iff.mpr (mt hmem.mp h)]
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sum_ite_mem_int_eq_card]
    rw [hsum]
    have h2Uz : 2 * (#U : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast h2U
    nlinarith
  · have hzero : ∀ x3 : V, term_cb3_012_c c t0 t1 t2 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x3; dsimp only [term_cb3_012_c]
      have : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false false false = false := by
        cases h : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false false false
        · rfl
        · exact absurd h hm
      simp [this]
    simp [hzero]

-- 8. term_cb3_v01_c (requires t0 != .b, t1 != .b)
private def term_cb3_v01_c (c : ℤ) (t0 t1 t2 : C3) (e02 e12 : Bool) (g : R4) : ℤ :=
  if matchTri g t0 t1 t2 false e02 e12 then (if C3.beq g.c3 .b || g.e03 || g.e13 then -c else c) else 0

private lemma sum_term_cb3_v01_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c) (t0 t1 t2 : C3)
    (ht0 : t0 ≠ .b) (ht1 : t1 ≠ .b) (e02 e12 : Bool) :
    0 ≤ ∑ f : Fin 4 → V, term_cb3_v01_c c t0 t1 t2 e02 e12 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => ?_
  by_cases hm : matchTri (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 false e02 e12 = true
  · have hhm : vcol G u v x0 = t0 ∧ vcol G u v x1 = t1 ∧ ¬ G.Adj x0 x1 := by
      simp only [matchTri, mkR4, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm
      exact ⟨hm.1.1.1.1.1, hm.1.1.1.1.2, hm.1.1.2⟩
    have hnv0 : ¬ G.Adj v x0 := fun h => ht0 (hhm.1.symm.trans ((vcol_eq_b G hTF u v huv x0).mpr h))
    have hnv1 : ¬ G.Adj v x1 := fun h => ht1 (hhm.2.1.symm.trans ((vcol_eq_b G hTF u v huv x1).mpr h))
    let U : Finset V := Finset.univ.filter (fun x => G.Adj v x ∨ G.Adj x0 x ∨ G.Adj x1 x)
    have hU_set : (U : Set V) = G.neighborSet v ∪ G.neighborSet x0 ∪ G.neighborSet x1 := by
      ext x; simp [U, SimpleGraph.mem_neighborSet, or_assoc]
    have h2U : 2 * #U < Fintype.card V := by
      have := hB3 v x0 x1 hnv0 hnv1 hhm.2.2
      rwa [← hU_set, Set.ncard_coe_finset] at this
    have hsum : (∑ x3 : V, term_cb3_v01_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3)) =
        c * ((Fintype.card V : ℤ) - 2 * (#U : ℤ)) := by
      have hrew : ∀ x3 : V, term_cb3_v01_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3) =
          c * (1 - 2 * (if x3 ∈ U then (1 : ℤ) else 0)) := by
        intro x3
        have hm3 : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false e02 e12 = true := hm
        dsimp only [term_cb3_v01_c]; rw [hm3]; dsimp only [if_true, mkR4]
        have hmem : (C3.beq (vcol G u v x3) .b || decide (G.Adj x0 x3) || decide (G.Adj x1 x3)) = true ↔ x3 ∈ U := by
          simp [U, C3.beq_eq_true, vcol_eq_b G hTF u v huv, or_assoc]
        by_cases h : x3 ∈ U
        · simp [h, hmem.mpr h]
        · simp [h, Bool.eq_false_iff.mpr (mt hmem.mp h)]
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sum_ite_mem_int_eq_card]
    rw [hsum]
    have h2Uz : 2 * (#U : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast h2U
    nlinarith
  · have hzero : ∀ x3 : V, term_cb3_v01_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x3; dsimp only [term_cb3_v01_c]
      have : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false e02 e12 = false := by
        cases h : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false e02 e12
        · rfl
        · exact absurd h hm
      simp [this]
    simp [hzero]

-- 9. term_R01_c

-- Helper for PSD bilinear forms Q(i, j) = sum_{(m, w) in ws} m * (w i * w j)
private def psdSum (ws : List (ℤ × (Nat → ℤ))) (i j : Nat) : ℤ :=
  (ws.map (fun cw => cw.1 * (cw.2 i * cw.2 j))).sum

private lemma sum_psdSum_nonneg {α : Type} [Fintype α] (idx : α → Nat)
    (ws : List (ℤ × (Nat → ℤ))) (hpos : ∀ cw ∈ ws, 0 ≤ cw.1) :
    0 ≤ ∑ a : α, ∑ b : α, psdSum ws (idx a) (idx b) := by
  induction ws with
  | nil => simp [psdSum]
  | cons cw rest ih =>
    have hcw : 0 ≤ cw.1 := hpos cw (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 0 ≤ x.1 := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have hsplit : ∀ a b : α, psdSum (cw :: rest) (idx a) (idx b) =
        cw.1 * (cw.2 (idx a) * cw.2 (idx b)) + psdSum rest (idx a) (idx b) := by
      intro a b; simp [psdSum]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsq : 0 ≤ ∑ a : α, ∑ b : α, cw.1 * (cw.2 (idx a) * cw.2 (idx b)) := by
      have hfac : (∑ a : α, ∑ b : α, cw.1 * (cw.2 (idx a) * cw.2 (idx b))) =
          cw.1 * (∑ a : α, cw.2 (idx a)) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [hfac]
      exact mul_nonneg hcw (sq_nonneg _)
    linarith [ih hrest]

private lemma sum_psd_nonneg {α : Type} [Fintype α] (idx : α → Nat) (dim : Nat)
    (hidx : ∀ a : α, idx a < dim)
    (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range dim).all (fun i => (List.range dim).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ a : α, ∑ b : α, Q (idx a) (idx b) := by
  have hQ : ∀ a b : α, Q (idx a) (idx b) = psdSum ws (idx a) (idx b) := by
    intro a b
    have h1 := List.all_eq_true.mp heq (idx a) (List.mem_range.mpr (hidx a))
    have h2 := List.all_eq_true.mp h1 (idx b) (List.mem_range.mpr (hidx b))
    exact beq_iff_eq.mp h2
  simp_rw [hQ]
  exact sum_psdSum_nonneg idx ws hpos

-- 11. term_Q0v
private def term_Q0v (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  Q (ptIdx g.c0 g.c1 g.e01) (ptIdx g.c2 g.c3 g.e23)

private lemma sum_term_Q0v_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q0v Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have h1 : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, term_Q0v Q (mkR4 G u v x0 x1 x2 x3)) =
      ∑ p : V × V, ∑ q : V × V,
        Q (ptIdx (vcol G u v p.1) (vcol G u v p.2) (decide (G.Adj p.1 p.2)))
          (ptIdx (vcol G u v q.1) (vcol G u v q.2) (decide (G.Adj q.1 q.2))) := by
    simp only [Fintype.sum_prod_type, term_Q0v, mkR4]
  rw [h1]
  exact sum_psd_nonneg (fun p : V × V => ptIdx (vcol G u v p.1) (vcol G u v p.2) (decide (G.Adj p.1 p.2)))
    16 (fun p => ptIdx_lt _ _ _) Q ws hpos heq

-- 12. term_Q2v_all
private def Q_zero (_ _ : Nat) : ℤ := 0

private def term_Q2v_all (Qaa0 Qab0 Qab1 Qar0 Qar1 Qrr0 Qrr1 : Nat → Nat → ℤ) (g : R4) : ℤ :=
  match g.c0, g.c1, g.e01 with
  | .a, .a, false => Qaa0 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .a, .b, false => Qab0 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .a, .b, true  => Qab1 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .a, .r, false => Qar0 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .a, .r, true  => Qar1 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .r, .r, false => Qrr0 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .r, .r, true  => Qrr1 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | _, _, _ => 0

private lemma sum_term_Q2v_all_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (Qaa0 Qab0 Qab1 Qar0 Qar1 Qrr0 Qrr1 : Nat → Nat → ℤ)
    (haa0 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qaa0 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (hab0 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qab0 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (hab1 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qab1 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (har0 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qar0 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (har1 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qar1 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (hrr0 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qrr0 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (hrr1 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qrr1 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3)))) :
    0 ≤ ∑ f : Fin 4 → V, term_Q2v_all Qaa0 Qab0 Qab1 Qar0 Qar1 Qrr0 Qrr1 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => ?_
  dsimp only [term_Q2v_all, mkR4]
  generalize hv0 : vcol G u v x0 = c0
  generalize hv1 : vcol G u v x1 = c1
  generalize he01 : decide (G.Adj x0 x1) = e01
  cases c0 <;> cases c1 <;> cases e01
  all_goals first
    | exact haa0 x0 x1 | exact hab0 x0 x1 | exact hab1 x0 x1
    | exact har0 x0 x1 | exact har1 x0 x1 | exact hrr0 x0 x1 | exact hrr1 x0 x1
    | (simp [Finset.sum_const_zero])

private lemma Q2v_psd_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q i j == psdSum ws i j)) = true) :
    ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Q (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
        (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))) :=
  fun x0 x1 => sum_psd_nonneg (fun x => feat2 (vcol G u v x) (decide (G.Adj x0 x)) (decide (G.Adj x1 x)))
    12 (fun _ => feat2_lt _ _ _) Q ws hpos heq

private lemma Q2v_zero_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Q_zero (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
             (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))) :=
  fun _ _ => by simp [Q_zero]

-- 13. term_Q1w (4 weight kinds: he, cbv0, d0, du)
private def term_Q1w_he (c0 : C3) (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    if !C3.beq g.c3 .r then v else -v
  else 0

private def term_Q1w_cbv0 (c0 : C3) (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    if C3.beq g.c3 .b || g.e03 then -v else v
  else 0

private def term_Q1w_d0 (c0 : C3) (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    if g.e03 then -(3 * v) else 2 * v
  else 0

private def term_Q1w_du (c0 : C3) (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    if C3.beq g.c3 .a then -(3 * v) else 2 * v
  else 0

private lemma sum_Q1w_generic {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c0 : C3) (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true)
    (W : V → V → ℤ) (hW : ∀ x0 : V, C3.beq (vcol G u v x0) c0 = true → 0 ≤ ∑ x3 : V, W x0 x3) :
    0 ≤ ∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
      if C3.beq (vcol G u v x0) c0 then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1)))
          (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) * W x0 x3
      else 0 := by
  refine Finset.sum_nonneg fun x0 _ => ?_
  by_cases hx0 : C3.beq (vcol G u v x0) c0 = true
  · simp_rw [hx0, if_true, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_nonneg (sum_psd_nonneg (fun x => feat1 (vcol G u v x) (decide (G.Adj x0 x)))
      6 (fun _ => feat1_lt _ _) Q ws hpos heq) (hW x0 hx0)
  · simp [Bool.eq_false_iff.mpr hx0]

private lemma sum_term_Q1w_he_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (c0 : C3) (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q1w_he c0 Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_Q1w_he c0 Q (mkR4 G u v x0 x1 x2 x3) =
      if C3.beq (vcol G u v x0) c0 then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1)))
          (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) *
          (if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else -1)
      else 0 := by
    intro x0 x1 x2 x3; dsimp only [term_Q1w_he, mkR4]
    split_ifs <;> ring
  simp_rw [hrew]
  refine sum_Q1w_generic G u v c0 Q ws hpos heq
    (fun _ x3 => if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else -1) (fun _ _ => ?_)
  have h1 : ∀ x3 : V, (if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else -1) =
      2 * (if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else 0) - 1 := by
    intro x3; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_vcol_ne_r G hTF u v huv,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcovz : (Fintype.card V : ℤ) < 2 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by
    exact_mod_cast hcov
  omega

private lemma sum_term_Q1w_cbv0_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (u v : V) (huv : G.Adj u v) (c0 : C3) (hc0 : c0 ≠ .b)
    (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q1w_cbv0 c0 Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_Q1w_cbv0 c0 Q (mkR4 G u v x0 x1 x2 x3) =
      if C3.beq (vcol G u v x0) c0 then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1)))
          (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) *
          (if C3.beq (vcol G u v x3) .b || decide (G.Adj x0 x3) then (-1 : ℤ) else 1)
      else 0 := by
    intro x0 x1 x2 x3; dsimp only [term_Q1w_cbv0, mkR4]
    split_ifs <;> ring
  simp_rw [hrew]
  refine sum_Q1w_generic G u v c0 Q ws hpos heq
    (fun x0 x3 => if C3.beq (vcol G u v x3) .b || decide (G.Adj x0 x3) then (-1 : ℤ) else 1) (fun x0 hx0 => ?_)
  have hnv0 : ¬ G.Adj v x0 := fun h =>
    hc0 (((C3.beq_eq_true _ _).mp hx0).symm.trans ((vcol_eq_b G hTF u v huv x0).mpr h))
  let U : Finset V := Finset.univ.filter (fun x => G.Adj v x ∨ G.Adj x0 x)
  have hU_set : (U : Set V) = G.neighborSet v ∪ G.neighborSet x0 := by
    ext x; simp [U, SimpleGraph.mem_neighborSet]
  have h2U : 2 * #U < Fintype.card V := by
    have := hB v x0 hnv0; rwa [← hU_set, Set.ncard_coe_finset] at this
  have h1 : ∀ x3 : V, (if C3.beq (vcol G u v x3) .b || decide (G.Adj x0 x3) then (-1 : ℤ) else 1) =
      1 - 2 * (if x3 ∈ U then (1 : ℤ) else 0) := by
    intro x3
    have hmem : (C3.beq (vcol G u v x3) .b || decide (G.Adj x0 x3)) = true ↔ x3 ∈ U := by
      simp [U, C3.beq_eq_true, vcol_eq_b G hTF u v huv]
    by_cases h : x3 ∈ U
    · simp [h, hmem.mpr h]
    · simp [h, Bool.eq_false_iff.mpr (mt hmem.mp h)]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, sum_ite_mem_int_eq_card]
  have h2Uz : 2 * (#U : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast h2U
  omega


/- ## Section 4b: New `R4` terms (`f4_*_Q0`, `dAb`, `e_lo/hi`, `eR_hi`, `Q1w_abub/d0_frac/du_frac/bsubd`, and 5 targets) -/

private lemma neighborSet_isIndep {V : Type} [DecidableEq V] (G : SimpleGraph V) (hTF : G.CliqueFree 3) (x : V) :
    G.IsIndepSet (G.neighborSet x) := fun a ha b hb _ hab =>
  hTF {x, a, b} (by
    refine ⟨?_, ?_⟩
    · intro p hp q hq hpq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals first | exact absurd rfl hpq | exact ha | exact hb | exact hab | exact ha.symm | exact hb.symm | exact hab.symm
    · have hxa : x ≠ a := G.ne_of_adj ha
      have hxb : x ≠ b := G.ne_of_adj hb
      have hab_ne : a ≠ b := G.ne_of_adj hab
      rw [Finset.card_insert_of_notMem (by simp [hxa, hxb]),
          Finset.card_insert_of_notMem (by simp [hab_ne]), Finset.card_singleton])

private lemma sum_Q0_expanded {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wf : Finset V) (c : ℤ) :
    (∑ x : V, ∑ y : V, c * (25 * (if x ∈ Wf then (if y ∈ Wf then (if G.Adj x y then (1 : ℤ) else 0) else 0) else 0) -
         8 * ((if x ∈ Wf then (1 : ℤ) else 0) * (if y ∈ Wf then (1 : ℤ) else 0)) +
         2 * (if x ∈ Wf then (1 : ℤ) else 0) + 2 * (if y ∈ Wf then (1 : ℤ) else 0) - 1)) =
    c * (25 * (crossEdges G Wf Wf : ℤ) - 8 * (#Wf : ℤ) ^ 2 + 4 * (#Wf : ℤ) * (Fintype.card V : ℤ) - (Fintype.card V : ℤ) ^ 2) := by
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ x : V, ∑ y : V, if x ∈ Wf then (if y ∈ Wf then (if G.Adj x y then (1 : ℤ) else 0) else 0) else 0) =
      (crossEdges G Wf Wf : ℤ) := by
    have hinner : ∀ x : V, (∑ y : V, if x ∈ Wf then (if y ∈ Wf then (if G.Adj x y then (1 : ℤ) else 0) else 0) else 0) =
        if x ∈ Wf then (∑ y ∈ Wf, if G.Adj x y then (1 : ℤ) else 0) else 0 := fun x => by
      by_cases hx : x ∈ Wf
      · simp only [hx, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
      · simp [hx]
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
    rw [crossEdges_eq_sum_ite]; push_cast; rfl
  have h2 : (∑ x : V, (if x ∈ Wf then (1 : ℤ) else 0) * ∑ y : V, if y ∈ Wf then (1 : ℤ) else 0) = (#Wf : ℤ) ^ 2 := by
    simp_rw [← Finset.sum_mul, sum_ite_mem_int_eq_card]; ring
  have h3 : (∑ x : V, ∑ _y : V, if x ∈ Wf then (1 : ℤ) else 0) = (#Wf : ℤ) * (Fintype.card V : ℤ) := by
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, sum_ite_mem_int_eq_card]; ring
  have h4 : (∑ _x : V, ∑ y : V, if y ∈ Wf then (1 : ℤ) else 0) = (Fintype.card V : ℤ) * (#Wf : ℤ) := by
    simp_rw [sum_ite_mem_int_eq_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h5 : (∑ _x : V, ∑ _y : V, (1 : ℤ)) = (Fintype.card V : ℤ) ^ 2 := by
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; ring
  rw [h1, h2, h3, h4, h5]; ring

-- f4_Vv0_Q0_c (c0 != .b): W = V \ (N(v) u N(x0))
private def term_f4_Vv0_Q0_c (c : ℤ) (c0 c3 : C3) (e03 : Bool) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 && C3.beq g.c3 c3 && (g.e03 == e03) then
    let w1 := !C3.beq g.c1 .b && !g.e01
    let w2 := !C3.beq g.c2 .b && !g.e02
    c * ((if w1 && w2 && g.e12 then 25 else 0) - (if w1 && w2 then 8 else 0) +
         (if w1 then 2 else 0) + (if w2 then 2 else 0) - 1)
  else 0

private lemma sum_term_f4_Vv0_Q0_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ))
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c) (c0 : C3) (hc0 : c0 ≠ .b) (c3 : C3) (e03 : Bool) :
    0 ≤ ∑ f : Fin 4 → V, term_f4_Vv0_Q0_c c c0 c3 e03 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => ?_
  have hswap : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, term_f4_Vv0_Q0_c c c0 c3 e03 (mkR4 G u v x0 x1 x2 x3)) =
      ∑ x3 : V, ∑ x1 : V, ∑ x2 : V, term_f4_Vv0_Q0_c c c0 c3 e03 (mkR4 G u v x0 x1 x2 x3) := by
    trans (∑ x1 : V, ∑ x3 : V, ∑ x2 : V, term_f4_Vv0_Q0_c c c0 c3 e03 (mkR4 G u v x0 x1 x2 x3))
    · exact Finset.sum_congr rfl fun x1 _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg fun x3 _ => ?_
  by_cases hm : (C3.beq (vcol G u v x0) c0 && C3.beq (vcol G u v x3) c3 && (decide (G.Adj x0 x3) == e03)) = true
  · have hx0 : vcol G u v x0 = c0 := by
      simp only [Bool.and_eq_true, C3.beq_eq_true] at hm; exact hm.1.1
    have hnv0 : ¬ G.Adj v x0 := fun h => hc0 (hx0.symm.trans ((vcol_eq_b G hTF u v huv x0).mpr h))
    let Uf : Finset V := Finset.univ.filter (fun x => G.Adj v x ∨ G.Adj x0 x)
    let Wf : Finset V := Finset.univ.filter (fun x => ¬ G.Adj v x ∧ ¬ G.Adj x0 x)
    have hUf_set : (Uf : Set V) = G.neighborSet v ∪ G.neighborSet x0 := by
      ext x; simp [Uf, SimpleGraph.mem_neighborSet]
    have h2U : 2 * #Uf < Fintype.card V := by
      have := hB v x0 hnv0; rwa [← hUf_set, Set.ncard_coe_finset] at this
    have hdisj : Disjoint Uf Wf := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; tauto
    have hunion : Uf ∪ Wf = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Uf, Wf]; tauto
    have hcard : #Uf + #Wf = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hW_ge : Fintype.card V ≤ 2 * #Wf := by omega
    have hq0 := hQ0 Wf hW_ge
    have hmemW : ∀ x : V, (!C3.beq (vcol G u v x) .b && !decide (G.Adj x0 x)) = true ↔ x ∈ Wf := fun x => by
      simp [Wf, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, C3.beq_eq_true, vcol_eq_b G hTF u v huv]
    have hrew : ∀ x1 x2 : V, term_f4_Vv0_Q0_c c c0 c3 e03 (mkR4 G u v x0 x1 x2 x3) =
        c * (25 * (if x1 ∈ Wf then (if x2 ∈ Wf then (if G.Adj x1 x2 then (1 : ℤ) else 0) else 0) else 0) -
             8 * ((if x1 ∈ Wf then (1 : ℤ) else 0) * (if x2 ∈ Wf then (1 : ℤ) else 0)) +
             2 * (if x1 ∈ Wf then (1 : ℤ) else 0) + 2 * (if x2 ∈ Wf then (1 : ℤ) else 0) - 1) := by
      intro x1 x2; dsimp only [term_f4_Vv0_Q0_c, mkR4]; rw [hm]; simp only [↓reduceIte]
      by_cases h1 : x1 ∈ Wf <;> by_cases h2 : x2 ∈ Wf
      · have hm1 := (hmemW x1).mpr h1; have hm2 := (hmemW x2).mpr h2
        simp only [h1, h2, hm1, hm2, Bool.true_and, ↓reduceIte, decide_eq_true_eq]
        split_ifs <;> ring
      · have hm1 := (hmemW x1).mpr h1; have hm2 := Bool.eq_false_iff.mpr (mt (hmemW x2).mp h2)
        simp only [h1, h2, hm1, hm2, Bool.and_false, Bool.false_and, ↓reduceIte, Bool.false_eq_true]; ring
      · have hm1 := Bool.eq_false_iff.mpr (mt (hmemW x1).mp h1); have hm2 := (hmemW x2).mpr h2
        simp only [h1, h2, hm1, hm2, Bool.false_and, ↓reduceIte, Bool.false_eq_true]; ring
      · have hm1 := Bool.eq_false_iff.mpr (mt (hmemW x1).mp h1); have hm2 := Bool.eq_false_iff.mpr (mt (hmemW x2).mp h2)
        simp only [h1, h2, hm1, hm2, Bool.false_and, ↓reduceIte, Bool.false_eq_true]; ring
    simp_rw [hrew]; rw [sum_Q0_expanded G Wf c]; nlinarith only [hc, hq0]
  · have hzero : ∀ x1 x2 : V, term_f4_Vv0_Q0_c c c0 c3 e03 (mkR4 G u v x0 x1 x2 x3) = 0 := fun x1 x2 => by
      dsimp only [term_f4_Vv0_Q0_c, mkR4]; simp [Bool.eq_false_iff.mpr hm]
    simp [hzero]

-- f4_R01_Q0_c: W = V \ (N(x0) u N(x1)) for ¬ x0 ~ x1
private def term_f4_R01_Q0_c (c : ℤ) (t0 t1 : C3) (g : R4) : ℤ :=
  if matchPair g t0 t1 false then
    let w2 := !g.e02 && !g.e12
    let w3 := !g.e03 && !g.e13
    c * ((if w2 && w3 && g.e23 then 25 else 0) - (if w2 && w3 then 8 else 0) +
         (if w2 then 2 else 0) + (if w3 then 2 else 0) - 1)
  else 0

private lemma sum_term_f4_R01_Q0_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ))
    (u v : V) (c : ℤ) (hc : 0 ≤ c) (t0 t1 : C3) :
    0 ≤ ∑ f : Fin 4 → V, term_f4_R01_Q0_c c t0 t1 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => ?_
  by_cases hm : matchPair (mkR4 G u v x0 x1 x0 x0) t0 t1 false = true
  · have hna : ¬ G.Adj x0 x1 := by
      simp only [matchPair, mkR4, Bool.and_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm; exact hm.2
    let Uf : Finset V := Finset.univ.filter (fun x => G.Adj x0 x ∨ G.Adj x1 x)
    let Wf : Finset V := Finset.univ.filter (fun x => ¬ G.Adj x0 x ∧ ¬ G.Adj x1 x)
    have hUf_set : (Uf : Set V) = G.neighborSet x0 ∪ G.neighborSet x1 := by
      ext x; simp [Uf, SimpleGraph.mem_neighborSet]
    have h2U : 2 * #Uf < Fintype.card V := by
      have := hB x0 x1 hna; rwa [← hUf_set, Set.ncard_coe_finset] at this
    have hdisj : Disjoint Uf Wf := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; tauto
    have hunion : Uf ∪ Wf = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Uf, Wf]; tauto
    have hcard : #Uf + #Wf = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hq0 := hQ0 Wf (by omega)
    have hmemW : ∀ x : V, (!decide (G.Adj x0 x) && !decide (G.Adj x1 x)) = true ↔ x ∈ Wf := fun x => by
      simp [Wf]
    have hrew : ∀ x2 x3 : V, term_f4_R01_Q0_c c t0 t1 (mkR4 G u v x0 x1 x2 x3) =
        c * (25 * (if x2 ∈ Wf then (if x3 ∈ Wf then (if G.Adj x2 x3 then (1 : ℤ) else 0) else 0) else 0) -
             8 * ((if x2 ∈ Wf then (1 : ℤ) else 0) * (if x3 ∈ Wf then (1 : ℤ) else 0)) +
             2 * (if x2 ∈ Wf then (1 : ℤ) else 0) + 2 * (if x3 ∈ Wf then (1 : ℤ) else 0) - 1) := by
      intro x2 x3
      have hm' : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = true := hm
      dsimp only [term_f4_R01_Q0_c]; rw [hm']; dsimp only [mkR4]; simp only [↓reduceIte]
      by_cases h2 : x2 ∈ Wf <;> by_cases h3 : x3 ∈ Wf
      · have hm2 := (hmemW x2).mpr h2; have hm3 := (hmemW x3).mpr h3
        simp only [h2, h3, hm2, hm3, Bool.true_and, ↓reduceIte, decide_eq_true_eq]
        split_ifs <;> ring
      · have hm2 := (hmemW x2).mpr h2; have hm3 := Bool.eq_false_iff.mpr (mt (hmemW x3).mp h3)
        simp only [h2, h3, hm2, hm3, Bool.and_false, Bool.false_and, ↓reduceIte, Bool.false_eq_true]; ring
      · have hm2 := Bool.eq_false_iff.mpr (mt (hmemW x2).mp h2); have hm3 := (hmemW x3).mpr h3
        simp only [h2, h3, hm2, hm3, Bool.false_and, ↓reduceIte, Bool.false_eq_true]; ring
      · have hm2 := Bool.eq_false_iff.mpr (mt (hmemW x2).mp h2); have hm3 := Bool.eq_false_iff.mpr (mt (hmemW x3).mp h3)
        simp only [h2, h3, hm2, hm3, Bool.false_and, ↓reduceIte, Bool.false_eq_true]; ring
    simp_rw [hrew]; rw [sum_Q0_expanded G Wf c]; nlinarith only [hc, hq0]
  · have hzero : ∀ x2 x3 : V, term_f4_R01_Q0_c c t0 t1 (mkR4 G u v x0 x1 x2 x3) = 0 := fun x2 x3 => by
      dsimp only [term_f4_R01_Q0_c]
      have : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = false := Bool.eq_false_iff.mpr hm
      simp [this]
    simp [hzero]

-- f4_Rv01_Q0_c (t0 != .b, t1 != .b): W = V \ (N(v) u N(x0) u N(x1))
private def term_f4_Rv01_Q0_c (c : ℤ) (t0 t1 : C3) (g : R4) : ℤ :=
  if matchPair g t0 t1 false then
    let w2 := !C3.beq g.c2 .b && !g.e02 && !g.e12
    let w3 := !C3.beq g.c3 .b && !g.e03 && !g.e13
    c * ((if w2 && w3 && g.e23 then 25 else 0) - (if w2 && w3 then 8 else 0) +
         (if w2 then 2 else 0) + (if w3 then 2 else 0) - 1)
  else 0

private lemma sum_term_f4_Rv01_Q0_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ))
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c) (t0 t1 : C3) (ht0 : t0 ≠ .b) (ht1 : t1 ≠ .b) :
    0 ≤ ∑ f : Fin 4 → V, term_f4_Rv01_Q0_c c t0 t1 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => ?_
  by_cases hm : matchPair (mkR4 G u v x0 x1 x0 x0) t0 t1 false = true
  · have hhm : vcol G u v x0 = t0 ∧ vcol G u v x1 = t1 ∧ ¬ G.Adj x0 x1 := by
      simp only [matchPair, mkR4, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm
      exact ⟨hm.1.1, hm.1.2, hm.2⟩
    have hnv0 : ¬ G.Adj v x0 := fun h => ht0 (hhm.1.symm.trans ((vcol_eq_b G hTF u v huv x0).mpr h))
    have hnv1 : ¬ G.Adj v x1 := fun h => ht1 (hhm.2.1.symm.trans ((vcol_eq_b G hTF u v huv x1).mpr h))
    let Uf : Finset V := Finset.univ.filter (fun x => G.Adj v x ∨ G.Adj x0 x ∨ G.Adj x1 x)
    let Wf : Finset V := Finset.univ.filter (fun x => ¬ G.Adj v x ∧ ¬ G.Adj x0 x ∧ ¬ G.Adj x1 x)
    have hUf_set : (Uf : Set V) = G.neighborSet v ∪ G.neighborSet x0 ∪ G.neighborSet x1 := by
      ext x; simp [Uf, SimpleGraph.mem_neighborSet, or_assoc]
    have h2U : 2 * #Uf < Fintype.card V := by
      have := hB3 v x0 x1 hnv0 hnv1 hhm.2.2; rwa [← hUf_set, Set.ncard_coe_finset] at this
    have hdisj : Disjoint Uf Wf := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; tauto
    have hunion : Uf ∪ Wf = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Uf, Wf]; tauto
    have hcard : #Uf + #Wf = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hq0 := hQ0 Wf (by omega)
    have hmemW : ∀ x : V, (!C3.beq (vcol G u v x) .b && !decide (G.Adj x0 x) && !decide (G.Adj x1 x)) = true ↔ x ∈ Wf := fun x => by
      simp [Wf, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, C3.beq_eq_true, vcol_eq_b G hTF u v huv, and_assoc]
    have hrew : ∀ x2 x3 : V, term_f4_Rv01_Q0_c c t0 t1 (mkR4 G u v x0 x1 x2 x3) =
        c * (25 * (if x2 ∈ Wf then (if x3 ∈ Wf then (if G.Adj x2 x3 then (1 : ℤ) else 0) else 0) else 0) -
             8 * ((if x2 ∈ Wf then (1 : ℤ) else 0) * (if x3 ∈ Wf then (1 : ℤ) else 0)) +
             2 * (if x2 ∈ Wf then (1 : ℤ) else 0) + 2 * (if x3 ∈ Wf then (1 : ℤ) else 0) - 1) := by
      intro x2 x3
      have hm' : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = true := hm
      dsimp only [term_f4_Rv01_Q0_c]; rw [hm']; dsimp only [mkR4]; simp only [↓reduceIte]
      by_cases h2 : x2 ∈ Wf <;> by_cases h3 : x3 ∈ Wf
      · have hm2 := (hmemW x2).mpr h2; have hm3 := (hmemW x3).mpr h3
        simp only [h2, h3, hm2, hm3, Bool.true_and, ↓reduceIte, decide_eq_true_eq]
        split_ifs <;> ring
      · have hm2 := (hmemW x2).mpr h2; have hm3 := Bool.eq_false_iff.mpr (mt (hmemW x3).mp h3)
        simp only [h2, h3, hm2, hm3, Bool.and_false, Bool.false_and, ↓reduceIte, Bool.false_eq_true]; ring
      · have hm2 := Bool.eq_false_iff.mpr (mt (hmemW x2).mp h2); have hm3 := (hmemW x3).mpr h3
        simp only [h2, h3, hm2, hm3, Bool.false_and, ↓reduceIte, Bool.false_eq_true]; ring
      · have hm2 := Bool.eq_false_iff.mpr (mt (hmemW x2).mp h2); have hm3 := Bool.eq_false_iff.mpr (mt (hmemW x3).mp h3)
        simp only [h2, h3, hm2, hm3, Bool.false_and, ↓reduceIte, Bool.false_eq_true]; ring
    simp_rw [hrew]; rw [sum_Q0_expanded G Wf c]; nlinarith only [hc, hq0]
  · have hzero : ∀ x2 x3 : V, term_f4_Rv01_Q0_c c t0 t1 (mkR4 G u v x0 x1 x2 x3) = 0 := fun x2 x3 => by
      dsimp only [term_f4_Rv01_Q0_c]
      have : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = false := Bool.eq_false_iff.mpr hm
      simp [this]
    simp [hzero]

-- term_dAb_c: x0 ∈ A => d(x0) ≤ |B|
private def term_dAb_c (c : ℤ) (t1 t2 : C3) (e01 e02 e12 : Bool) (g : R4) : ℤ :=
  if matchTri g .a t1 t2 e01 e02 e12 then
    c * ((if C3.beq g.c3 .b then (1 : ℤ) else 0) - (if g.e03 then 1 else 0))
  else 0

private lemma sum_term_dAb_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v)
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
      (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (c : ℤ) (hc : 0 ≤ c) (t1 t2 : C3) (e01 e02 e12 : Bool) :
    0 ≤ ∑ f : Fin 4 → V, term_dAb_c c t1 t2 e01 e02 e12 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => ?_
  by_cases hm : matchTri (mkR4 G u v x0 x1 x2 x0) .a t1 t2 e01 e02 e12 = true
  · have hux0 : G.Adj u x0 := by
      simp only [matchTri, mkR4, Bool.and_eq_true, C3.beq_eq_true] at hm
      exact (vcol_eq_a G u v x0).mp hm.1.1.1.1.1
    have hdle : (G.neighborSet x0).ncard ≤ (G.neighborSet v).ncard := by
      have := hmax u x0 hux0; omega
    have hsum : (∑ x3 : V, term_dAb_c c t1 t2 e01 e02 e12 (mkR4 G u v x0 x1 x2 x3)) =
        c * (((G.neighborSet v).ncard : ℤ) - ((G.neighborSet x0).ncard : ℤ)) := by
      have hrew : ∀ x3 : V, term_dAb_c c t1 t2 e01 e02 e12 (mkR4 G u v x0 x1 x2 x3) =
          c * ((if G.Adj v x3 then (1 : ℤ) else 0) - (if G.Adj x0 x3 then (1 : ℤ) else 0)) := by
        intro x3
        have hm3 : matchTri (mkR4 G u v x0 x1 x2 x3) .a t1 t2 e01 e02 e12 = true := hm
        dsimp only [term_dAb_c]; rw [hm3]; dsimp only [if_true, mkR4]
        by_cases h1 : G.Adj v x3 <;> by_cases h2 : G.Adj x0 x3 <;>
          simp [C3.beq_eq_true, vcol_eq_b G hTF u v huv, h1, h2]
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_ite_int_eq_card,
        ← ncard_neighborSet_eq_card_filter G v, ← ncard_neighborSet_eq_card_filter G x0]
    rw [hsum]
    have hdz : ((G.neighborSet x0).ncard : ℤ) ≤ ((G.neighborSet v).ncard : ℤ) := by exact_mod_cast hdle
    nlinarith
  · have hzero : ∀ x3 : V, term_dAb_c c t1 t2 e01 e02 e12 (mkR4 G u v x0 x1 x2 x3) = 0 := fun x3 => by
      dsimp only [term_dAb_c]
      have : matchTri (mkR4 G u v x0 x1 x2 x3) .a t1 t2 e01 e02 e12 = false := Bool.eq_false_iff.mpr hm
      simp [this]
    simp [hzero]

-- term_e_lo_c: a_lo * (2e) - b_lo * n^2 >= 0
private def term_e_lo_c (c a_lo b_lo : ℤ) (t0 t1 : C3) (e01 : Bool) (g : R4) : ℤ :=
  if matchPair g t0 t1 e01 then c * ((if g.e23 then a_lo else 0) - b_lo) else 0

private lemma sum_term_e_lo_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : ℤ) (hc : 0 ≤ c) (a_lo b_lo : ℤ)
    (he : b_lo * (Fintype.card V : ℤ) ^ 2 ≤ 2 * a_lo * (G.edgeSet.ncard : ℤ))
    (t0 t1 : C3) (e01 : Bool) :
    0 ≤ ∑ f : Fin 4 → V, term_e_lo_c c a_lo b_lo t0 t1 e01 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => ?_
  by_cases hm : matchPair (mkR4 G u v x0 x1 x0 x0) t0 t1 e01 = true
  · have hrew : ∀ x2 x3 : V, term_e_lo_c c a_lo b_lo t0 t1 e01 (mkR4 G u v x0 x1 x2 x3) =
        c * (a_lo * (if G.Adj x2 x3 then (1 : ℤ) else 0) - b_lo) := by
      intro x2 x3
      have hm' : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 e01 = true := hm
      dsimp only [term_e_lo_c]; rw [hm']; dsimp only [if_true, mkR4]
      simp only [decide_eq_true_eq]; split_ifs <;> ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hedge : (∑ x2 : V, ∑ x3 : V, if G.Adj x2 x3 then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
      have hnat : (∑ x2 : V, ∑ x3 : V, if G.Adj x2 x3 then 1 else 0) = 2 * G.edgeSet.ncard := by
        rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
      exact_mod_cast hnat
    rw [hedge]; nlinarith
  · have hzero : ∀ x2 x3 : V, term_e_lo_c c a_lo b_lo t0 t1 e01 (mkR4 G u v x0 x1 x2 x3) = 0 := fun x2 x3 => by
      dsimp only [term_e_lo_c]
      have : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 e01 = false := Bool.eq_false_iff.mpr hm
      simp [this]
    simp [hzero]

-- term_e_hi_c: b_hi * n^2 - a_hi * (2e) >= 0
private def term_e_hi_c (c a_hi b_hi : ℤ) (t0 t1 : C3) (e01 : Bool) (g : R4) : ℤ :=
  if matchPair g t0 t1 e01 then c * (b_hi - (if g.e23 then a_hi else 0)) else 0

private lemma sum_term_e_hi_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : ℤ) (hc : 0 ≤ c) (a_hi b_hi : ℤ)
    (he : 2 * a_hi * (G.edgeSet.ncard : ℤ) ≤ b_hi * (Fintype.card V : ℤ) ^ 2)
    (t0 t1 : C3) (e01 : Bool) :
    0 ≤ ∑ f : Fin 4 → V, term_e_hi_c c a_hi b_hi t0 t1 e01 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => ?_
  by_cases hm : matchPair (mkR4 G u v x0 x1 x0 x0) t0 t1 e01 = true
  · have hrew : ∀ x2 x3 : V, term_e_hi_c c a_hi b_hi t0 t1 e01 (mkR4 G u v x0 x1 x2 x3) =
        c * (b_hi - a_hi * (if G.Adj x2 x3 then (1 : ℤ) else 0)) := by
      intro x2 x3
      have hm' : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 e01 = true := hm
      dsimp only [term_e_hi_c]; rw [hm']; dsimp only [if_true, mkR4]
      simp only [decide_eq_true_eq]; split_ifs <;> ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hedge : (∑ x2 : V, ∑ x3 : V, if G.Adj x2 x3 then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
      have hnat : (∑ x2 : V, ∑ x3 : V, if G.Adj x2 x3 then 1 else 0) = 2 * G.edgeSet.ncard := by
        rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
      exact_mod_cast hnat
    rw [hedge]; nlinarith
  · have hzero : ∀ x2 x3 : V, term_e_hi_c c a_hi b_hi t0 t1 e01 (mkR4 G u v x0 x1 x2 x3) = 0 := fun x2 x3 => by
      dsimp only [term_e_hi_c]
      have : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 e01 = false := Bool.eq_false_iff.mpr hm
      simp [this]
    simp [hzero]

-- term_eR_hi_c: 1000 * e(G[R]) < 22 * n^2  <=>  11 * n^2 - 250 * (2eR) > 0
private def term_eR_hi_c (c : ℤ) (t0 t1 : C3) (e01 : Bool) (g : R4) : ℤ :=
  if matchPair g t0 t1 e01 then
    c * (11 - (if C3.beq g.c2 .r && C3.beq g.c3 .r && g.e23 then 250 else 0))
  else 0

private lemma sum_eR_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (∑ x0 : V, ∑ x1 : V,
      if C3.beq (vcol G u v x0) .r && C3.beq (vcol G u v x1) .r && decide (G.Adj x0 x1) then (1 : ℤ) else 0) =
      2 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) := by
  let Rf : Finset V := Finset.univ.filter (fun x => ¬ G.Adj u x ∧ ¬ G.Adj v x)
  have hRf_set : (Rf : Set V) = Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by
    ext x; simp [Rf, SimpleGraph.mem_neighborSet, not_or]
  have hmemR : ∀ x : V, C3.beq (vcol G u v x) .r = true ↔ x ∈ Rf := fun x => by
    simp [Rf, C3.beq_eq_true, vcol_eq_r]
  have h1 : (∑ x0 : V, ∑ x1 : V,
      if C3.beq (vcol G u v x0) .r && C3.beq (vcol G u v x1) .r && decide (G.Adj x0 x1) then (1 : ℤ) else 0) =
      (crossEdges G Rf Rf : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ Rf)]
    · refine Finset.sum_congr rfl fun x0 hx0 => ?_
      rw [← Finset.sum_subset (Finset.subset_univ Rf)]
      · refine Finset.sum_congr rfl fun x1 hx1 => ?_
        simp [(hmemR x0).mpr hx0, (hmemR x1).mpr hx1]
      · intro x1 _ hx1; simp [Bool.eq_false_iff.mpr (mt (hmemR x1).mp hx1)]
    · intro x0 _ hx0; refine Finset.sum_eq_zero fun x1 _ => ?_
      simp [Bool.eq_false_iff.mpr (mt (hmemR x0).mp hx0)]
  rw [h1, crossEdges_self_eq_two_mul_induce, hRf_set]; push_cast; rfl

private lemma sum_term_eR_hi_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (heR : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 22 * Fintype.card V ^ 2)
    (c : ℤ) (hc : 0 ≤ c) (t0 t1 : C3) (e01 : Bool) :
    0 ≤ ∑ f : Fin 4 → V, term_eR_hi_c c t0 t1 e01 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => ?_
  by_cases hm : matchPair (mkR4 G u v x0 x1 x0 x0) t0 t1 e01 = true
  · have hrew : ∀ x2 x3 : V, term_eR_hi_c c t0 t1 e01 (mkR4 G u v x0 x1 x2 x3) =
        c * (11 - 250 * (if C3.beq (vcol G u v x2) .r && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then (1 : ℤ) else 0)) := by
      intro x2 x3
      have hm' : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 e01 = true := hm
      dsimp only [term_eR_hi_c]; rw [hm']; dsimp only [if_true, mkR4]
      by_cases h : (C3.beq (vcol G u v x2) .r && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3)) = true <;>
        simp [h] <;> ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_eR_edges G u v,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hz : 1000 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) <
        22 * (Fintype.card V : ℤ) ^ 2 := by exact_mod_cast heR
    nlinarith
  · have hzero : ∀ x2 x3 : V, term_eR_hi_c c t0 t1 e01 (mkR4 G u v x0 x1 x2 x3) = 0 := fun x2 x3 => by
      dsimp only [term_eR_hi_c]
      have : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 e01 = false := Bool.eq_false_iff.mpr hm
      simp [this]
    simp [hzero]

-- New Q1w terms: abub, d0_frac, du_frac, bsubd
private def term_Q1w_abub (abN abD : ℤ) (c0 : C3) (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    (if !C3.beq g.c3 .r then abN - abD else abN) * v
  else 0

private lemma sum_term_Q1w_abub_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v) (abN abD : ℤ)
    (hab : abD * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) ≤ abN * (Fintype.card V : ℤ))
    (c0 : C3) (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q1w_abub abN abD c0 Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_Q1w_abub abN abD c0 Q (mkR4 G u v x0 x1 x2 x3) =
      if C3.beq (vcol G u v x0) c0 then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1))) (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) *
          (if !C3.beq (vcol G u v x3) .r then abN - abD else abN)
      else 0 := fun x0 x1 x2 x3 => by dsimp only [term_Q1w_abub, mkR4]; split_ifs <;> ring
  simp_rw [hrew]
  refine sum_Q1w_generic G u v c0 Q ws hpos heq (fun _ x3 => if !C3.beq (vcol G u v x3) .r then abN - abD else abN) (fun _ _ => ?_)
  have h1 : ∀ x3 : V, (if !C3.beq (vcol G u v x3) .r then abN - abD else abN) =
      abN - abD * (if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else 0) := fun x3 => by split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_vcol_ne_r G hTF u v huv,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

private def term_Q1w_d0_frac (alN alD : ℤ) (c0 : C3) (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    (if g.e03 then alN - alD else alN) * v
  else 0

private lemma sum_term_Q1w_d0_frac_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hTF : G.CliqueFree 3)
    (u v : V) (alN alD : ℤ)
    (hdeg : ∀ x : V, alD * ((G.neighborSet x).ncard : ℤ) ≤ alN * (Fintype.card V : ℤ))
    (c0 : C3) (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q1w_d0_frac alN alD c0 Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_Q1w_d0_frac alN alD c0 Q (mkR4 G u v x0 x1 x2 x3) =
      if C3.beq (vcol G u v x0) c0 then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1))) (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) *
          (if decide (G.Adj x0 x3) then alN - alD else alN)
      else 0 := fun x0 x1 x2 x3 => by dsimp only [term_Q1w_d0_frac, mkR4]; split_ifs <;> ring
  simp_rw [hrew]
  refine sum_Q1w_generic G u v c0 Q ws hpos heq (fun x0 x3 => if decide (G.Adj x0 x3) then alN - alD else alN) (fun x0 _ => ?_)
  have h1 : ∀ x3 : V, (if decide (G.Adj x0 x3) then alN - alD else alN) =
      alN - alD * (if G.Adj x0 x3 then (1 : ℤ) else 0) := fun x3 => by simp only [decide_eq_true_eq]; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_int_eq_card,
    ← ncard_neighborSet_eq_card_filter G x0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [hdeg x0]

private def term_Q1w_du_frac (alN alD : ℤ) (c0 : C3) (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    (if C3.beq g.c3 .a then alN - alD else alN) * v
  else 0

private lemma sum_term_Q1w_du_frac_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hTF : G.CliqueFree 3)
    (u v : V) (alN alD : ℤ)
    (hdu : alD * ((G.neighborSet u).ncard : ℤ) ≤ alN * (Fintype.card V : ℤ))
    (c0 : C3) (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q1w_du_frac alN alD c0 Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_Q1w_du_frac alN alD c0 Q (mkR4 G u v x0 x1 x2 x3) =
      if C3.beq (vcol G u v x0) c0 then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1))) (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) *
          (if C3.beq (vcol G u v x3) .a then alN - alD else alN)
      else 0 := fun x0 x1 x2 x3 => by dsimp only [term_Q1w_du_frac, mkR4]; split_ifs <;> ring
  simp_rw [hrew]
  refine sum_Q1w_generic G u v c0 Q ws hpos heq (fun _ x3 => if C3.beq (vcol G u v x3) .a then alN - alD else alN) (fun _ _ => ?_)
  have h1 : ∀ x3 : V, (if C3.beq (vcol G u v x3) .a then alN - alD else alN) =
      alN - alD * (if G.Adj u x3 then (1 : ℤ) else 0) := fun x3 => by
    simp only [C3.beq_eq_true, vcol_eq_a]; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_int_eq_card,
    ← ncard_neighborSet_eq_card_filter G u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

private def term_Q1w_bsubd (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 .a then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    ((if C3.beq g.c3 .b then (1 : ℤ) else 0) - (if g.e03 then 1 else 0)) * v
  else 0

private lemma sum_term_Q1w_bsubd_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v)
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
      (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q1w_bsubd Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_Q1w_bsubd Q (mkR4 G u v x0 x1 x2 x3) =
      if C3.beq (vcol G u v x0) .a then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1))) (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) *
          ((if C3.beq (vcol G u v x3) .b then (1 : ℤ) else 0) - (if decide (G.Adj x0 x3) then 1 else 0))
      else 0 := fun x0 x1 x2 x3 => by dsimp only [term_Q1w_bsubd, mkR4]; split_ifs <;> ring
  simp_rw [hrew]
  refine sum_Q1w_generic G u v .a Q ws hpos heq
    (fun x0 x3 => (if C3.beq (vcol G u v x3) .b then (1 : ℤ) else 0) - (if decide (G.Adj x0 x3) then 1 else 0)) (fun x0 hx0 => ?_)
  have hux0 : G.Adj u x0 := (vcol_eq_a G u v x0).mp ((C3.beq_eq_true _ _).mp hx0)
  have hdle : (G.neighborSet x0).ncard ≤ (G.neighborSet v).ncard := by have := hmax u x0 hux0; omega
  have h1 : ∀ x3 : V, ((if C3.beq (vcol G u v x3) .b then (1 : ℤ) else 0) - (if decide (G.Adj x0 x3) then 1 else 0)) =
      (if G.Adj v x3 then (1 : ℤ) else 0) - (if G.Adj x0 x3 then (1 : ℤ) else 0) := fun x3 => by
    simp only [C3.beq_eq_true, vcol_eq_b G hTF u v huv, decide_eq_true_eq]
  simp_rw [h1, Finset.sum_sub_distrib, sum_ite_int_eq_card,
    ← ncard_neighborSet_eq_card_filter G v, ← ncard_neighborSet_eq_card_filter G x0]
  have hdz : ((G.neighborSet x0).ncard : ℤ) ≤ ((G.neighborSet v).ncard : ℤ) := by exact_mod_cast hdle
  linarith

-- Helper sums for V\A and V\B induced edges
private lemma sum_eVA_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (∑ x0 : V, ∑ x1 : V,
      if !C3.beq (vcol G u v x0) .a && !C3.beq (vcol G u v x1) .a && decide (G.Adj x0 x1) then (1 : ℤ) else 0) =
      2 * ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℤ) := by
  let Wf : Finset V := Finset.univ.filter (fun x => ¬ G.Adj u x)
  have hWf_set : (Wf : Set V) = Set.univ \ G.neighborSet u := by
    ext x; simp [Wf, SimpleGraph.mem_neighborSet]
  have hmem : ∀ x : V, (!C3.beq (vcol G u v x) .a) = true ↔ x ∈ Wf := fun x => by
    simp [Wf, Bool.not_eq_true', Bool.eq_false_iff, C3.beq_eq_true, vcol_eq_a]
  have h1 : (∑ x0 : V, ∑ x1 : V,
      if !C3.beq (vcol G u v x0) .a && !C3.beq (vcol G u v x1) .a && decide (G.Adj x0 x1) then (1 : ℤ) else 0) =
      (crossEdges G Wf Wf : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ Wf)]
    · refine Finset.sum_congr rfl fun x0 hx0 => ?_
      rw [← Finset.sum_subset (Finset.subset_univ Wf)]
      · refine Finset.sum_congr rfl fun x1 hx1 => ?_
        simp [(hmem x0).mpr hx0, (hmem x1).mpr hx1]
      · intro x1 _ hx1; simp [Bool.eq_false_iff.mpr (mt (hmem x1).mp hx1)]
    · intro x0 _ hx0; refine Finset.sum_eq_zero fun x1 _ => ?_
      simp [Bool.eq_false_iff.mpr (mt (hmem x0).mp hx0)]
  rw [h1, crossEdges_self_eq_two_mul_induce, hWf_set]; push_cast; rfl

private lemma sum_eVB_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v) :
    (∑ x0 : V, ∑ x1 : V,
      if !C3.beq (vcol G u v x0) .b && !C3.beq (vcol G u v x1) .b && decide (G.Adj x0 x1) then (1 : ℤ) else 0) =
      2 * ((G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard : ℤ) := by
  let Wf : Finset V := Finset.univ.filter (fun x => ¬ G.Adj v x)
  have hWf_set : (Wf : Set V) = Set.univ \ G.neighborSet v := by
    ext x; simp [Wf, SimpleGraph.mem_neighborSet]
  have hmem : ∀ x : V, (!C3.beq (vcol G u v x) .b) = true ↔ x ∈ Wf := fun x => by
    simp [Wf, Bool.not_eq_true', Bool.eq_false_iff, C3.beq_eq_true, vcol_eq_b G hTF u v huv]
  have h1 : (∑ x0 : V, ∑ x1 : V,
      if !C3.beq (vcol G u v x0) .b && !C3.beq (vcol G u v x1) .b && decide (G.Adj x0 x1) then (1 : ℤ) else 0) =
      (crossEdges G Wf Wf : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ Wf)]
    · refine Finset.sum_congr rfl fun x0 hx0 => ?_
      rw [← Finset.sum_subset (Finset.subset_univ Wf)]
      · refine Finset.sum_congr rfl fun x1 hx1 => ?_
        simp [(hmem x0).mpr hx0, (hmem x1).mpr hx1]
      · intro x1 _ hx1; simp [Bool.eq_false_iff.mpr (mt (hmem x1).mp hx1)]
    · intro x0 _ hx0; refine Finset.sum_eq_zero fun x1 _ => ?_
      simp [Bool.eq_false_iff.mpr (mt (hmem x0).mp hx0)]
  rw [h1, crossEdges_self_eq_two_mul_induce, hWf_set]; push_cast; rfl

-- 5 Target terms and their non-negativity lemmas
private def term_target_e_ub (c : ℤ) (g : R4) : ℤ :=
  c * ((if g.e01 then 10000 else 0) - 2267)

private lemma sum_target_e_ub_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (c : ℤ) (hc : 0 ≤ c)
    (h : 11335 * Fintype.card V ^ 2 ≤ 100000 * G.edgeSet.ncard) :
    0 ≤ ∑ f : Fin 4 → V, term_target_e_ub c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_target_e_ub c (mkR4 G u v x0 x1 x2 x3) =
      c * (10000 * (if G.Adj x0 x1 then (1 : ℤ) else 0) - 2267) := fun x0 x1 x2 x3 => by
    dsimp only [term_target_e_ub, mkR4]; simp only [decide_eq_true_eq]; split_ifs <;> ring
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hedge : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
    have hnat : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then 1 else 0) = 2 * G.edgeSet.ncard := by
      rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
    exact_mod_cast hnat
  rw [hedge]
  have hz : 11335 * (Fintype.card V : ℤ) ^ 2 ≤ 100000 * (G.edgeSet.ncard : ℤ) := by exact_mod_cast h
  have hnn : 0 ≤ (Fintype.card V : ℤ) ^ 2 * c := mul_nonneg (sq_nonneg _) hc
  nlinarith

private def term_target_ab_ub (c : ℤ) (g : R4) : ℤ :=
  c * ((if !C3.beq g.c0 .r then 2500 else 0) - 1267)

private lemma sum_target_ab_ub_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c)
    (h : 5068 * Fintype.card V ≤ 10000 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    0 ≤ ∑ f : Fin 4 → V, term_target_ab_ub c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_target_ab_ub c (mkR4 G u v x0 x1 x2 x3) =
      c * (2500 * (if !C3.beq (vcol G u v x0) .r then (1 : ℤ) else 0) - 1267) := fun x0 x1 x2 x3 => by
    dsimp only [term_target_ab_ub, mkR4]; split_ifs <;> ring
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_vcol_ne_r G hTF u v huv,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hz : 5068 * (Fintype.card V : ℤ) ≤
      10000 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by exact_mod_cast h
  have hnn : 0 ≤ (Fintype.card V : ℤ) ^ 3 * c := mul_nonneg (by positivity) hc
  nlinarith

private def term_target_amb2_ub (c : ℤ) (g : R4) : ℤ :=
  let s0 : ℤ := if C3.beq g.c0 .a then 1 else if C3.beq g.c0 .b then -1 else 0
  let s1 : ℤ := if C3.beq g.c1 .a then 1 else if C3.beq g.c1 .b then -1 else 0
  c * (10000 * (s0 * s1) - 39)

private lemma sum_target_amb2_ub_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c)
    (h : 39 * (Fintype.card V : ℤ) ^ 2 ≤
      10000 * (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2) :
    0 ≤ ∑ f : Fin 4 → V, term_target_amb2_ub c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  let sg : V → ℤ := fun x => if C3.beq (vcol G u v x) .a then 1 else if C3.beq (vcol G u v x) .b then -1 else 0
  have hsg_sum : (∑ x : V, sg x) = ((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ) := by
    have h1 : ∀ x : V, sg x = (if G.Adj u x then (1 : ℤ) else 0) - (if G.Adj v x then (1 : ℤ) else 0) := by
      intro x; dsimp only [sg]
      by_cases hu : G.Adj u x
      · have hv : ¬ G.Adj v x := fun hv => not_adj_of_common_nbr hTF hu.symm hv.symm huv
        simp [C3.beq_eq_true, vcol_eq_a, hu, hv]
      · by_cases hv : G.Adj v x
        · simp [C3.beq_eq_true, vcol_eq_a, vcol_eq_b G hTF u v huv, hu, hv]
        · simp [C3.beq_eq_true, vcol_eq_a, vcol_eq_b G hTF u v huv, hu, hv]
    simp_rw [h1, Finset.sum_sub_distrib, sum_ite_int_eq_card,
      ← ncard_neighborSet_eq_card_filter G u, ← ncard_neighborSet_eq_card_filter G v]
  have hrew : ∀ x0 x1 x2 x3 : V, term_target_amb2_ub c (mkR4 G u v x0 x1 x2 x3) =
      c * (10000 * (sg x0 * sg x1) - 39) := fun _ _ _ _ => rfl
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsg_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnn : 0 ≤ (Fintype.card V : ℤ) ^ 2 * c := mul_nonneg (sq_nonneg _) hc
  nlinarith [sq (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ))]

private def term_target_comboA (c : ℤ) (g : R4) : ℤ :=
  let e01 : ℤ := if g.e01 then 1 else 0
  let eva : ℤ := if !C3.beq g.c0 .a && !C3.beq g.c1 .a && g.e01 then 1 else 0
  let evb : ℤ := if !C3.beq g.c0 .b && !C3.beq g.c1 .b && g.e01 then 1 else 0
  let ab  : ℤ := if !C3.beq g.c0 .r then 1 else 0
  c * (10000 * (2 * e01 + eva + evb) + 4000 * ab - 8647)

private lemma sum_target_comboA_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c)
    (h : 43235 * Fintype.card V ^ 2 ≤
      100000 * (2 * G.edgeSet.ncard +
        (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard +
        (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard) +
      20000 * Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    0 ≤ ∑ f : Fin 4 → V, term_target_comboA c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_target_comboA c (mkR4 G u v x0 x1 x2 x3) =
      c * (20000 * (if G.Adj x0 x1 then (1 : ℤ) else 0) +
           10000 * (if !C3.beq (vcol G u v x0) .a && !C3.beq (vcol G u v x1) .a && decide (G.Adj x0 x1) then (1 : ℤ) else 0) +
           10000 * (if !C3.beq (vcol G u v x0) .b && !C3.beq (vcol G u v x1) .b && decide (G.Adj x0 x1) then (1 : ℤ) else 0) +
           4000 * (if !C3.beq (vcol G u v x0) .r then (1 : ℤ) else 0) - 8647) := fun x0 x1 x2 x3 => by
    dsimp only [term_target_comboA, mkR4]; simp only [decide_eq_true_eq]; ring
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hedge : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
    have hnat : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then 1 else 0) = 2 * G.edgeSet.ncard := by
      rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
    exact_mod_cast hnat
  have hcol : (∑ x0 : V, (Fintype.card V : ℤ) * (if !C3.beq (vcol G u v x0) .r then (1 : ℤ) else 0)) =
      (Fintype.card V : ℤ) * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by
    rw [← Finset.mul_sum, sum_vcol_ne_r G hTF u v huv]
  rw [hedge, sum_eVA_edges G u v, sum_eVB_edges G hTF u v huv, hcol]
  have hz : 43235 * (Fintype.card V : ℤ) ^ 2 ≤
      100000 * (2 * (G.edgeSet.ncard : ℤ) +
        ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℤ) +
        ((G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard : ℤ)) +
      20000 * (Fintype.card V : ℤ) * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by
    exact_mod_cast h
  have hnn : 0 ≤ (Fintype.card V : ℤ) ^ 2 * c := mul_nonneg (sq_nonneg _) hc
  nlinarith

private def term_target_comboB (c : ℤ) (g : R4) : ℤ :=
  let e01 : ℤ := if g.e01 then 1 else 0
  let eva : ℤ := if !C3.beq g.c0 .a && !C3.beq g.c1 .a && g.e01 then 1 else 0
  let evb : ℤ := if !C3.beq g.c0 .b && !C3.beq g.c1 .b && g.e01 then 1 else 0
  let ab  : ℤ := if !C3.beq g.c0 .r then 1 else 0
  c * (1000 * (e01 + eva + evb) + 600 * ab - 739)

private lemma sum_target_comboB_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c)
    (h : 36950 * Fintype.card V ^ 2 ≤
      100000 * (G.edgeSet.ncard +
        (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard +
        (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard) +
      30000 * Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    0 ≤ ∑ f : Fin 4 → V, term_target_comboB c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_target_comboB c (mkR4 G u v x0 x1 x2 x3) =
      c * (1000 * (if G.Adj x0 x1 then (1 : ℤ) else 0) +
           1000 * (if !C3.beq (vcol G u v x0) .a && !C3.beq (vcol G u v x1) .a && decide (G.Adj x0 x1) then (1 : ℤ) else 0) +
           1000 * (if !C3.beq (vcol G u v x0) .b && !C3.beq (vcol G u v x1) .b && decide (G.Adj x0 x1) then (1 : ℤ) else 0) +
           600 * (if !C3.beq (vcol G u v x0) .r then (1 : ℤ) else 0) - 739) := fun x0 x1 x2 x3 => by
    dsimp only [term_target_comboB, mkR4]; simp only [decide_eq_true_eq]; ring
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hedge : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
    have hnat : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then 1 else 0) = 2 * G.edgeSet.ncard := by
      rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
    exact_mod_cast hnat
  have hcol : (∑ x0 : V, (Fintype.card V : ℤ) * (if !C3.beq (vcol G u v x0) .r then (1 : ℤ) else 0)) =
      (Fintype.card V : ℤ) * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by
    rw [← Finset.mul_sum, sum_vcol_ne_r G hTF u v huv]
  rw [hedge, sum_eVA_edges G u v, sum_eVB_edges G hTF u v huv, hcol]
  have hz : 36950 * (Fintype.card V : ℤ) ^ 2 ≤
      100000 * ((G.edgeSet.ncard : ℤ) +
        ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℤ) +
        ((G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard : ℤ)) +
      30000 * (Fintype.card V : ℤ) * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by
    exact_mod_cast h
  have hnn : 0 ≤ (Fintype.card V : ℤ) ^ 2 * c := mul_nonneg (sq_nonneg _) hc
  nlinarith

/- ## Section 5: Exact certified 79-state flag algebra bounds -/

private def v4 (a0 a1 a2 a3 : ℤ) : Nat → ℤ
  | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

private def v6 (a0 a1 a2 a3 a4 a5 : ℤ) : Nat → ℤ
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5

private def v12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℤ) (i : Nat) : ℤ :=
  if i < 6 then v6 a0 a1 a2 a3 a4 a5 i else v6 a6 a7 a8 a9 a10 a11 (i - 6)

private def v16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ) (i : Nat) : ℤ :=
  if i < 8 then (if i < 4 then v4 a0 a1 a2 a3 i else v4 a4 a5 a6 a7 (i - 4))
  else (if i < 12 then v4 a8 a9 a10 a11 (i - 8) else v4 a12 a13 a14 a15 (i - 12))


/- ### Certificate `e_ub` -/

private def Q0v_e_ub : Nat → Nat → ℤ
  | 0 => v16 4417556868 (-1013137320) 391199970 (-1493301742) (-2774857730) (-1013137320) 391199970 (-3093997788) 719631182 2772783790 (-1493301742) (-2774857730) 719631182 2772783790 418480150 558451600
  | 1 => v16 (-1013137320) 1560257330 (-570102210) 606476590 (-7312830) 1560257330 (-570102210) (-1013137320) 606476590 (-7312830) 606476590 (-7312830) 606476590 (-7312830) (-659520020) (-917449590)
  | 2 => v16 391199970 (-570102210) 1124314559 239942582 (-73270635) (-570102210) 1124314559 391199970 239942582 (-73270635) 239942582 (-73270635) 239942582 (-73270635) (-441915505) (-1453265162)
  | 3 => v16 (-1493301742) 606476590 239942582 980242529 580934984 606476590 239942582 719631182 75759683 (-643458244) 980242529 580934984 75759683 (-643458244) (-677891440) (-1419031386)
  | 4 => v16 (-2774857730) (-7312830) (-73270635) 580934984 2393021871 (-7312830) (-73270635) 2772783790 (-643458244) (-2369703481) 580934984 2393021871 (-643458244) (-2369703481) 45641165 132453430
  | 5 => v16 (-1013137320) 1560257330 (-570102210) 606476590 (-7312830) 1560257330 (-570102210) (-1013137320) 606476590 (-7312830) 606476590 (-7312830) 606476590 (-7312830) (-659520020) (-917449590)
  | 6 => v16 391199970 (-570102210) 1124314559 239942582 (-73270635) (-570102210) 1124314559 391199970 239942582 (-73270635) 239942582 (-73270635) 239942582 (-73270635) (-441915505) (-1453265162)
  | 7 => v16 (-3093997788) (-1013137320) 391199970 719631182 2772783790 (-1013137320) 391199970 4417556868 (-1493301742) (-2774857730) 719631182 2772783790 (-1493301742) (-2774857730) 418480150 558451600
  | 8 => v16 719631182 606476590 239942582 75759683 (-643458244) 606476590 239942582 (-1493301742) 980242529 580934984 75759683 (-643458244) 980242529 580934984 (-677891440) (-1419031386)
  | 9 => v16 2772783790 (-7312830) (-73270635) (-643458244) (-2369703481) (-7312830) (-73270635) (-2774857730) 580934984 2393021871 (-643458244) (-2369703481) 580934984 2393021871 45641165 132453430
  | 10 => v16 (-1493301742) 606476590 239942582 980242529 580934984 606476590 239942582 719631182 75759683 (-643458244) 980242529 580934984 75759683 (-643458244) (-677891440) (-1419031386)
  | 11 => v16 (-2774857730) (-7312830) (-73270635) 580934984 2393021871 (-7312830) (-73270635) 2772783790 (-643458244) (-2369703481) 580934984 2393021871 (-643458244) (-2369703481) 45641165 132453430
  | 12 => v16 719631182 606476590 239942582 75759683 (-643458244) 606476590 239942582 (-1493301742) 980242529 580934984 75759683 (-643458244) 980242529 580934984 (-677891440) (-1419031386)
  | 13 => v16 2772783790 (-7312830) (-73270635) (-643458244) (-2369703481) (-7312830) (-73270635) (-2774857730) 580934984 2393021871 (-643458244) (-2369703481) 580934984 2393021871 45641165 132453430
  | 14 => v16 418480150 (-659520020) (-441915505) (-677891440) 45641165 (-659520020) (-441915505) 418480150 (-677891440) 45641165 (-677891440) 45641165 (-677891440) 45641165 888799345 1928064030
  | _ => v16 558451600 (-917449590) (-1453265162) (-1419031386) 132453430 (-917449590) (-1453265162) 558451600 (-1419031386) 132453430 (-1419031386) 132453430 (-1419031386) 132453430 1928064030 4478305761
private def Q0v_e_ub_ws : List (ℤ × (Nat → ℤ)) := [(3929230, (v16 8 (-13) (-5) (-11) 1 (-13) (-5) 8 (-11) 1 (-11) 1 (-11) 1 14 30)), (748427, (v16 30 0 0 (-9) (-22) 0 0 (-30) 9 22 (-9) (-22) 9 22 0 0)), (2681172, (v16 30 0 0 (-12) (-17) 0 0 (-30) 12 17 (-12) (-17) 12 17 0 0)), (1382517, (v16 22 0 0 2 (-30) 0 0 (-22) (-2) 30 2 (-30) (-2) 30 0 0)), (598249, (v16 20 (-30) 16 (-2) 0 (-30) 16 20 (-2) 0 (-2) 0 (-2) 0 0 (-13))), (908185, (v16 10 (-16) 29 4 (-1) (-16) 29 10 4 (-1) 4 (-1) 4 (-1) (-9) (-30))), (139220, (v16 24 (-30) 28 (-16) (-7) (-30) 28 24 (-16) (-7) (-16) (-7) (-16) (-7) 18 13))]
private lemma Q0v_e_ub_pos : ∀ cw ∈ Q0v_e_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q0v_e_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q0v_e_ub_eq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q0v_e_ub i j == psdSum Q0v_e_ub_ws i j)) = true := by decide +kernel
private def Q2v_e_ub_aa0 : Nat → Nat → ℤ
  | 0 => v12 5681373236 0 0 0 (-3321227284) 4525706728 4525706728 (-269782476) (-1479500384) (-6604841760) (-6604841760) (-959521668)
  | 1 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-3321227284) 0 0 0 1945031969 (-2625642203) (-2625642203) 167318181 863434783 3845703990 3845703990 556931148
  | 5 => v12 4525706728 0 0 0 (-2625642203) 3778614973 3778614973 (-147849903) (-1181118625) (-5392094250) (-5392094250) (-785201824)
  | 6 => v12 4525706728 0 0 0 (-2625642203) 3778614973 3778614973 (-147849903) (-1181118625) (-5392094250) (-5392094250) (-785201824)
  | 7 => v12 (-269782476) 0 0 0 167318181 (-147849903) (-147849903) 41671347 67445619 262640070 262640070 35018676
  | 8 => v12 (-1479500384) 0 0 0 863434783 (-1181118625) (-1181118625) 67445619 386439077 1722198930 1722198930 251711832
  | 9 => v12 (-6604841760) 0 0 0 3845703990 (-5392094250) (-5392094250) 262640070 1722198930 7777041300 7777041300 1131590160
  | 10 => v12 (-6604841760) 0 0 0 3845703990 (-5392094250) (-5392094250) 262640070 1722198930 7777041300 7777041300 1131590160
  | _ => v12 (-959521668) 0 0 0 556931148 (-785201824) (-785201824) 35018676 251711832 1131590160 1131590160 166653908
private def Q2v_e_ub_aa0_ws : List (ℤ × (Nat → ℤ)) := [(3155044, (v12 25 0 0 0 (-14) 21 21 0 (-7) (-30) (-30) (-5))), (1540734, (v12 20 0 0 0 (-11) 25 25 2 (-5) (-30) (-30) (-4))), (3945379, (v12 28 0 0 0 (-17) 19 19 (-3) (-7) (-30) (-30) (-4)))]
private lemma Q2v_e_ub_aa0_pos : ∀ cw ∈ Q2v_e_ub_aa0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_ub_aa0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_ub_aa0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_ub_aa0 i j == psdSum Q2v_e_ub_aa0_ws i j)) = true := by decide +kernel
private def Q2v_e_ub_ab0 : Nat → Nat → ℤ
  | 0 => v12 38749669 (-21478086) 0 0 38749669 0 (-21478086) 0 62637351 (-286027350) (-286027350) 172832121
  | 1 => v12 (-21478086) 38039645 0 0 (-21478086) 0 38039645 0 (-80180198) 260657670 260657670 (-189558411)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 38749669 (-21478086) 0 0 38749669 0 (-21478086) 0 62637351 (-286027350) (-286027350) 172832121
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-21478086) 38039645 0 0 (-21478086) 0 38039645 0 (-80180198) 260657670 260657670 (-189558411)
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 62637351 (-80180198) 0 0 62637351 0 (-80180198) 0 180332173 (-639983610) (-639983610) 442454999
  | 9 => v12 (-286027350) 260657670 0 0 (-286027350) 0 260657670 0 (-639983610) 2510386200 2510386200 (-1642409160)
  | 10 => v12 (-286027350) 260657670 0 0 (-286027350) 0 260657670 0 (-639983610) 2510386200 2510386200 (-1642409160)
  | _ => v12 172832121 (-189558411) 0 0 172832121 0 (-189558411) 0 442454999 (-1642409160) (-1642409160) 1108372286
private def Q2v_e_ub_ab0_ws : List (ℤ × (Nat → ℤ)) := [(1302392, (v12 5 (-1) 0 0 5 0 (-1) 0 5 (-30) (-30) 16)), (48433, (v12 3 (-4) 0 0 3 0 (-4) 0 9 (-30) (-30) 17)), (1438493, (v12 2 (-5) 0 0 2 0 (-5) 0 10 (-30) (-30) 23))]
private lemma Q2v_e_ub_ab0_pos : ∀ cw ∈ Q2v_e_ub_ab0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_ub_ab0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_ub_ab0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_ub_ab0 i j == psdSum Q2v_e_ub_ab0_ws i j)) = true := by decide +kernel
private def Q2v_e_ub_ab1 : Nat → Nat → ℤ
  | 0 => v12 3334532508 (-828965598) 0 0 1638489060 0 (-828708258) 0 1450464624 (-3271849560) (-2944427400) 0
  | 1 => v12 (-828965598) 770666663 0 0 (-828708258) 0 (-218108711) 0 (-483488208) 909459524 1162632796 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 1638489060 (-828708258) 0 0 3334532508 0 (-828965598) 0 1450464624 (-2944427400) (-3271849560) 0
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-828708258) (-218108711) 0 0 (-828965598) 0 770666663 0 (-483488208) 1162632796 909459524 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 1450464624 (-483488208) 0 0 1450464624 0 (-483488208) 0 846104364 (-1813080780) (-1813080780) 0
  | 9 => v12 (-3271849560) 909459524 0 0 (-2944427400) 0 1162632796 0 (-1813080780) 3949202508 3821143692 0
  | 10 => v12 (-2944427400) 1162632796 0 0 (-3271849560) 0 909459524 0 (-1813080780) 3821143692 3949202508 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_e_ub_ab1_ws : List (ℤ × (Nat → ℤ)) := [(502396, (v12 12 30 0 0 (-12) 0 (-30) 0 0 (-10) 10 0)), (4316859, (v12 24 (-8) 0 0 24 0 (-8) 0 14 (-30) (-30) 0)), (861863, (v12 30 (-7) 0 0 (-30) 0 7 0 0 (-4) 4 0))]
private lemma Q2v_e_ub_ab1_pos : ∀ cw ∈ Q2v_e_ub_ab1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_ub_ab1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_ub_ab1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_ub_ab1 i j == psdSum Q2v_e_ub_ab1_ws i j)) = true := by decide +kernel
private def Q2v_e_ub_ar0 : Nat → Nat → ℤ
  | 0 => v12 2469950160 1118668491 0 0 2654760380 1791992724 2529254411 1106273766 (-1265796176) (-4223900211) (-3999191732) (-2577298341)
  | 1 => v12 1118668491 4827638066 0 0 6712208158 (-1430369463) 3102349854 11013217608 (-4873398215) (-1510810116) (-2701878476) 642005065
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 2654760380 6712208158 0 0 9917887373 (-966897458) 5229855223 14631914796 (-6855515205) (-4046072814) (-5441515049) (-474310833)
  | 5 => v12 1791992724 (-1430369463) 0 0 (-966897458) 2503333809 808798552 (-4694634138) 1326000509 (-3263953119) (-2437842790) (-2787329175)
  | 6 => v12 2529254411 3102349854 0 0 5229855223 808798552 3494196872 5882443980 (-3242310309) (-4168004850) (-4506177497) (-1826441240)
  | 7 => v12 1106273766 11013217608 0 0 14631914796 (-4694634138) 5882443980 26173351224 (-11055482538) (-890804700) (-3953308968) 3237809502
  | 8 => v12 (-1265796176) (-4873398215) 0 0 (-6855515205) 1326000509 (-3242310309) (-11055482538) 4935534798 1760162913 2934665201 (-474898202)
  | 9 => v12 (-4223900211) (-1510810116) 0 0 (-4046072814) (-3263953119) (-4168004850) (-890804700) 1760162913 7296733230 6768254892 4579652145
  | 10 => v12 (-3999191732) (-2701878476) 0 0 (-5441515049) (-2437842790) (-4506177497) (-3953308968) 2934665201 6768254892 6664203253 3796736599
  | _ => v12 (-2577298341) 642005065 0 0 (-474310833) (-2787329175) (-1826441240) 3237809502 (-474898202) 4579652145 3796736599 3469500641
private def Q2v_e_ub_ar0_ws : List (ℤ × (Nat → ℤ)) := [(2454407, (v12 17 (-2) 0 0 8 16 13 (-12) 0 (-30) (-26) (-21))), (19954033, (v12 2 13 0 0 18 (-5) 8 30 (-13) (-3) (-6) 3)), (1706553, (v12 11 (-7) 0 0 (-6) 18 6 (-30) 8 (-21) (-16) (-14))), (76416, (v12 4 (-12) 0 0 (-11) 13 0 (-30) 10 (-10) (-4) (-10))), (4546589, (v12 18 10 0 0 21 12 19 12 (-11) (-30) (-29) (-19))), (6224340, (v12 0 12 0 0 14 (-5) 4 30 (-12) 3 (-2) 6))]
private lemma Q2v_e_ub_ar0_pos : ∀ cw ∈ Q2v_e_ub_ar0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_ub_ar0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_ub_ar0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_ub_ar0 i j == psdSum Q2v_e_ub_ar0_ws i j)) = true := by decide +kernel
private def Q2v_e_ub_ar1 : Nat → Nat → ℤ
  | 0 => v12 237225945 (-481636635) 0 0 (-936929205) (-953887785) (-387458250) 0 213082620 (-464678055) 1038486510 0
  | 1 => v12 (-481636635) 7028063779 0 0 8091561071 7571535297 3143600388 0 (-2573362916) 3457112223 (-10278817500) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-936929205) 8091561071 0 0 10397559524 9909268548 4259162357 0 (-3191121764) 4302921202 (-12674658030) 0
  | 5 => v12 (-953887785) 7571535297 0 0 9909268548 9473391606 4081241019 0 (-3015382788) 4102388424 (-12007157580) 0
  | 6 => v12 (-387458250) 3143600388 0 0 4259162357 4081241019 1827247321 0 (-1320714752) 1647940091 (-5065842330) 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 213082620 (-2573362916) 0 0 (-3191121764) (-3015382788) (-1320714752) 0 1018529744 (-1261473772) 3917539320 0
  | 9 => v12 (-464678055) 3457112223 0 0 4302921202 4102388424 1647940091 0 (-1261473772) 1984063366 (-5367712500) 0
  | 10 => v12 1038486510 (-10278817500) 0 0 (-12674658030) (-12007157580) (-5065842330) 0 3917539320 (-5367712500) 15705984870 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_e_ub_ar1_ws : List (ℤ × (Nat → ℤ)) := [(12396901, (v12 0 22 0 0 23 21 9 0 (-8) 9 (-30) 0)), (2764785, (v12 7 (-17) 0 0 (-23) (-23) (-6) 0 4 (-17) 30 0)), (2826430, (v12 6 (-9) 0 0 (-29) (-30) (-16) 0 8 (-8) 27 0))]
private lemma Q2v_e_ub_ar1_pos : ∀ cw ∈ Q2v_e_ub_ar1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_ub_ar1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_ub_ar1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_ub_ar1 i j == psdSum Q2v_e_ub_ar1_ws i j)) = true := by decide +kernel
private def Q2v_e_ub_rr0 : Nat → Nat → ℤ
  | 0 => v12 1359638843 (-290452905) (-290452905) (-339202662) 993883333 290452905 290452905 (-984653562) 0 (-2132879472) (-2132879472) (-2206427040)
  | 1 => v12 (-290452905) 461307555 461307555 (-512563950) 290452905 (-461307555) (-461307555) 512563950 0 0 0 0
  | 2 => v12 (-290452905) 461307555 461307555 (-512563950) 290452905 (-461307555) (-461307555) 512563950 0 0 0 0
  | 3 => v12 (-339202662) (-512563950) (-512563950) 941850063 (-984653562) 512563950 512563950 (-197180937) 0 1199744703 1199744703 1241115210
  | 4 => v12 993883333 290452905 290452905 (-984653562) 1359638843 (-290452905) (-290452905) (-339202662) 0 (-2132879472) (-2132879472) (-2206427040)
  | 5 => v12 290452905 (-461307555) (-461307555) 512563950 (-290452905) 461307555 461307555 (-512563950) 0 0 0 0
  | 6 => v12 290452905 (-461307555) (-461307555) 512563950 (-290452905) 461307555 461307555 (-512563950) 0 0 0 0
  | 7 => v12 (-984653562) 512563950 512563950 (-197180937) (-339202662) (-512563950) (-512563950) 941850063 0 1199744703 1199744703 1241115210
  | 8 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 9 => v12 (-2132879472) 0 0 1199744703 (-2132879472) 0 0 1199744703 0 3865844043 3865844043 3999149010
  | 10 => v12 (-2132879472) 0 0 1199744703 (-2132879472) 0 0 1199744703 0 3865844043 3865844043 3999149010
  | _ => v12 (-2206427040) 0 0 1241115210 (-2206427040) 0 0 1241115210 0 3999149010 3999149010 4137050700
private def Q2v_e_ub_rr0_ws : List (ℤ × (Nat → ℤ)) := [(4596723, (v12 16 0 0 (-9) 16 0 0 (-9) 0 (-29) (-29) (-30))), (632795, (v12 17 (-27) (-27) 30 (-17) 27 27 (-30) 0 0 0 0))]
private lemma Q2v_e_ub_rr0_pos : ∀ cw ∈ Q2v_e_ub_rr0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_ub_rr0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q2v_e_ub_rr0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_ub_rr0 i j == psdSum Q2v_e_ub_rr0_ws i j)) = true := by decide +kernel
private def Q2v_e_ub_rr1 : Nat → Nat → ℤ
  | 0 => v12 7086702807 2406902970 2406902970 0 (-6125286393) 202379610 202379610 0 (-987411066) (-642029859) (-642029859) 0
  | 1 => v12 2406902970 5682529806 3625271434 0 202379610 5270816766 3213558394 0 (-3251674300) (-486633990) (-3317214030) 0
  | 2 => v12 2406902970 3625271434 5682529806 0 202379610 3213558394 5270816766 0 (-3251674300) (-3317214030) (-486633990) 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-6125286393) 202379610 202379610 0 7086702807 2406902970 2406902970 0 (-987411066) (-642029859) (-642029859) 0
  | 5 => v12 202379610 5270816766 3213558394 0 2406902970 5682529806 3625271434 0 (-3251674300) (-486633990) (-3317214030) 0
  | 6 => v12 202379610 3213558394 5270816766 0 2406902970 3625271434 5682529806 0 (-3251674300) (-3317214030) (-486633990) 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-987411066) (-3251674300) (-3251674300) 0 (-987411066) (-3251674300) (-3251674300) 0 2388651036 1419283570 1419283570 0
  | 9 => v12 (-642029859) (-486633990) (-3317214030) 0 (-642029859) (-486633990) (-3317214030) 0 1419283570 2836688311 (-1065657689) 0
  | 10 => v12 (-642029859) (-3317214030) (-486633990) 0 (-642029859) (-3317214030) (-486633990) 0 1419283570 (-1065657689) 2836688311 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_e_ub_rr1_ws : List (ℤ × (Nat → ℤ)) := [(90218, (v12 30 (-10) (-10) 0 30 (-10) (-10) 0 (-4) (-24) (-24) 0)), (824482, (v12 0 23 (-23) 0 0 23 (-23) 0 0 30 (-30) 0)), (5515517, (v12 30 6 6 0 (-30) (-6) (-6) 0 0 0 0 0)), (4932247, (v12 9 30 30 0 9 30 30 0 (-22) (-13) (-13) 0)), (1824477, (v12 30 2 2 0 (-30) (-2) (-2) 0 0 0 0 0)), (1343488, (v12 0 21 (-21) 0 0 21 (-21) 0 0 30 (-30) 0))]
private lemma Q2v_e_ub_rr1_pos : ∀ cw ∈ Q2v_e_ub_rr1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_ub_rr1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_ub_rr1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_ub_rr1 i j == psdSum Q2v_e_ub_rr1_ws i j)) = true := by decide +kernel
private def Q1w_he_a_e_ub : Nat → Nat → ℤ
  | 0 => v6 27058227158 0 7722294294 27139666420 (-31444863380) (-12376124340)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 7722294294 0 5519904956 10900811082 (-11029110480) (-5127559918)
  | 3 => v6 27139666420 0 10900811082 30415824206 (-33581851420) (-13926683154)
  | 4 => v6 (-31444863380) 0 (-11029110480) (-33581851420) 37855492700 15369030180
  | _ => v6 (-12376124340) 0 (-5127559918) (-13926683154) 15369030180 6428469806
private def Q1w_he_a_e_ub_ws : List (ℤ × (Nat → ℤ)) := [(1813772, (v6 26 0 (-30) (-14) (-5) 6)), (31334006, (v6 24 0 11 27 (-30) (-13))), (10677270, (v6 27 0 3 26 (-30) (-10)))]
private lemma Q1w_he_a_e_ub_pos : ∀ cw ∈ Q1w_he_a_e_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_he_a_e_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_he_a_e_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_he_a_e_ub i j == psdSum Q1w_he_a_e_ub_ws i j)) = true := by decide +kernel
private def Q1w_he_r_e_ub : Nat → Nat → ℤ
  | 0 => v6 14032286784 16371001248 14032286784 16371001248 (-17540358480) (-13447608168)
  | 1 => v6 16371001248 19099501456 16371001248 19099501456 (-20463751560) (-15688876196)
  | 2 => v6 14032286784 16371001248 14032286784 16371001248 (-17540358480) (-13447608168)
  | 3 => v6 16371001248 19099501456 16371001248 19099501456 (-20463751560) (-15688876196)
  | 4 => v6 (-17540358480) (-20463751560) (-17540358480) (-20463751560) 21925448100 16809510210
  | _ => v6 (-13447608168) (-15688876196) (-13447608168) (-15688876196) 16809510210 12887291161
private def Q1w_he_r_e_ub_ws : List (ℤ × (Nat → ℤ)) := [(24361609, (v6 24 28 24 28 (-30) (-23)))]
private lemma Q1w_he_r_e_ub_pos : ∀ cw ∈ Q1w_he_r_e_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_he_r_e_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_he_r_e_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_he_r_e_ub i j == psdSum Q1w_he_r_e_ub_ws i j)) = true := by decide +kernel
private def Q1w_abub_a_e_ub : Nat → Nat → ℤ
  | 0 => v6 162930600 0 108620400 124913460 (-141206520) (-130344480)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 108620400 0 72413600 83275640 (-94137680) (-86896320)
  | 3 => v6 124913460 0 83275640 95766986 (-108258332) (-99930768)
  | 4 => v6 (-141206520) 0 (-94137680) (-108258332) 122378984 112965216
  | _ => v6 (-130344480) 0 (-86896320) (-99930768) 112965216 104275584
private def Q1w_abub_a_e_ub_ws : List (ℤ × (Nat → ℤ)) := [(181034, (v6 30 0 20 23 (-26) (-24)))]
private lemma Q1w_abub_a_e_ub_pos : ∀ cw ∈ Q1w_abub_a_e_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_abub_a_e_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_abub_a_e_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_abub_a_e_ub i j == psdSum Q1w_abub_a_e_ub_ws i j)) = true := by decide +kernel
private def Q1w_abub_r_e_ub : Nat → Nat → ℤ
  | 0 => v6 58734581 67170522 58734581 67170522 (-61524454) (-51664811)
  | 1 => v6 67170522 80272146 67170522 80272146 (-72081180) (-56126370)
  | 2 => v6 58734581 67170522 58734581 67170522 (-61524454) (-51664811)
  | 3 => v6 67170522 80272146 67170522 80272146 (-72081180) (-56126370)
  | 4 => v6 (-61524454) (-72081180) (-61524454) (-72081180) 65305768 52643062
  | _ => v6 (-51664811) (-56126370) (-51664811) (-56126370) 52643062 47983073
private def Q1w_abub_r_e_ub_ws : List (ℤ × (Nat → ℤ)) := [(14452, (v6 26 30 26 30 (-27) (-23))), (23214, (v6 24 17 24 17 (-20) (-30))), (67285, (v6 23 30 23 30 (-26) (-17)))]
private lemma Q1w_abub_r_e_ub_pos : ∀ cw ∈ Q1w_abub_r_e_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_abub_r_e_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_abub_r_e_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_abub_r_e_ub i j == psdSum Q1w_abub_r_e_ub_ws i j)) = true := by decide +kernel
private def Q1w_cbv0_r_e_ub : Nat → Nat → ℤ
  | 0 => v6 268339395 1538193762 608863878 822505467 (-895795080) 893348364
  | 1 => v6 1538193762 9911312352 4736324196 6462325110 (-6218507358) 5739522546
  | 2 => v6 608863878 4736324196 3102953676 4098221478 (-3391171952) 2514419704
  | 3 => v6 822505467 6462325110 4098221478 5505981239 (-4576200230) 3552641226
  | 4 => v6 (-895795080) (-6218507358) (-3391171952) (-4576200230) 4115033909 (-3505658603)
  | _ => v6 893348364 5739522546 2514419704 3552641226 (-3505658603) 3480549437
private def Q1w_cbv0_r_e_ub_ws : List (ℤ × (Nat → ℤ)) := [(380752, (v6 9 24 (-28) (-30) 4 27)), (2723466, (v6 4 30 16 23 (-20) 18)), (2972198, (v6 3 30 22 30 (-23) 17)), (572697, (v6 3 30 6 17 (-16) 28)), (4500527, (v6 6 30 12 14 (-17) 15))]
private lemma Q1w_cbv0_r_e_ub_pos : ∀ cw ∈ Q1w_cbv0_r_e_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_cbv0_r_e_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_cbv0_r_e_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_cbv0_r_e_ub i j == psdSum Q1w_cbv0_r_e_ub_ws i j)) = true := by decide +kernel
private def Q1w_d0_r_e_ub : Nat → Nat → ℤ
  | 0 => v6 110642 474180 110642 474180 (-252896) 47418
  | 1 => v6 474180 2032200 474180 2032200 (-1083840) 203220
  | 2 => v6 110642 474180 110642 474180 (-252896) 47418
  | 3 => v6 474180 2032200 474180 2032200 (-1083840) 203220
  | 4 => v6 (-252896) (-1083840) (-252896) (-1083840) 578048 (-108384)
  | _ => v6 47418 203220 47418 203220 (-108384) 20322
private def Q1w_d0_r_e_ub_ws : List (ℤ × (Nat → ℤ)) := [(2258, (v6 7 30 7 30 (-16) 3))]
private lemma Q1w_d0_r_e_ub_pos : ∀ cw ∈ Q1w_d0_r_e_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_d0_r_e_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_d0_r_e_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_d0_r_e_ub i j == psdSum Q1w_d0_r_e_ub_ws i j)) = true := by decide +kernel
private def Q1w_du_a_e_ub : Nat → Nat → ℤ
  | 0 => v6 3725100 0 (-3104250) (-3352590) (-124170) (-620850)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-3104250) 0 2586875 2793825 103475 517375
  | 3 => v6 (-3352590) 0 2793825 3017331 111753 558765
  | 4 => v6 (-124170) 0 103475 111753 4139 20695
  | _ => v6 (-620850) 0 517375 558765 20695 103475
private def Q1w_du_a_e_ub_ws : List (ℤ × (Nat → ℤ)) := [(4139, (v6 30 0 (-25) (-27) (-1) (-5)))]
private lemma Q1w_du_a_e_ub_pos : ∀ cw ∈ Q1w_du_a_e_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_du_a_e_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_du_a_e_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_du_a_e_ub i j == psdSum Q1w_du_a_e_ub_ws i j)) = true := by decide +kernel
private def Q1w_bsubd_a_e_ub : Nat → Nat → ℤ
  | 0 => v6 22193809937 0 27801896937 27790766261 (-26164435760) (-17607009948)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 27801896937 0 56835786338 41904761797 (-45695211563) (-22032242327)
  | 3 => v6 27790766261 0 41904761797 47219207179 (-36835742186) (-24352642543)
  | 4 => v6 (-26164435760) 0 (-45695211563) (-36835742186) 38432660889 20705715202
  | _ => v6 (-17607009948) 0 (-22032242327) (-24352642543) 20705715202 14618700423
private def Q1w_bsubd_a_e_ub_ws : List (ℤ × (Nat → ℤ)) := [(1474802, (v6 13 0 (-30) 28 12 (-15))), (30550649, (v6 19 0 30 26 (-26) (-15))), (1989810, (v6 26 0 (-25) 30 4 (-30))), (23915665, (v6 10 0 30 20 (-22) (-9))), (8766019, (v6 3 0 (-6) (-30) 2 4)), (2480729, (v6 30 0 5 28 (-17) (-20))), (5787819, (v6 29 0 29 27 (-30) (-21)))]
private lemma Q1w_bsubd_a_e_ub_pos : ∀ cw ∈ Q1w_bsubd_a_e_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_bsubd_a_e_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_bsubd_a_e_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_bsubd_a_e_ub i j == psdSum Q1w_bsubd_a_e_ub_ws i j)) = true := by decide +kernel
private def cert_e_ub (g : R4) : ℤ :=
  term_target_e_ub 100000 g +
  term_he_c 508275971 .a .b .r true false false g +
  term_dAb_c 29686678585 .a .b false true true g +
  term_dAb_c 21703603267 .a .r false true true g +
  term_dAb_c 1161243041 .b .r true false false g +
  term_dAb_c 3068931 .r .r true false true g +
  term_cb3_012_c 125608079 .a .a .b g +
  term_cb3_012_c 10975318333 .a .b .r g +
  term_cb3_v01_c 6847738 .a .r .a false false g +
  term_cb3_v01_c 145766215 .a .r .a false true g +
  term_cb3_v01_c 1461905511 .a .r .b false false g +
  term_cb3_v01_c 360353825 .a .r .b false true g +
  term_cb3_v01_c 3189982137 .a .r .r true false g +
  term_cb3_v01_c 29217474629 .a .r .r true true g +
  term_cb3_v01_c 9701409623 .r .r .a true false g +
  term_cb3_v01_c 13115306426 .r .r .b true false g +
  term_cb3_v01_c 21780730003 .r .r .r true false g +
  term_cb3_v01_c 19978814643 .r .r .r true true g +
  term_f4_Vv0_Q0_c 1372751802 .r .r true g +
  term_f4_R01_Q0_c 575619658 .a .b g +
  term_f4_Rv01_Q0_c 197074412 .a .a g +
  term_f4_Rv01_Q0_c 262617335 .a .r g +
  term_fcut_xR1_A_c 71860750 .b g +
  term_fcut_xR1_A_c 244539211 .r g +
  term_Q0v Q0v_e_ub g +
  term_Q2v_all Q2v_e_ub_aa0 Q2v_e_ub_ab0 Q2v_e_ub_ab1 Q2v_e_ub_ar0 Q2v_e_ub_ar1 Q2v_e_ub_rr0 Q2v_e_ub_rr1 g +
  term_Q1w_he .a Q1w_he_a_e_ub g +
  term_Q1w_he .r Q1w_he_r_e_ub g +
  term_Q1w_abub 261 500 .a Q1w_abub_a_e_ub g +
  term_Q1w_abub 261 500 .r Q1w_abub_r_e_ub g +
  term_Q1w_cbv0 .r Q1w_cbv0_r_e_ub g +
  term_Q1w_d0_frac 179 500 .r Q1w_d0_r_e_ub g +
  term_Q1w_du_frac 179 500 .a Q1w_du_a_e_ub g +
  term_Q1w_bsubd Q1w_bsubd_a_e_ub g

private theorem cert_e_ub_neg : allCanons.all (fun g => isNegInt (symEval cert_e_ub g)) = true := by decide +kernel

private lemma sum_cert_e_ub_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα5 : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hα_frac : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ))
    (he_lo : Fintype.card V ^ 2 < 9 * G.edgeSet.ncard)
    (he_hi : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hab_ub : 500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 261 * Fintype.card V)
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (heR_hi : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 22 * Fintype.card V ^ 2)
    (htgt : 11335 * Fintype.card V ^ 2 ≤ 100000 * G.edgeSet.ncard) :
    0 ≤ ∑ f : Fin 4 → V, cert_e_ub (ofVerts G u v f) := by
  dsimp only [cert_e_ub]
  exact (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum_target_e_ub_nonneg G u v 100000 (by norm_num) htgt)
    (sum_term_he_c_nonneg G hTF u v huv hcov 508275971 (by norm_num) .a .b .r true false false))
    (sum_term_dAb_c_nonneg G hTF u v huv hmax 29686678585 (by norm_num) .a .b false true true))
    (sum_term_dAb_c_nonneg G hTF u v huv hmax 21703603267 (by norm_num) .a .r false true true))
    (sum_term_dAb_c_nonneg G hTF u v huv hmax 1161243041 (by norm_num) .b .r true false false))
    (sum_term_dAb_c_nonneg G hTF u v huv hmax 3068931 (by norm_num) .r .r true false true))
    (sum_term_cb3_012_c_nonneg G hB3 u v 125608079 (by norm_num) .a .a .b))
    (sum_term_cb3_012_c_nonneg G hB3 u v 10975318333 (by norm_num) .a .b .r))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 6847738 (by norm_num) .a .r .a (by intro h; cases h) (by intro h; cases h) false false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 145766215 (by norm_num) .a .r .a (by intro h; cases h) (by intro h; cases h) false true))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 1461905511 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 360353825 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false true))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 3189982137 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 29217474629 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) true true))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 9701409623 (by norm_num) .r .r .a (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 13115306426 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 21780730003 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 19978814643 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true true))
    (sum_term_f4_Vv0_Q0_c_nonneg G hTF hB hQ0 u v huv 1372751802 (by norm_num) .r (by intro h; cases h) .r true))
    (sum_term_f4_R01_Q0_c_nonneg G hB hQ0 u v 575619658 (by norm_num) .a .b))
    (sum_term_f4_Rv01_Q0_c_nonneg G hTF hB3 hQ0 u v huv 197074412 (by norm_num) .a .a (by intro h; cases h) (by intro h; cases h)))
    (sum_term_f4_Rv01_Q0_c_nonneg G hTF hB3 hQ0 u v huv 262617335 (by norm_num) .a .r (by intro h; cases h) (by intro h; cases h)))
    (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα5 u v huv hcov 71860750 (by norm_num) .b))
    (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα5 u v huv hcov 244539211 (by norm_num) .r))
    (sum_term_Q0v_nonneg G u v Q0v_e_ub Q0v_e_ub_ws Q0v_e_ub_pos Q0v_e_ub_eq))
    (sum_term_Q2v_all_nonneg G u v Q2v_e_ub_aa0 Q2v_e_ub_ab0 Q2v_e_ub_ab1 Q2v_e_ub_ar0 Q2v_e_ub_ar1 Q2v_e_ub_rr0 Q2v_e_ub_rr1 (Q2v_psd_nonneg G u v Q2v_e_ub_aa0 Q2v_e_ub_aa0_ws Q2v_e_ub_aa0_pos Q2v_e_ub_aa0_eq) (Q2v_psd_nonneg G u v Q2v_e_ub_ab0 Q2v_e_ub_ab0_ws Q2v_e_ub_ab0_pos Q2v_e_ub_ab0_eq) (Q2v_psd_nonneg G u v Q2v_e_ub_ab1 Q2v_e_ub_ab1_ws Q2v_e_ub_ab1_pos Q2v_e_ub_ab1_eq) (Q2v_psd_nonneg G u v Q2v_e_ub_ar0 Q2v_e_ub_ar0_ws Q2v_e_ub_ar0_pos Q2v_e_ub_ar0_eq) (Q2v_psd_nonneg G u v Q2v_e_ub_ar1 Q2v_e_ub_ar1_ws Q2v_e_ub_ar1_pos Q2v_e_ub_ar1_eq) (Q2v_psd_nonneg G u v Q2v_e_ub_rr0 Q2v_e_ub_rr0_ws Q2v_e_ub_rr0_pos Q2v_e_ub_rr0_eq) (Q2v_psd_nonneg G u v Q2v_e_ub_rr1 Q2v_e_ub_rr1_ws Q2v_e_ub_rr1_pos Q2v_e_ub_rr1_eq)))
    (sum_term_Q1w_he_nonneg G hTF u v huv hcov .a Q1w_he_a_e_ub Q1w_he_a_e_ub_ws Q1w_he_a_e_ub_pos Q1w_he_a_e_ub_eq))
    (sum_term_Q1w_he_nonneg G hTF u v huv hcov .r Q1w_he_r_e_ub Q1w_he_r_e_ub_ws Q1w_he_r_e_ub_pos Q1w_he_r_e_ub_eq))
    (sum_term_Q1w_abub_nonneg G hTF u v huv 261 500 (by omega) .a Q1w_abub_a_e_ub Q1w_abub_a_e_ub_ws Q1w_abub_a_e_ub_pos Q1w_abub_a_e_ub_eq))
    (sum_term_Q1w_abub_nonneg G hTF u v huv 261 500 (by omega) .r Q1w_abub_r_e_ub Q1w_abub_r_e_ub_ws Q1w_abub_r_e_ub_pos Q1w_abub_r_e_ub_eq))
    (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .r (by intro h; cases h) Q1w_cbv0_r_e_ub Q1w_cbv0_r_e_ub_ws Q1w_cbv0_r_e_ub_pos Q1w_cbv0_r_e_ub_eq))
    (sum_term_Q1w_d0_frac_nonneg G hTF u v 179 500 (fun x => by have := hα_frac (G.neighborSet x) (neighborSet_isIndep G hTF x); omega) .r Q1w_d0_r_e_ub Q1w_d0_r_e_ub_ws Q1w_d0_r_e_ub_pos Q1w_d0_r_e_ub_eq))
    (sum_term_Q1w_du_frac_nonneg G hTF u v 179 500 (by have := hα_frac (G.neighborSet u) (neighborSet_isIndep G hTF u); omega) .a Q1w_du_a_e_ub Q1w_du_a_e_ub_ws Q1w_du_a_e_ub_pos Q1w_du_a_e_ub_eq))
    (sum_term_Q1w_bsubd_nonneg G hTF u v huv hmax Q1w_bsubd_a_e_ub Q1w_bsubd_a_e_ub_ws Q1w_bsubd_a_e_ub_pos Q1w_bsubd_a_e_ub_eq))

private theorem bound_e_ub {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα5 : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hα_frac : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ))
    (he_lo : Fintype.card V ^ 2 < 9 * G.edgeSet.ncard)
    (he_hi : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hab_ub : 500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 261 * Fintype.card V)
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (heR_hi : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 22 * Fintype.card V ^ 2) :
    100000 * G.edgeSet.ncard < 11335 * Fintype.card V ^ 2 := by
  by_contra htgt; push Not at htgt
  have hmax' : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet v).ncard + (G.neighborSet u).ncard :=
    fun x y hxy => by have := hmax x y hxy; omega
  have heR_hi' : 1000 * (G.induce (Set.univ \ (G.neighborSet v ∪ G.neighborSet u))).edgeSet.ncard < 22 * Fintype.card V ^ 2 := by
    rwa [Set.union_comm]
  exact flagR4_refute G hTF hn u v huv cert_e_ub
    (sum_cert_e_ub_nonneg G hTF hH hα5 hα_frac hB hB3 hQ0 he_lo he_hi u v huv hcov hab_ub hmax heR_hi htgt)
    (sum_cert_e_ub_nonneg G hTF hH hα5 hα_frac hB hB3 hQ0 he_lo he_hi v u huv.symm (by omega) (by omega) hmax' heR_hi' htgt)
    cert_e_ub_neg

/- ### Certificate `ab_ub` -/

private def Q0v_ab_ub : Nat → Nat → ℤ
  | 0 => v16 8532337426 (-8971679328) (-3614475456) (-653581186) (-1668088914) (-8971679328) (-3614475456) 8532337426 (-653581186) (-1668088914) (-653581186) (-1668088914) (-653581186) (-1668088914) 1555189622 (-2466565488)
  | 1 => v16 (-8971679328) 9920272245 2735684286 426714627 2332042248 9920272245 2735684286 (-8971679328) 426714627 2332042248 426714627 2332042248 426714627 2332042248 (-1739491968) 4395331833
  | 2 => v16 (-3614475456) 2735684286 3862052815 846536540 (-559176832) 2735684286 3862052815 (-3614475456) 846536540 (-559176832) 846536540 (-559176832) 846536540 (-559176832) (-429702649) (-2898394004)
  | 3 => v16 (-653581186) 426714627 846536540 191104487 (-180498314) 426714627 846536540 (-653581186) 191104487 (-180498314) 191104487 (-180498314) 191104487 (-180498314) (-65068972) (-777995557)
  | 4 => v16 (-1668088914) 2332042248 (-559176832) (-180498314) 1014303190 2332042248 (-559176832) (-1668088914) (-180498314) 1014303190 (-180498314) 1014303190 (-180498314) 1014303190 (-429847790) 2622070592
  | 5 => v16 (-8971679328) 9920272245 2735684286 426714627 2332042248 9920272245 2735684286 (-8971679328) 426714627 2332042248 426714627 2332042248 426714627 2332042248 (-1739491968) 4395331833
  | 6 => v16 (-3614475456) 2735684286 3862052815 846536540 (-559176832) 2735684286 3862052815 (-3614475456) 846536540 (-559176832) 846536540 (-559176832) 846536540 (-559176832) (-429702649) (-2898394004)
  | 7 => v16 8532337426 (-8971679328) (-3614475456) (-653581186) (-1668088914) (-8971679328) (-3614475456) 8532337426 (-653581186) (-1668088914) (-653581186) (-1668088914) (-653581186) (-1668088914) 1555189622 (-2466565488)
  | 8 => v16 (-653581186) 426714627 846536540 191104487 (-180498314) 426714627 846536540 (-653581186) 191104487 (-180498314) 191104487 (-180498314) 191104487 (-180498314) (-65068972) (-777995557)
  | 9 => v16 (-1668088914) 2332042248 (-559176832) (-180498314) 1014303190 2332042248 (-559176832) (-1668088914) (-180498314) 1014303190 (-180498314) 1014303190 (-180498314) 1014303190 (-429847790) 2622070592
  | 10 => v16 (-653581186) 426714627 846536540 191104487 (-180498314) 426714627 846536540 (-653581186) 191104487 (-180498314) 191104487 (-180498314) 191104487 (-180498314) (-65068972) (-777995557)
  | 11 => v16 (-1668088914) 2332042248 (-559176832) (-180498314) 1014303190 2332042248 (-559176832) (-1668088914) (-180498314) 1014303190 (-180498314) 1014303190 (-180498314) 1014303190 (-429847790) 2622070592
  | 12 => v16 (-653581186) 426714627 846536540 191104487 (-180498314) 426714627 846536540 (-653581186) 191104487 (-180498314) 191104487 (-180498314) 191104487 (-180498314) (-65068972) (-777995557)
  | 13 => v16 (-1668088914) 2332042248 (-559176832) (-180498314) 1014303190 2332042248 (-559176832) (-1668088914) (-180498314) 1014303190 (-180498314) 1014303190 (-180498314) 1014303190 (-429847790) 2622070592
  | 14 => v16 1555189622 (-1739491968) (-429702649) (-65068972) (-429847790) (-1739491968) (-429702649) 1555189622 (-65068972) (-429847790) (-65068972) (-429847790) (-65068972) (-429847790) 308465045 (-834375442)
  | _ => v16 (-2466565488) 4395331833 (-2898394004) (-777995557) 2622070592 4395331833 (-2898394004) (-2466565488) (-777995557) 2622070592 (-777995557) 2622070592 (-777995557) 2622070592 (-834375442) 7390657609
private def Q0v_ab_ub_ws : List (ℤ × (Nat → ℤ)) := [(2622516, (v16 6 2 (-21) (-5) 9 2 (-21) 6 (-5) 9 (-5) 9 (-5) 9 (-1) 30)), (2188869, (v16 28 (-21) (-30) (-7) 4 (-21) (-30) 28 (-7) 4 (-7) 4 (-7) 4 4 23)), (2484727, (v16 16 (-24) 9 2 (-12) (-24) 9 16 2 (-12) 2 (-12) 2 (-12) 5 (-30))), (8348098, (v16 27 (-30) (-8) (-1) (-7) (-30) (-8) 27 (-1) (-7) (-1) (-7) (-1) (-7) 5 (-14)))]
private lemma Q0v_ab_ub_pos : ∀ cw ∈ Q0v_ab_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q0v_ab_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q0v_ab_ub_eq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q0v_ab_ub i j == psdSum Q0v_ab_ub_ws i j)) = true := by decide +kernel
private def Q2v_ab_ub_aa0 : Nat → Nat → ℤ
  | 0 => v12 5006760400 0 0 0 (-6508788520) 3755070300 3755070300 (-2253042180) 1251690100 (-7510140600) (-7510140600) 500676040
  | 1 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-6508788520) 0 0 0 8461425076 (-4881591390) (-4881591390) 2928954834 (-1627197130) 9763182780 9763182780 (-650878852)
  | 5 => v12 3755070300 0 0 0 (-4881591390) 2816302725 2816302725 (-1689781635) 938767575 (-5632605450) (-5632605450) 375507030
  | 6 => v12 3755070300 0 0 0 (-4881591390) 2816302725 2816302725 (-1689781635) 938767575 (-5632605450) (-5632605450) 375507030
  | 7 => v12 (-2253042180) 0 0 0 2928954834 (-1689781635) (-1689781635) 1013868981 (-563260545) 3379563270 3379563270 (-225304218)
  | 8 => v12 1251690100 0 0 0 (-1627197130) 938767575 938767575 (-563260545) 312922525 (-1877535150) (-1877535150) 125169010
  | 9 => v12 (-7510140600) 0 0 0 9763182780 (-5632605450) (-5632605450) 3379563270 (-1877535150) 11265210900 11265210900 (-751014060)
  | 10 => v12 (-7510140600) 0 0 0 9763182780 (-5632605450) (-5632605450) 3379563270 (-1877535150) 11265210900 11265210900 (-751014060)
  | _ => v12 500676040 0 0 0 (-650878852) 375507030 375507030 (-225304218) 125169010 (-751014060) (-751014060) 50067604
private def Q2v_ab_ub_aa0_ws : List (ℤ × (Nat → ℤ)) := [(12516901, (v12 20 0 0 0 (-26) 15 15 (-9) 5 (-30) (-30) 2))]
private lemma Q2v_ab_ub_aa0_pos : ∀ cw ∈ Q2v_ab_ub_aa0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_ub_aa0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q2v_ab_ub_aa0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_ub_aa0 i j == psdSum Q2v_ab_ub_aa0_ws i j)) = true := by decide +kernel
private def Q2v_ab_ub_ab0 : Nat → Nat → ℤ
  | 0 => v12 7689175586 (-682406974) 0 0 7689175586 0 (-682406974) 0 4011176426 (-27261956460) (-27261956460) 4666564210
  | 1 => v12 (-682406974) 107767589 0 0 (-682406974) 0 107767589 0 (-404231533) 2478611310 2478611310 (-419960594)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 7689175586 (-682406974) 0 0 7689175586 0 (-682406974) 0 4011176426 (-27261956460) (-27261956460) 4666564210
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-682406974) 107767589 0 0 (-682406974) 0 107767589 0 (-404231533) 2478611310 2478611310 (-419960594)
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 4011176426 (-404231533) 0 0 4011176426 0 (-404231533) 0 2186853953 (-14390195070) (-14390195070) 2364624262
  | 9 => v12 (-27261956460) 2478611310 0 0 (-27261956460) 0 2478611310 0 (-14390195070) 96990830100 96990830100 (-16370899620)
  | 10 => v12 (-27261956460) 2478611310 0 0 (-27261956460) 0 2478611310 0 (-14390195070) 96990830100 96990830100 (-16370899620)
  | _ => v12 4666564210 (-419960594) 0 0 4666564210 0 (-419960594) 0 2364624262 (-16370899620) (-16370899620) 2960023490
private def Q2v_ab_ub_ab0_ws : List (ℤ × (Nat → ℤ)) := [(61176419, (v12 8 (-1) 0 0 8 0 (-1) 0 5 (-30) (-30) 4)), (34017564, (v12 9 (-1) 0 0 9 0 (-1) 0 4 (-30) (-30) 7)), (12573606, (v12 9 1 0 0 9 0 1 0 3 (-30) (-30) 5))]
private lemma Q2v_ab_ub_ab0_pos : ∀ cw ∈ Q2v_ab_ub_ab0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_ub_ab0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_ub_ab0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_ub_ab0 i j == psdSum Q2v_ab_ub_ab0_ws i j)) = true := by decide +kernel
private def Q2v_ab_ub_ab1 : Nat → Nat → ℤ
  | 0 => v12 42624004165 14158489140 0 0 (-38916212479) 0 (-19102211388) 0 6179652810 13281371094 (-24816723006) 0
  | 1 => v12 14158489140 16105921628 0 0 (-19102211388) 0 (-9514291964) 0 (-8239537080) 22851983091 (-7471513875) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-38916212479) (-19102211388) 0 0 42624004165 0 14158489140 0 6179652810 (-24816723006) 13281371094 0
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-19102211388) (-9514291964) 0 0 14158489140 0 16105921628 0 (-8239537080) (-7471513875) 22851983091 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 6179652810 (-8239537080) 0 0 6179652810 0 (-8239537080) 0 20598842700 (-19225586520) (-19225586520) 0
  | 9 => v12 13281371094 22851983091 0 0 (-24816723006) 0 (-7471513875) 0 (-19225586520) 35938299051 (-50537547) 0
  | 10 => v12 (-24816723006) (-7471513875) 0 0 13281371094 0 22851983091 0 (-19225586520) (-50537547) 35938299051 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_ab_ub_ab1_ws : List (ℤ × (Nat → ℤ)) := [(22887603, (v12 9 (-12) 0 0 9 0 (-12) 0 30 (-28) (-28) 0)), (24575645, (v12 30 16 0 0 (-30) 0 (-16) 0 0 18 (-18) 0)), (4329118, (v12 23 (-24) 0 0 (-23) 0 24 0 0 (-30) 30 0)), (13913159, (v12 30 17 0 0 (-30) 0 (-17) 0 0 21 (-21) 0)), (4266757, (v12 30 1 0 0 (-30) 0 (-1) 0 0 0 0 0))]
private lemma Q2v_ab_ub_ab1_pos : ∀ cw ∈ Q2v_ab_ub_ab1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_ub_ab1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_ub_ab1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_ub_ab1 i j == psdSum Q2v_ab_ub_ab1_ws i j)) = true := by decide +kernel
private def Q2v_ab_ub_ar0 : Nat → Nat → ℤ
  | 0 => v12 95421226104 (-47599019672) 0 0 4215823102 1682072797 10649171450 (-77835301319) 15522893756 (-103601107074) (-89959232190) (-142035592571)
  | 1 => v12 (-47599019672) 41148872157 0 0 12878087011 (-10218759775) (-687606437) 44585012395 (-9842616681) 38097148820 22682109854 91673044273
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 4215823102 12878087011 0 0 14572039608 (-11164193100) 6017671007 (-1626720059) (-381255716) (-18186256844) (-24230953933) 8497411828
  | 5 => v12 1682072797 (-10218759775) 0 0 (-11164193100) 11905024553 (-5528767369) 2211514464 (-234742142) 9644160973 12979168334 (-7293835694)
  | 6 => v12 10649171450 (-687606437) 0 0 6017671007 (-5528767369) 4317024077 (-10656839081) 1851960839 (-17120815458) (-16772120998) (-14436320143)
  | 7 => v12 (-77835301319) 44585012395 0 0 (-1626720059) 2211514464 (-10656839081) 72351345390 (-14901491793) 84153379383 68203376177 130155333483
  | 8 => v12 15522893756 (-9842616681) 0 0 (-381255716) (-234742142) 1851960839 (-14901491793) 3237197756 (-16294237346) (-12713156415) (-26905279692)
  | 9 => v12 (-103601107074) 38097148820 0 0 (-18186256844) 9644160973 (-17120815458) 84153379383 (-16294237346) 125793324516 116644182334 141917135447
  | 10 => v12 (-89959232190) 22682109854 0 0 (-24230953933) 12979168334 (-16772120998) 68203376177 (-12713156415) 116644182334 114600213319 108597815978
  | _ => v12 (-142035592571) 91673044273 0 0 8497411828 (-7293835694) (-14436320143) 130155333483 (-26905279692) 141917135447 108597815978 245686305663
private def Q2v_ab_ub_ar0_ws : List (ℤ × (Nat → ℤ)) := [(5291559, (v12 19 (-7) 0 0 (-12) 30 (-15) 19 (-4) (-3) (-12) 13)), (11027357, (v12 1 21 0 0 20 (-13) 7 6 (-2) (-19) (-30) 24)), (21398381, (v12 20 (-10) 0 0 1 0 2 (-17) 3 (-22) (-19) (-30))), (82305866, (v12 16 (-13) 0 0 (-3) 2 1 (-15) 3 (-13) (-9) (-30))), (25955356, (v12 22 (-9) 0 0 5 (-7) 3 (-21) 6 (-30) (-29) (-28))), (26289756, (v12 16 (-16) 0 0 (-8) 9 (-2) (-12) 3 (-10) (-4) (-30))), (111564949, (v12 18 (-9) 0 0 1 0 3 (-16) 3 (-20) (-16) (-30))), (43013666, (v12 14 7 0 0 12 (-6) 5 (-6) 0 (-25) (-30) (-4)))]
private lemma Q2v_ab_ub_ar0_pos : ∀ cw ∈ Q2v_ab_ub_ar0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_ub_ar0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_ub_ar0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_ub_ar0 i j == psdSum Q2v_ab_ub_ar0_ws i j)) = true := by decide +kernel
private def Q2v_ab_ub_ar1 : Nat → Nat → ℤ
  | 0 => v12 1215443516 8904751706 0 0 2873361878 5489848579 (-1517569732) 0 (-1221805455) 5829238222 (-10132919100) 0
  | 1 => v12 8904751706 119592034580 0 0 39602137766 75883095979 (-21088793674) 0 (-13402336239) 84136683172 (-138267130320) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 2873361878 39602137766 0 0 13661057612 25442407870 (-6487456282) 0 (-4599003954) 27505361662 (-46099044900) 0
  | 5 => v12 5489848579 75883095979 0 0 25442407870 48355389507 (-13123012921) 0 (-8542223113) 53285182243 (-87937056570) 0
  | 6 => v12 (-1517569732) (-21088793674) 0 0 (-6487456282) (-13123012921) 4195962107 0 2161551428 (-15266487015) 24124008270 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-1221805455) (-13402336239) 0 0 (-4599003954) (-8542223113) 2161551428 0 1662893206 (-9106319384) 15535027380 0
  | 9 => v12 5829238222 84136683172 0 0 27505361662 53285182243 (-15266487015) 0 (-9106319384) 59859790851 (-97180417950) 0
  | 10 => v12 (-10132919100) (-138267130320) 0 0 (-46099044900) (-87937056570) 24124008270 0 15535027380 (-97180417950) 160065571500 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_ab_ub_ar1_ws : List (ℤ × (Nat → ℤ)) := [(21812683, (v12 2 26 0 0 8 16 (-5) 0 (-3) 19 (-30) 0)), (85625059, (v12 1 25 0 0 10 17 (-3) 0 (-3) 17 (-30) 0)), (41702709, (v12 5 27 0 0 8 16 (-5) 0 (-4) 17 (-30) 0)), (28710184, (v12 0 27 0 0 6 16 (-8) 0 (-1) 23 (-30) 0))]
private lemma Q2v_ab_ub_ar1_pos : ∀ cw ∈ Q2v_ab_ub_ar1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_ub_ar1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_ub_ar1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_ub_ar1 i j == psdSum Q2v_ab_ub_ar1_ws i j)) = true := by decide +kernel
private def Q2v_ab_ub_rr0 : Nat → Nat → ℤ
  | 0 => v12 9135065564 (-10126938646) (-10126938646) 4762263111 (-4745111966) 2322576694 2322576694 (-18907669149) 3658294665 (-7072703019) (-7072703019) (-7316589330)
  | 1 => v12 (-10126938646) 12993465724 12993465724 1347035020 2322576694 880955524 880955524 23800353492 (-6503634960) 12573694256 12573694256 13007269920
  | 2 => v12 (-10126938646) 12993465724 12993465724 1347035020 2322576694 880955524 880955524 23800353492 (-6503634960) 12573694256 12573694256 13007269920
  | 3 => v12 4762263111 1347035020 1347035020 43763806547 (-18907669149) 23800353492 23800353492 1815835131 (-11787838365) 22789820839 22789820839 23575676730
  | 4 => v12 (-4745111966) 2322576694 2322576694 (-18907669149) 9135065564 (-10126938646) (-10126938646) 4762263111 3658294665 (-7072703019) (-7072703019) (-7316589330)
  | 5 => v12 2322576694 880955524 880955524 23800353492 (-10126938646) 12993465724 12993465724 1347035020 (-6503634960) 12573694256 12573694256 13007269920
  | 6 => v12 2322576694 880955524 880955524 23800353492 (-10126938646) 12993465724 12993465724 1347035020 (-6503634960) 12573694256 12573694256 13007269920
  | 7 => v12 (-18907669149) 23800353492 23800353492 1815835131 4762263111 1347035020 1347035020 43763806547 (-11787838365) 22789820839 22789820839 23575676730
  | 8 => v12 3658294665 (-6503634960) (-6503634960) (-11787838365) 3658294665 (-6503634960) (-6503634960) (-11787838365) 6097157775 (-11787838365) (-11787838365) (-12194315550)
  | 9 => v12 (-7072703019) 12573694256 12573694256 22789820839 (-7072703019) 12573694256 12573694256 22789820839 (-11787838365) 22789820839 22789820839 23575676730
  | 10 => v12 (-7072703019) 12573694256 12573694256 22789820839 (-7072703019) 12573694256 12573694256 22789820839 (-11787838365) 22789820839 22789820839 23575676730
  | _ => v12 (-7316589330) 13007269920 13007269920 23575676730 (-7316589330) 13007269920 13007269920 23575676730 (-12194315550) 23575676730 23575676730 24388631100
private def Q2v_ab_ub_rr0_ws : List (ℤ × (Nat → ℤ)) := [(268102, (v12 30 14 14 (-2) (-30) (-14) (-14) 2 0 0 0 0)), (22743260, (v12 17 (-16) (-16) 30 (-17) 16 16 (-30) 0 0 0 0)), (27098479, (v12 9 (-16) (-16) (-29) 9 (-16) (-16) (-29) 15 (-29) (-29) (-30))), (559977, (v12 15 (-18) (-18) 30 (-15) 18 18 (-30) 0 0 0 0))]
private lemma Q2v_ab_ub_rr0_pos : ∀ cw ∈ Q2v_ab_ub_rr0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_ub_rr0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_ub_rr0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_ub_rr0 i j == psdSum Q2v_ab_ub_rr0_ws i j)) = true := by decide +kernel
private def Q2v_ab_ub_rr1 : Nat → Nat → ℤ
  | 0 => v12 53367187500 5435101800 5435101800 0 (-47765443500) (-8049249000) (-8049249000) 0 (-280087200) (-1960610400) (-1960610400) 0
  | 1 => v12 5435101800 18216443971 (-15198595171) 0 (-8049249000) 16418530531 (-16996508611) 0 130707360 17736454590 (-15906551550) 0
  | 2 => v12 5435101800 (-15198595171) 18216443971 0 (-8049249000) (-16996508611) 16418530531 0 130707360 (-15906551550) 17736454590 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-47765443500) (-8049249000) (-8049249000) 0 53367187500 5435101800 5435101800 0 (-280087200) (-1960610400) (-1960610400) 0
  | 5 => v12 (-8049249000) 16418530531 (-16996508611) 0 5435101800 18216443971 (-15198595171) 0 130707360 17736454590 (-15906551550) 0
  | 6 => v12 (-8049249000) (-16996508611) 16418530531 0 5435101800 (-15198595171) 18216443971 0 130707360 (-15906551550) 17736454590 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-280087200) 130707360 130707360 0 (-280087200) 130707360 130707360 0 28008720 196061040 196061040 0
  | 9 => v12 (-1960610400) 17736454590 (-15906551550) 0 (-1960610400) 17736454590 (-15906551550) 0 196061040 18597064680 (-15852210120) 0
  | 10 => v12 (-1960610400) (-15906551550) 17736454590 0 (-1960610400) (-15906551550) 17736454590 0 196061040 (-15852210120) 18597064680 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_ab_ub_rr1_ws : List (ℤ × (Nat → ℤ)) := [(139249, (v12 0 15 (-15) 0 0 15 (-15) 0 0 (-30) 30 0)), (3112080, (v12 30 (-14) (-14) 0 30 (-14) (-14) 0 (-3) (-21) (-21) 0)), (56184795, (v12 30 4 4 0 (-30) (-4) (-4) 0 0 0 0 0)), (7171606, (v12 0 29 (-29) 0 0 29 (-29) 0 0 30 (-30) 0)), (11827631, (v12 0 30 (-30) 0 0 30 (-30) 0 0 30 (-30) 0))]
private lemma Q2v_ab_ub_rr1_pos : ∀ cw ∈ Q2v_ab_ub_rr1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_ub_rr1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_ub_rr1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_ub_rr1 i j == psdSum Q2v_ab_ub_rr1_ws i j)) = true := by decide +kernel
private def Q1w_he_a_ab_ub : Nat → Nat → ℤ
  | 0 => v6 48731776352 0 56224160164 63797474700 (-63632848532) (-51081548952)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 56224160164 0 72134826972 81084790400 (-77441605782) (-62739377346)
  | 3 => v6 63797474700 0 81084790400 95528479900 (-89630571850) (-69312052170)
  | 4 => v6 (-63632848532) 0 (-77441605782) (-89630571850) 86425122198 68060811396
  | _ => v6 (-51081548952) 0 (-62739377346) (-69312052170) 68060811396 56042284494
private def Q1w_he_a_ab_ub_ws : List (ℤ × (Nat → ℤ)) := [(71004819, (v6 18 0 28 30 (-27) (-23))), (20181763, (v6 30 0 22 20 (-29) (-27))), (26168264, (v6 17 0 16 30 (-26) (-12)))]
private lemma Q1w_he_a_ab_ub_pos : ∀ cw ∈ Q1w_he_a_ab_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_he_a_ab_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_he_a_ab_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_he_a_ab_ub i j == psdSum Q1w_he_a_ab_ub_ws i j)) = true := by decide +kernel
private def Q1w_he_r_ab_ub : Nat → Nat → ℤ
  | 0 => v6 55040062950 34873263960 34913573550 42229853040 (-47118571500) (-64252597500)
  | 1 => v6 34873263960 34631183524 42229853040 31457202476 (-40387347000) (-55073655000)
  | 2 => v6 34913573550 42229853040 55040062950 34873263960 (-47118571500) (-64252597500)
  | 3 => v6 42229853040 31457202476 34873263960 34631183524 (-40387347000) (-55073655000)
  | 4 => v6 (-47118571500) (-40387347000) (-47118571500) (-40387347000) 49362313000 67312245000
  | _ => v6 (-64252597500) (-55073655000) (-64252597500) (-55073655000) 67312245000 91789425000
private def Q1w_he_r_ab_ub_ws : List (ℤ × (Nat → ℤ)) := [(1690567, (v6 30 (-22) (-30) 22 0 0)), (101988250, (v6 21 18 21 18 (-22) (-30))), (9490816, (v6 30 (-9) (-30) 9 0 0))]
private lemma Q1w_he_r_ab_ub_pos : ∀ cw ∈ Q1w_he_r_ab_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_he_r_ab_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_he_r_ab_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_he_r_ab_ub i j == psdSum Q1w_he_r_ab_ub_ws i j)) = true := by decide +kernel
private def Q1w_abub_a_ab_ub : Nat → Nat → ℤ
  | 0 => v6 207354300 0 196758714 245747286 (-209287500) (-217950987)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 196758714 0 378642398 429289620 (-389009134) (-27563624)
  | 3 => v6 245747286 0 429289620 491654412 (-442523766) (-75392070)
  | 4 => v6 (-209287500) 0 (-389009134) (-442523766) 400211300 41905447
  | _ => v6 (-217950987) 0 (-27563624) (-75392070) 41905447 397421237
private def Q1w_abub_a_ab_ub_ws : List (ℤ × (Nat → ℤ)) := [(125297, (v6 9 0 28 30 (-29) 11)), (311283, (v6 11 0 (-10) (-8) 9 (-30))), (398850, (v6 20 0 25 30 (-26) (-16)))]
private lemma Q1w_abub_a_ab_ub_pos : ∀ cw ∈ Q1w_abub_a_ab_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_abub_a_ab_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_abub_a_ab_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_abub_a_ab_ub i j == psdSum Q1w_abub_a_ab_ub_ws i j)) = true := by decide +kernel
private def Q1w_abub_r_ab_ub : Nat → Nat → ℤ
  | 0 => v6 240616461 117774060 240616461 117774060 (-190811256) (-313344840)
  | 1 => v6 117774060 161401462 117774060 161401462 (-138137416) (-87593100)
  | 2 => v6 240616461 117774060 240616461 117774060 (-190811256) (-313344840)
  | 3 => v6 117774060 161401462 117774060 161401462 (-138137416) (-87593100)
  | 4 => v6 (-190811256) (-138137416) (-190811256) (-138137416) 170852221 218745450
  | _ => v6 (-313344840) (-87593100) (-313344840) (-87593100) 218745450 458315160
private def Q1w_abub_r_ab_ub_ws : List (ℤ × (Nat → ℤ)) := [(1671, (v6 20 (-14) 20 (-14) (-17) 30)), (85515, (v6 5 (-30) 5 (-30) 10 (-28))), (404473, (v6 24 14 24 14 (-20) (-30))), (28602, (v6 13 (-13) 13 (-13) (-1) (-30)))]
private lemma Q1w_abub_r_ab_ub_pos : ∀ cw ∈ Q1w_abub_r_ab_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_abub_r_ab_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_abub_r_ab_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_abub_r_ab_ub i j == psdSum Q1w_abub_r_ab_ub_ws i j)) = true := by decide +kernel
private def Q1w_cbv0_r_ab_ub : Nat → Nat → ℤ
  | 0 => v6 580089663 (-5735872125) (-191652927) (-3283754169) 2190309642 (-5544219198)
  | 1 => v6 (-5735872125) 56730151035 1938204105 32555768835 (-21686348070) 54791946930
  | 2 => v6 (-191652927) 1938204105 192793123 1343850881 (-809961378) 1745410982
  | 3 => v6 (-3283754169) 32555768835 1343850881 19106472607 (-12571470966) 31211917954
  | 4 => v6 2190309642 (-21686348070) (-809961378) (-12571470966) 8327741868 (-20876386692)
  | _ => v6 (-5544219198) 54791946930 1745410982 31211917954 (-20876386692) 53046535948
private def Q1w_cbv0_r_ab_ub_ws : List (ℤ × (Nat → ℤ)) := [(21674835, (v6 3 (-29) 1 (-13) 10 (-30))), (42779572, (v6 3 (-30) (-2) (-19) 12 (-28)))]
private lemma Q1w_cbv0_r_ab_ub_pos : ∀ cw ∈ Q1w_cbv0_r_ab_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_cbv0_r_ab_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q1w_cbv0_r_ab_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_cbv0_r_ab_ub i j == psdSum Q1w_cbv0_r_ab_ub_ws i j)) = true := by decide +kernel
private def Q1w_bsubd_a_ab_ub : Nat → Nat → ℤ
  | 0 => v6 45161907856 0 (-31028935174) 4991639858 (-946039602) (-26678959770)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-31028935174) 0 27070212269 (-10322200779) (-5882846747) 31598722529
  | 3 => v6 4991639858 0 (-10322200779) 11710618209 8944535931 (-24092841069)
  | 4 => v6 (-946039602) 0 (-5882846747) 8944535931 7976545051 (-16783848149)
  | _ => v6 (-26678959770) 0 31598722529 (-24092841069) (-16783848149) 56094746003
private def Q1w_bsubd_a_ab_ub_ws : List (ℤ × (Nat → ℤ)) := [(10797862, (v6 30 0 (-4) (-17) (-19) 19)), (44708080, (v6 25 0 (-22) 11 6 (-30))), (5182076, (v6 9 0 (-6) (-18) (-8) 30)), (621054, (v6 30 0 (-16) 7 (-2) (-26))), (7631664, (v6 0 0 15 (-13) (-16) 30)), (7247317, (v6 30 0 (-21) (-5) (-5) (-1)))]
private lemma Q1w_bsubd_a_ab_ub_pos : ∀ cw ∈ Q1w_bsubd_a_ab_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_bsubd_a_ab_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_bsubd_a_ab_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_bsubd_a_ab_ub i j == psdSum Q1w_bsubd_a_ab_ub_ws i j)) = true := by decide +kernel
private def cert_ab_ub (g : R4) : ℤ :=
  term_target_ab_ub 1000000 g +
  term_dAb_c 3368730650 .a .b false true true g +
  term_cb3_012_c 24692969126 .a .b .r g +
  term_cb3_v01_c 6042062147 .a .r .b false false g +
  term_cb3_v01_c 51259829030 .a .r .b false true g +
  term_cb3_v01_c 7061637968 .a .r .r false true g +
  term_cb3_v01_c 244293728399 .a .r .r true true g +
  term_cb3_v01_c 57908217349 .r .r .a true false g +
  term_cb3_v01_c 139191658275 .r .r .b true false g +
  term_cb3_v01_c 111260280201 .r .r .r true false g +
  term_cb3_v01_c 132626863698 .r .r .r true true g +
  term_f4_Vv0_Q0_c 18875107 .r .b true g +
  term_f4_Vv0_Q0_c 6681322692 .r .r true g +
  term_f4_R01_Q0_c 1057678174 .a .b g +
  term_f4_Rv01_Q0_c 4722456238 .a .a g +
  term_f4_Rv01_Q0_c 3776415152 .a .r g +
  term_f4_Rv01_Q0_c 1600659560 .r .r g +
  term_e_lo_c 953696 12500 2799 .a .b false g +
  term_e_lo_c 900452 12500 2799 .a .r false g +
  term_e_lo_c 247715 12500 2799 .r .r false g +
  term_e_lo_c 793423 12500 2799 .r .r true g +
  term_fcut_xR1_A_c 49785099 .a g +
  term_fcut_xR1_A_c 1306535840 .b g +
  term_fcut_xR1_A_c 1174443555 .r g +
  term_Q0v Q0v_ab_ub g +
  term_Q2v_all Q2v_ab_ub_aa0 Q2v_ab_ub_ab0 Q2v_ab_ub_ab1 Q2v_ab_ub_ar0 Q2v_ab_ub_ar1 Q2v_ab_ub_rr0 Q2v_ab_ub_rr1 g +
  term_Q1w_he .a Q1w_he_a_ab_ub g +
  term_Q1w_he .r Q1w_he_r_ab_ub g +
  term_Q1w_abub 261 500 .a Q1w_abub_a_ab_ub g +
  term_Q1w_abub 261 500 .r Q1w_abub_r_ab_ub g +
  term_Q1w_cbv0 .r Q1w_cbv0_r_ab_ub g +
  term_Q1w_bsubd Q1w_bsubd_a_ab_ub g

private theorem cert_ab_ub_neg : allCanons.all (fun g => isNegInt (symEval cert_ab_ub g)) = true := by decide +kernel

private lemma sum_cert_ab_ub_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα5 : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hα_frac : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ))
    (he_lo : 11196 * Fintype.card V ^ 2 < 100000 * G.edgeSet.ncard)
    (he_hi : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hab_ub : 500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 261 * Fintype.card V)
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (heR_hi : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 22 * Fintype.card V ^ 2)
    (htgt : 5068 * Fintype.card V ≤ 10000 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    0 ≤ ∑ f : Fin 4 → V, cert_ab_ub (ofVerts G u v f) := by
  dsimp only [cert_ab_ub]
  exact (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum_target_ab_ub_nonneg G hTF u v huv 1000000 (by norm_num) htgt)
    (sum_term_dAb_c_nonneg G hTF u v huv hmax 3368730650 (by norm_num) .a .b false true true))
    (sum_term_cb3_012_c_nonneg G hB3 u v 24692969126 (by norm_num) .a .b .r))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 6042062147 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 51259829030 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false true))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 7061637968 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) false true))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 244293728399 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) true true))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 57908217349 (by norm_num) .r .r .a (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 139191658275 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 111260280201 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 132626863698 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true true))
    (sum_term_f4_Vv0_Q0_c_nonneg G hTF hB hQ0 u v huv 18875107 (by norm_num) .r (by intro h; cases h) .b true))
    (sum_term_f4_Vv0_Q0_c_nonneg G hTF hB hQ0 u v huv 6681322692 (by norm_num) .r (by intro h; cases h) .r true))
    (sum_term_f4_R01_Q0_c_nonneg G hB hQ0 u v 1057678174 (by norm_num) .a .b))
    (sum_term_f4_Rv01_Q0_c_nonneg G hTF hB3 hQ0 u v huv 4722456238 (by norm_num) .a .a (by intro h; cases h) (by intro h; cases h)))
    (sum_term_f4_Rv01_Q0_c_nonneg G hTF hB3 hQ0 u v huv 3776415152 (by norm_num) .a .r (by intro h; cases h) (by intro h; cases h)))
    (sum_term_f4_Rv01_Q0_c_nonneg G hTF hB3 hQ0 u v huv 1600659560 (by norm_num) .r .r (by intro h; cases h) (by intro h; cases h)))
    (sum_term_e_lo_c_nonneg G u v 953696 (by norm_num) 12500 2799 (by have h := he_lo; zify at h; linarith only [h]) .a .b false))
    (sum_term_e_lo_c_nonneg G u v 900452 (by norm_num) 12500 2799 (by have h := he_lo; zify at h; linarith only [h]) .a .r false))
    (sum_term_e_lo_c_nonneg G u v 247715 (by norm_num) 12500 2799 (by have h := he_lo; zify at h; linarith only [h]) .r .r false))
    (sum_term_e_lo_c_nonneg G u v 793423 (by norm_num) 12500 2799 (by have h := he_lo; zify at h; linarith only [h]) .r .r true))
    (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα5 u v huv hcov 49785099 (by norm_num) .a))
    (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα5 u v huv hcov 1306535840 (by norm_num) .b))
    (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα5 u v huv hcov 1174443555 (by norm_num) .r))
    (sum_term_Q0v_nonneg G u v Q0v_ab_ub Q0v_ab_ub_ws Q0v_ab_ub_pos Q0v_ab_ub_eq))
    (sum_term_Q2v_all_nonneg G u v Q2v_ab_ub_aa0 Q2v_ab_ub_ab0 Q2v_ab_ub_ab1 Q2v_ab_ub_ar0 Q2v_ab_ub_ar1 Q2v_ab_ub_rr0 Q2v_ab_ub_rr1 (Q2v_psd_nonneg G u v Q2v_ab_ub_aa0 Q2v_ab_ub_aa0_ws Q2v_ab_ub_aa0_pos Q2v_ab_ub_aa0_eq) (Q2v_psd_nonneg G u v Q2v_ab_ub_ab0 Q2v_ab_ub_ab0_ws Q2v_ab_ub_ab0_pos Q2v_ab_ub_ab0_eq) (Q2v_psd_nonneg G u v Q2v_ab_ub_ab1 Q2v_ab_ub_ab1_ws Q2v_ab_ub_ab1_pos Q2v_ab_ub_ab1_eq) (Q2v_psd_nonneg G u v Q2v_ab_ub_ar0 Q2v_ab_ub_ar0_ws Q2v_ab_ub_ar0_pos Q2v_ab_ub_ar0_eq) (Q2v_psd_nonneg G u v Q2v_ab_ub_ar1 Q2v_ab_ub_ar1_ws Q2v_ab_ub_ar1_pos Q2v_ab_ub_ar1_eq) (Q2v_psd_nonneg G u v Q2v_ab_ub_rr0 Q2v_ab_ub_rr0_ws Q2v_ab_ub_rr0_pos Q2v_ab_ub_rr0_eq) (Q2v_psd_nonneg G u v Q2v_ab_ub_rr1 Q2v_ab_ub_rr1_ws Q2v_ab_ub_rr1_pos Q2v_ab_ub_rr1_eq)))
    (sum_term_Q1w_he_nonneg G hTF u v huv hcov .a Q1w_he_a_ab_ub Q1w_he_a_ab_ub_ws Q1w_he_a_ab_ub_pos Q1w_he_a_ab_ub_eq))
    (sum_term_Q1w_he_nonneg G hTF u v huv hcov .r Q1w_he_r_ab_ub Q1w_he_r_ab_ub_ws Q1w_he_r_ab_ub_pos Q1w_he_r_ab_ub_eq))
    (sum_term_Q1w_abub_nonneg G hTF u v huv 261 500 (by omega) .a Q1w_abub_a_ab_ub Q1w_abub_a_ab_ub_ws Q1w_abub_a_ab_ub_pos Q1w_abub_a_ab_ub_eq))
    (sum_term_Q1w_abub_nonneg G hTF u v huv 261 500 (by omega) .r Q1w_abub_r_ab_ub Q1w_abub_r_ab_ub_ws Q1w_abub_r_ab_ub_pos Q1w_abub_r_ab_ub_eq))
    (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .r (by intro h; cases h) Q1w_cbv0_r_ab_ub Q1w_cbv0_r_ab_ub_ws Q1w_cbv0_r_ab_ub_pos Q1w_cbv0_r_ab_ub_eq))
    (sum_term_Q1w_bsubd_nonneg G hTF u v huv hmax Q1w_bsubd_a_ab_ub Q1w_bsubd_a_ab_ub_ws Q1w_bsubd_a_ab_ub_pos Q1w_bsubd_a_ab_ub_eq))

private theorem bound_ab_ub {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα5 : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hα_frac : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ))
    (he_lo : 11196 * Fintype.card V ^ 2 < 100000 * G.edgeSet.ncard)
    (he_hi : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hab_ub : 500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 261 * Fintype.card V)
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (heR_hi : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 22 * Fintype.card V ^ 2) :
    10000 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 5068 * Fintype.card V := by
  by_contra htgt; push Not at htgt
  have hmax' : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet v).ncard + (G.neighborSet u).ncard :=
    fun x y hxy => by have := hmax x y hxy; omega
  have heR_hi' : 1000 * (G.induce (Set.univ \ (G.neighborSet v ∪ G.neighborSet u))).edgeSet.ncard < 22 * Fintype.card V ^ 2 := by
    rwa [Set.union_comm]
  exact flagR4_refute G hTF hn u v huv cert_ab_ub
    (sum_cert_ab_ub_nonneg G hTF hH hα5 hα_frac hB hB3 hQ0 he_lo he_hi u v huv hcov hab_ub hmax heR_hi htgt)
    (sum_cert_ab_ub_nonneg G hTF hH hα5 hα_frac hB hB3 hQ0 he_lo he_hi v u huv.symm (by omega) (by omega) hmax' heR_hi' (by omega))
    cert_ab_ub_neg

/- ### Certificate `amb2_ub` -/

private def Q0v_amb2_ub : Nat → Nat → ℤ
  | 0 => v16 27714046772 (-46603635420) (-13876032450) (-11210973304) 6628667514 (-46603635420) (-13876032450) 15992795972 (-271139224) 3112292274 (-11210973304) 6628667514 (-271139224) 3112292274 10033716190 15932359718
  | 1 => v16 (-46603635420) 99442824300 29635863210 12372614880 (-10338250590) 99442824300 29635863210 (-46603635420) 12372614880 (-10338250590) 12372614880 (-10338250590) 12372614880 (-10338250590) (-21627453030) (-34295544030)
  | 2 => v16 (-13876032450) 29635863210 8844796011 3744615144 (-3055512225) 29635863210 8844796011 (-13876032450) 3744615144 (-3055512225) 3744615144 (-3055512225) 3744615144 (-3055512225) (-6547331133) (-10360890705)
  | 3 => v16 (-11210973304) 12372614880 3744615144 6902675948 (-2812575240) 12372614880 3744615144 (-271139224) (-3307835860) 469374984 6902675948 (-2812575240) (-3307835860) 469374984 (-3149588912) (-4897762936)
  | 4 => v16 6628667514 (-10338250590) (-3055512225) (-2812575240) 1653207249 (-10338250590) (-3055512225) 3112292274 469374984 598294677 (-2812575240) 1653207249 469374984 598294677 2044554855 3285099411
  | 5 => v16 (-46603635420) 99442824300 29635863210 12372614880 (-10338250590) 99442824300 29635863210 (-46603635420) 12372614880 (-10338250590) 12372614880 (-10338250590) 12372614880 (-10338250590) (-21627453030) (-34295544030)
  | 6 => v16 (-13876032450) 29635863210 8844796011 3744615144 (-3055512225) 29635863210 8844796011 (-13876032450) 3744615144 (-3055512225) 3744615144 (-3055512225) 3744615144 (-3055512225) (-6547331133) (-10360890705)
  | 7 => v16 15992795972 (-46603635420) (-13876032450) (-271139224) 3112292274 (-46603635420) (-13876032450) 27714046772 (-11210973304) 6628667514 (-271139224) 3112292274 (-11210973304) 6628667514 10033716190 15932359718
  | 8 => v16 (-271139224) 12372614880 3744615144 (-3307835860) 469374984 12372614880 3744615144 (-11210973304) 6902675948 (-2812575240) (-3307835860) 469374984 6902675948 (-2812575240) (-3149588912) (-4897762936)
  | 9 => v16 3112292274 (-10338250590) (-3055512225) 469374984 598294677 (-10338250590) (-3055512225) 6628667514 (-2812575240) 1653207249 469374984 598294677 (-2812575240) 1653207249 2044554855 3285099411
  | 10 => v16 (-11210973304) 12372614880 3744615144 6902675948 (-2812575240) 12372614880 3744615144 (-271139224) (-3307835860) 469374984 6902675948 (-2812575240) (-3307835860) 469374984 (-3149588912) (-4897762936)
  | 11 => v16 6628667514 (-10338250590) (-3055512225) (-2812575240) 1653207249 (-10338250590) (-3055512225) 3112292274 469374984 598294677 (-2812575240) 1653207249 469374984 598294677 2044554855 3285099411
  | 12 => v16 (-271139224) 12372614880 3744615144 (-3307835860) 469374984 12372614880 3744615144 (-11210973304) 6902675948 (-2812575240) (-3307835860) 469374984 6902675948 (-2812575240) (-3149588912) (-4897762936)
  | 13 => v16 3112292274 (-10338250590) (-3055512225) 469374984 598294677 (-10338250590) (-3055512225) 6628667514 (-2812575240) 1653207249 469374984 598294677 (-2812575240) 1653207249 2044554855 3285099411
  | 14 => v16 10033716190 (-21627453030) (-6547331133) (-3149588912) 2044554855 (-21627453030) (-6547331133) 10033716190 (-3149588912) 2044554855 (-3149588912) 2044554855 (-3149588912) 2044554855 5519167499 8580113575
  | _ => v16 15932359718 (-34295544030) (-10360890705) (-4897762936) 3285099411 (-34295544030) (-10360890705) 15932359718 (-4897762936) 3285099411 (-4897762936) 3285099411 (-4897762936) 3285099411 8580113575 13369535267
private def Q0v_amb2_ub_ws : List (ℤ × (Nat → ℤ)) := [(6511806, (v16 30 0 0 (-28) 9 0 0 (-30) 28 (-9) (-28) 9 28 (-9) 0 0)), (107208959, (v16 14 (-30) (-9) (-4) 3 (-30) (-9) 14 (-4) 3 (-4) 3 (-4) 3 7 11)), (3283068, (v16 16 (-30) (-7) 5 7 (-30) (-7) 16 5 7 5 7 5 7 (-9) (-11)))]
private lemma Q0v_amb2_ub_pos : ∀ cw ∈ Q0v_amb2_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q0v_amb2_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q0v_amb2_ub_eq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q0v_amb2_ub i j == psdSum Q0v_amb2_ub_ws i j)) = true := by decide +kernel
private def Q2v_amb2_ub_aa0 : Nat → Nat → ℤ
  | 0 => v12 42925500684 0 0 0 1951159122 44876659806 44876659806 13658113854 (-19511591220) (-58534773660) (-58534773660) (-27316227708)
  | 1 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 1951159122 0 0 0 88689051 2039848173 2039848173 620823357 (-886890510) (-2660671530) (-2660671530) (-1241646714)
  | 5 => v12 44876659806 0 0 0 2039848173 46916507979 46916507979 14278937211 (-20398481730) (-61195445190) (-61195445190) (-28557874422)
  | 6 => v12 44876659806 0 0 0 2039848173 46916507979 46916507979 14278937211 (-20398481730) (-61195445190) (-61195445190) (-28557874422)
  | 7 => v12 13658113854 0 0 0 620823357 14278937211 14278937211 4345763499 (-6208233570) (-18624700710) (-18624700710) (-8691526998)
  | 8 => v12 (-19511591220) 0 0 0 (-886890510) (-20398481730) (-20398481730) (-6208233570) 8868905100 26606715300 26606715300 12416467140
  | 9 => v12 (-58534773660) 0 0 0 (-2660671530) (-61195445190) (-61195445190) (-18624700710) 26606715300 79820145900 79820145900 37249401420
  | 10 => v12 (-58534773660) 0 0 0 (-2660671530) (-61195445190) (-61195445190) (-18624700710) 26606715300 79820145900 79820145900 37249401420
  | _ => v12 (-27316227708) 0 0 0 (-1241646714) (-28557874422) (-28557874422) (-8691526998) 12416467140 37249401420 37249401420 17383053996
private def Q2v_amb2_ub_aa0_ws : List (ℤ × (Nat → ℤ)) := [(88689051, (v12 22 0 0 0 1 23 23 7 (-10) (-30) (-30) (-14)))]
private lemma Q2v_amb2_ub_aa0_pos : ∀ cw ∈ Q2v_amb2_ub_aa0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_amb2_ub_aa0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q2v_amb2_ub_aa0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_amb2_ub_aa0 i j == psdSum Q2v_amb2_ub_aa0_ws i j)) = true := by decide +kernel
private def Q2v_amb2_ub_ab0 : Nat → Nat → ℤ
  | 0 => v12 13244696956 8155158913 0 0 13244696956 0 8155158913 0 (-4243366614) (-31905172720) (-31905172720) (-108287207)
  | 1 => v12 8155158913 5384783441 0 0 8155158913 0 5384783441 0 (-3147654120) (-18628183170) (-18628183170) (-875342388)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 13244696956 8155158913 0 0 13244696956 0 8155158913 0 (-4243366614) (-31905172720) (-31905172720) (-108287207)
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 8155158913 5384783441 0 0 8155158913 0 5384783441 0 (-3147654120) (-18628183170) (-18628183170) (-875342388)
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-4243366614) (-3147654120) 0 0 (-4243366614) 0 (-3147654120) 0 2168212562 8674123820 8674123820 1270024670
  | 9 => v12 (-31905172720) (-18628183170) 0 0 (-31905172720) 0 (-18628183170) 0 8674123820 79869456400 79869456400 (-2170826490)
  | 10 => v12 (-31905172720) (-18628183170) 0 0 (-31905172720) 0 (-18628183170) 0 8674123820 79869456400 79869456400 (-2170826490)
  | _ => v12 (-108287207) (-875342388) 0 0 (-108287207) 0 (-875342388) 0 1270024670 (-2170826490) (-2170826490) 1977304223
private def Q2v_amb2_ub_ab0_ws : List (ℤ × (Nat → ℤ)) := [(1006879, (v12 11 21 0 0 11 0 21 0 (-22) 10 10 (-30))), (23061508, (v12 15 11 0 0 15 0 11 0 (-8) (-30) (-30) (-5))), (19111738, (v12 11 5 0 0 11 0 5 0 (-1) (-30) (-30) 2)), (46458719, (v12 11 6 0 0 11 0 6 0 (-2) (-30) (-30) 3))]
private lemma Q2v_amb2_ub_ab0_pos : ∀ cw ∈ Q2v_amb2_ub_ab0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_amb2_ub_ab0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_amb2_ub_ab0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_amb2_ub_ab0 i j == psdSum Q2v_amb2_ub_ab0_ws i j)) = true := by decide +kernel
private def Q2v_amb2_ub_ab1 : Nat → Nat → ℤ
  | 0 => v12 28091763942 21056184542 0 0 22818227846 0 18497175278 0 (-20219909516) (-23178559976) (-27896140456) 0
  | 1 => v12 21056184542 24722741098 0 0 18497175278 0 20834007634 0 (-29124000988) (-11277560952) (-15695194872) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 22818227846 18497175278 0 0 28091763942 0 21056184542 0 (-20219909516) (-27896140456) (-23178559976) 0
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 18497175278 20834007634 0 0 21056184542 0 24722741098 0 (-29124000988) (-15695194872) (-11277560952) 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-20219909516) (-29124000988) 0 0 (-20219909516) 0 (-29124000988) 0 40335515768 8787096240 8787096240 0
  | 9 => v12 (-23178559976) (-11277560952) 0 0 (-27896140456) 0 (-15695194872) 0 8787096240 34032337448 28100665048 0
  | 10 => v12 (-27896140456) (-15695194872) 0 0 (-23178559976) 0 (-11277560952) 0 8787096240 28100665048 34032337448 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_amb2_ub_ab1_ws : List (ℤ × (Nat → ℤ)) := [(3231252, (v12 26 21 0 0 (-26) 0 (-21) 0 0 30 (-30) 0)), (42850142, (v12 19 23 0 0 19 0 23 0 (-30) (-12) (-12) 0)), (27662312, (v12 19 2 0 0 19 0 2 0 8 (-30) (-30) 0)), (577094, (v12 28 (-30) 0 0 (-28) 0 30 0 0 (-10) 10 0))]
private lemma Q2v_amb2_ub_ab1_pos : ∀ cw ∈ Q2v_amb2_ub_ab1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_amb2_ub_ab1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_amb2_ub_ab1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_amb2_ub_ab1 i j == psdSum Q2v_amb2_ub_ab1_ws i j)) = true := by decide +kernel
private def Q2v_amb2_ub_ar0 : Nat → Nat → ℤ
  | 0 => v12 44520286982 19013172490 0 0 30742728582 39173740201 45345564422 (-14104518402) (-13094088907) (-74276584451) (-69874104319) (-48857790322)
  | 1 => v12 19013172490 21130492433 0 0 25483025045 (-2114646930) 21649033101 15653761202 (-10299717230) (-38784931202) (-42493989633) (-2235835401)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 30742728582 25483025045 0 0 33102763591 8710419022 33425205023 11190282450 (-13607834524) (-57837748950) (-60173076469) (-16215804053)
  | 5 => v12 39173740201 (-2114646930) 0 0 8710419022 63465323757 36688090152 (-44885723210) (-4432050262) (-55527050481) (-43343690440) (-69439641710)
  | 6 => v12 45345564422 21649033101 0 0 33425205023 36688090152 46748375103 (-10995322666) (-13935774638) (-77286915852) (-73782547067) (-46362228541)
  | 7 => v12 (-14104518402) 15653761202 0 0 11190282450 (-44885723210) (-10995322666) 42325704408 (-4438563112) 12983270418 2213275818 45743632078
  | 8 => v12 (-13094088907) (-10299717230) 0 0 (-13607834524) (-4432050262) (-13935774638) (-4438563112) 5920190327 23793191160 24513307909 7916463862
  | 9 => v12 (-74276584451) (-38784931202) 0 0 (-57837748950) (-55527050481) (-77286915852) 12983270418 23793191160 128781463337 124477412710 70950295994
  | 10 => v12 (-69874104319) (-42493989633) 0 0 (-60173076469) (-43343690440) (-73782547067) 2213275818 24513307909 124477412710 123058929582 58130861817
  | _ => v12 (-48857790322) (-2235835401) 0 0 (-16215804053) (-69439641710) (-46362228541) 45743632078 7916463862 70950295994 58130861817 80770535473
private def Q2v_amb2_ub_ar0_ws : List (ℤ × (Nat → ℤ)) := [(36877242, (v12 1 (-16) 0 0 (-15) 25 (-1) (-30) 7 5 12 (-24))), (43513144, (v12 18 9 0 0 14 15 18 (-3) (-6) (-30) (-29) (-18))), (18847029, (v12 20 3 0 0 7 30 19 (-18) (-4) (-30) (-25) (-27))), (46837720, (v12 19 7 0 0 13 14 19 (-5) (-6) (-30) (-28) (-24))), (34650079, (v12 13 12 0 0 14 5 16 2 (-4) (-29) (-30) (-4))), (3608800, (v12 3 (-13) 0 0 (-13) 29 (-2) (-16) (-1) 11 20 (-30))), (1011837, (v12 7 (-10) 0 0 (-6) 24 4 (-20) 1 (-2) 5 (-30)))]
private lemma Q2v_amb2_ub_ar0_pos : ∀ cw ∈ Q2v_amb2_ub_ar0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_amb2_ub_ar0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_amb2_ub_ar0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_amb2_ub_ar0 i j == psdSum Q2v_amb2_ub_ar0_ws i j)) = true := by decide +kernel
private def Q2v_amb2_ub_ar1 : Nat → Nat → ℤ
  | 0 => v12 10595770867 (-18587216902) 0 0 2261968537 (-10173219895) 16984313474 0 (-6532346821) (-41279177634) 22151366358 0
  | 1 => v12 (-18587216902) 39975840132 0 0 (-2065309330) 22898359310 (-31769193312) 0 10689048846 80660367780 (-47263618948) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 2261968537 (-2065309330) 0 0 1101499423 (-1337912881) 3035746616 0 (-1471955359) (-7166764626) 2767262310 0
  | 5 => v12 (-10173219895) 22898359310 0 0 (-1337912881) 14984754951 (-17372683456) 0 5299730573 47100290190 (-27821405918) 0
  | 6 => v12 16984313474 (-31769193312) 0 0 3035746616 (-17372683456) 27807943551 0 (-10342692180) (-68086039722) 37638734558 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-6532346821) 10689048846 0 0 (-1471955359) 5299730573 (-10342692180) 0 4224239667 24132455262 (-12584877148) 0
  | 9 => v12 (-41279177634) 80660367780 0 0 (-7166764626) 47100290190 (-68086039722) 0 24132455262 171926484096 (-96530686224) 0
  | 10 => v12 22151366358 (-47263618948) 0 0 2767262310 (-27821405918) 37638734558 0 (-12584877148) (-96530686224) 56265245786 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_amb2_ub_ar1_ws : List (ℤ × (Nat → ℤ)) := [(937101, (v12 4 (-20) 0 0 (-14) 30 17 0 (-12) 14 4 0)), (4417139, (v12 9 (-10) 0 0 3 (-5) 14 0 (-7) (-30) 14 0)), (131528622, (v12 6 (-16) 0 0 0 (-10) 11 0 (-3) (-30) 19 0)), (54879586, (v12 10 (-10) 0 0 4 (-4) 14 0 (-7) (-30) 12 0))]
private lemma Q2v_amb2_ub_ar1_pos : ∀ cw ∈ Q2v_amb2_ub_ar1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_amb2_ub_ar1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_amb2_ub_ar1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_amb2_ub_ar1 i j == psdSum Q2v_amb2_ub_ar1_ws i j)) = true := by decide +kernel
private def Q2v_amb2_ub_rr0 : Nat → Nat → ℤ
  | 0 => v12 79322530 (-244382620) (-244382620) 861754200 (-79322530) 244382620 244382620 (-861754200) 0 0 0 0
  | 1 => v12 (-244382620) 831715480 831715480 (-3009571800) 244382620 (-831715480) (-831715480) 3009571800 0 0 0 0
  | 2 => v12 (-244382620) 831715480 831715480 (-3009571800) 244382620 (-831715480) (-831715480) 3009571800 0 0 0 0
  | 3 => v12 861754200 (-3009571800) (-3009571800) 10957810500 (-861754200) 3009571800 3009571800 (-10957810500) 0 0 0 0
  | 4 => v12 (-79322530) 244382620 244382620 (-861754200) 79322530 (-244382620) (-244382620) 861754200 0 0 0 0
  | 5 => v12 244382620 (-831715480) (-831715480) 3009571800 (-244382620) 831715480 831715480 (-3009571800) 0 0 0 0
  | 6 => v12 244382620 (-831715480) (-831715480) 3009571800 (-244382620) 831715480 831715480 (-3009571800) 0 0 0 0
  | 7 => v12 (-861754200) 3009571800 3009571800 (-10957810500) 861754200 (-3009571800) (-3009571800) 10957810500 0 0 0 0
  | 8 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 9 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 10 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_amb2_ub_rr0_ws : List (ℤ × (Nat → ℤ)) := [(10717195, (v12 2 (-8) (-8) 30 (-2) 8 8 (-30) 0 0 0 0)), (1458150, (v12 5 (-10) (-10) 30 (-5) 10 10 (-30) 0 0 0 0))]
private lemma Q2v_amb2_ub_rr0_pos : ∀ cw ∈ Q2v_amb2_ub_rr0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_amb2_ub_rr0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q2v_amb2_ub_rr0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_amb2_ub_rr0 i j == psdSum Q2v_amb2_ub_rr0_ws i j)) = true := by decide +kernel
private def Q2v_amb2_ub_rr1 : Nat → Nat → ℤ
  | 0 => v12 34948957500 6782087340 6782087340 0 14533044300 16309513500 16309513500 0 (-16494000600) (-22266900810) (-22266900810) 0
  | 1 => v12 6782087340 12433568875 2788643725 0 16309513500 7987436667 (-1657488483) 0 (-7697200280) (-5032928628) (-15749512128) 0
  | 2 => v12 6782087340 2788643725 12433568875 0 16309513500 (-1657488483) 7987436667 0 (-7697200280) (-15749512128) (-5032928628) 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 14533044300 16309513500 16309513500 0 34948957500 6782087340 6782087340 0 (-16494000600) (-22266900810) (-22266900810) 0
  | 5 => v12 16309513500 7987436667 (-1657488483) 0 6782087340 12433568875 2788643725 0 (-7697200280) (-5032928628) (-15749512128) 0
  | 6 => v12 16309513500 (-1657488483) 7987436667 0 6782087340 2788643725 12433568875 0 (-7697200280) (-15749512128) (-5032928628) 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-16494000600) (-7697200280) (-7697200280) 0 (-16494000600) (-7697200280) (-7697200280) 0 10996000400 14844600540 14844600540 0
  | 9 => v12 (-22266900810) (-5032928628) (-15749512128) 0 (-22266900810) (-5032928628) (-15749512128) 0 14844600540 25993868229 14086553229 0
  | 10 => v12 (-22266900810) (-15749512128) (-5032928628) 0 (-22266900810) (-15749512128) (-5032928628) 0 14844600540 14086553229 25993868229 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_amb2_ub_rr1_ws : List (ℤ × (Nat → ℤ)) := [(11342174, (v12 30 (-14) (-14) 0 (-30) 14 14 0 0 0 0 0)), (6615175, (v12 0 27 (-27) 0 0 27 (-27) 0 0 30 (-30) 0)), (27490001, (v12 30 14 14 0 30 14 14 0 (-20) (-27) (-27) 0))]
private lemma Q2v_amb2_ub_rr1_pos : ∀ cw ∈ Q2v_amb2_ub_rr1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_amb2_ub_rr1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_amb2_ub_rr1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_amb2_ub_rr1 i j == psdSum Q2v_amb2_ub_rr1_ws i j)) = true := by decide +kernel
private def Q1w_he_a_amb2_ub : Nat → Nat → ℤ
  | 0 => v6 16743139362 0 7277078466 29351952408 (-22178350536) (-7628665440)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 7277078466 0 12941729068 18366650400 (-12053638375) (-11127423924)
  | 3 => v6 29351952408 0 18366650400 54674509832 (-40263549502) (-17855216144)
  | 4 => v6 (-22178350536) 0 (-12053638375) (-40263549502) 29977634475 12032363710
  | _ => v6 (-7628665440) 0 (-11127423924) (-17855216144) 12032363710 9716703272
private def Q1w_he_a_amb2_ub_ws : List (ℤ × (Nat → ℤ)) := [(2644142, (v6 21 0 (-30) 14 (-19) 22)), (21773223, (v6 12 0 21 30 (-20) (-18))), (38400397, (v6 18 0 5 30 (-23) (-6)))]
private lemma Q1w_he_a_amb2_ub_pos : ∀ cw ∈ Q1w_he_a_amb2_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_he_a_amb2_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_he_a_amb2_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_he_a_amb2_ub i j == psdSum Q1w_he_a_amb2_ub_ws i j)) = true := by decide +kernel
private def Q1w_he_r_amb2_ub : Nat → Nat → ℤ
  | 0 => v6 121468847744 156210807630 121274685992 154269190110 (-162990587892) (-105274095872)
  | 1 => v6 156210807630 251961029397 154269190110 232544854197 (-240962898702) (-103195536618)
  | 2 => v6 121274685992 154269190110 121468847744 156210807630 (-162990587892) (-105274095872)
  | 3 => v6 154269190110 232544854197 156210807630 251961029397 (-240962898702) (-103195536618)
  | 4 => v6 (-162990587892) (-240962898702) (-162990587892) (-240962898702) 243053241588 118015569780
  | _ => v6 (-105274095872) (-103195536618) (-105274095872) (-103195536618) 118015569780 114036326072
private def Q1w_he_r_amb2_ub_ws : List (ℤ × (Nat → ℤ)) := [(10786764, (v6 3 30 (-3) (-30) 0 0)), (50468108, (v6 11 (-14) 11 (-14) 6 (-30))), (150427069, (v6 22 29 22 29 (-30) (-18))), (117613364, (v6 19 30 19 30 (-30) (-13)))]
private lemma Q1w_he_r_amb2_ub_pos : ∀ cw ∈ Q1w_he_r_amb2_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_he_r_amb2_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_he_r_amb2_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_he_r_amb2_ub i j == psdSum Q1w_he_r_amb2_ub_ws i j)) = true := by decide +kernel
private def Q1w_abub_a_amb2_ub : Nat → Nat → ℤ
  | 0 => v6 96830400 0 48348686 39612172 (-49299266) (-133248570)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 48348686 0 27513951 22367438 (-28369473) (-61042581)
  | 3 => v6 39612172 0 22367438 18214460 (-23064530) (-50264106)
  | 4 => v6 (-49299266) 0 (-28369473) (-23064530) 29288367 61707987
  | _ => v6 (-133248570) 0 (-61042581) (-50264106) 61707987 192347163
private def Q1w_abub_a_amb2_ub_ws : List (ℤ × (Nat → ℤ)) := [(48938, (v6 23 0 13 10 (-13) (-30))), (15843, (v6 30 0 27 22 (-29) (-21))), (157018, (v6 19 0 7 6 (-7) (-30)))]
private lemma Q1w_abub_a_amb2_ub_pos : ∀ cw ∈ Q1w_abub_a_amb2_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_abub_a_amb2_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_abub_a_amb2_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_abub_a_amb2_ub i j == psdSum Q1w_abub_a_amb2_ub_ws i j)) = true := by decide +kernel
private def Q1w_abub_r_amb2_ub : Nat → Nat → ℤ
  | 0 => v6 114766277 158151645 114766277 158151645 (-134196314) (-86285652)
  | 1 => v6 158151645 268447275 158151645 268447275 (-206586060) (-82863630)
  | 2 => v6 114766277 158151645 114766277 158151645 (-134196314) (-86285652)
  | 3 => v6 158151645 268447275 158151645 268447275 (-206586060) (-82863630)
  | 4 => v6 (-134196314) (-206586060) (-134196314) (-206586060) 166204234 85440582
  | _ => v6 (-86285652) (-82863630) (-86285652) (-82863630) 85440582 90594486
private def Q1w_abub_r_amb2_ub_ws : List (ℤ × (Nat → ℤ)) := [(35299, (v6 11 (-15) 11 (-15) 0 (-30))), (245694, (v6 21 30 21 30 (-25) (-15))), (43756, (v6 7 30 7 30 (-17) 9))]
private lemma Q1w_abub_r_amb2_ub_pos : ∀ cw ∈ Q1w_abub_r_amb2_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_abub_r_amb2_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_abub_r_amb2_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_abub_r_amb2_ub i j == psdSum Q1w_abub_r_amb2_ub_ws i j)) = true := by decide +kernel
private def Q1w_cbv0_a_amb2_ub : Nat → Nat → ℤ
  | 0 => v6 10563348672 0 17605581120 13497612192 (-16431875712) (-2347410816)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 17605581120 0 29342635200 22496020320 (-27386459520) (-3912351360)
  | 3 => v6 13497612192 0 22496020320 17246948912 (-20996285632) (-2999469376)
  | 4 => v6 (-16431875712) 0 (-27386459520) (-20996285632) 25560695552 3651527936
  | _ => v6 (-2347410816) 0 (-3912351360) (-2999469376) 3651527936 521646848
private def Q1w_cbv0_a_amb2_ub_ws : List (ℤ × (Nat → ℤ)) := [(32602928, (v6 18 0 30 23 (-28) (-4)))]
private lemma Q1w_cbv0_a_amb2_ub_pos : ∀ cw ∈ Q1w_cbv0_a_amb2_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_cbv0_a_amb2_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_cbv0_a_amb2_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_cbv0_a_amb2_ub i j == psdSum Q1w_cbv0_a_amb2_ub_ws i j)) = true := by decide +kernel
private def Q1w_cbv0_r_amb2_ub : Nat → Nat → ℤ
  | 0 => v6 4482020880 18359142840 8989112976 14508680592 (-12077211708) 7813890864
  | 1 => v6 18359142840 80483519700 38813321520 63047063160 (-52439053410) 35720160840
  | 2 => v6 8989112976 38813321520 18938723064 30336122496 (-25373628312) 16818471360
  | 3 => v6 14508680592 63047063160 30336122496 49544482128 (-41102732748) 28040227632
  | 4 => v6 (-12077211708) (-52439053410) (-25373628312) (-41102732748) 34218228501 (-23091673140)
  | _ => v6 7813890864 35720160840 16818471360 28040227632 (-23091673140) 16639232976
private def Q1w_cbv0_r_amb2_ub_ws : List (ℤ × (Nat → ℤ)) := [(63566724, (v6 8 30 15 24 (-20) 12)), (14694804, (v6 4 30 11 24 (-18) 20)), (11164605, (v6 4 30 16 20 (-19) 12))]
private lemma Q1w_cbv0_r_amb2_ub_pos : ∀ cw ∈ Q1w_cbv0_r_amb2_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_cbv0_r_amb2_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_cbv0_r_amb2_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_cbv0_r_amb2_ub i j == psdSum Q1w_cbv0_r_amb2_ub_ws i j)) = true := by decide +kernel
private def Q1w_d0_r_amb2_ub : Nat → Nat → ℤ
  | 0 => v6 427382892 (-166204458) 427382892 (-166204458) (-189947952) (-712304820)
  | 1 => v6 (-166204458) 64635067 (-166204458) 64635067 73868648 277007430
  | 2 => v6 427382892 (-166204458) 427382892 (-166204458) (-189947952) (-712304820)
  | 3 => v6 (-166204458) 64635067 (-166204458) 64635067 73868648 277007430
  | 4 => v6 (-189947952) 73868648 (-189947952) 73868648 84421312 316579920
  | _ => v6 (-712304820) 277007430 (-712304820) 277007430 316579920 1187174700
private def Q1w_d0_r_amb2_ub_ws : List (ℤ × (Nat → ℤ)) := [(1319083, (v6 18 (-7) 18 (-7) (-8) (-30)))]
private lemma Q1w_d0_r_amb2_ub_pos : ∀ cw ∈ Q1w_d0_r_amb2_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_d0_r_amb2_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_d0_r_amb2_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_d0_r_amb2_ub i j == psdSum Q1w_d0_r_amb2_ub_ws i j)) = true := by decide +kernel
private def Q1w_bsubd_a_amb2_ub : Nat → Nat → ℤ
  | 0 => v6 344222494032 0 (-111195414750) (-144636633874) (-51053709162) (-31372347354)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-111195414750) 0 332735108825 248695222760 (-186606565591) (-73676473440)
  | 3 => v6 (-144636633874) 0 248695222760 222402722765 (-116204608010) (-65546811523)
  | 4 => v6 (-51053709162) 0 (-186606565591) (-116204608010) 146575060042 61402260037
  | _ => v6 (-31372347354) 0 (-73676473440) (-65546811523) 61402260037 47118164696
private def Q1w_bsubd_a_amb2_ub_ws : List (ℤ × (Nat → ℤ)) := [(16398845, (v6 6 0 (-15) 24 9 (-30))), (36671378, (v6 30 0 13 1 (-20) (-6))), (111224654, (v6 23 0 (-30) (-24) 12 4)), (175685002, (v6 1 0 30 23 (-21) (-10))), (14887362, (v6 30 0 (-29) (-18) 9 (-1))), (137147829, (v6 30 0 6 (-2) (-15) (-9))), (125476568, (v6 30 0 (-18) (-20) 1 2)), (7241349, (v6 16 0 30 7 (-26) (-3)))]
private lemma Q1w_bsubd_a_amb2_ub_pos : ∀ cw ∈ Q1w_bsubd_a_amb2_ub_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_bsubd_a_amb2_ub_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_bsubd_a_amb2_ub_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_bsubd_a_amb2_ub i j == psdSum Q1w_bsubd_a_amb2_ub_ws i j)) = true := by decide +kernel
private def cert_amb2_ub (g : R4) : ℤ :=
  term_target_amb2_ub 1000000 g +
  term_he_c 622753355 .r .r .r true false false g +
  term_dAb_c 137283661295 .a .b false true true g +
  term_dAb_c 59583872282 .a .r false true true g +
  term_cb3_012_c 47474367248 .a .b .r g +
  term_cb3_v01_c 23541210495 .a .r .b false false g +
  term_cb3_v01_c 11088719212 .a .r .b true false g +
  term_cb3_v01_c 41892929398 .a .r .b false true g +
  term_cb3_v01_c 168289534383 .a .r .r true true g +
  term_cb3_v01_c 45761796240 .r .r .b false false g +
  term_cb3_v01_c 203962584637 .r .r .b true false g +
  term_cb3_v01_c 79475153374 .r .r .r true false g +
  term_cb3_v01_c 124822570747 .r .r .r true true g +
  term_f4_Vv0_Q0_c 8738221017 .r .r true g +
  term_f4_R01_Q0_c 2561339799 .a .b g +
  term_f4_Rv01_Q0_c 895892802 .a .a g +
  term_f4_Rv01_Q0_c 3069417512 .a .r g +
  term_f4_Rv01_Q0_c 1563704047 .r .r g +
  term_e_lo_c 7757592 12500 2799 .a .a false g +
  term_e_lo_c 2840103 12500 2799 .a .b false g +
  term_e_hi_c 2325095 10000 2267 .a .b true g +
  term_e_lo_c 110596 12500 2799 .a .r true g +
  term_e_lo_c 230254 12500 2799 .r .r true g +
  term_fcut_xR1_A_c 4517780341 .b g +
  term_fcut_xR1_A_c 40052827 .r g +
  term_Q0v Q0v_amb2_ub g +
  term_Q2v_all Q2v_amb2_ub_aa0 Q2v_amb2_ub_ab0 Q2v_amb2_ub_ab1 Q2v_amb2_ub_ar0 Q2v_amb2_ub_ar1 Q2v_amb2_ub_rr0 Q2v_amb2_ub_rr1 g +
  term_Q1w_he .a Q1w_he_a_amb2_ub g +
  term_Q1w_he .r Q1w_he_r_amb2_ub g +
  term_Q1w_abub 1267 2500 .a Q1w_abub_a_amb2_ub g +
  term_Q1w_abub 1267 2500 .r Q1w_abub_r_amb2_ub g +
  term_Q1w_cbv0 .a Q1w_cbv0_a_amb2_ub g +
  term_Q1w_cbv0 .r Q1w_cbv0_r_amb2_ub g +
  term_Q1w_d0_frac 7 20 .r Q1w_d0_r_amb2_ub g +
  term_Q1w_bsubd Q1w_bsubd_a_amb2_ub g

private theorem cert_amb2_ub_neg : allCanons.all (fun g => isNegInt (symEval cert_amb2_ub g)) = true := by decide +kernel

private lemma sum_cert_amb2_ub_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα5 : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hα_frac : ∀ I : Set V, G.IsIndepSet I → 20 * I.ncard < 7 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ))
    (he_lo : 11196 * Fintype.card V ^ 2 < 100000 * G.edgeSet.ncard)
    (he_hi : 100000 * G.edgeSet.ncard < 11335 * Fintype.card V ^ 2)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hab_ub : 10000 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 5068 * Fintype.card V)
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (heR_hi : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 22 * Fintype.card V ^ 2)
    (htgt : 39 * (Fintype.card V : ℤ) ^ 2 ≤ 10000 * (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2) :
    0 ≤ ∑ f : Fin 4 → V, cert_amb2_ub (ofVerts G u v f) := by
  dsimp only [cert_amb2_ub]
  exact (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum_target_amb2_ub_nonneg G hTF u v huv 1000000 (by norm_num) htgt)
    (sum_term_he_c_nonneg G hTF u v huv hcov 622753355 (by norm_num) .r .r .r true false false))
    (sum_term_dAb_c_nonneg G hTF u v huv hmax 137283661295 (by norm_num) .a .b false true true))
    (sum_term_dAb_c_nonneg G hTF u v huv hmax 59583872282 (by norm_num) .a .r false true true))
    (sum_term_cb3_012_c_nonneg G hB3 u v 47474367248 (by norm_num) .a .b .r))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 23541210495 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 11088719212 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 41892929398 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false true))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 168289534383 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) true true))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 45761796240 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 203962584637 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 79475153374 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 124822570747 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true true))
    (sum_term_f4_Vv0_Q0_c_nonneg G hTF hB hQ0 u v huv 8738221017 (by norm_num) .r (by intro h; cases h) .r true))
    (sum_term_f4_R01_Q0_c_nonneg G hB hQ0 u v 2561339799 (by norm_num) .a .b))
    (sum_term_f4_Rv01_Q0_c_nonneg G hTF hB3 hQ0 u v huv 895892802 (by norm_num) .a .a (by intro h; cases h) (by intro h; cases h)))
    (sum_term_f4_Rv01_Q0_c_nonneg G hTF hB3 hQ0 u v huv 3069417512 (by norm_num) .a .r (by intro h; cases h) (by intro h; cases h)))
    (sum_term_f4_Rv01_Q0_c_nonneg G hTF hB3 hQ0 u v huv 1563704047 (by norm_num) .r .r (by intro h; cases h) (by intro h; cases h)))
    (sum_term_e_lo_c_nonneg G u v 7757592 (by norm_num) 12500 2799 (by have h := he_lo; zify at h; linarith only [h]) .a .a false))
    (sum_term_e_lo_c_nonneg G u v 2840103 (by norm_num) 12500 2799 (by have h := he_lo; zify at h; linarith only [h]) .a .b false))
    (sum_term_e_hi_c_nonneg G u v 2325095 (by norm_num) 10000 2267 (by have h := he_hi; zify at h; linarith only [h]) .a .b true))
    (sum_term_e_lo_c_nonneg G u v 110596 (by norm_num) 12500 2799 (by have h := he_lo; zify at h; linarith only [h]) .a .r true))
    (sum_term_e_lo_c_nonneg G u v 230254 (by norm_num) 12500 2799 (by have h := he_lo; zify at h; linarith only [h]) .r .r true))
    (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα5 u v huv hcov 4517780341 (by norm_num) .b))
    (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα5 u v huv hcov 40052827 (by norm_num) .r))
    (sum_term_Q0v_nonneg G u v Q0v_amb2_ub Q0v_amb2_ub_ws Q0v_amb2_ub_pos Q0v_amb2_ub_eq))
    (sum_term_Q2v_all_nonneg G u v Q2v_amb2_ub_aa0 Q2v_amb2_ub_ab0 Q2v_amb2_ub_ab1 Q2v_amb2_ub_ar0 Q2v_amb2_ub_ar1 Q2v_amb2_ub_rr0 Q2v_amb2_ub_rr1 (Q2v_psd_nonneg G u v Q2v_amb2_ub_aa0 Q2v_amb2_ub_aa0_ws Q2v_amb2_ub_aa0_pos Q2v_amb2_ub_aa0_eq) (Q2v_psd_nonneg G u v Q2v_amb2_ub_ab0 Q2v_amb2_ub_ab0_ws Q2v_amb2_ub_ab0_pos Q2v_amb2_ub_ab0_eq) (Q2v_psd_nonneg G u v Q2v_amb2_ub_ab1 Q2v_amb2_ub_ab1_ws Q2v_amb2_ub_ab1_pos Q2v_amb2_ub_ab1_eq) (Q2v_psd_nonneg G u v Q2v_amb2_ub_ar0 Q2v_amb2_ub_ar0_ws Q2v_amb2_ub_ar0_pos Q2v_amb2_ub_ar0_eq) (Q2v_psd_nonneg G u v Q2v_amb2_ub_ar1 Q2v_amb2_ub_ar1_ws Q2v_amb2_ub_ar1_pos Q2v_amb2_ub_ar1_eq) (Q2v_psd_nonneg G u v Q2v_amb2_ub_rr0 Q2v_amb2_ub_rr0_ws Q2v_amb2_ub_rr0_pos Q2v_amb2_ub_rr0_eq) (Q2v_psd_nonneg G u v Q2v_amb2_ub_rr1 Q2v_amb2_ub_rr1_ws Q2v_amb2_ub_rr1_pos Q2v_amb2_ub_rr1_eq)))
    (sum_term_Q1w_he_nonneg G hTF u v huv hcov .a Q1w_he_a_amb2_ub Q1w_he_a_amb2_ub_ws Q1w_he_a_amb2_ub_pos Q1w_he_a_amb2_ub_eq))
    (sum_term_Q1w_he_nonneg G hTF u v huv hcov .r Q1w_he_r_amb2_ub Q1w_he_r_amb2_ub_ws Q1w_he_r_amb2_ub_pos Q1w_he_r_amb2_ub_eq))
    (sum_term_Q1w_abub_nonneg G hTF u v huv 1267 2500 (by omega) .a Q1w_abub_a_amb2_ub Q1w_abub_a_amb2_ub_ws Q1w_abub_a_amb2_ub_pos Q1w_abub_a_amb2_ub_eq))
    (sum_term_Q1w_abub_nonneg G hTF u v huv 1267 2500 (by omega) .r Q1w_abub_r_amb2_ub Q1w_abub_r_amb2_ub_ws Q1w_abub_r_amb2_ub_pos Q1w_abub_r_amb2_ub_eq))
    (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .a (by intro h; cases h) Q1w_cbv0_a_amb2_ub Q1w_cbv0_a_amb2_ub_ws Q1w_cbv0_a_amb2_ub_pos Q1w_cbv0_a_amb2_ub_eq))
    (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .r (by intro h; cases h) Q1w_cbv0_r_amb2_ub Q1w_cbv0_r_amb2_ub_ws Q1w_cbv0_r_amb2_ub_pos Q1w_cbv0_r_amb2_ub_eq))
    (sum_term_Q1w_d0_frac_nonneg G hTF u v 7 20 (fun x => by have := hα_frac (G.neighborSet x) (neighborSet_isIndep G hTF x); omega) .r Q1w_d0_r_amb2_ub Q1w_d0_r_amb2_ub_ws Q1w_d0_r_amb2_ub_pos Q1w_d0_r_amb2_ub_eq))
    (sum_term_Q1w_bsubd_nonneg G hTF u v huv hmax Q1w_bsubd_a_amb2_ub Q1w_bsubd_a_amb2_ub_ws Q1w_bsubd_a_amb2_ub_pos Q1w_bsubd_a_amb2_ub_eq))

private theorem bound_amb2_ub {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα5 : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hα_frac : ∀ I : Set V, G.IsIndepSet I → 20 * I.ncard < 7 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ))
    (he_lo : 11196 * Fintype.card V ^ 2 < 100000 * G.edgeSet.ncard)
    (he_hi : 100000 * G.edgeSet.ncard < 11335 * Fintype.card V ^ 2)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hab_ub : 10000 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 5068 * Fintype.card V)
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (heR_hi : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 22 * Fintype.card V ^ 2) :
    10000 * (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 < 39 * (Fintype.card V : ℤ) ^ 2 := by
  by_contra htgt; push Not at htgt
  have hmax' : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet v).ncard + (G.neighborSet u).ncard :=
    fun x y hxy => by have := hmax x y hxy; omega
  have heR_hi' : 1000 * (G.induce (Set.univ \ (G.neighborSet v ∪ G.neighborSet u))).edgeSet.ncard < 22 * Fintype.card V ^ 2 := by
    rwa [Set.union_comm]
  have htgt' : 39 * (Fintype.card V : ℤ) ^ 2 ≤ 10000 * (((G.neighborSet v).ncard : ℤ) - ((G.neighborSet u).ncard : ℤ)) ^ 2 := by
    have : (((G.neighborSet v).ncard : ℤ) - ((G.neighborSet u).ncard : ℤ)) ^ 2 =
           (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 := by ring
    linarith
  exact flagR4_refute G hTF hn u v huv cert_amb2_ub
    (sum_cert_amb2_ub_nonneg G hTF hH hα5 hα_frac hB hB3 hQ0 he_lo he_hi u v huv hcov hab_ub hmax heR_hi htgt)
    (sum_cert_amb2_ub_nonneg G hTF hH hα5 hα_frac hB hB3 hQ0 he_lo he_hi v u huv.symm (by omega) (by omega) hmax' heR_hi' htgt')
    cert_amb2_ub_neg

/- ### Certificate `comboA` -/

private def Q0v_comboA : Nat → Nat → ℤ
  | 0 => v16 652873006359 (-179043663358) 257391127186 (-45748769674) (-472204875386) (-179043663358) 257391127186 (-110653542669) 61330253434 345334318814 (-45748769674) (-472204875386) 61330253434 345334318814 (-74182794096) (-349723723508)
  | 1 => v16 (-179043663358) 609490196828 23179194638 170352388192 (-82611791696) 609490196828 23179194638 (-179043663358) 170352388192 (-82611791696) 170352388192 (-82611791696) 170352388192 (-82611791696) (-276878744232) (-407140735276)
  | 2 => v16 257391127186 23179194638 339722609653 73076476989 (-116503351029) 23179194638 339722609653 257391127186 73076476989 (-116503351029) 73076476989 (-116503351029) 73076476989 (-116503351029) (-191629551581) (-589966813714)
  | 3 => v16 (-45748769674) 170352388192 73076476989 77599596597 8791249146 170352388192 73076476989 61330253434 53612439185 (-92853706654) 77599596597 8791249146 53612439185 (-92853706654) (-124837357136) (-240003806528)
  | 4 => v16 (-472204875386) (-82611791696) (-116503351029) 8791249146 501494486850 (-82611791696) (-116503351029) 345334318814 (-92853706654) (-393393283150) 8791249146 501494486850 (-92853706654) (-393393283150) 89708029756 241922858776
  | 5 => v16 (-179043663358) 609490196828 23179194638 170352388192 (-82611791696) 609490196828 23179194638 (-179043663358) 170352388192 (-82611791696) 170352388192 (-82611791696) 170352388192 (-82611791696) (-276878744232) (-407140735276)
  | 6 => v16 257391127186 23179194638 339722609653 73076476989 (-116503351029) 23179194638 339722609653 257391127186 73076476989 (-116503351029) 73076476989 (-116503351029) 73076476989 (-116503351029) (-191629551581) (-589966813714)
  | 7 => v16 (-110653542669) (-179043663358) 257391127186 61330253434 345334318814 (-179043663358) 257391127186 652873006359 (-45748769674) (-472204875386) 61330253434 345334318814 (-45748769674) (-472204875386) (-74182794096) (-349723723508)
  | 8 => v16 61330253434 170352388192 73076476989 53612439185 (-92853706654) 170352388192 73076476989 (-45748769674) 77599596597 8791249146 53612439185 (-92853706654) 77599596597 8791249146 (-124837357136) (-240003806528)
  | 9 => v16 345334318814 (-82611791696) (-116503351029) (-92853706654) (-393393283150) (-82611791696) (-116503351029) (-472204875386) 8791249146 501494486850 (-92853706654) (-393393283150) 8791249146 501494486850 89708029756 241922858776
  | 10 => v16 (-45748769674) 170352388192 73076476989 77599596597 8791249146 170352388192 73076476989 61330253434 53612439185 (-92853706654) 77599596597 8791249146 53612439185 (-92853706654) (-124837357136) (-240003806528)
  | 11 => v16 (-472204875386) (-82611791696) (-116503351029) 8791249146 501494486850 (-82611791696) (-116503351029) 345334318814 (-92853706654) (-393393283150) 8791249146 501494486850 (-92853706654) (-393393283150) 89708029756 241922858776
  | 12 => v16 61330253434 170352388192 73076476989 53612439185 (-92853706654) 170352388192 73076476989 (-45748769674) 77599596597 8791249146 53612439185 (-92853706654) 77599596597 8791249146 (-124837357136) (-240003806528)
  | 13 => v16 345334318814 (-82611791696) (-116503351029) (-92853706654) (-393393283150) (-82611791696) (-116503351029) (-472204875386) 8791249146 501494486850 (-92853706654) (-393393283150) 8791249146 501494486850 89708029756 241922858776
  | 14 => v16 (-74182794096) (-276878744232) (-191629551581) (-124837357136) 89708029756 (-276878744232) (-191629551581) (-74182794096) (-124837357136) 89708029756 (-124837357136) 89708029756 (-124837357136) 89708029756 251450221426 524013278270
  | _ => v16 (-349723723508) (-407140735276) (-589966813714) (-240003806528) 241922858776 (-407140735276) (-589966813714) (-349723723508) (-240003806528) 241922858776 (-240003806528) 241922858776 (-240003806528) 241922858776 524013278270 1287507906415
private def Q0v_comboA_ws : List (ℤ × (Nat → ℤ)) := [(165438886, (v16 47 0 0 (-7) (-50) 0 0 (-47) 7 50 (-7) (-50) 7 50 0 0)), (11593160, (v16 37 0 0 5 (-50) 0 0 (-37) (-5) 50 5 (-50) (-5) 50 0 0)), (41201089, (v16 3 (-34) (-18) (-16) 2 (-34) (-18) 3 (-16) 2 (-16) 2 (-16) 2 32 50)), (1945508, (v16 15 0 0 (-43) 50 0 0 (-15) 43 (-50) (-43) 50 43 (-50) 0 0)), (112255401, (v16 28 (-50) 13 (-9) 5 (-50) 13 28 (-9) 5 (-9) 5 (-9) 5 9 4)), (77751165, (v16 8 (-50) (-2) (-17) 5 (-50) (-2) 8 (-17) 5 (-17) 5 (-17) 5 31 44)), (102174256, (v16 23 1 20 9 (-6) 1 20 23 9 (-6) 9 (-6) 9 (-6) (-22) (-50))), (296562321, (v16 16 12 28 7 (-12) 12 28 16 7 (-12) 7 (-12) 7 (-12) (-16) (-50))), (19113791, (v16 50 (-48) 42 (-6) (-12) (-48) 42 50 (-6) (-12) (-6) (-12) (-6) (-12) 2 (-43)))]
private lemma Q0v_comboA_pos : ∀ cw ∈ Q0v_comboA_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q0v_comboA_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q0v_comboA_eq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q0v_comboA i j == psdSum Q0v_comboA_ws i j)) = true := by decide +kernel
private def Q2v_comboA_aa0 : Nat → Nat → ℤ
  | 0 => v12 1286759029639 0 0 0 (-776188700365) 696960947475 696960947475 (-428009740933) (-131988794062) (-1463066207050) (-1463066207050) (-164006038926)
  | 1 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-776188700365) 0 0 0 477724496119 (-416440710021) (-416440710021) 266613363919 73408549822 882208435750 882208435750 93598795710
  | 5 => v12 696960947475 0 0 0 (-416440710021) 379177330389 379177330389 (-228346846101) (-74048236368) (-792606684750) (-792606684750) (-91035576300)
  | 6 => v12 696960947475 0 0 0 (-416440710021) 379177330389 379177330389 (-228346846101) (-74048236368) (-792606684750) (-792606684750) (-91035576300)
  | 7 => v12 (-428009740933) 0 0 0 266613363919 (-228346846101) (-228346846101) 149947511815 38308687366 486394241350 486394241350 49766957382
  | 8 => v12 (-131988794062) 0 0 0 73408549822 (-74048236368) (-74048236368) 38308687366 17668811782 150260766400 150260766400 20353911438
  | 9 => v12 (-1463066207050) 0 0 0 882208435750 (-792606684750) (-792606684750) 486394241350 150260766400 1663552022500 1663552022500 186643999200
  | 10 => v12 (-1463066207050) 0 0 0 882208435750 (-792606684750) (-792606684750) 486394241350 150260766400 1663552022500 1663552022500 186643999200
  | _ => v12 (-164006038926) 0 0 0 93598795710 (-91035576300) (-91035576300) 49766957382 20353911438 186643999200 186643999200 23925546354
private def Q2v_comboA_aa0_ws : List (ℤ × (Nat → ℤ)) := [(568794052, (v12 44 0 0 0 (-26) 24 24 (-14) (-5) (-50) (-50) (-6))), (79435302, (v12 44 0 0 0 (-34) 21 21 (-22) 1 (-50) (-50) (-1))), (17191455, (v12 43 0 0 0 (-9) 31 31 (-1) (-14) (-50) (-50) (-14)))]
private lemma Q2v_comboA_aa0_pos : ∀ cw ∈ Q2v_comboA_aa0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_comboA_aa0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_comboA_aa0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_comboA_aa0 i j == psdSum Q2v_comboA_aa0_ws i j)) = true := by decide +kernel
private def Q2v_comboA_ab0 : Nat → Nat → ℤ
  | 0 => v12 55282137906 109897148442 0 0 55282137906 0 109897148442 0 (-121478621222) 60032623742 60032623742 (-158197554724)
  | 1 => v12 109897148442 302636457450 0 0 109897148442 0 302636457450 0 (-353096655018) 319092531222 319092531222 (-482156810988)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 55282137906 109897148442 0 0 55282137906 0 109897148442 0 (-121478621222) 60032623742 60032623742 (-158197554724)
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 109897148442 302636457450 0 0 109897148442 0 302636457450 0 (-353096655018) 319092531222 319092531222 (-482156810988)
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-121478621222) (-353096655018) 0 0 (-121478621222) 0 (-353096655018) 0 414938077891 (-396847123559) (-396847123559) 570035750722
  | 9 => v12 60032623742 319092531222 0 0 60032623742 0 319092531222 0 (-396847123559) 539611629897 539611629897 (-570171679650)
  | 10 => v12 60032623742 319092531222 0 0 60032623742 0 319092531222 0 (-396847123559) 539611629897 539611629897 (-570171679650)
  | _ => v12 (-158197554724) (-482156810988) 0 0 (-158197554724) 0 (-482156810988) 0 570035750722 (-570171679650) (-570171679650) 787296915852
private def Q2v_comboA_ab0_ws : List (ℤ × (Nat → ℤ)) := [(15753978, (v12 9 33 0 0 9 0 33 0 (-39) 41 41 (-50))), (196257322, (v12 2 24 0 0 2 0 24 0 (-31) 50 50 (-46))), (133052591, (v12 20 36 0 0 20 0 36 0 (-39) 13 13 (-50)))]
private lemma Q2v_comboA_ab0_pos : ∀ cw ∈ Q2v_comboA_ab0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_comboA_ab0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_comboA_ab0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_comboA_ab0 i j == psdSum Q2v_comboA_ab0_ws i j)) = true := by decide +kernel
private def Q2v_comboA_ab1 : Nat → Nat → ℤ
  | 0 => v12 750766913266 (-131975773966) 0 0 (-695651521734) 0 53526712634 0 72928134750 (-63467989948) (-60484921348) 0
  | 1 => v12 (-131975773966) 409045770850 0 0 53526712634 0 384399017578 0 (-634392445850) 279728739276 279132125556 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-695651521734) 53526712634 0 0 750766913266 0 (-131975773966) 0 72928134750 (-60484921348) (-63467989948) 0
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 53526712634 384399017578 0 0 (-131975773966) 0 409045770850 0 (-634392445850) 279132125556 279728739276 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 72928134750 (-634392445850) 0 0 72928134750 0 (-634392445850) 0 1019196292250 (-461835485800) (-461835485800) 0
  | 9 => v12 (-63467989948) 279728739276 0 0 (-60484921348) 0 279132125556 0 (-461835485800) 246784897408 246725236036 0
  | 10 => v12 (-60484921348) 279132125556 0 0 (-63467989948) 0 279728739276 0 (-461835485800) 246725236036 246784897408 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_comboA_ab1_ws : List (ℤ × (Nat → ℤ)) := [(259453001, (v12 50 (-6) 0 0 (-50) 0 6 0 0 0 0 0)), (331682508, (v12 3 (-31) 0 0 3 0 (-31) 0 50 (-22) (-22) 0)), (28924210, (v12 29 (-15) 0 0 29 0 (-15) 0 35 (-50) (-50) 0)), (29830686, (v12 50 (-10) 0 0 (-50) 0 10 0 0 (-1) 1 0)), (61823146, (v12 2 34 0 0 2 0 34 0 (-50) 15 15 0))]
private lemma Q2v_comboA_ab1_pos : ∀ cw ∈ Q2v_comboA_ab1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_comboA_ab1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_comboA_ab1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_comboA_ab1 i j == psdSum Q2v_comboA_ab1_ws i j)) = true := by decide +kernel
private def Q2v_comboA_ar0 : Nat → Nat → ℤ
  | 0 => v12 151897346993 (-445822536286) 0 0 (-379463417841) 64678550519 (-44308331589) (-912062898550) 346136848239 (-267392899944) (-63332840876) (-394246297364)
  | 1 => v12 (-445822536286) 1777102645181 0 0 1482658281258 (-184052926882) 262180497174 3388906660550 (-1369982625801) 878264005302 132468846838 1339193416426
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-379463417841) 1482658281258 0 0 1239997230446 (-154356340054) 217400651402 2841549278400 (-1144481950765) 741147839279 116187578621 1125483333020
  | 5 => v12 64678550519 (-184052926882) 0 0 (-154356340054) 32787801121 (-12807714208) (-374288282350) 140962781930 (-112872328621) (-27126484404) (-170376321300)
  | 6 => v12 (-44308331589) 262180497174 0 0 217400651402 (-12807714208) 54723070706 470985158700 (-202506177979) 103580635823 3402439127 161718643844
  | 7 => v12 (-912062898550) 3388906660550 0 0 2841549278400 (-374288282350) 470985158700 6563780465000 (-2618447389050) 1747671938850 299838660400 2639277232300
  | 8 => v12 346136848239 (-1369982625801) 0 0 (-1144481950765) 140962781930 (-202506177979) (-2618447389050) 1057101760073 (-679919814160) (-104194032205) (-1034114002258)
  | 9 => v12 (-267392899944) 878264005302 0 0 741147839279 (-112872328621) 103580635823 1747671938850 (-679919814160) 489875291561 101184812279 730945441340
  | 10 => v12 (-63332840876) 132468846838 0 0 116187578621 (-27126484404) 3402439127 299838660400 (-104194032205) 101184812279 32798696116 143492007460
  | _ => v12 (-394246297364) 1339193416426 0 0 1125483333020 (-170376321300) 161718643844 2639277232300 (-1034114002258) 730945441340 143492007460 1098773437108
private def Q2v_comboA_ar0_ws : List (ℤ × (Nat → ℤ)) := [(1402193809, (v12 7 (-26) 0 0 (-22) 3 (-4) (-50) 20 (-13) (-2) (-20))), (788986585, (v12 4 (-29) 0 0 (-23) 2 (-5) (-50) 22 (-11) 0 (-18))), (170121105, (v12 17 (-17) 0 0 (-15) 10 7 (-50) 13 (-24) (-11) (-34))), (264210687, (v12 9 (-21) 0 0 (-20) 0 (-4) (-50) 18 (-15) (-5) (-18)))]
private lemma Q2v_comboA_ar0_pos : ∀ cw ∈ Q2v_comboA_ar0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_comboA_ar0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_comboA_ar0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_comboA_ar0 i j == psdSum Q2v_comboA_ar0_ws i j)) = true := by decide +kernel
private def Q2v_comboA_ar1 : Nat → Nat → ℤ
  | 0 => v12 100637865232 488509057968 0 0 363912032164 451927296180 50661877112 0 (-163322190692) 224977682664 (-626843254600) 0
  | 1 => v12 488509057968 2375530141653 0 0 1768294685445 2195618651658 245226205056 0 (-793219921653) 1095015757122 (-3047108636850) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 363912032164 1768294685445 0 0 1316705486014 1635010626987 182899113446 0 (-590767616414) 814793908572 (-2268555842500) 0
  | 5 => v12 451927296180 2195618651658 0 0 1635010626987 2030293400589 227192532534 0 (-733613803515) 1011613657518 (-2816865073350) 0
  | 6 => v12 50661877112 245226205056 0 0 182899113446 227192532534 25616725636 0 (-82146933382) 112774628412 (-314850562700) 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-163322190692) (-793219921653) 0 0 (-590767616414) (-733613803515) (-82146933382) 0 265094911102 (-365410117404) 1017727204100 0
  | 9 => v12 224977682664 1095015757122 0 0 814793908572 1011613657518 112774628412 0 (-365410117404) 504985190904 (-1404324347400) 0
  | 10 => v12 (-626843254600) (-3047108636850) 0 0 (-2268555842500) (-2816865073350) (-314850562700) 0 1017727204100 (-1404324347400) 3908839495000 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_comboA_ar1_ws : List (ℤ × (Nat → ℤ)) := [(1556391121, (v12 8 39 0 0 29 36 4 0 (-13) 18 (-50) 0)), (7144677, (v12 12 34 0 0 33 43 10 0 (-17) 10 (-50) 0))]
private lemma Q2v_comboA_ar1_pos : ∀ cw ∈ Q2v_comboA_ar1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_comboA_ar1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q2v_comboA_ar1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_comboA_ar1 i j == psdSum Q2v_comboA_ar1_ws i j)) = true := by decide +kernel
private def Q2v_comboA_rr0 : Nat → Nat → ℤ
  | 0 => v12 296159088382 (-26583928032) (-26583928032) 107931065828 150804756862 100601112048 100601112048 (-194890458172) (-37008592008) (-392796670900) (-392796670900) (-385422975982)
  | 1 => v12 (-26583928032) 70222190472 70222190472 (-128098097583) 100601112048 (-41064719598) (-41064719598) 136870735917 (-14578735437) (-58195658850) (-58195658850) (-56670066798)
  | 2 => v12 (-26583928032) 70222190472 70222190472 (-128098097583) 100601112048 (-41064719598) (-41064719598) 136870735917 (-14578735437) (-58195658850) (-58195658850) (-56670066798)
  | 3 => v12 107931065828 (-128098097583) (-128098097583) 339785461897 (-194890458172) 136870735917 136870735917 (-291092713103) (-4386319167) 85815359650 85815359650 84798298282
  | 4 => v12 150804756862 100601112048 100601112048 (-194890458172) 296159088382 (-26583928032) (-26583928032) 107931065828 (-37008592008) (-392796670900) (-392796670900) (-385422975982)
  | 5 => v12 100601112048 (-41064719598) (-41064719598) 136870735917 (-26583928032) 70222190472 70222190472 (-128098097583) (-14578735437) (-58195658850) (-58195658850) (-56670066798)
  | 6 => v12 100601112048 (-41064719598) (-41064719598) 136870735917 (-26583928032) 70222190472 70222190472 (-128098097583) (-14578735437) (-58195658850) (-58195658850) (-56670066798)
  | 7 => v12 (-194890458172) 136870735917 136870735917 (-291092713103) 107931065828 (-128098097583) (-128098097583) 339785461897 (-4386319167) 85815359650 85815359650 84798298282
  | 8 => v12 (-37008592008) (-14578735437) (-14578735437) (-4386319167) (-37008592008) (-14578735437) (-14578735437) (-4386319167) 14578735437 58195658850 58195658850 56670066798
  | 9 => v12 (-392796670900) (-58195658850) (-58195658850) 85815359650 (-392796670900) (-58195658850) (-58195658850) 85815359650 58195658850 695943167500 695943167500 683229900400
  | 10 => v12 (-392796670900) (-58195658850) (-58195658850) 85815359650 (-392796670900) (-58195658850) (-58195658850) 85815359650 58195658850 695943167500 695943167500 683229900400
  | _ => v12 (-385422975982) (-56670066798) (-56670066798) 84798298282 (-385422975982) (-56670066798) (-56670066798) 84798298282 56670066798 683229900400 683229900400 670770898642
private def Q2v_comboA_rr0_ws : List (ℤ × (Nat → ℤ)) := [(126175635, (v12 24 (-21) (-21) 50 (-24) 21 21 (-50) 0 0 0 0)), (24111925, (v12 20 (-15) (-15) (-29) 20 (-15) (-15) (-29) 15 (-50) (-50) (-50))), (254265342, (v12 29 6 6 (-4) 29 6 6 (-4) (-6) (-50) (-50) (-49)))]
private lemma Q2v_comboA_rr0_pos : ∀ cw ∈ Q2v_comboA_rr0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_comboA_rr0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_comboA_rr0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_comboA_rr0 i j == psdSum Q2v_comboA_rr0_ws i j)) = true := by decide +kernel
private def Q2v_comboA_rr1 : Nat → Nat → ℤ
  | 0 => v12 1975424145231 420421536300 420421536300 0 (-1921132099769) (-126380992000) (-126380992000) 0 (-100236236502) (-56392606297) (-56392606297) 0
  | 1 => v12 420421536300 1109343876841 623426555241 0 (-126380992000) 1032431819759 546514498159 0 (-562219931500) (-9370933250) (-616767585250) 0
  | 2 => v12 420421536300 623426555241 1109343876841 0 (-126380992000) 546514498159 1032431819759 0 (-562219931500) (-616767585250) (-9370933250) 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-1921132099769) (-126380992000) (-126380992000) 0 1975424145231 420421536300 420421536300 0 (-100236236502) (-56392606297) (-56392606297) 0
  | 5 => v12 (-126380992000) 1032431819759 546514498159 0 420421536300 1109343876841 623426555241 0 (-562219931500) (-9370933250) (-616767585250) 0
  | 6 => v12 (-126380992000) 546514498159 1032431819759 0 420421536300 623426555241 1109343876841 0 (-562219931500) (-616767585250) (-9370933250) 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-100236236502) (-562219931500) (-562219931500) 0 (-100236236502) (-562219931500) (-562219931500) 0 381939033740 212902534610 212902534610 0
  | 9 => v12 (-56392606297) (-9370933250) (-616767585250) 0 (-56392606297) (-9370933250) (-616767585250) 0 212902534610 498620102655 (-260625712345) 0
  | 10 => v12 (-56392606297) (-616767585250) (-9370933250) 0 (-56392606297) (-616767585250) (-9370933250) 0 212902534610 (-260625712345) 498620102655 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_comboA_rr1_ws : List (ℤ × (Nat → ℤ)) := [(329627843, (v12 9 50 50 0 9 50 50 0 (-34) (-19) (-19) 0)), (777476029, (v12 50 7 7 0 (-50) (-7) (-7) 0 0 0 0 0)), (1835220, (v12 50 14 14 0 (-50) (-14) (-14) 0 0 0 0 0)), (151849163, (v12 0 40 (-40) 0 0 40 (-40) 0 0 50 (-50) 0)), (1543832, (v12 17 (-50) (-50) 0 17 (-50) (-50) 0 24 (-1) (-1) 0))]
private lemma Q2v_comboA_rr1_pos : ∀ cw ∈ Q2v_comboA_rr1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_comboA_rr1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_comboA_rr1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_comboA_rr1 i j == psdSum Q2v_comboA_rr1_ws i j)) = true := by decide +kernel
private def Q1w_he_a_comboA : Nat → Nat → ℤ
  | 0 => v6 5996814416184 0 (-270433366620) 3584874253500 (-5655020265348) (-1558971252096)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-270433366620) 0 72673872726 (-11475633078) 165836449434 70145595228
  | 3 => v6 3584874253500 0 (-11475633078) 2516016039030 (-3602025725418) (-932345772732)
  | 4 => v6 (-5655020265348) 0 165836449434 (-3602025725418) 5464219738818 1470349823682
  | _ => v6 (-1558971252096) 0 70145595228 (-932345772732) 1470349823682 405282401517
private def Q1w_he_a_comboA_ws : List (ℤ × (Nat → ℤ)) := [(15470379, (v6 36 0 (-30) (-50) 8 (-9))), (2249453226, (v6 50 0 (-1) 33 (-49) (-13))), (141252696, (v6 50 0 (-20) (-14) (-21) (-13)))]
private lemma Q1w_he_a_comboA_pos : ∀ cw ∈ Q1w_he_a_comboA_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_he_a_comboA_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_he_a_comboA_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_he_a_comboA i j == psdSum Q1w_he_a_comboA_ws i j)) = true := by decide +kernel
private def Q1w_he_r_comboA : Nat → Nat → ℤ
  | 0 => v6 1669429602512 2981124290200 1669429602512 2981124290200 (-2861879318592) (-1430939659296)
  | 1 => v6 2981124290200 5323436232500 2981124290200 5323436232500 (-5110498783200) (-2555249391600)
  | 2 => v6 1669429602512 2981124290200 1669429602512 2981124290200 (-2861879318592) (-1430939659296)
  | 3 => v6 2981124290200 5323436232500 2981124290200 5323436232500 (-5110498783200) (-2555249391600)
  | 4 => v6 (-2861879318592) (-5110498783200) (-2861879318592) (-5110498783200) 4906078831872 2453039415936
  | _ => v6 (-1430939659296) (-2555249391600) (-1430939659296) (-2555249391600) 2453039415936 1226519707968
private def Q1w_he_r_comboA_ws : List (ℤ × (Nat → ℤ)) := [(2129374493, (v6 28 50 28 50 (-48) (-24)))]
private lemma Q1w_he_r_comboA_pos : ∀ cw ∈ Q1w_he_r_comboA_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_he_r_comboA_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_he_r_comboA_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_he_r_comboA i j == psdSum Q1w_he_r_comboA_ws i j)) = true := by decide +kernel
private def Q1w_abub_a_comboA : Nat → Nat → ℤ
  | 0 => v6 6465972500 0 3491625150 3491625150 (-5560736350) (-3103666800)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 3491625150 0 1885477581 1885477581 (-3002797629) (-1675980072)
  | 3 => v6 3491625150 0 1885477581 1885477581 (-3002797629) (-1675980072)
  | 4 => v6 (-5560736350) 0 (-3002797629) (-3002797629) 4782233261 2669153448
  | _ => v6 (-3103666800) 0 (-1675980072) (-1675980072) 2669153448 1489760064
private def Q1w_abub_a_comboA_ws : List (ℤ × (Nat → ℤ)) := [(2586389, (v6 50 0 27 27 (-43) (-24)))]
private lemma Q1w_abub_a_comboA_pos : ∀ cw ∈ Q1w_abub_a_comboA_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_abub_a_comboA_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_abub_a_comboA_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_abub_a_comboA i j == psdSum Q1w_abub_a_comboA_ws i j)) = true := by decide +kernel
private def Q1w_abub_r_comboA : Nat → Nat → ℤ
  | 0 => v6 2102165856 2502578400 2102165856 2502578400 (-2352423696) (-1401443904)
  | 1 => v6 2502578400 2979260000 2502578400 2979260000 (-2800504400) (-1668385600)
  | 2 => v6 2102165856 2502578400 2102165856 2502578400 (-2352423696) (-1401443904)
  | 3 => v6 2502578400 2979260000 2502578400 2979260000 (-2800504400) (-1668385600)
  | 4 => v6 (-2352423696) (-2800504400) (-2352423696) (-2800504400) 2632474136 1568282464
  | _ => v6 (-1401443904) (-1668385600) (-1401443904) (-1668385600) 1568282464 934295936
private def Q1w_abub_r_comboA_ws : List (ℤ × (Nat → ℤ)) := [(1191704, (v6 42 50 42 50 (-47) (-28)))]
private lemma Q1w_abub_r_comboA_pos : ∀ cw ∈ Q1w_abub_r_comboA_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_abub_r_comboA_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_abub_r_comboA_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_abub_r_comboA i j == psdSum Q1w_abub_r_comboA_ws i j)) = true := by decide +kernel
private def Q1w_cbv0_a_comboA : Nat → Nat → ℤ
  | 0 => v6 252818569100 0 341646715000 300649109200 (-314314977800) (-204988029000)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 341646715000 0 461684750000 406282580000 (-424749970000) (-277010850000)
  | 3 => v6 300649109200 0 406282580000 357528670400 (-373779973600) (-243769548000)
  | 4 => v6 (-314314977800) 0 (-424749970000) (-373779973600) 390769972400 254849982000
  | _ => v6 (-204988029000) 0 (-277010850000) (-243769548000) 254849982000 166206510000
private def Q1w_cbv0_a_comboA_ws : List (ℤ × (Nat → ℤ)) := [(184673900, (v6 37 0 50 44 (-46) (-30)))]
private lemma Q1w_cbv0_a_comboA_pos : ∀ cw ∈ Q1w_cbv0_a_comboA_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_cbv0_a_comboA_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_cbv0_a_comboA_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_cbv0_a_comboA i j == psdSum Q1w_cbv0_a_comboA_ws i j)) = true := by decide +kernel
private def Q1w_cbv0_r_comboA : Nat → Nat → ℤ
  | 0 => v6 193487669661 724803597932 371293905159 507373044257 (-499160968829) 399485004015
  | 1 => v6 724803597932 2775606956264 1412515103166 1931032676400 (-1902918910682) 1555524126650
  | 2 => v6 371293905159 1412515103166 722653777923 983525203563 (-970716049428) 787237601796
  | 3 => v6 507373044257 1931032676400 983525203563 1346167761211 (-1325122262925) 1077412440257
  | 4 => v6 (-499160968829) (-1902918910682) (-970716049428) (-1325122262925) 1306249274285 (-1062690258803)
  | _ => v6 399485004015 1555524126650 787237601796 1077412440257 (-1062690258803) 882612250995
private def Q1w_cbv0_r_comboA_ws : List (ℤ × (Nat → ℤ)) := [(643442649, (v6 13 50 25 35 (-34) 28)), (17000491, (v6 1 (-48) (-12) (-25) 24 (-50))), (380403546, (v6 13 50 27 34 (-35) 28)), (70728935, (v6 17 50 24 39 (-35) 23))]
private lemma Q1w_cbv0_r_comboA_pos : ∀ cw ∈ Q1w_cbv0_r_comboA_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_cbv0_r_comboA_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_cbv0_r_comboA_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_cbv0_r_comboA i j == psdSum Q1w_cbv0_r_comboA_ws i j)) = true := by decide +kernel
private def Q1w_d0_r_comboA : Nat → Nat → ℤ
  | 0 => v6 6109713016 13885711400 6109713016 13885711400 (-8609141068) (-4443427648)
  | 1 => v6 13885711400 31558435000 13885711400 31558435000 (-19566229700) (-10098699200)
  | 2 => v6 6109713016 13885711400 6109713016 13885711400 (-8609141068) (-4443427648)
  | 3 => v6 13885711400 31558435000 13885711400 31558435000 (-19566229700) (-10098699200)
  | 4 => v6 (-8609141068) (-19566229700) (-8609141068) (-19566229700) 12131062414 6261193504
  | _ => v6 (-4443427648) (-10098699200) (-4443427648) (-10098699200) 6261193504 3231583744
private def Q1w_d0_r_comboA_ws : List (ℤ × (Nat → ℤ)) := [(12623374, (v6 22 50 22 50 (-31) (-16)))]
private lemma Q1w_d0_r_comboA_pos : ∀ cw ∈ Q1w_d0_r_comboA_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_d0_r_comboA_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_d0_r_comboA_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_d0_r_comboA i j == psdSum Q1w_d0_r_comboA_ws i j)) = true := by decide +kernel
private def Q1w_du_a_comboA : Nat → Nat → ℤ
  | 0 => v6 23712580000 0 (-16124554400) (-19918567200) (-1897006400) (-6165270800)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-16124554400) 0 10964696992 13544625696 1289964352 4192384144
  | 3 => v6 (-19918567200) 0 13544625696 16731596448 1593485376 5178827472
  | 4 => v6 (-1897006400) 0 1289964352 1593485376 151760512 493221664
  | _ => v6 (-6165270800) 0 4192384144 5178827472 493221664 1602970408
private def Q1w_du_a_comboA_ws : List (ℤ × (Nat → ℤ)) := [(9485032, (v6 50 0 (-34) (-42) (-4) (-13)))]
private lemma Q1w_du_a_comboA_pos : ∀ cw ∈ Q1w_du_a_comboA_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_du_a_comboA_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  subst hcw; norm_num
private theorem Q1w_du_a_comboA_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_du_a_comboA i j == psdSum Q1w_du_a_comboA_ws i j)) = true := by decide +kernel
private def Q1w_bsubd_a_comboA : Nat → Nat → ℤ
  | 0 => v6 4452668045103 0 5426282609727 6294919033114 (-5093563821451) (-4098189342579)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 5426282609727 0 12683606314305 8894157181150 (-9773494342823) (-4397688820631)
  | 3 => v6 6294919033114 0 8894157181150 9358150563120 (-7919890669214) (-5711163388764)
  | 4 => v6 (-5093563821451) 0 (-9773494342823) (-7919890669214) 7922049093203 4334096439681
  | _ => v6 (-4098189342579) 0 (-4397688820631) (-5711163388764) 4334096439681 3868752934562
private def Q1w_bsubd_a_comboA_ws : List (ℤ × (Nat → ℤ)) := [(23681252, (v6 31 0 (-50) 28 16 (-37))), (746950556, (v6 0 0 50 8 (-29) 1)), (136344278, (v6 29 0 36 50 (-35) (-20))), (3421745757, (v6 35 0 41 50 (-39) (-33))), (452624045, (v6 8 0 (-50) (-18) 26 (-11))), (1478723952, (v6 8 0 50 13 (-33) 0))]
private lemma Q1w_bsubd_a_comboA_pos : ∀ cw ∈ Q1w_bsubd_a_comboA_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_bsubd_a_comboA_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_bsubd_a_comboA_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_bsubd_a_comboA i j == psdSum Q1w_bsubd_a_comboA_ws i j)) = true := by decide +kernel
private def cert_comboA (g : R4) : ℤ :=
  term_target_comboA 10000000 g +
  term_he_c 1566753501432 .a .a .b false true false g +
  term_he_c 71927045980 .r .r .r true false false g +
  term_dAb_c 4418131060343 .a .b false true true g +
  term_dAb_c 5737157344249 .a .r false true true g +
  term_dAb_c 141284994278 .b .r true false false g +
  term_dAb_c 71182896596 .r .r true false true g +
  term_cb3_012_c 1982247552722 .a .b .r g +
  term_cb3_v01_c 1529713492814 .a .r .b false false g +
  term_cb3_v01_c 1034668499103 .a .r .r true false g +
  term_cb3_v01_c 9009406236062 .a .r .r true true g +
  term_cb3_v01_c 3128617388033 .r .r .a true false g +
  term_cb3_v01_c 162208852659 .r .r .b false false g +
  term_cb3_v01_c 4264114712525 .r .r .b true false g +
  term_cb3_v01_c 6240031424739 .r .r .r true false g +
  term_cb3_v01_c 5931651324799 .r .r .r true true g +
  term_f4_Vv0_Q0_c 439502567953 .r .r true g +
  term_f4_R01_Q0_c 105135165692 .a .b g +
  term_f4_Rv01_Q0_c 88974106814 .a .a g +
  term_f4_Rv01_Q0_c 38454213587 .a .r g +
  term_e_hi_c 16415591 10000 2267 .a .b true g +
  term_e_hi_c 23369731 10000 2267 .a .r true g +
  term_eR_hi_c 746776357 .r .r true g +
  term_fcut_xR1_A_c 11767766641 .a g +
  term_fcut_xR1_A_c 55411590719 .b g +
  term_fcut_xR1_A_c 45123413259 .r g +
  term_Q0v Q0v_comboA g +
  term_Q2v_all Q2v_comboA_aa0 Q2v_comboA_ab0 Q2v_comboA_ab1 Q2v_comboA_ar0 Q2v_comboA_ar1 Q2v_comboA_rr0 Q2v_comboA_rr1 g +
  term_Q1w_he .a Q1w_he_a_comboA g +
  term_Q1w_he .r Q1w_he_r_comboA g +
  term_Q1w_abub 1267 2500 .a Q1w_abub_a_comboA g +
  term_Q1w_abub 1267 2500 .r Q1w_abub_r_comboA g +
  term_Q1w_cbv0 .a Q1w_cbv0_a_comboA g +
  term_Q1w_cbv0 .r Q1w_cbv0_r_comboA g +
  term_Q1w_d0_frac 7 20 .r Q1w_d0_r_comboA g +
  term_Q1w_du_frac 7 20 .a Q1w_du_a_comboA g +
  term_Q1w_bsubd Q1w_bsubd_a_comboA g

private theorem cert_comboA_neg : allCanons.all (fun g => isNegInt (symEval cert_comboA g)) = true := by decide +kernel

private lemma sum_cert_comboA_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα5 : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hα_frac : ∀ I : Set V, G.IsIndepSet I → 20 * I.ncard < 7 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ))
    (he_lo : 11196 * Fintype.card V ^ 2 < 100000 * G.edgeSet.ncard)
    (he_hi : 100000 * G.edgeSet.ncard < 11335 * Fintype.card V ^ 2)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hab_ub : 10000 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 5068 * Fintype.card V)
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (heR_hi : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 22 * Fintype.card V ^ 2)
    (htgt : 43235 * Fintype.card V ^ 2 ≤
      100000 * (2 * G.edgeSet.ncard +
        (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard +
        (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard) +
      20000 * Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    0 ≤ ∑ f : Fin 4 → V, cert_comboA (ofVerts G u v f) := by
  dsimp only [cert_comboA]
  exact (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum_target_comboA_nonneg G hTF u v huv 10000000 (by norm_num) htgt)
    (sum_term_he_c_nonneg G hTF u v huv hcov 1566753501432 (by norm_num) .a .a .b false true false))
    (sum_term_he_c_nonneg G hTF u v huv hcov 71927045980 (by norm_num) .r .r .r true false false))
    (sum_term_dAb_c_nonneg G hTF u v huv hmax 4418131060343 (by norm_num) .a .b false true true))
    (sum_term_dAb_c_nonneg G hTF u v huv hmax 5737157344249 (by norm_num) .a .r false true true))
    (sum_term_dAb_c_nonneg G hTF u v huv hmax 141284994278 (by norm_num) .b .r true false false))
    (sum_term_dAb_c_nonneg G hTF u v huv hmax 71182896596 (by norm_num) .r .r true false true))
    (sum_term_cb3_012_c_nonneg G hB3 u v 1982247552722 (by norm_num) .a .b .r))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 1529713492814 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 1034668499103 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 9009406236062 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) true true))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 3128617388033 (by norm_num) .r .r .a (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 162208852659 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 4264114712525 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 6240031424739 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true false))
    (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 5931651324799 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true true))
    (sum_term_f4_Vv0_Q0_c_nonneg G hTF hB hQ0 u v huv 439502567953 (by norm_num) .r (by intro h; cases h) .r true))
    (sum_term_f4_R01_Q0_c_nonneg G hB hQ0 u v 105135165692 (by norm_num) .a .b))
    (sum_term_f4_Rv01_Q0_c_nonneg G hTF hB3 hQ0 u v huv 88974106814 (by norm_num) .a .a (by intro h; cases h) (by intro h; cases h)))
    (sum_term_f4_Rv01_Q0_c_nonneg G hTF hB3 hQ0 u v huv 38454213587 (by norm_num) .a .r (by intro h; cases h) (by intro h; cases h)))
    (sum_term_e_hi_c_nonneg G u v 16415591 (by norm_num) 10000 2267 (by have h := he_hi; zify at h; linarith only [h]) .a .b true))
    (sum_term_e_hi_c_nonneg G u v 23369731 (by norm_num) 10000 2267 (by have h := he_hi; zify at h; linarith only [h]) .a .r true))
    (sum_term_eR_hi_c_nonneg G u v heR_hi 746776357 (by norm_num) .r .r true))
    (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα5 u v huv hcov 11767766641 (by norm_num) .a))
    (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα5 u v huv hcov 55411590719 (by norm_num) .b))
    (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα5 u v huv hcov 45123413259 (by norm_num) .r))
    (sum_term_Q0v_nonneg G u v Q0v_comboA Q0v_comboA_ws Q0v_comboA_pos Q0v_comboA_eq))
    (sum_term_Q2v_all_nonneg G u v Q2v_comboA_aa0 Q2v_comboA_ab0 Q2v_comboA_ab1 Q2v_comboA_ar0 Q2v_comboA_ar1 Q2v_comboA_rr0 Q2v_comboA_rr1 (Q2v_psd_nonneg G u v Q2v_comboA_aa0 Q2v_comboA_aa0_ws Q2v_comboA_aa0_pos Q2v_comboA_aa0_eq) (Q2v_psd_nonneg G u v Q2v_comboA_ab0 Q2v_comboA_ab0_ws Q2v_comboA_ab0_pos Q2v_comboA_ab0_eq) (Q2v_psd_nonneg G u v Q2v_comboA_ab1 Q2v_comboA_ab1_ws Q2v_comboA_ab1_pos Q2v_comboA_ab1_eq) (Q2v_psd_nonneg G u v Q2v_comboA_ar0 Q2v_comboA_ar0_ws Q2v_comboA_ar0_pos Q2v_comboA_ar0_eq) (Q2v_psd_nonneg G u v Q2v_comboA_ar1 Q2v_comboA_ar1_ws Q2v_comboA_ar1_pos Q2v_comboA_ar1_eq) (Q2v_psd_nonneg G u v Q2v_comboA_rr0 Q2v_comboA_rr0_ws Q2v_comboA_rr0_pos Q2v_comboA_rr0_eq) (Q2v_psd_nonneg G u v Q2v_comboA_rr1 Q2v_comboA_rr1_ws Q2v_comboA_rr1_pos Q2v_comboA_rr1_eq)))
    (sum_term_Q1w_he_nonneg G hTF u v huv hcov .a Q1w_he_a_comboA Q1w_he_a_comboA_ws Q1w_he_a_comboA_pos Q1w_he_a_comboA_eq))
    (sum_term_Q1w_he_nonneg G hTF u v huv hcov .r Q1w_he_r_comboA Q1w_he_r_comboA_ws Q1w_he_r_comboA_pos Q1w_he_r_comboA_eq))
    (sum_term_Q1w_abub_nonneg G hTF u v huv 1267 2500 (by omega) .a Q1w_abub_a_comboA Q1w_abub_a_comboA_ws Q1w_abub_a_comboA_pos Q1w_abub_a_comboA_eq))
    (sum_term_Q1w_abub_nonneg G hTF u v huv 1267 2500 (by omega) .r Q1w_abub_r_comboA Q1w_abub_r_comboA_ws Q1w_abub_r_comboA_pos Q1w_abub_r_comboA_eq))
    (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .a (by intro h; cases h) Q1w_cbv0_a_comboA Q1w_cbv0_a_comboA_ws Q1w_cbv0_a_comboA_pos Q1w_cbv0_a_comboA_eq))
    (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .r (by intro h; cases h) Q1w_cbv0_r_comboA Q1w_cbv0_r_comboA_ws Q1w_cbv0_r_comboA_pos Q1w_cbv0_r_comboA_eq))
    (sum_term_Q1w_d0_frac_nonneg G hTF u v 7 20 (fun x => by have := hα_frac (G.neighborSet x) (neighborSet_isIndep G hTF x); omega) .r Q1w_d0_r_comboA Q1w_d0_r_comboA_ws Q1w_d0_r_comboA_pos Q1w_d0_r_comboA_eq))
    (sum_term_Q1w_du_frac_nonneg G hTF u v 7 20 (by have := hα_frac (G.neighborSet u) (neighborSet_isIndep G hTF u); omega) .a Q1w_du_a_comboA Q1w_du_a_comboA_ws Q1w_du_a_comboA_pos Q1w_du_a_comboA_eq))
    (sum_term_Q1w_bsubd_nonneg G hTF u v huv hmax Q1w_bsubd_a_comboA Q1w_bsubd_a_comboA_ws Q1w_bsubd_a_comboA_pos Q1w_bsubd_a_comboA_eq))

private theorem bound_comboA {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα5 : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hα_frac : ∀ I : Set V, G.IsIndepSet I → 20 * I.ncard < 7 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ))
    (he_lo : 11196 * Fintype.card V ^ 2 < 100000 * G.edgeSet.ncard)
    (he_hi : 100000 * G.edgeSet.ncard < 11335 * Fintype.card V ^ 2)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hab_ub : 10000 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 5068 * Fintype.card V)
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (heR_hi : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 22 * Fintype.card V ^ 2) :
    100000 * (2 * G.edgeSet.ncard +
      (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard +
      (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard) +
    20000 * Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) <
    43235 * Fintype.card V ^ 2 := by
  by_contra htgt; push Not at htgt
  have hmax' : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet v).ncard + (G.neighborSet u).ncard :=
    fun x y hxy => by have := hmax x y hxy; omega
  have heR_hi' : 1000 * (G.induce (Set.univ \ (G.neighborSet v ∪ G.neighborSet u))).edgeSet.ncard < 22 * Fintype.card V ^ 2 := by
    rwa [Set.union_comm]
  exact flagR4_refute G hTF hn u v huv cert_comboA
    (sum_cert_comboA_nonneg G hTF hH hα5 hα_frac hB hB3 hQ0 he_lo he_hi u v huv hcov hab_ub hmax heR_hi htgt)
    (sum_cert_comboA_nonneg G hTF hH hα5 hα_frac hB hB3 hQ0 he_lo he_hi v u huv.symm (by omega) (by omega) hmax' heR_hi'
      (by rw [add_comm ((G.neighborSet v).ncard), add_assoc, add_comm ((G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard), ← add_assoc]; exact htgt))
    cert_comboA_neg


end Helpers

/- ## Section 6: Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1.H1 := by
  intro hH1 hH2 V _ G n₀ e₀ hTF hn23 h4 hnot3 he9 he29 _hmom hα358 _hC5 hB _hquad _hcub _hnonnbr _hmin29 hab_all hheavy hB3 _hC4
  classical
  by_contra hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'; by_contra hle; push Not at hle; exact hno ⟨V', hV', hle⟩
  have hn_pos : 0 < Fintype.card V := by omega
  have hα5 : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V := by
    intro I hI; have := hα358 I hI; omega
  have hQ0 : ∀ W : Finset V, Fintype.card V ≤ 2 * #W →
      8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        25 * (crossEdges G W W : ℤ) :=
    fun W hW => four_color_subset_Q0 G hn_pos hH h4 W hW
  obtain ⟨u, v, huv, hcov, hmax, heR17, heR22, hRbip⟩ := hheavy
  have hab261 : 500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 261 * Fintype.card V :=
    hab_all u v huv
  -- Step 1: Sorted 4-coloring + 11196 * n^2 < 100000 * e
  obtain ⟨col, hC32, hC21, hC10, hC3_pos, h12_nat, hC_lt, he11196, hmain_lt, hinv_lt⟩ :=
    sorted_four_coloring_bounds G hn_pos hH h4 hnot3 he29
  -- Step 2: Pass 1 flag algebra bounds: e < 11335/100000, a+b < 5068/10000
  have he11335 : 100000 * G.edgeSet.ncard < 11335 * Fintype.card V ^ 2 :=
    bound_e_ub G hTF hn_pos hH hα5 hα358 hB hB3 hQ0 he9 he29 u v huv hcov hab261 hmax heR22
  have hab5068 : 10000 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 5068 * Fintype.card V :=
    bound_ab_ub G hTF hn_pos hH hα5 hα358 hB hB3 hQ0 he11196 he29 u v huv hcov hab261 hmax heR22
  -- Step 3: Tightened independence bound alpha < 7/20
  have hα7 : ∀ I : Set V, G.IsIndepSet I → 20 * I.ncard < 7 * Fintype.card V :=
    fun I hI => alpha_lt_7_20 G hn_pos hH h4 hα358 he11335 I hI
  -- Step 4: Pass 2 flag algebra bounds: (a-b)^2 < 39/10000, comboA < 43235/100000, comboB < 36950/100000
  have hamb2 : 10000 * (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 <
      39 * (Fintype.card V : ℤ) ^ 2 :=
    bound_amb2_ub G hTF hn_pos hH hα5 hα7 hB hB3 hQ0 he11196 he11335 u v huv hcov hab5068 hmax heR22
  have hcomboA : 100000 * (2 * G.edgeSet.ncard +
      (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard +
      (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard) +
      20000 * Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) <
      43235 * Fintype.card V ^ 2 :=
    bound_comboA G hTF hn_pos hH hα5 hα7 hB hB3 hQ0 he11196 he11335 u v huv hcov hab5068 hmax heR22
  -- Step 5: Tightened color class sizes
  set n := Fintype.card V
  have hn_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
  let Cf : Fin 4 → Finset V := fun i => Finset.univ.filter (fun w => col w = i)
  let Cs : Fin 4 → Set V := fun i => {w : V | col w = i}
  have hCs_card : ∀ i : Fin 4, (Cs i).ncard = #(Cf i) := by
    intro i
    have heq : Cs i = (Cf i : Set V) := by ext w; simp [Cs, Cf]
    rw [heq, Set.ncard_coe_finset]
  let a : Fin 4 → ℚ := fun i => (#(Cf i) : ℚ) / (n : ℚ)
  have ha_lt : ∀ i : Fin 4, a i < 1 / 2 := fun i => by
    dsimp [a]; rw [div_lt_iff₀ hn_q]
    have : 2 * (#(Cf i) : ℚ) < (n : ℚ) := by exact_mod_cast hC_lt i
    linarith
  have ha_sum : a 0 + a 1 + a 2 + a 3 = 1 := by
    have hcard : #(Cf 0) + #(Cf 1) + #(Cf 2) + #(Cf 3) = n := by
      have h := col_sum_weight (fun w => col w) (fun _ => (1 : ℚ))
      simp only [Fin.sum_univ_four, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
      have : ((#(Cf 0) + #(Cf 1) + #(Cf 2) + #(Cf 3) : ℕ) : ℚ) = (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    dsimp [a]; field_simp [hn_q.ne']
    have : (#(Cf 0) : ℚ) + (#(Cf 1) : ℚ) + (#(Cf 2) : ℚ) + (#(Cf 3) : ℚ) = (n : ℚ) := by exact_mod_cast hcard
    linarith
  have htight := tighten_color_classes hn_pos he11335
    (div_pos (by exact_mod_cast hC3_pos) hn_q) (ha_lt 0) (ha_lt 1) (ha_lt 2) (ha_lt 3) ha_sum hmain_lt hinv_lt
  have hC3_lo : 78 * n < 1000 * (Cs 3).ncard := by
    rw [hCs_card 3]
    have h1 := htight.1; rw [lt_div_iff₀ hn_q] at h1
    have : ((78 * n : ℕ) : ℚ) < ((1000 * #(Cf 3) : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hC3_hi : 1000 * (Cs 3).ncard < 186 * n := by
    rw [hCs_card 3]
    have h1 := htight.2.1; rw [div_lt_iff₀ hn_q] at h1
    have : ((1000 * #(Cf 3) : ℕ) : ℚ) < ((186 * n : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hCbig : ∀ i : Fin 4, i ≠ 3 → 23 * n < 100 * (Cs i).ncard ∧ 100 * (Cs i).ncard < 34 * n := by
    intro i hi
    have hpair : 23 / 100 < a i ∧ a i < 34 / 100 := by
      fin_cases i
      · exact htight.2.2.1
      · exact htight.2.2.2.1
      · exact htight.2.2.2.2
      · exact absurd rfl hi
    rw [hCs_card i]
    have h1 := hpair.1; have h2 := hpair.2
    dsimp [a] at h1 h2; rw [lt_div_iff₀ hn_q] at h1; rw [div_lt_iff₀ hn_q] at h2
    constructor
    · have : ((23 * n : ℕ) : ℚ) < ((100 * #(Cf i) : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((100 * #(Cf i) : ℕ) : ℚ) < ((34 * n : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
  -- Step 6: Split by whether u or v lies in the small class C_3!
  by_cases hu3 : col u = 3
  · have hv3 : col v ≠ 3 := fun hv => col.valid huv (hu3.trans hv.symm)
    exact hno (hH2 V G hTF hn23 hnot3 he11196 he11335 hα7 hB hB3
      ⟨col, u, v, huv, hu3, hv3, hmax, hcov, hab5068, hamb2, hcomboA,
       by rw [hCs_card 3, hCs_card 2]; exact hC32,
       by rw [hCs_card 2, hCs_card 1]; exact hC21,
       by rw [hCs_card 1, hCs_card 0]; exact hC10,
       by rw [hCs_card 1, hCs_card 2]; exact h12_nat,
       hC3_lo, hC3_hi, hCbig, heR17, heR22, hRbip⟩)
  · by_cases hv3 : col v = 3
    · have hmax' : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet v).ncard + (G.neighborSet u).ncard := fun x y hxy => by have := hmax x y hxy; omega
      have hamb2' : 10000 * (((G.neighborSet v).ncard : ℤ) - ((G.neighborSet u).ncard : ℤ)) ^ 2 <
          39 * (Fintype.card V : ℤ) ^ 2 := by
        have : (((G.neighborSet v).ncard : ℤ) - ((G.neighborSet u).ncard : ℤ)) ^ 2 =
               (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 := by ring
        linarith
      have hRcomm : Set.univ \ (G.neighborSet v ∪ G.neighborSet u) = Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by
        rw [Set.union_comm]
      exact hno (hH2 V G hTF hn23 hnot3 he11196 he11335 hα7 hB hB3
        ⟨col, v, u, huv.symm, hv3, hu3, hmax', by omega, by omega, hamb2',
         by rw [add_comm ((G.neighborSet v).ncard), add_assoc, add_comm ((G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard), ← add_assoc]; exact hcomboA,
         by rw [hCs_card 3, hCs_card 2]; exact hC32,
         by rw [hCs_card 2, hCs_card 1]; exact hC21,
         by rw [hCs_card 1, hCs_card 0]; exact hC10,
         by rw [hCs_card 1, hCs_card 2]; exact h12_nat,
         hC3_lo, hC3_hi, hCbig,
         by rw [hRcomm]; exact heR17,
         by rw [hRcomm]; exact heR22,
         by rw [hRcomm]; exact hRbip⟩)
    · exact hno (hH1 V G hTF hn23 hnot3 he11196 he11335 hα7 hB hB3
        ⟨col, u, v, huv, hu3, hv3, hmax, hcov, hab5068, hamb2, hcomboA,
         by rw [hCs_card 3, hCs_card 2]; exact hC32,
         by rw [hCs_card 2, hCs_card 1]; exact hC21,
         by rw [hCs_card 1, hCs_card 0]; exact hC10,
         by rw [hCs_card 1, hCs_card 2]; exact h12_nat,
         hC3_lo, hC3_hi, hCbig, heR17, heR22, hRbip⟩)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H1_R1
