import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1

open Finset
open SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let e := H.edgeSet.ncard
    let N := H.neighborSet
    let P : Fin 3 → Set V := fun i => {v : V | col v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    H.CliqueFree 3 → (∀ u v, H.Adj u v → col u ≠ col v) →
    (∀ u v, col u ≠ col v → ¬ H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n → 3 * n ^ 2 < 25 * e → 10000 * e < 1253 * n ^ 2 →
    (∀ I, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → 200 * p 0 < 71 * n → 29 * n < 100 * p 2 →
    (∀ v, col v = 2 → (∃ u, col u = 0 ∧ H.Adj u v) ∧ (∃ u, col u = 1 ∧ H.Adj u v)) →
    (∀ i j : Fin 3, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * (H.induce (P i ∪ P j)).edgeSet.ncard) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) → n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * e →
    (∃ w : Fin 6 → V, (∀ i, (col (w i)).val = i.val % 3) ∧ (∀ i, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧ (∀ u, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧
      (∑ i : Fin 6, (N (w i)).ncard ≤ 2 * n)) →
    (∀ u w, col u ≠ col w → ¬ H.Adj u w → 2 * (N u ∪ N w).ncard < n) →
    (∃ u w, u ≠ w ∧ col u = col w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ H.Adj u w → n ≤ 2 * (N u ∪ N w).ncard → 50 * (N u ∩ N w).ncard < 11 * n) →
    (∃ a b c, a ≠ b ∧ col a = col b ∧ col c ≠ col a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∃ v, 1000 * (N v).ncard < 231 * n) →
    (∀ a b c, col a ≠ col b → col a ≠ col c → col b ≠ col c → ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c → 2 * (N a ∪ N b ∪ N c).ncard < n) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (H.induce V').edgeSet.ncard ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let e := H.edgeSet.ncard
    let N := H.neighborSet
    let P : Fin 3 → Set V := fun i => {v : V | col v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    H.CliqueFree 3 → (∀ u v, H.Adj u v → col u ≠ col v) →
    (∀ u v, col u ≠ col v → ¬ H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n → 3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 →
    (∀ I, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → 200 * p 0 < 71 * n → 29 * n < 100 * p 2 →
    (∀ v, col v = 2 → (∃ u, col u = 0 ∧ H.Adj u v) ∧ (∃ u, col u = 1 ∧ H.Adj u v)) →
    (∀ i j : Fin 3, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * (H.induce (P i ∪ P j)).edgeSet.ncard) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) → n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * e →
    (∃ w : Fin 6 → V, (∀ i, (col (w i)).val = i.val % 3) ∧ (∀ i, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧ (∀ u, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧
      (∑ i : Fin 6, (N (w i)).ncard ≤ 2 * n)) →
    (∀ u w, col u ≠ col w → ¬ H.Adj u w → 2 * (N u ∪ N w).ncard < n) →
    (∃ u w, u ≠ w ∧ col u = col w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ H.Adj u w → n ≤ 2 * (N u ∪ N w).ncard → 50 * (N u ∩ N w).ncard < 11 * n) →
    (∃ a b c, a ≠ b ∧ col a = col b ∧ col c ≠ col a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∃ v, 25 * (N v).ncard < 7 * n) →
    (∃ a b c, col a ≠ col b ∧ col a ≠ col c ∧ col b ≠ col c ∧ ¬ H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (H.induce V').edgeSet.ncard ≤ n ^ 2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let e := H.edgeSet.ncard
    let N := H.neighborSet
    let P : Fin 3 → Set V := fun i => {v : V | col v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    H.CliqueFree 3 → (∀ u v, H.Adj u v → col u ≠ col v) →
    (∀ u v, col u ≠ col v → ¬ H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n → n ^ 2 < 8 * e → 500 * e < 81 * n ^ 2 →
    (∀ I, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5 * p 2 →
    (∀ v, col v = 2 → (∃ u, col u = 0 ∧ H.Adj u v) ∧ (∃ u, col u = 1 ∧ H.Adj u v)) →
    (∀ i j : Fin 3, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * (H.induce (P i ∪ P j)).edgeSet.ncard) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) → n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * e →
    (∃ w : Fin 6 → V, (∀ i, (col (w i)).val = i.val % 3) ∧ (∀ i, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧ (∀ u, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧
      (∑ i : Fin 6, (N (w i)).ncard ≤ 2 * n)) →
    (∀ u w, col u ≠ col w → ¬ H.Adj u w → 2 * (N u ∪ N w).ncard < n) →
    (∃ u w, u ≠ w ∧ col u = col w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ H.Adj u w → n ≤ 2 * (N u ∪ N w).ncard → 50 * (N u ∩ N w).ncard < 11 * n) →
    (∃ a b c, a ≠ b ∧ col a = col b ∧ col c ≠ col a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∃ v, 200 * (N v).ncard < 61 * n) →
    (∃ a b c, col a ≠ col b ∧ col a ≠ col c ∧ col b ≠ col c ∧ ¬ H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (H.induce V').edgeSet.ncard ≤ n ^ 2

namespace FlagEngine
private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))
lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [crossEdges, Finset.card_filter]
lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]
lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hAB : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  simp only [crossEdges, Finset.sum_union hAB]
lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hBC : Disjoint B C) :
    crossEdges G A (B ∪ C) = crossEdges G A B + crossEdges G A C := by
  rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]
lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    crossEdges G S S = 0 := by
  rw [crossEdges_eq_sum_ite]
  exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by simp [hS x hx y hy]
lemma indep_fractional_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I S : Finset V) (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hS_lt : 2 * #S < Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#I + #S)) :
    2 * (#I : ℚ) * (Fintype.card V : ℚ) ^ 2 <
      50 * (crossEdges G I S : ℚ) * ((Fintype.card V : ℚ) - 2 * (#S : ℚ)) +
      50 * (crossEdges G S S : ℚ) * (#I : ℚ) := by
  set n := Fintype.card V
  have hI_pos : 0 < #I := by omega
  have hIq_pos : (0 : ℚ) < (#I : ℚ) := by exact_mod_cast hI_pos
  have hS_lt_q : 2 * (#S : ℚ) < (n : ℚ) := by exact_mod_cast hS_lt
  have hcov_q : (n : ℚ) ≤ 2 * ((#I : ℚ) + (#S : ℚ)) := by exact_mod_cast hcov
  let w : ℚ := ((n : ℚ) - 2 * (#S : ℚ)) / (2 * (#I : ℚ))
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let x : V → ℚ := fun v => if v ∈ S then 1 else if v ∈ I then w else 0
  have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by
    intro v; dsimp only [x]; split_ifs <;> constructor <;> linarith
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
    have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ S ∪ I → x v = 0 := by
      intro v _ hv; simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_union hdisj.symm]
    have h1 : ∑ v ∈ S, x v = (#S : ℚ) := by
      trans ∑ _v ∈ S, (1 : ℚ); · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
      · simp
    have h2 : ∑ v ∈ I, x v = (#I : ℚ) * w := by
      trans ∑ _v ∈ I, w
      · exact Finset.sum_congr rfl fun v hv => by
          have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
          simp [x, hv, hvS]
      · simp
    rw [h1, h2]; dsimp only [w]; field_simp [ne_of_gt hIq_pos]; linarith
  have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV'1, hV'2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV'2 (not_le.mpr (hH V' hV'1))
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
      (crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ) := by
    have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        ∑ u ∈ S ∪ I, ∑ v ∈ S ∪ I, if G.Adj u v then x u * x v else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        intro v _ hv; simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2]
      · intro u _ hu; simp only [Finset.mem_union, not_or] at hu
        exact Finset.sum_eq_zero fun v _ => by simp [x, hu.1, hu.2]
    rw [houter, Finset.sum_union hdisj.symm]; simp_rw [Finset.sum_union hdisj.symm]
    have hSS : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = (crossEdges G S S : ℚ) := by
      rw [crossEdges_eq_sum_ite]; push_cast
      exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by simp [x, hu, hv]
    have hSI : (∑ u ∈ S, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
      rw [crossEdges_comm G I S, crossEdges_eq_sum_ite]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
      simp only [x, hu, hv, hvS, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
    have hIS : (∑ u ∈ I, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
      rw [crossEdges_eq_sum_ite]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have huS : u ∉ S := Finset.disjoint_left.mp hdisj hu
      simp only [x, hu, hv, huS, ↓reduceIte, mul_one, mul_ite, mul_zero]
    have hII : (∑ u ∈ I, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by simp [hI u hu v hv]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSS, hSI, hIS, hII]; ring
  rw [hquad] at hedge_gt
  have hmul : 2 * (#I : ℚ) * (n : ℚ) ^ 2 <
      2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) := by
    nlinarith
  have hsimp : 2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) =
      50 * (crossEdges G I S : ℚ) * ((n : ℚ) - 2 * (#S : ℚ)) +
      50 * (crossEdges G S S : ℚ) * (#I : ℚ) := by
    dsimp only [w]; field_simp [ne_of_gt hIq_pos]; ring
  linarith
lemma bterm1_nn {c x x' : ℚ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hx' : 0 ≤ x') (i j : ℕ) :
    0 ≤ c * x ^ i * x' ^ j :=
  mul_nonneg (mul_nonneg hc (pow_nonneg hx _)) (pow_nonneg hx' _)
lemma lt_of_mul_lt_and_poly {A B E P : ℚ} (hA : 0 < A) (hBE : B < E * A)
    (hP : 0 ≤ B - A * P) : P < E := by
  have h1 : A * P < A * E := by linarith
  exact lt_of_mul_lt_mul_left h1 (le_of_lt hA)
lemma poly_case1 {M E : ℚ} (hM_ge : (1 : ℚ) / 2 ≤ M) (hM_lt1 : M < 1)
    (hEM : M < E * (1 - M)) :
    (12 * M ^ 2 - (17 : ℚ) / 2 * M + (9 : ℚ) / 4 < E) ∧
    (11 * M - (11 : ℚ) / 2 < E) ∧
    (8 * M ^ 2 - 4 * M + 1 < E) := by
  have h1M : 0 < 1 - M := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hid : M - (1 - M) * (12 * M ^ 2 - (17 : ℚ) / 2 * M + (9 : ℚ) / 4) =
        (2 * M - 1) * (24 * M ^ 2 - 29 * M + 9) / 4 := by ring
    have hq : 0 ≤ 24 * M ^ 2 - 29 * M + 9 := by nlinarith [sq_nonneg (48 * M - 29)]
    have hpos : 0 ≤ M - (1 - M) * (12 * M ^ 2 - (17 : ℚ) / 2 * M + (9 : ℚ) / 4) := by
      rw [hid]; exact div_nonneg (mul_nonneg (by linarith) hq) (by norm_num)
    exact lt_of_mul_lt_and_poly h1M hEM hpos
  · have hpos : 0 ≤ M - (1 - M) * (11 * M - (11 : ℚ) / 2) := by
      nlinarith [sq_nonneg (44 * M - 31)]
    exact lt_of_mul_lt_and_poly h1M hEM hpos
  · have hpos : 0 ≤ M - (1 - M) * (8 * M ^ 2 - 4 * M + 1) := by
      have hid : M - (1 - M) * (8 * M ^ 2 - 4 * M + 1) = (2 * M - 1) ^ 3 := by ring
      rw [hid]; exact pow_nonneg (by linarith) 3
    exact lt_of_mul_lt_and_poly h1M hEM hpos
lemma poly_case2 {u s2 E : ℚ} (hu_lo : (1 : ℚ) / 2 ≤ u) (hu_hi : u ≤ (4 : ℚ) / 5)
    (hs2_nn : 0 ≤ s2) (hs2_hi : 2 * s2 ≤ 1 - u)
    (hE_c2 : u * (1 + 2 * s2) < E * (1 - u) * (1 - 2 * s2)) :
    (12 * (u + s2) ^ 2 - (17 : ℚ) / 2 * (u + s2) + (9 : ℚ) / 4 < E) ∧
    (11 * (u + s2) - (11 : ℚ) / 2 < E) ∧
    (8 * (u + s2) ^ 2 - 4 * (u + s2) + 1 < E) := by
  have h1u : 0 < 1 - u := by linarith
  have h12s2 : 0 < 1 - 2 * s2 := by linarith
  have hden_pos : 0 < (1 - u) * (1 - 2 * s2) := mul_pos h1u h12s2
  have hE_c2' : u * (1 + 2 * s2) < E * ((1 - u) * (1 - 2 * s2)) := by linarith
  set x : ℚ := (u - (1 : ℚ) / 2) / ((3 : ℚ) / 10)
  set y : ℚ := 2 * s2 / (1 - u)
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (le_of_lt h1u)
  have hy1 : y ≤ 1 := (div_le_one h1u).mpr (by linarith)
  have hu_eq : u = (1 : ℚ) / 2 + (3 : ℚ) / 10 * x := by dsimp [x]; ring
  have hs2_eq : s2 = y * (1 - u) / 2 := by
    dsimp [y]; rw [div_mul_cancel₀ _ (ne_of_gt h1u)]; ring
  have hx1' : 0 ≤ 1 - x := by linarith
  have hy1' : 0 ≤ 1 - y := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hpoly : 0 ≤ 4 * (u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
        (12 * (u + s2) ^ 2 - (17 : ℚ) / 2 * (u + s2) + (9 : ℚ) / 4)) := by
      have hid : 4 * (u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
          (12 * (u + s2) ^ 2 - (17 : ℚ) / 2 * (u + s2) + (9 : ℚ) / 4)) =
          ((3 : ℚ) / 10 * (x)^1 * (1 - x)^3 + (99 : ℚ) / 250 * (x)^3 * (1 - x)^1 + (87 : ℚ) / 125 * (x)^4 * (1 - x)^0) * (y)^0 * (1 - y)^4 + ((1 : ℚ) / 4 * (x)^0 * (1 - x)^4 + (11 : ℚ) / 20 * (x)^1 * (1 - x)^3 + (3 : ℚ) / 50 * (x)^2 * (1 - x)^2 + (61 : ℚ) / 25 * (x)^3 * (1 - x)^1 + (1918 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^1 * (1 - y)^3 + ((1 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (11 : ℚ) / 40 * (x)^1 * (1 - x)^3 + (129 : ℚ) / 100 * (x)^2 * (1 - x)^2 + (1367 : ℚ) / 250 * (x)^3 * (1 - x)^1 + (3191 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^2 * (1 - y)^2 + ((1 : ℚ) / 4 * (x)^0 * (1 - x)^4 + (13 : ℚ) / 10 * (x)^1 * (1 - x)^3 + (78 : ℚ) / 25 * (x)^2 * (1 - x)^2 + (674 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (476 : ℚ) / 125 * (x)^4 * (1 - x)^0) * (y)^3 * (1 - y)^1 + ((3 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (51 : ℚ) / 40 * (x)^1 * (1 - x)^3 + (189 : ℚ) / 100 * (x)^2 * (1 - x)^2 + (246 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (672 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^4 * (1 - y)^0 := by rw [hs2_eq, hu_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 1 3) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 0 4) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 1 3)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 2 2)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 3 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 4 0)
    exact lt_of_mul_lt_and_poly hden_pos hE_c2' (by linarith)
  · have hcub : 0 ≤ 44 - 188 * u + 264 * u ^ 2 - 121 * u ^ 3 := by
      have hid : 44 - 188 * u + 264 * u ^ 2 - 121 * u ^ 3 = (7 : ℚ) / 8 * (x)^0 * (1 - x)^12 + (243 : ℚ) / 40 * (x)^1 * (1 - x)^11 + (33 : ℚ) / 2 * (x)^2 * (1 - x)^10 + (5027 : ℚ) / 250 * (x)^3 * (1 - x)^9 + (3861 : ℚ) / 500 * (x)^4 * (1 - x)^8 + (3069 : ℚ) / 500 * (x)^5 * (1 - x)^7 + (12243 : ℚ) / 250 * (x)^6 * (1 - x)^6 + (27027 : ℚ) / 250 * (x)^7 * (1 - x)^5 + (120483 : ℚ) / 1000 * (x)^8 * (1 - x)^4 + (78947 : ℚ) / 1000 * (x)^9 * (1 - x)^3 + (3861 : ℚ) / 125 * (x)^10 * (1 - x)^2 + (834 : ℚ) / 125 * (x)^11 * (1 - x)^1 + (76 : ℚ) / 125 * (x)^12 * (1 - x)^0 := by
        rw [hu_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 12) (bterm1_nn (by norm_num) hx0 hx1' 1 11)) (bterm1_nn (by norm_num) hx0 hx1' 2 10)) (bterm1_nn (by norm_num) hx0 hx1' 3 9)) (bterm1_nn (by norm_num) hx0 hx1' 4 8)) (bterm1_nn (by norm_num) hx0 hx1' 5 7)) (bterm1_nn (by norm_num) hx0 hx1' 6 6)) (bterm1_nn (by norm_num) hx0 hx1' 7 5)) (bterm1_nn (by norm_num) hx0 hx1' 8 4)) (bterm1_nn (by norm_num) hx0 hx1' 9 3)) (bterm1_nn (by norm_num) hx0 hx1' 10 2)) (bterm1_nn (by norm_num) hx0 hx1' 11 1)) (bterm1_nn (by norm_num) hx0 hx1' 12 0)
    have hcomp : 44 * (1 - u) * (2 * (u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
        (11 * (u + s2) - (11 : ℚ) / 2))) =
        (44 * (1 - u) * s2 - (22 * u ^ 2 - 46 * u + 22)) ^ 2 +
        4 * u * (44 - 188 * u + 264 * u ^ 2 - 121 * u ^ 3) := by ring
    have hrhs : 0 ≤ 44 * (1 - u) * (2 * (u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
        (11 * (u + s2) - (11 : ℚ) / 2))) := by
      rw [hcomp]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hcub)
    have hpoly : 0 ≤ u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) * (11 * (u + s2) - (11 : ℚ) / 2) := by
      have hpos : 0 < 88 * (1 - u) := by linarith
      have hmul : 0 ≤ (88 * (1 - u)) * (u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
          (11 * (u + s2) - (11 : ℚ) / 2)) := by linarith
      exact nonneg_of_mul_nonneg_right hmul hpos
    exact lt_of_mul_lt_and_poly hden_pos hE_c2' hpoly
  · have hpoly : 0 ≤ u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
        (8 * (u + s2) ^ 2 - 4 * (u + s2) + 1) := by
      have hid : u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
          (8 * (u + s2) ^ 2 - 4 * (u + s2) + 1) =
          ((27 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (27 : ℚ) / 125 * (x)^4 * (1 - x)^0) * (y)^0 * (1 - y)^3 + ((9 : ℚ) / 25 * (x)^2 * (1 - x)^2 + (261 : ℚ) / 250 * (x)^3 * (1 - x)^1 + (468 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^1 * (1 - y)^2 + ((3 : ℚ) / 10 * (x)^1 * (1 - x)^3 + (27 : ℚ) / 25 * (x)^2 * (1 - x)^2 + (198 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (543 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^2 * (1 - y)^1 + ((1 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (1 : ℚ) / 2 * (x)^1 * (1 - x)^3 + (21 : ℚ) / 25 * (x)^2 * (1 - x)^2 + (197 : ℚ) / 250 * (x)^3 * (1 - x)^1 + (212 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^3 * (1 - y)^0 := by rw [hs2_eq, hu_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (bterm1_nn (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 3 1) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 0 3) (bterm1_nn (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 2 2) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 1 2)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 1 3) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 2 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 3 0)
    exact lt_of_mul_lt_and_poly hden_pos hE_c2' hpoly
lemma poly_case3 {s0 r E : ℚ} (hs0_lo : (1 : ℚ) / 4 ≤ s0) (hs0_hi : s0 < (2 : ℚ) / 5)
    (hr_lo : 1 - 2 * s0 ≤ r) (hr_hi : r < (1 : ℚ) / 2)
    (hE_c3 : s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r < E * s0 * (1 - 2 * s0))
    (hE_pair : 2 * r < E * (1 - 2 * s0)) :
    (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E) ∧
    (11 * (s0 + r) - (11 : ℚ) / 2 < E) ∧
    (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 < E) := by
  have hs0_pos : 0 < s0 := by linarith
  have h12s0_pos : 0 < 1 - 2 * s0 := by linarith
  have hden_pos : 0 < s0 * (1 - 2 * s0) := mul_pos hs0_pos h12s0_pos
  have hE_c3' : s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r < E * (s0 * (1 - 2 * s0)) := by linarith
  set x : ℚ := (s0 - (1 : ℚ) / 4) / ((3 : ℚ) / 20)
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hx1' : 0 ≤ 1 - x := by linarith
  have hs0_eq : s0 = (1 : ℚ) / 4 + (3 : ℚ) / 20 * x := by dsimp [x]; ring
  have hQ3a : 12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E := by
    have hden_y : 0 < 2 * s0 - (1 : ℚ) / 2 := by linarith
    set y : ℚ := (r - (1 - 2 * s0)) / (2 * s0 - (1 : ℚ) / 2)
    have hy0 : 0 ≤ y := div_nonneg (by linarith) (le_of_lt hden_y)
    have hy1 : y ≤ 1 := (div_le_one hden_y).mpr (by linarith)
    have hy1' : 0 ≤ 1 - y := by linarith
    have hr_eq : r = (1 - 2 * s0) + y * (2 * s0 - (1 : ℚ) / 2) := by
      dsimp [y]; rw [div_mul_cancel₀ _ (ne_of_gt hden_y)]; ring
    have hpoly : 0 ≤ 4 * (s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r -
        s0 * (1 - 2 * s0) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) := by
      have hid : 4 * (s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r -
          s0 * (1 - 2 * s0) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) =
          ((3 : ℚ) / 16 * (x)^0 * (1 - x)^4 + (21 : ℚ) / 80 * (x)^1 * (1 - x)^3 + (9 : ℚ) / 50 * (x)^2 * (1 - x)^2 + (33 : ℚ) / 500 * (x)^3 * (1 - x)^1 + (6 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^0 * (1 - y)^2 + ((3 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (9 : ℚ) / 10 * (x)^1 * (1 - x)^3 + (189 : ℚ) / 200 * (x)^2 * (1 - x)^2 + (69 : ℚ) / 100 * (x)^3 * (1 - x)^1 + (108 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^1 * (1 - y)^1 + ((3 : ℚ) / 16 * (x)^0 * (1 - x)^4 + (51 : ℚ) / 80 * (x)^1 * (1 - x)^3 + (189 : ℚ) / 200 * (x)^2 * (1 - x)^2 + (123 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (336 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^2 * (1 - y)^0 := by rw [hr_eq, hs0_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 0 2) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 1 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 2 0)
    exact lt_of_mul_lt_and_poly hden_pos hE_c3' (by linarith)
  have hQ3b : 11 * (s0 + r) - (11 : ℚ) / 2 < E := by
    have hcub : 0 ≤ 242 * s0 ^ 3 - 165 * s0 ^ 2 + 32 * s0 - 1 := by
      have hid : 242 * s0 ^ 3 - 165 * s0 ^ 2 + 32 * s0 - 1 = (15 : ℚ) / 32 * (x)^0 * (1 - x)^3 + (51 : ℚ) / 80 * (x)^1 * (1 - x)^2 + (6 : ℚ) / 25 * (x)^2 * (1 - x)^1 + (111 : ℚ) / 125 * (x)^3 * (1 - x)^0 := by
        rw [hs0_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 3) (bterm1_nn (by norm_num) hx0 hx1' 1 2)) (bterm1_nn (by norm_num) hx0 hx1' 2 1)) (bterm1_nn (by norm_num) hx0 hx1' 3 0)
    have hcomp : 4 * (2 * (s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r -
        s0 * (1 - 2 * s0) * (11 * (s0 + r) - (11 : ℚ) / 2))) =
        (4 * r + (22 * s0 ^ 2 - 9 * s0 - 1)) ^ 2 +
        (1 - 2 * s0) * (242 * s0 ^ 3 - 165 * s0 ^ 2 + 32 * s0 - 1) := by ring
    have hpoly : 0 ≤ s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r -
        s0 * (1 - 2 * s0) * (11 * (s0 + r) - (11 : ℚ) / 2) := by
      have hrhs : 0 ≤ (4 * r + (22 * s0 ^ 2 - 9 * s0 - 1)) ^ 2 +
          (1 - 2 * s0) * (242 * s0 ^ 3 - 165 * s0 ^ 2 + 32 * s0 - 1) :=
        add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt h12s0_pos) hcub)
      linarith
    exact lt_of_mul_lt_and_poly hden_pos hE_c3' hpoly
  have hQ0 : 8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 < E := by
    by_cases hM58 : (5 : ℚ) / 8 ≤ s0 + r
    · have hid : (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4) -
          (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1) = (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 := by ring
      have hnn : 0 ≤ (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith
    · have hE_gt2 : (2 : ℚ) < E := lt_of_mul_lt_and_poly h12s0_pos hE_pair (by linarith)
      have hm_hi : s0 + r - (1 : ℚ) / 4 < (3 : ℚ) / 8 := by linarith
      have hm_lo : 0 ≤ s0 + r - (1 : ℚ) / 4 := by linarith
      have hsq : (s0 + r - (1 : ℚ) / 4) ^ 2 ≤ ((3 : ℚ) / 8) ^ 2 := by nlinarith
      have hid : 8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 = 8 * (s0 + r - (1 : ℚ) / 4) ^ 2 + (1 : ℚ) / 2 := by ring
      linarith
  exact ⟨hQ3a, hQ3b, hQ0⟩
lemma poly_case4a {s0 r E : ℚ} (hs0_lo : (1 : ℚ) / 4 ≤ s0) (hs0_hi : s0 ≤ (1 : ℚ) / 3)
    (hr_lo : (1 : ℚ) / 2 ≤ r) (hr_hi : r ≤ 2 * s0)
    (hE_c4 : 2 * r * (1 - r) + r * (1 - 2 * s0) < E * (1 - 2 * s0) * (1 - r)) :
    (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E) ∧
    (11 * (s0 + r) - (11 : ℚ) / 2 < E) ∧
    (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 < E) := by
  have h12s0 : 0 < 1 - 2 * s0 := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hden_pos : 0 < (1 - 2 * s0) * (1 - r) := mul_pos h12s0 h1r
  have hE_c4' : 2 * r * (1 - r) + r * (1 - 2 * s0) < E * ((1 - 2 * s0) * (1 - r)) := by linarith
  have hQ3a_Q0 : 8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 ≤
      12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 := by
    have hid : (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4) -
        (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1) = (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 := by ring
    have hnn : 0 ≤ (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  set x : ℚ := (s0 - (1 : ℚ) / 4) / ((1 : ℚ) / 12)
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hx1' : 0 ≤ 1 - x := by linarith
  have hs0_eq : s0 = (1 : ℚ) / 4 + (1 : ℚ) / 12 * x := by dsimp [x]; ring
  have hQ3a : 12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E := by
    by_cases hzero : 2 * s0 - (1 : ℚ) / 2 = 0
    · have hs0_v : s0 = (1 : ℚ) / 4 := by linarith
      have hr_v : r = (1 : ℚ) / 2 := by linarith
      rw [hs0_v, hr_v] at hE_c4 ⊢
      norm_num at hE_c4 ⊢
      linarith
    · have hden_y : 0 < 2 * s0 - (1 : ℚ) / 2 := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
      set y : ℚ := (r - (1 : ℚ) / 2) / (2 * s0 - (1 : ℚ) / 2)
      have hy0 : 0 ≤ y := div_nonneg (by linarith) (le_of_lt hden_y)
      have hy1 : y ≤ 1 := (div_le_one hden_y).mpr (by linarith)
      have hy1' : 0 ≤ 1 - y := by linarith
      have hr_eq : r = (1 : ℚ) / 2 + y * (2 * s0 - (1 : ℚ) / 2) := by
        dsimp [y]; rw [div_mul_cancel₀ _ (ne_of_gt hden_y)]; ring
      have hpoly : 0 ≤ 4 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
          (1 - 2 * s0) * (1 - r) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) := by
        have hid : 4 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
            (1 - 2 * s0) * (1 - r) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) =
            ((3 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (5 : ℚ) / 4 * (x)^1 * (1 - x)^3 + (121 : ℚ) / 72 * (x)^2 * (1 - x)^2 + (41 : ℚ) / 36 * (x)^3 * (1 - x)^1 + (1 : ℚ) / 3 * (x)^4 * (1 - x)^0) * (y)^0 * (1 - y)^3 + ((9 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (27 : ℚ) / 8 * (x)^1 * (1 - x)^3 + (143 : ℚ) / 36 * (x)^2 * (1 - x)^2 + (265 : ℚ) / 108 * (x)^3 * (1 - x)^1 + (13 : ℚ) / 18 * (x)^4 * (1 - x)^0) * (y)^1 * (1 - y)^2 + ((9 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (3 : ℚ) * (x)^1 * (1 - x)^3 + (23 : ℚ) / 8 * (x)^2 * (1 - x)^2 + (40 : ℚ) / 27 * (x)^3 * (1 - x)^1 + (23 : ℚ) / 54 * (x)^4 * (1 - x)^0) * (y)^2 * (1 - y)^1 + ((3 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (7 : ℚ) / 8 * (x)^1 * (1 - x)^3 + (7 : ℚ) / 12 * (x)^2 * (1 - x)^2 + (5 : ℚ) / 18 * (x)^3 * (1 - x)^1 + (1 : ℚ) / 9 * (x)^4 * (1 - x)^0) * (y)^3 * (1 - y)^0 := by rw [hr_eq, hs0_eq]; ring
        rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 0 3) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 1 2)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 2 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 3 0)
      exact lt_of_mul_lt_and_poly hden_pos hE_c4' (by linarith)
  have hQ3b : 11 * (s0 + r) - (11 : ℚ) / 2 < E := by
    have hcub : 0 ≤ 88 * s0 ^ 3 + 52 * s0 ^ 2 - 46 * s0 + 7 := by
      have hid : 88 * s0 ^ 3 + 52 * s0 ^ 2 - 46 * s0 + 7 = (1 : ℚ) / 8 * (x)^0 * (1 - x)^3 + (1 : ℚ) / 12 * (x)^1 * (1 - x)^2 + (11 : ℚ) / 18 * (x)^2 * (1 - x)^1 + (19 : ℚ) / 27 * (x)^3 * (1 - x)^0 := by
        rw [hs0_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 3) (bterm1_nn (by norm_num) hx0 hx1' 1 2)) (bterm1_nn (by norm_num) hx0 hx1' 2 1)) (bterm1_nn (by norm_num) hx0 hx1' 3 0)
    have h922 : 0 < 9 - 22 * s0 := by linarith
    have hcomp : 8 * (9 - 22 * s0) * (2 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
        (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2))) =
        (4 * (9 - 22 * s0) * r + (-44 * s0 ^ 2 + 84 * s0 - 27)) ^ 2 +
        (9 - 22 * s0) * (88 * s0 ^ 3 + 52 * s0 ^ 2 - 46 * s0 + 7) := by ring
    have hrhs : 0 ≤ 8 * (9 - 22 * s0) * (2 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
        (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2))) := by
      rw [hcomp]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt h922) hcub)
    have hpoly : 0 ≤ 2 * r * (1 - r) + r * (1 - 2 * s0) -
        (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2) := by
      have hpos : 0 < 16 * (9 - 22 * s0) := by linarith
      have hmul : 0 ≤ (16 * (9 - 22 * s0)) * (2 * r * (1 - r) + r * (1 - 2 * s0) -
          (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2)) := by linarith
      exact nonneg_of_mul_nonneg_right hmul hpos
    exact lt_of_mul_lt_and_poly hden_pos hE_c4' hpoly
  exact ⟨hQ3a, hQ3b, by linarith⟩
lemma poly_case4b {s0 r E : ℚ} (hs0_lo : (1 : ℚ) / 3 ≤ s0) (hs0_hi : s0 < (2 : ℚ) / 5)
    (hr_lo : (1 : ℚ) / 2 ≤ r) (hr_hi : r ≤ 1 - s0)
    (hE_c4 : 2 * r * (1 - r) + r * (1 - 2 * s0) < E * (1 - 2 * s0) * (1 - r)) :
    (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E) ∧
    (11 * (s0 + r) - (11 : ℚ) / 2 < E) ∧
    (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 < E) := by
  have h12s0 : 0 < 1 - 2 * s0 := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hden_pos : 0 < (1 - 2 * s0) * (1 - r) := mul_pos h12s0 h1r
  have hE_c4' : 2 * r * (1 - r) + r * (1 - 2 * s0) < E * ((1 - 2 * s0) * (1 - r)) := by linarith
  have hQ3a_Q0 : 8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 ≤
      12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 := by
    have hid : (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4) -
        (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1) = (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 := by ring
    have hnn : 0 ≤ (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  set x : ℚ := (s0 - (1 : ℚ) / 3) / ((1 : ℚ) / 15)
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hx1' : 0 ≤ 1 - x := by linarith
  have hs0_eq : s0 = (1 : ℚ) / 3 + (1 : ℚ) / 15 * x := by dsimp [x]; ring
  have hden_y : 0 < (1 : ℚ) / 2 - s0 := by linarith
  set y : ℚ := (r - (1 : ℚ) / 2) / ((1 : ℚ) / 2 - s0)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (le_of_lt hden_y)
  have hy1 : y ≤ 1 := (div_le_one hden_y).mpr (by linarith)
  have hy1' : 0 ≤ 1 - y := by linarith
  have hr_eq : r = (1 : ℚ) / 2 + y * ((1 : ℚ) / 2 - s0) := by
    dsimp [y]; rw [div_mul_cancel₀ _ (ne_of_gt hden_y)]; ring
  have hQ3a : 12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E := by
    have hpoly : 0 ≤ 4 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
        (1 - 2 * s0) * (1 - r) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) := by
      have hid : 4 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
          (1 - 2 * s0) * (1 - r) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) =
          ((1 : ℚ) / 3 * (x)^0 * (1 - x)^4 + (67 : ℚ) / 45 * (x)^1 * (1 - x)^3 + (593 : ℚ) / 225 * (x)^2 * (1 - x)^2 + (269 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (84 : ℚ) / 125 * (x)^4 * (1 - x)^0) * (y)^0 * (1 - y)^3 + ((13 : ℚ) / 18 * (x)^0 * (1 - x)^4 + (482 : ℚ) / 135 * (x)^1 * (1 - x)^3 + (1543 : ℚ) / 225 * (x)^2 * (1 - x)^2 + (2222 : ℚ) / 375 * (x)^3 * (1 - x)^1 + (2397 : ℚ) / 1250 * (x)^4 * (1 - x)^0) * (y)^1 * (1 - y)^2 + ((23 : ℚ) / 54 * (x)^0 * (1 - x)^4 + (70 : ℚ) / 27 * (x)^1 * (1 - x)^3 + (17 : ℚ) / 3 * (x)^2 * (1 - x)^2 + (662 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (449 : ℚ) / 250 * (x)^4 * (1 - x)^0) * (y)^2 * (1 - y)^1 + ((1 : ℚ) / 9 * (x)^0 * (1 - x)^4 + (31 : ℚ) / 45 * (x)^1 * (1 - x)^3 + (361 : ℚ) / 225 * (x)^2 * (1 - x)^2 + (119 : ℚ) / 75 * (x)^3 * (1 - x)^1 + (14 : ℚ) / 25 * (x)^4 * (1 - x)^0) * (y)^3 * (1 - y)^0 := by rw [hr_eq, hs0_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 0 3) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 1 2)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 2 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 3 0)
    exact lt_of_mul_lt_and_poly hden_pos hE_c4' (by linarith)
  have hQ3b : 11 * (s0 + r) - (11 : ℚ) / 2 < E := by
    have hpoly : 0 ≤ 2 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
        (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2)) := by
      have hid : 2 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
          (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2)) =
          ((1 : ℚ) / 9 * (x)^0 * (1 - x)^3 + (4 : ℚ) / 9 * (x)^1 * (1 - x)^2 + (49 : ℚ) / 75 * (x)^2 * (1 - x)^1 + (8 : ℚ) / 25 * (x)^3 * (1 - x)^0) * (y)^0 * (1 - y)^2 + ((7 : ℚ) / 54 * (x)^0 * (1 - x)^3 + (23 : ℚ) / 30 * (x)^1 * (1 - x)^2 + (63 : ℚ) / 50 * (x)^2 * (1 - x)^1 + (159 : ℚ) / 250 * (x)^3 * (1 - x)^0) * (y)^1 * (1 - y)^1 + ((1 : ℚ) / 9 * (x)^0 * (1 - x)^3 + (4 : ℚ) / 9 * (x)^1 * (1 - x)^2 + (49 : ℚ) / 75 * (x)^2 * (1 - x)^1 + (8 : ℚ) / 25 * (x)^3 * (1 - x)^0) * (y)^2 * (1 - y)^0 := by rw [hr_eq, hs0_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 3) (bterm1_nn (by norm_num) hx0 hx1' 1 2)) (bterm1_nn (by norm_num) hx0 hx1' 2 1)) (bterm1_nn (by norm_num) hx0 hx1' 3 0)) hy0 hy1' 0 2) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 3) (bterm1_nn (by norm_num) hx0 hx1' 1 2)) (bterm1_nn (by norm_num) hx0 hx1' 2 1)) (bterm1_nn (by norm_num) hx0 hx1' 3 0)) hy0 hy1' 1 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 3) (bterm1_nn (by norm_num) hx0 hx1' 1 2)) (bterm1_nn (by norm_num) hx0 hx1' 2 1)) (bterm1_nn (by norm_num) hx0 hx1' 3 0)) hy0 hy1' 2 0)
    exact lt_of_mul_lt_and_poly hden_pos hE_c4' (by linarith)
  exact ⟨hQ3a, hQ3b, by linarith⟩
set_option maxHeartbeats 400000 in
lemma three_color_subset_floors_aux {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (W : Finset V) (hW : Fintype.card V ≤ 2 * #W) :
    let n : ℚ := (Fintype.card V : ℚ)
    let M : ℚ := (#W : ℚ) / n
    let E : ℚ := 50 * ((H.induce (W : Set V)).edgeSet.ncard : ℚ) / n ^ 2
    (8 * M ^ 2 - 4 * M + 1 < E) ∧
    (12 * M ^ 2 - (17 : ℚ) / 2 * M + (9 : ℚ) / 4 < E) ∧
    (11 * M - (11 : ℚ) / 2 < E) := by
  dsimp only
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  let C : Fin 3 → Finset V := fun i => W.filter (fun v => col v = i)
  have hC_ind : ∀ i : Fin 3, ∀ x ∈ C i, ∀ y ∈ C i, ¬ H.Adj x y := by
    intro i x hx y hy hxy
    exact hcol x y hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hC_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  have hC_lt : ∀ i : Fin 3, 5 * #(C i) < 2 * n := by
    intro i
    have hind : H.IsIndepSet (C i : Set V) := fun x hx y hy _ hxy =>
      hC_ind i x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
    have := hα (C i : Set V) hind
    rwa [Set.ncard_coe_finset] at this
  have hperm : ∃ i0 i1 i2 : Fin 3, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
      #(C i2) ≤ #(C i1) ∧ #(C i1) ≤ #(C i0) ∧
      C i0 ∪ C i1 ∪ C i2 = W := by
    have hU : C 0 ∪ C 1 ∪ C 2 = W := by
      ext v; simp only [C, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hv
        match h : col v with
        | ⟨0, _⟩ => left; left; exact ⟨hv, rfl⟩
        | ⟨1, _⟩ => left; right; exact ⟨hv, rfl⟩
        | ⟨2, _⟩ => right; exact ⟨hv, rfl⟩
    by_cases h01 : #(C 1) ≤ #(C 0)
    · by_cases h12 : #(C 2) ≤ #(C 1)
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, h01, hU⟩
      · by_cases h02 : #(C 2) ≤ #(C 0)
        · exact ⟨0, 2, 1, by decide, by decide, by decide, by omega, h02, by
            rw [← hU]; ext v; simp only [Finset.mem_union]; tauto⟩
        · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, by omega, by
            rw [← hU]; ext v; simp only [Finset.mem_union]; tauto⟩
    · by_cases h02 : #(C 2) ≤ #(C 0)
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, by omega, by
          rw [← hU]; ext v; simp only [Finset.mem_union]; tauto⟩
      · by_cases h12 : #(C 2) ≤ #(C 1)
        · exact ⟨1, 2, 0, by decide, by decide, by decide, by omega, h12, by
            rw [← hU]; ext v; simp only [Finset.mem_union]; tauto⟩
        · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega, by
            rw [← hU]; ext v; simp only [Finset.mem_union]; tauto⟩
  obtain ⟨i0, i1, i2, h01, h02, h12, hs21, hs10, hW_eq⟩ := hperm
  let A0 := C i0; let A1 := C i1; let A2 := C i2
  have hA21 : #A2 ≤ #A1 := hs21
  have hA10 : #A1 ≤ #A0 := hs10
  have hd01 : Disjoint A0 A1 := hC_disj i0 i1 h01
  have hd02 : Disjoint A0 A2 := hC_disj i0 i2 h02
  have hd12 : Disjoint A1 A2 := hC_disj i1 i2 h12
  have hd01_2 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hA0_ind : ∀ x ∈ A0, ∀ y ∈ A0, ¬ H.Adj x y := hC_ind i0
  have hA1_ind : ∀ x ∈ A1, ∀ y ∈ A1, ¬ H.Adj x y := hC_ind i1
  have hA2_ind : ∀ x ∈ A2, ∀ y ∈ A2, ¬ H.Adj x y := hC_ind i2
  have hcardW : #W = #A0 + #A1 + #A2 := by
    rw [← hW_eq, Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01]
  have hedgeW : (H.induce (W : Set V)).edgeSet.ncard =
      crossEdges H A0 A1 + crossEdges H A0 A2 + crossEdges H A1 A2 := by
    have h2 := two_mul_induce_edgeSet_ncard H W
    have hce : crossEdges H W W = 2 * (H.induce (W : Set V)).edgeSet.ncard := by
      dsimp [crossEdges]; exact h2.symm
    have hce_exp : crossEdges H W W =
        2 * (crossEdges H A0 A1 + crossEdges H A0 A2 + crossEdges H A1 A2) := by
      calc crossEdges H W W = crossEdges H (A0 ∪ A1 ∪ A2) (A0 ∪ A1 ∪ A2) := by rw [hW_eq]
        _ = crossEdges H (A0 ∪ A1) (A0 ∪ A1 ∪ A2) + crossEdges H A2 (A0 ∪ A1 ∪ A2) :=
            crossEdges_union_left H hd01_2
        _ = (crossEdges H A0 (A0 ∪ A1 ∪ A2) + crossEdges H A1 (A0 ∪ A1 ∪ A2)) +
            crossEdges H A2 (A0 ∪ A1 ∪ A2) := by rw [crossEdges_union_left H hd01]
        _ = 2 * (crossEdges H A0 A1 + crossEdges H A0 A2 + crossEdges H A1 A2) := by
            simp only [crossEdges_union_right H hd01_2, crossEdges_union_right H hd01,
              crossEdges_indep_self H hA0_ind, crossEdges_indep_self H hA1_ind,
              crossEdges_indep_self H hA2_ind, crossEdges_comm H A1 A0,
              crossEdges_comm H A2 A0, crossEdges_comm H A2 A1]
            ring
    omega
  set s0 : ℚ := (#A0 : ℚ) / (n : ℚ)
  set s1 : ℚ := (#A1 : ℚ) / (n : ℚ)
  set s2 : ℚ := (#A2 : ℚ) / (n : ℚ)
  set M : ℚ := (#W : ℚ) / (n : ℚ)
  set E01 : ℚ := 50 * (crossEdges H A0 A1 : ℚ) / (n : ℚ) ^ 2
  set E02 : ℚ := 50 * (crossEdges H A0 A2 : ℚ) / (n : ℚ) ^ 2
  set E12 : ℚ := 50 * (crossEdges H A1 A2 : ℚ) / (n : ℚ) ^ 2
  set E : ℚ := 50 * ((H.induce (W : Set V)).edgeSet.ncard : ℚ) / (n : ℚ) ^ 2
  have hM_eq : M = s0 + s1 + s2 := by
    dsimp only [M, s0, s1, s2]; rw [hcardW]; push_cast; ring
  have hE_eq : E = E01 + E02 + E12 := by
    dsimp only [E, E01, E02, E12]; rw [hedgeW]; push_cast; ring
  have hs0_nn : 0 ≤ s0 := by positivity
  have hs1_nn : 0 ≤ s1 := by positivity
  have hs2_nn : 0 ≤ s2 := by positivity
  have hs21_q : s2 ≤ s1 := by dsimp only [s2, s1]; gcongr
  have hs10_q : s1 ≤ s0 := by dsimp only [s1, s0]; gcongr
  have hs0_lt : s0 < (2 : ℚ) / 5 := by
    dsimp only [s0]; rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℚ) < 5)]
    have : (5 : ℚ) * (#A0 : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hC_lt i0
    linarith
  have hM_ge : (1 : ℚ) / 2 ≤ M := by
    dsimp only [M]; rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hn_pos]
    have : (n : ℚ) ≤ 2 * (#W : ℚ) := by exact_mod_cast hW
    linarith
  have hM_le : M ≤ 1 := by
    dsimp only [M]; rw [div_le_one hn_pos]; exact_mod_cast Finset.card_le_univ W
  have hE01_nn : 0 ≤ E01 := by positivity
  have hE02_nn : 0 ≤ E02 := by positivity
  have hE12_nn : 0 ≤ E12 := by positivity
  have hpair_cut : ∀ (X Y : Finset V), Disjoint X Y →
      (∀ x ∈ X, ∀ y ∈ X, ¬ H.Adj x y) → (∀ x ∈ Y, ∀ y ∈ Y, ¬ H.Adj x y) →
      2 * #X < n → n ≤ 2 * (#X + #Y) →
      2 * ((#Y : ℚ) / (n : ℚ)) <
        (50 * (crossEdges H X Y : ℚ) / (n : ℚ) ^ 2) * (1 - 2 * ((#X : ℚ) / (n : ℚ))) := by
    intro X Y hd hX hY hXlt hXY
    have hc := indep_fractional_cut H hH Y X hd.symm hY hXlt (by omega)
    rw [crossEdges_indep_self H hX, crossEdges_comm H Y X] at hc
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hc
    have hdiv := div_lt_div_of_pos_right hc (by positivity : (0 : ℚ) < (n : ℚ) ^ 3)
    have hL : 2 * (#Y : ℚ) * (n : ℚ) ^ 2 / (n : ℚ) ^ 3 = 2 * ((#Y : ℚ) / (n : ℚ)) := by
      field_simp [ne_of_gt hn_pos]
    have hR : 50 * (crossEdges H X Y : ℚ) * ((n : ℚ) - 2 * (#X : ℚ)) / (n : ℚ) ^ 3 =
        (50 * (crossEdges H X Y : ℚ) / (n : ℚ) ^ 2) * (1 - 2 * ((#X : ℚ) / (n : ℚ))) := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have htri_cut : ∀ (X Y Z : Finset V), Disjoint X Y → Disjoint X Z → Disjoint Y Z →
      (∀ x ∈ X, ∀ y ∈ X, ¬ H.Adj x y) → (∀ x ∈ Y, ∀ y ∈ Y, ¬ H.Adj x y) →
      (∀ x ∈ Z, ∀ y ∈ Z, ¬ H.Adj x y) →
      2 * (#X + #Y) < n → n ≤ 2 * (#X + #Y + #Z) →
      (2 * ((#X : ℚ) / (n : ℚ) + (#Y : ℚ) / (n : ℚ) + (#Z : ℚ) / (n : ℚ)) - 1) *
        (50 * (crossEdges H X Z : ℚ) / (n : ℚ) ^ 2 + 50 * (crossEdges H Y Z : ℚ) / (n : ℚ) ^ 2) <
      2 * ((#Z : ℚ) / (n : ℚ)) *
        ((50 * (crossEdges H X Y : ℚ) / (n : ℚ) ^ 2 + 50 * (crossEdges H X Z : ℚ) / (n : ℚ) ^ 2 +
          50 * (crossEdges H Y Z : ℚ) / (n : ℚ) ^ 2) - 1) := by
    intro X Y Z hXY hXZ hYZ hX hY hZ hSlt hcov
    have hd_Z_XY : Disjoint Z (X ∪ Y) := Finset.disjoint_union_right.mpr ⟨hXZ.symm, hYZ.symm⟩
    have hc := indep_fractional_cut H hH Z (X ∪ Y) hd_Z_XY hZ
      (by rw [Finset.card_union_of_disjoint hXY]; exact hSlt)
      (by rw [Finset.card_union_of_disjoint hXY]; omega)
    rw [Finset.card_union_of_disjoint hXY, crossEdges_union_right H hXY,
      crossEdges_union_left H hXY, crossEdges_union_right H hXY, crossEdges_union_right H hXY,
      crossEdges_indep_self H hX, crossEdges_indep_self H hY,
      crossEdges_comm H Y X, crossEdges_comm H Z X, crossEdges_comm H Z Y] at hc
    have hdiv := div_lt_div_of_pos_right hc (by positivity : (0 : ℚ) < (n : ℚ) ^ 3)
    have hL : 2 * (#Z : ℚ) * (n : ℚ) ^ 2 / (n : ℚ) ^ 3 = 2 * ((#Z : ℚ) / (n : ℚ)) := by
      field_simp [ne_of_gt hn_pos]
    have hR : (50 * ((crossEdges H X Z + crossEdges H Y Z : ℕ) : ℚ) *
        ((n : ℚ) - 2 * ((#X + #Y : ℕ) : ℚ)) +
        50 * ((0 + crossEdges H X Y + (crossEdges H X Y + 0) : ℕ) : ℚ) * (#Z : ℚ)) / (n : ℚ) ^ 3 =
        (50 * (crossEdges H X Z : ℚ) / (n : ℚ) ^ 2 + 50 * (crossEdges H Y Z : ℚ) / (n : ℚ) ^ 2) *
          (1 - 2 * ((#X : ℚ) / (n : ℚ)) - 2 * ((#Y : ℚ) / (n : ℚ))) +
        2 * (50 * (crossEdges H X Y : ℚ) / (n : ℚ) ^ 2) * ((#Z : ℚ) / (n : ℚ)) := by
      push_cast; field_simp [ne_of_gt hn_pos]; ring
    rw [hL, hR] at hdiv
    linarith
  have hE_main :
      (12 * M ^ 2 - (17 : ℚ) / 2 * M + (9 : ℚ) / 4 < E) ∧
      (11 * M - (11 : ℚ) / 2 < E) ∧
      (8 * M ^ 2 - 4 * M + 1 < E) := by
    by_cases h01_lt : 2 * (#A0 + #A1) < n
    · have h02_lt : 2 * (#A0 + #A2) < n := by omega
      have h12_lt : 2 * (#A1 + #A2) < n := by omega
      have hc2 := htri_cut A0 A1 A2 hd01 hd02 hd12 hA0_ind hA1_ind hA2_ind h01_lt (by omega)
      have hc1 := htri_cut A0 A2 A1 hd02 hd01 hd12.symm hA0_ind hA2_ind hA1_ind h02_lt (by omega)
      have hc0 := htri_cut A1 A2 A0 hd12 hd01.symm hd02.symm hA1_ind hA2_ind hA0_ind h12_lt (by omega)
      rw [crossEdges_comm H A2 A1] at hc1
      rw [crossEdges_comm H A1 A0, crossEdges_comm H A2 A0] at hc0
      change (2 * (s0 + s1 + s2) - 1) * (E02 + E12) < 2 * s2 * (E01 + E02 + E12 - 1) at hc2
      change (2 * (s0 + s2 + s1) - 1) * (E01 + E12) < 2 * s1 * (E02 + E01 + E12 - 1) at hc1
      change (2 * (s1 + s2 + s0) - 1) * (E01 + E02) < 2 * s0 * (E12 + E01 + E02 - 1) at hc0
      have hsum : (2 * M - 1) * (2 * E) < 2 * M * (E - 1) := by
        have hL : (2 * M - 1) * (2 * E) =
            (2 * (s0 + s1 + s2) - 1) * (E02 + E12) +
            (2 * (s0 + s2 + s1) - 1) * (E01 + E12) +
            (2 * (s1 + s2 + s0) - 1) * (E01 + E02) := by rw [hM_eq, hE_eq]; ring
        have hR : 2 * M * (E - 1) =
            2 * s2 * (E01 + E02 + E12 - 1) +
            2 * s1 * (E02 + E01 + E12 - 1) +
            2 * s0 * (E12 + E01 + E02 - 1) := by rw [hM_eq, hE_eq]; ring
        linarith
      have hM_lt1 : M < 1 := by
        have : s0 + s1 < (1 : ℚ) / 2 := by
          dsimp only [s0, s1]; rw [← add_div, div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℚ) < 2)]
          have : 2 * ((#A0 : ℚ) + (#A1 : ℚ)) < (n : ℚ) := by exact_mod_cast h01_lt
          linarith
        linarith
      exact poly_case1 hM_ge hM_lt1 (by linarith)
    · push Not at h01_lt
      have hA0_lt2 : 2 * #A0 < n := by have := hC_lt i0; change 5 * #A0 < 2 * n at this; omega
      have hA1_lt2 : 2 * #A1 < n := by have := hC_lt i1; change 5 * #A1 < 2 * n at this; omega
      have he01_a := hpair_cut A0 A1 hd01 hA0_ind hA1_ind hA0_lt2 h01_lt
      have he01_b := hpair_cut A1 A0 hd01.symm hA1_ind hA0_ind hA1_lt2 (by omega)
      rw [crossEdges_comm H A1 A0] at he01_b
      change 2 * s1 < E01 * (1 - 2 * s0) at he01_a
      change 2 * s0 < E01 * (1 - 2 * s1) at he01_b
      by_cases h02_lt : 2 * (#A0 + #A2) < n
      · have h12_lt : 2 * (#A1 + #A2) < n := by omega
        have hc1 := htri_cut A0 A2 A1 hd02 hd01 hd12.symm hA0_ind hA2_ind hA1_ind h02_lt (by omega)
        have hc0 := htri_cut A1 A2 A0 hd12 hd01.symm hd02.symm hA1_ind hA2_ind hA0_ind h12_lt (by omega)
        rw [crossEdges_comm H A2 A1] at hc1
        rw [crossEdges_comm H A1 A0, crossEdges_comm H A2 A0] at hc0
        change (2 * (s0 + s2 + s1) - 1) * (E01 + E12) < 2 * s1 * (E02 + E01 + E12 - 1) at hc1
        change (2 * (s1 + s2 + s0) - 1) * (E01 + E02) < 2 * s0 * (E12 + E01 + E02 - 1) at hc0
        set u : ℚ := s0 + s1
        have hu_lo : (1 : ℚ) / 2 ≤ u := by
          dsimp only [u, s0, s1]; rw [← add_div, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hn_pos]
          have : (n : ℚ) ≤ 2 * ((#A0 : ℚ) + (#A1 : ℚ)) := by exact_mod_cast h01_lt
          linarith
        have hu_hi : u ≤ (4 : ℚ) / 5 := by linarith
        have hs2_hi : 2 * s2 ≤ 1 - u := by
          have : s0 + s2 < (1 : ℚ) / 2 := by
            dsimp only [s0, s2]; rw [← add_div, div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℚ) < 2)]
            have : 2 * ((#A0 : ℚ) + (#A2 : ℚ)) < (n : ℚ) := by exact_mod_cast h02_lt
            linarith
          linarith
        have hE01_u : u < E01 * (1 - u) := by linarith
        have hM_u : M = u + s2 := by linarith
        have hE_c2 : u * (1 + 2 * s2) < E * (1 - u) * (1 - 2 * s2) := by
          have h1 : 2 * u + (2 * M - 1) * E01 < E * (1 - 2 * s2) := by
            have hL : (2 * (s0 + s2 + s1) - 1) * (E01 + E12) +
                (2 * (s1 + s2 + s0) - 1) * (E01 + E02) = (2 * M - 1) * (E + E01) := by rw [hM_eq, hE_eq]; ring
            have hR : 2 * s1 * (E02 + E01 + E12 - 1) + 2 * s0 * (E12 + E01 + E02 - 1) =
                2 * u * (E - 1) := by rw [hE_eq]; dsimp only [u]; ring
            have hdiff : E * (1 - 2 * s2) - (2 * u + (2 * M - 1) * E01) =
                2 * u * (E - 1) - (2 * M - 1) * (E + E01) := by rw [hM_u]; ring
            linarith
          have h1u_pos : 0 < 1 - u := by linarith
          have h2M_nn : 0 ≤ 2 * M - 1 := by linarith
          have h2 : (1 - u) * (2 * u + (2 * M - 1) * E01) < (1 - u) * (E * (1 - 2 * s2)) :=
            mul_lt_mul_of_pos_left h1 h1u_pos
          have h3 : (2 * M - 1) * u ≤ (2 * M - 1) * (E01 * (1 - u)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hE01_u) h2M_nn
          have hid : u * (1 + 2 * s2) = (1 - u) * (2 * u) + (2 * M - 1) * u := by rw [hM_u]; ring
          have hL2 : (1 - u) * (2 * u + (2 * M - 1) * E01) =
              (1 - u) * (2 * u) + (2 * M - 1) * (E01 * (1 - u)) := by ring
          have hR2 : (1 - u) * (E * (1 - 2 * s2)) = E * (1 - u) * (1 - 2 * s2) := by ring
          linarith
        rw [hM_u]
        exact poly_case2 hu_lo hu_hi hs2_nn hs2_hi hE_c2
      · push Not at h02_lt
        have he02_a := hpair_cut A0 A2 hd02 hA0_ind hA2_ind hA0_lt2 h02_lt
        change 2 * s2 < E02 * (1 - 2 * s0) at he02_a
        set r : ℚ := s1 + s2
        have hE0102 : 2 * r < (E01 + E02) * (1 - 2 * s0) := by linarith
        have hM_r : M = s0 + r := by linarith
        have h12s0_pos : 0 < 1 - 2 * s0 := by linarith
        by_cases h12_lt : 2 * (#A1 + #A2) < n
        · have hc0 := htri_cut A1 A2 A0 hd12 hd01.symm hd02.symm hA1_ind hA2_ind hA0_ind h12_lt (by omega)
          rw [crossEdges_comm H A1 A0, crossEdges_comm H A2 A0] at hc0
          change (2 * (s1 + s2 + s0) - 1) * (E01 + E02) < 2 * s0 * (E12 + E01 + E02 - 1) at hc0
          have hs0_s2 : (1 : ℚ) / 2 ≤ s0 + s2 := by
            dsimp only [s0, s2]; rw [← add_div, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hn_pos]
            have : (n : ℚ) ≤ 2 * ((#A0 : ℚ) + (#A2 : ℚ)) := by exact_mod_cast h02_lt
            linarith
          have hs0_lo : (1 : ℚ) / 4 ≤ s0 := by linarith
          have hr_lo : 1 - 2 * s0 ≤ r := by linarith
          have hr_hi : r < (1 : ℚ) / 2 := by
            dsimp only [r, s1, s2]; rw [← add_div, div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℚ) < 2)]
            have : 2 * ((#A1 : ℚ) + (#A2 : ℚ)) < (n : ℚ) := by exact_mod_cast h12_lt
            linarith
          have hE_c3 : s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r < E * s0 * (1 - 2 * s0) := by
            have h1 : (2 * (s0 + r) - 1) * (E01 + E02) < 2 * s0 * (E - 1) := by
              have hL : (2 * (s1 + s2 + s0) - 1) * (E01 + E02) = (2 * (s0 + r) - 1) * (E01 + E02) := by
                dsimp only [r]; ring
              have hR : 2 * s0 * (E12 + E01 + E02 - 1) = 2 * s0 * (E - 1) := by rw [hE_eq]; ring
              linarith
            have h2M_nn : 0 ≤ 2 * (s0 + r) - 1 := by linarith
            have h2 : (1 - 2 * s0) * ((2 * (s0 + r) - 1) * (E01 + E02)) <
                (1 - 2 * s0) * (2 * s0 * (E - 1)) := mul_lt_mul_of_pos_left h1 h12s0_pos
            have h3 : (2 * (s0 + r) - 1) * (2 * r) ≤
                (2 * (s0 + r) - 1) * ((E01 + E02) * (1 - 2 * s0)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hE0102) h2M_nn
            have hL2 : (1 - 2 * s0) * ((2 * (s0 + r) - 1) * (E01 + E02)) =
                (2 * (s0 + r) - 1) * ((E01 + E02) * (1 - 2 * s0)) := by ring
            have hR2 : (1 - 2 * s0) * (2 * s0 * (E - 1)) =
                2 * (E * s0 * (1 - 2 * s0) - s0 * (1 - 2 * s0)) := by ring
            have hM2 : (2 * (s0 + r) - 1) * (2 * r) = 2 * ((2 * (s0 + r) - 1) * r) := by ring
            linarith
          have hE_pair : 2 * r < E * (1 - 2 * s0) := by
            have h3 : (E01 + E02) * (1 - 2 * s0) ≤ E * (1 - 2 * s0) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h12s0_pos)
            linarith
          rw [hM_r]
          exact poly_case3 hs0_lo hs0_lt hr_lo hr_hi hE_c3 hE_pair
        · push Not at h12_lt
          have hA2_lt2 : 2 * #A2 < n := by have := hC_lt i2; change 5 * #A2 < 2 * n at this; omega
          have he12_a := hpair_cut A1 A2 hd12 hA1_ind hA2_ind hA1_lt2 h12_lt
          have he12_b := hpair_cut A2 A1 hd12.symm hA2_ind hA1_ind hA2_lt2 (by omega)
          rw [crossEdges_comm H A2 A1] at he12_b
          change 2 * s2 < E12 * (1 - 2 * s1) at he12_a
          change 2 * s1 < E12 * (1 - 2 * s2) at he12_b
          have hE12_r : r < E12 * (1 - r) := by linarith
          have hr_lo : (1 : ℚ) / 2 ≤ r := by
            dsimp only [r, s1, s2]; rw [← add_div, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hn_pos]
            have : (n : ℚ) ≤ 2 * ((#A1 : ℚ) + (#A2 : ℚ)) := by exact_mod_cast h12_lt
            linarith
          have hr_le_2s0 : r ≤ 2 * s0 := by linarith
          have hr_le_1s0 : r ≤ 1 - s0 := by linarith
          have hs0_lo : (1 : ℚ) / 4 ≤ s0 := by linarith
          have h1r_pos : 0 < 1 - r := by linarith
          have hE_c4 : 2 * r * (1 - r) + r * (1 - 2 * s0) < E * (1 - 2 * s0) * (1 - r) := by
            have h1 : (1 - r) * (2 * r) < (1 - r) * ((E01 + E02) * (1 - 2 * s0)) :=
              mul_lt_mul_of_pos_left hE0102 h1r_pos
            have h2 : (1 - 2 * s0) * r < (1 - 2 * s0) * (E12 * (1 - r)) :=
              mul_lt_mul_of_pos_left hE12_r h12s0_pos
            have hR2 : (1 - r) * ((E01 + E02) * (1 - 2 * s0)) + (1 - 2 * s0) * (E12 * (1 - r)) =
                E * (1 - 2 * s0) * (1 - r) := by rw [hE_eq]; ring
            have hL2 : (1 - r) * (2 * r) + (1 - 2 * s0) * r =
                2 * r * (1 - r) + r * (1 - 2 * s0) := by ring
            linarith
          rw [hM_r]
          by_cases hs0_mid : s0 ≤ (1 : ℚ) / 3
          · exact poly_case4a hs0_lo hs0_mid hr_lo hr_le_2s0 hE_c4
          · push Not at hs0_mid
            exact poly_case4b (le_of_lt hs0_mid) hs0_lt hr_lo hr_le_1s0 hE_c4
  exact ⟨hE_main.2.2, hE_main.1, hE_main.2.1⟩
/-- Exact integer 3-colorable half-plus subset floors (`Q0`, `Q3a`, `Q3b`) for any `W : Set V`
    with `n ≤ 2 * |W|`. -/
lemma three_color_subset_floors {V : Type} [Fintype V] (H : SimpleGraph V)
    (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (W : Set V) (hW : Fintype.card V ≤ 2 * W.ncard) :
    let n : ℤ := (Fintype.card V : ℤ)
    let w : ℤ := (W.ncard : ℤ)
    let eW : ℤ := ((H.induce W).edgeSet.ncard : ℤ)
    (8 * w ^ 2 - 4 * w * n + n ^ 2 < 50 * eW) ∧
    (48 * w ^ 2 - 34 * w * n + 9 * n ^ 2 < 200 * eW) ∧
    (22 * w * n - 11 * n ^ 2 < 100 * eW) := by
  classical
  let Wf : Finset V := W.toFinset
  have hWf_coe : (Wf : Set V) = W := Set.coe_toFinset W
  have hWf_card : #Wf = W.ncard := by rw [← Set.ncard_coe_finset, hWf_coe]
  obtain ⟨h0, h3a, h3b⟩ := three_color_subset_floors_aux H col hcol hn hH hα Wf (by omega)
  rw [hWf_coe, hWf_card] at h0 h3a h3b
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℚ) < (Fintype.card V : ℚ) ^ 2 := by positivity
  have hq0 : 8 * (W.ncard : ℚ) ^ 2 - 4 * (W.ncard : ℚ) * (Fintype.card V : ℚ) + (Fintype.card V : ℚ) ^ 2 <
      50 * ((H.induce W).edgeSet.ncard : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right h0 hn2_pos
    have hL : (8 * ((W.ncard : ℚ) / (Fintype.card V : ℚ)) ^ 2 -
        4 * ((W.ncard : ℚ) / (Fintype.card V : ℚ)) + 1) * (Fintype.card V : ℚ) ^ 2 =
        8 * (W.ncard : ℚ) ^ 2 - 4 * (W.ncard : ℚ) * (Fintype.card V : ℚ) + (Fintype.card V : ℚ) ^ 2 := by
      field_simp [ne_of_gt hn_pos]
    have hR : 50 * ((H.induce W).edgeSet.ncard : ℚ) / (Fintype.card V : ℚ) ^ 2 * (Fintype.card V : ℚ) ^ 2 =
        50 * ((H.induce W).edgeSet.ncard : ℚ) := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have hq3a : 48 * (W.ncard : ℚ) ^ 2 - 34 * (W.ncard : ℚ) * (Fintype.card V : ℚ) + 9 * (Fintype.card V : ℚ) ^ 2 <
      200 * ((H.induce W).edgeSet.ncard : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right h3a (by positivity : (0 : ℚ) < 4 * (Fintype.card V : ℚ) ^ 2)
    have hL : (12 * ((W.ncard : ℚ) / (Fintype.card V : ℚ)) ^ 2 -
        (17 : ℚ) / 2 * ((W.ncard : ℚ) / (Fintype.card V : ℚ)) + (9 : ℚ) / 4) * (4 * (Fintype.card V : ℚ) ^ 2) =
        48 * (W.ncard : ℚ) ^ 2 - 34 * (W.ncard : ℚ) * (Fintype.card V : ℚ) + 9 * (Fintype.card V : ℚ) ^ 2 := by
      field_simp [ne_of_gt hn_pos]; ring
    have hR : 50 * ((H.induce W).edgeSet.ncard : ℚ) / (Fintype.card V : ℚ) ^ 2 * (4 * (Fintype.card V : ℚ) ^ 2) =
        200 * ((H.induce W).edgeSet.ncard : ℚ) := by
      field_simp [ne_of_gt hn_pos]; ring
    linarith
  have hq3b : 22 * (W.ncard : ℚ) * (Fintype.card V : ℚ) - 11 * (Fintype.card V : ℚ) ^ 2 <
      100 * ((H.induce W).edgeSet.ncard : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right h3b (by positivity : (0 : ℚ) < 2 * (Fintype.card V : ℚ) ^ 2)
    have hL : (11 * ((W.ncard : ℚ) / (Fintype.card V : ℚ)) - (11 : ℚ) / 2) * (2 * (Fintype.card V : ℚ) ^ 2) =
        22 * (W.ncard : ℚ) * (Fintype.card V : ℚ) - 11 * (Fintype.card V : ℚ) ^ 2 := by
      field_simp [ne_of_gt hn_pos]; ring
    have hR : 50 * ((H.induce W).edgeSet.ncard : ℚ) / (Fintype.card V : ℚ) ^ 2 * (2 * (Fintype.card V : ℚ) ^ 2) =
        100 * ((H.induce W).edgeSet.ncard : ℚ) := by
      field_simp [ne_of_gt hn_pos]; ring
    linarith
  exact ⟨by exact_mod_cast hq0, by exact_mod_cast hq3a, by exact_mod_cast hq3b⟩
lemma p0_p2_of_pet_hyp {n p0 p1 p2 e num den a b : ℕ}
    (hn : 0 < n) (hb : 0 < b) (hden : 0 < den) (h2ab : 2 * a ≤ b)
    (hp21 : p2 ≤ p1) (hp10 : p1 ≤ p0) (hsum : p0 + p1 + p2 = n)
    (h5p0 : 5 * p0 < 2 * n)
    (hpet : n ^ 3 * (n - p0) < 50 * p0 * (n - 2 * p0) * e)
    (he_ub : den * e < num * n ^ 2)
    (hcheck : 50 * num * a * (b - 2 * a) ≤ den * b * (b - a))
    (hdec : b * (50 * num + den) ≤ 200 * num * a) :
    b * p0 < a * n ∧ (b - 2 * a) * n < b * p2 := by
  have hbp0 : b * p0 < a * n := by
    by_contra hge; push Not at hge
    have hpetZ : ((n : ℤ) ^ 3 * ((n : ℤ) - (p0 : ℤ))) <
        50 * (p0 : ℤ) * ((n : ℤ) - 2 * (p0 : ℤ)) * (e : ℤ) := by
      have hp0_le : p0 ≤ n := by omega
      have h2p0_le : 2 * p0 ≤ n := by omega
      have := hpet; zify [hp0_le, h2p0_le] at this; linarith
    have hdenZ : (0 : ℤ) < (den : ℤ) := by exact_mod_cast hden
    have heZ : (den : ℤ) * (e : ℤ) < (num : ℤ) * (n : ℤ) ^ 2 := by exact_mod_cast he_ub
    have hfac_pos : (0 : ℤ) < 50 * (p0 : ℤ) * ((n : ℤ) - 2 * (p0 : ℤ)) := by
      have hp0_pos : 0 < p0 := by omega
      have h2p0_lt : 2 * p0 < n := by omega
      nlinarith
    have h1 : (den : ℤ) * ((n : ℤ) ^ 3 * ((n : ℤ) - (p0 : ℤ))) <
        (den : ℤ) * (50 * (p0 : ℤ) * ((n : ℤ) - 2 * (p0 : ℤ)) * (e : ℤ)) :=
      mul_lt_mul_of_pos_left hpetZ hdenZ
    have h2 : (50 * (p0 : ℤ) * ((n : ℤ) - 2 * (p0 : ℤ))) * ((den : ℤ) * (e : ℤ)) <
        (50 * (p0 : ℤ) * ((n : ℤ) - 2 * (p0 : ℤ))) * ((num : ℤ) * (n : ℤ) ^ 2) :=
      mul_lt_mul_of_pos_left heZ hfac_pos
    have h12 : ((den : ℤ) * (n : ℤ) * ((n : ℤ) - (p0 : ℤ))) * (n : ℤ) ^ 2 <
        (50 * (num : ℤ) * (p0 : ℤ) * ((n : ℤ) - 2 * (p0 : ℤ))) * (n : ℤ) ^ 2 := by
      linarith
    have h3 : (den : ℤ) * (n : ℤ) * ((n : ℤ) - (p0 : ℤ)) <
        50 * (num : ℤ) * (p0 : ℤ) * ((n : ℤ) - 2 * (p0 : ℤ)) :=
      lt_of_mul_lt_mul_right h12 (sq_nonneg (n : ℤ))
    have hcheckZ : 50 * (num : ℤ) * (a : ℤ) * ((b : ℤ) - 2 * (a : ℤ)) ≤
        (den : ℤ) * (b : ℤ) * ((b : ℤ) - (a : ℤ)) := by
      have := hcheck; zify [h2ab, (by omega : a ≤ b)] at this; linarith
    have hdecZ : (b : ℤ) * (50 * (num : ℤ) + (den : ℤ)) ≤ 200 * (num : ℤ) * (a : ℤ) := by
      exact_mod_cast hdec
    have hgeZ : (a : ℤ) * (n : ℤ) ≤ (b : ℤ) * (p0 : ℤ) := by exact_mod_cast hge
    have hnZ : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    have hnumZ : (0 : ℤ) ≤ (num : ℤ) := Nat.cast_nonneg num
    have hb2 : (0 : ℤ) < (b : ℤ) ^ 2 := by positivity
    have hid : (b : ℤ) ^ 2 * (50 * (num : ℤ) * (p0 : ℤ) * ((n : ℤ) - 2 * (p0 : ℤ)) -
        (den : ℤ) * (n : ℤ) * ((n : ℤ) - (p0 : ℤ))) =
        (n : ℤ) ^ 2 * (50 * (num : ℤ) * (a : ℤ) * ((b : ℤ) - 2 * (a : ℤ)) -
          (den : ℤ) * (b : ℤ) * ((b : ℤ) - (a : ℤ))) -
        ((b : ℤ) * (p0 : ℤ) - (a : ℤ) * (n : ℤ)) *
          ((n : ℤ) * (200 * (num : ℤ) * (a : ℤ) - (b : ℤ) * (50 * (num : ℤ) + (den : ℤ))) +
            100 * (num : ℤ) * ((b : ℤ) * (p0 : ℤ) - (a : ℤ) * (n : ℤ))) := by ring
    have ht1 : (n : ℤ) ^ 2 * (50 * (num : ℤ) * (a : ℤ) * ((b : ℤ) - 2 * (a : ℤ)) -
        (den : ℤ) * (b : ℤ) * ((b : ℤ) - (a : ℤ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have ht2 : 0 ≤ ((b : ℤ) * (p0 : ℤ) - (a : ℤ) * (n : ℤ)) *
        ((n : ℤ) * (200 * (num : ℤ) * (a : ℤ) - (b : ℤ) * (50 * (num : ℤ) + (den : ℤ))) +
          100 * (num : ℤ) * ((b : ℤ) * (p0 : ℤ) - (a : ℤ) * (n : ℤ))) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg hnZ (by linarith))
        (mul_nonneg (mul_nonneg (by norm_num) hnumZ) (by linarith)))
    have hpos_lhs : 0 < (b : ℤ) ^ 2 * (50 * (num : ℤ) * (p0 : ℤ) * ((n : ℤ) - 2 * (p0 : ℤ)) -
        (den : ℤ) * (n : ℤ) * ((n : ℤ) - (p0 : ℤ))) :=
      mul_pos hb2 (by linarith)
    linarith
  have hbp2 : (b - 2 * a) * n < b * p2 := by
    have : b * p0 + b * p1 + b * p2 = b * n := by
      calc b * p0 + b * p1 + b * p2 = b * (p0 + p1 + p2) := by ring
        _ = b * n := by rw [hsum]
    have hbp1 : b * p1 ≤ b * p0 := Nat.mul_le_mul_left b hp10
    have hsub : (b - 2 * a) * n + 2 * (a * n) = b * n := by
      have : (b - 2 * a) + 2 * a = b := by omega
      calc (b - 2 * a) * n + 2 * (a * n) = ((b - 2 * a) + 2 * a) * n := by ring
        _ = b * n := by rw [this]
    omega
  exact ⟨hbp0, hbp2⟩
private structure ColPerm3 where
  q0 : Fin 3
  q1 : Fin 3
  q2 : Fin 3
  deriving DecidableEq
private def ColPerm3.apply (p : ColPerm3) (c : Fin 3) : Fin 3 :=
  match c.val with
  | 0 => p.q0 | 1 => p.q1 | _ => p.q2
private def ColPerm3.isBij (p : ColPerm3) : Bool :=
  p.q0 != p.q1 && p.q0 != p.q2 && p.q1 != p.q2
private def ColPerm3.ofEquiv (π : Equiv.Perm (Fin 3)) : ColPerm3 :=
  ⟨π 0, π 1, π 2⟩
private def allColPerms3 : List ColPerm3 := [
  ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 2⟩, ⟨1, 2, 0⟩, ⟨2, 0, 1⟩, ⟨2, 1, 0⟩
]
private structure Perm5 where
  p0 : Fin 5
  p1 : Fin 5
  p2 : Fin 5
  p3 : Fin 5
  p4 : Fin 5
  deriving DecidableEq
private def Perm5.apply (p : Perm5) (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => p.p0 | 1 => p.p1 | 2 => p.p2 | 3 => p.p3 | _ => p.p4
private def Perm5.isBij (p : Perm5) : Bool :=
  p.p0 != p.p1 && p.p0 != p.p2 && p.p0 != p.p3 && p.p0 != p.p4 &&
  p.p1 != p.p2 && p.p1 != p.p3 && p.p1 != p.p4 &&
  p.p2 != p.p3 && p.p2 != p.p4 && p.p3 != p.p4
private def Perm5.ofEquiv (σ : Equiv.Perm (Fin 5)) : Perm5 :=
  ⟨σ 0, σ 1, σ 2, σ 3, σ 4⟩
private def allPerms5 : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 4, 3⟩, ⟨0, 1, 3, 2, 4⟩, ⟨0, 1, 3, 4, 2⟩, ⟨0, 1, 4, 2, 3⟩, ⟨0, 1, 4, 3, 2⟩,
  ⟨0, 2, 1, 3, 4⟩, ⟨0, 2, 1, 4, 3⟩, ⟨0, 2, 3, 1, 4⟩, ⟨0, 2, 3, 4, 1⟩, ⟨0, 2, 4, 1, 3⟩, ⟨0, 2, 4, 3, 1⟩,
  ⟨0, 3, 1, 2, 4⟩, ⟨0, 3, 1, 4, 2⟩, ⟨0, 3, 2, 1, 4⟩, ⟨0, 3, 2, 4, 1⟩, ⟨0, 3, 4, 1, 2⟩, ⟨0, 3, 4, 2, 1⟩,
  ⟨0, 4, 1, 2, 3⟩, ⟨0, 4, 1, 3, 2⟩, ⟨0, 4, 2, 1, 3⟩, ⟨0, 4, 2, 3, 1⟩, ⟨0, 4, 3, 1, 2⟩, ⟨0, 4, 3, 2, 1⟩,
  ⟨1, 0, 2, 3, 4⟩, ⟨1, 0, 2, 4, 3⟩, ⟨1, 0, 3, 2, 4⟩, ⟨1, 0, 3, 4, 2⟩, ⟨1, 0, 4, 2, 3⟩, ⟨1, 0, 4, 3, 2⟩,
  ⟨1, 2, 0, 3, 4⟩, ⟨1, 2, 0, 4, 3⟩, ⟨1, 2, 3, 0, 4⟩, ⟨1, 2, 3, 4, 0⟩, ⟨1, 2, 4, 0, 3⟩, ⟨1, 2, 4, 3, 0⟩,
  ⟨1, 3, 0, 2, 4⟩, ⟨1, 3, 0, 4, 2⟩, ⟨1, 3, 2, 0, 4⟩, ⟨1, 3, 2, 4, 0⟩, ⟨1, 3, 4, 0, 2⟩, ⟨1, 3, 4, 2, 0⟩,
  ⟨1, 4, 0, 2, 3⟩, ⟨1, 4, 0, 3, 2⟩, ⟨1, 4, 2, 0, 3⟩, ⟨1, 4, 2, 3, 0⟩, ⟨1, 4, 3, 0, 2⟩, ⟨1, 4, 3, 2, 0⟩,
  ⟨2, 0, 1, 3, 4⟩, ⟨2, 0, 1, 4, 3⟩, ⟨2, 0, 3, 1, 4⟩, ⟨2, 0, 3, 4, 1⟩, ⟨2, 0, 4, 1, 3⟩, ⟨2, 0, 4, 3, 1⟩,
  ⟨2, 1, 0, 3, 4⟩, ⟨2, 1, 0, 4, 3⟩, ⟨2, 1, 3, 0, 4⟩, ⟨2, 1, 3, 4, 0⟩, ⟨2, 1, 4, 0, 3⟩, ⟨2, 1, 4, 3, 0⟩,
  ⟨2, 3, 0, 1, 4⟩, ⟨2, 3, 0, 4, 1⟩, ⟨2, 3, 1, 0, 4⟩, ⟨2, 3, 1, 4, 0⟩, ⟨2, 3, 4, 0, 1⟩, ⟨2, 3, 4, 1, 0⟩,
  ⟨2, 4, 0, 1, 3⟩, ⟨2, 4, 0, 3, 1⟩, ⟨2, 4, 1, 0, 3⟩, ⟨2, 4, 1, 3, 0⟩, ⟨2, 4, 3, 0, 1⟩, ⟨2, 4, 3, 1, 0⟩,
  ⟨3, 0, 1, 2, 4⟩, ⟨3, 0, 1, 4, 2⟩, ⟨3, 0, 2, 1, 4⟩, ⟨3, 0, 2, 4, 1⟩, ⟨3, 0, 4, 1, 2⟩, ⟨3, 0, 4, 2, 1⟩,
  ⟨3, 1, 0, 2, 4⟩, ⟨3, 1, 0, 4, 2⟩, ⟨3, 1, 2, 0, 4⟩, ⟨3, 1, 2, 4, 0⟩, ⟨3, 1, 4, 0, 2⟩, ⟨3, 1, 4, 2, 0⟩,
  ⟨3, 2, 0, 1, 4⟩, ⟨3, 2, 0, 4, 1⟩, ⟨3, 2, 1, 0, 4⟩, ⟨3, 2, 1, 4, 0⟩, ⟨3, 2, 4, 0, 1⟩, ⟨3, 2, 4, 1, 0⟩,
  ⟨3, 4, 0, 1, 2⟩, ⟨3, 4, 0, 2, 1⟩, ⟨3, 4, 1, 0, 2⟩, ⟨3, 4, 1, 2, 0⟩, ⟨3, 4, 2, 0, 1⟩, ⟨3, 4, 2, 1, 0⟩,
  ⟨4, 0, 1, 2, 3⟩, ⟨4, 0, 1, 3, 2⟩, ⟨4, 0, 2, 1, 3⟩, ⟨4, 0, 2, 3, 1⟩, ⟨4, 0, 3, 1, 2⟩, ⟨4, 0, 3, 2, 1⟩,
  ⟨4, 1, 0, 2, 3⟩, ⟨4, 1, 0, 3, 2⟩, ⟨4, 1, 2, 0, 3⟩, ⟨4, 1, 2, 3, 0⟩, ⟨4, 1, 3, 0, 2⟩, ⟨4, 1, 3, 2, 0⟩,
  ⟨4, 2, 0, 1, 3⟩, ⟨4, 2, 0, 3, 1⟩, ⟨4, 2, 1, 0, 3⟩, ⟨4, 2, 1, 3, 0⟩, ⟨4, 2, 3, 0, 1⟩, ⟨4, 2, 3, 1, 0⟩,
  ⟨4, 3, 0, 1, 2⟩, ⟨4, 3, 0, 2, 1⟩, ⟨4, 3, 1, 0, 2⟩, ⟨4, 3, 1, 2, 0⟩, ⟨4, 3, 2, 0, 1⟩, ⟨4, 3, 2, 1, 0⟩
]
private structure CG5 where
  c0 : Fin 3
  c1 : Fin 3
  c2 : Fin 3
  c3 : Fin 3
  c4 : Fin 3
  ab : Bool
  ac : Bool
  ad : Bool
  ae : Bool
  bc : Bool
  bd : Bool
  be : Bool
  cd : Bool
  ce : Bool
  de : Bool
  deriving DecidableEq
private def colCG5 (g : CG5) (i : Fin 5) : Fin 3 :=
  match i.val with
  | 0 => g.c0 | 1 => g.c1 | 2 => g.c2 | 3 => g.c3 | _ => g.c4
private def edgeCG5 (g : CG5) (i j : Fin 5) : Bool :=
  match i.val with
  | 0 => match j.val with | 1 => g.ab | 2 => g.ac | 3 => g.ad | 4 => g.ae | _ => false
  | 1 => match j.val with | 0 => g.ab | 2 => g.bc | 3 => g.bd | 4 => g.be | _ => false
  | 2 => match j.val with | 0 => g.ac | 1 => g.bc | 3 => g.cd | 4 => g.ce | _ => false
  | 3 => match j.val with | 0 => g.ad | 1 => g.bd | 2 => g.cd | 4 => g.de | _ => false
  | _ => match j.val with | 0 => g.ae | 1 => g.be | 2 => g.ce | 3 => g.de | _ => false
private def permCG5 (cp : ColPerm3) (vp : Perm5) (g : CG5) : CG5 :=
  ⟨cp.apply (colCG5 g vp.p0), cp.apply (colCG5 g vp.p1), cp.apply (colCG5 g vp.p2),
   cp.apply (colCG5 g vp.p3), cp.apply (colCG5 g vp.p4),
   edgeCG5 g vp.p0 vp.p1, edgeCG5 g vp.p0 vp.p2, edgeCG5 g vp.p0 vp.p3, edgeCG5 g vp.p0 vp.p4,
   edgeCG5 g vp.p1 vp.p2, edgeCG5 g vp.p1 vp.p3, edgeCG5 g vp.p1 vp.p4,
   edgeCG5 g vp.p2 vp.p3, edgeCG5 g vp.p2 vp.p4, edgeCG5 g vp.p3 vp.p4⟩
private def isValidCG5 (g : CG5) : Bool :=
  (!g.ab || g.c0 != g.c1) && (!g.ac || g.c0 != g.c2) && (!g.ad || g.c0 != g.c3) &&
  (!g.ae || g.c0 != g.c4) && (!g.bc || g.c1 != g.c2) && (!g.bd || g.c1 != g.c3) &&
  (!g.be || g.c1 != g.c4) && (!g.cd || g.c2 != g.c3) && (!g.ce || g.c2 != g.c4) &&
  (!g.de || g.c3 != g.c4) &&
  !(g.ab && g.ac && g.bc) && !(g.ab && g.ad && g.bd) && !(g.ab && g.ae && g.be) &&
  !(g.ac && g.ad && g.cd) && !(g.ac && g.ae && g.ce) && !(g.ad && g.ae && g.de) &&
  !(g.bc && g.bd && g.cd) && !(g.bc && g.be && g.ce) && !(g.bd && g.be && g.de) &&
  !(g.cd && g.ce && g.de)
private def maskCG5 {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (v : Fin 5 → V) : CG5 :=
  ⟨col (v 0), col (v 1), col (v 2), col (v 3), col (v 4),
   decide (H.Adj (v 0) (v 1)), decide (H.Adj (v 0) (v 2)), decide (H.Adj (v 0) (v 3)),
   decide (H.Adj (v 0) (v 4)), decide (H.Adj (v 1) (v 2)), decide (H.Adj (v 1) (v 3)),
   decide (H.Adj (v 1) (v 4)), decide (H.Adj (v 2) (v 3)), decide (H.Adj (v 2) (v 4)),
   decide (H.Adj (v 3) (v 4))⟩
lemma colCG5_maskCG5 {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (v : Fin 5 → V) (i : Fin 5) :
    colCG5 (maskCG5 H col v) i = col (v i) := by
  fin_cases i <;> rfl
lemma edgeCG5_maskCG5 {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (v : Fin 5 → V) (i j : Fin 5) :
    edgeCG5 (maskCG5 H col v) i j = decide (H.Adj (v i) (v j)) := by
  fin_cases i <;> fin_cases j <;>
    dsimp only [edgeCG5, maskCG5] <;>
    first
    | rfl
    | exact (decide_eq_false (H.loopless.irrefl _)).symm
    | exact decide_eq_decide.mpr (H.adj_comm _ _)
lemma permCG5_maskCG5 {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (v : Fin 5 → V) (cp : ColPerm3) (vp : Perm5) :
    permCG5 cp vp (maskCG5 H col v) = maskCG5 H (cp.apply ∘ col) (v ∘ vp.apply) := by
  simp only [permCG5, colCG5_maskCG5, edgeCG5_maskCG5]
  rfl
lemma isValidCG5_maskCG5 {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (v : Fin 5 → V) : isValidCG5 (maskCG5 H col v) = true := by
  have hcol_ok : ∀ i j : Fin 5,
      (!(decide (H.Adj (v i) (v j))) || (col (v i) != col (v j))) = true := by
    intro i j
    by_cases h : H.Adj (v i) (v j)
    · simp [h, hcol _ _ h]
    · simp [h]
  have htf_ok : ∀ i j k : Fin 5,
      (!(decide (H.Adj (v i) (v j)) && decide (H.Adj (v i) (v k)) &&
        decide (H.Adj (v j) (v k)))) = true := by
    intro i j k
    by_cases h1 : H.Adj (v i) (v j) <;> by_cases h2 : H.Adj (v i) (v k) <;>
      by_cases h3 : H.Adj (v j) (v k)
    · exact (not_adj_of_cliqueFree_three hTF h1 h3 h2).elim
    all_goals simp [h1, h2, h3]
  unfold isValidCG5 maskCG5
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcol_ok 0 1, hcol_ok 0 2⟩, hcol_ok 0 3⟩, hcol_ok 0 4⟩,
    hcol_ok 1 2⟩, hcol_ok 1 3⟩, hcol_ok 1 4⟩, hcol_ok 2 3⟩, hcol_ok 2 4⟩, hcol_ok 3 4⟩,
    htf_ok 0 1 2⟩, htf_ok 0 1 3⟩, htf_ok 0 1 4⟩, htf_ok 0 2 3⟩, htf_ok 0 2 4⟩,
    htf_ok 0 3 4⟩, htf_ok 1 2 3⟩, htf_ok 1 2 4⟩, htf_ok 1 3 4⟩, htf_ok 2 3 4⟩
private def partCols (pid : Fin 5) : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  match pid.val with
  | 0 => (0, 0, 0, 0, 0)
  | 1 => (0, 0, 0, 0, 1)
  | 2 => (0, 0, 0, 1, 1)
  | 3 => (0, 0, 0, 1, 2)
  | _ => (0, 0, 1, 1, 2)
private def canon71 (k : Nat) : CG5 :=
  match k with
  | 0 => ⟨0, 0, 0, 0, 0, false, false, false, false, false, false, false, false, false, false⟩
  | 1 => ⟨0, 0, 0, 0, 1, false, false, false, false, false, false, false, false, false, false⟩
  | 2 => ⟨0, 0, 0, 0, 1, false, false, false, false, false, false, false, false, false, true⟩
  | 3 => ⟨0, 0, 0, 0, 1, false, false, false, false, false, false, false, false, true, true⟩
  | 4 => ⟨0, 0, 0, 0, 1, false, false, false, false, false, false, true, false, true, true⟩
  | 5 => ⟨0, 0, 0, 0, 1, false, false, false, true, false, false, true, false, true, true⟩
  | 6 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, false, false, false, false⟩
  | 7 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, false, false, true, false⟩
  | 8 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, false, true, true, false⟩
  | 9 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, true, false, true, false⟩
  | 10 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, true, true, false, false⟩
  | 11 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, true, true, true, false⟩
  | 12 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, true, true, true, true, false⟩
  | 13 => ⟨0, 0, 0, 1, 1, false, false, false, true, false, false, true, false, true, false⟩
  | 14 => ⟨0, 0, 0, 1, 1, false, false, false, true, false, false, true, true, false, false⟩
  | 15 => ⟨0, 0, 0, 1, 1, false, false, false, true, false, false, true, true, true, false⟩
  | 16 => ⟨0, 0, 0, 1, 1, false, false, false, true, false, true, false, true, true, false⟩
  | 17 => ⟨0, 0, 0, 1, 1, false, false, false, true, false, true, true, true, true, false⟩
  | 18 => ⟨0, 0, 0, 1, 1, false, false, true, true, false, true, true, true, true, false⟩
  | 19 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, false, false, false, false⟩
  | 20 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, false, false, false, true⟩
  | 21 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, false, false, true, false⟩
  | 22 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, false, false, true, true⟩
  | 23 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, false, true, true, false⟩
  | 24 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, true, false, true, false⟩
  | 25 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, true, false, true, true⟩
  | 26 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, true, true, false, false⟩
  | 27 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, true, true, false, true⟩
  | 28 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, true, true, true, false⟩
  | 29 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, true, true, true, true, false⟩
  | 30 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, false, true, false, true, false⟩
  | 31 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, false, true, false, true, true⟩
  | 32 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, false, true, true, false, false⟩
  | 33 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, false, true, true, false, true⟩
  | 34 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, false, true, true, true, false⟩
  | 35 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, true, false, true, true, false⟩
  | 36 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, true, true, true, true, false⟩
  | 37 => ⟨0, 0, 0, 1, 2, false, false, true, true, false, true, true, true, true, false⟩
  | 38 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, false, false, false, false, false⟩
  | 39 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, false, false, false, false, true⟩
  | 40 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, false, false, false, true, true⟩
  | 41 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, false, true, false, false, true⟩
  | 42 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, false, true, false, true, true⟩
  | 43 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, true, false, false, false, false⟩
  | 44 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, true, false, false, false, true⟩
  | 45 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, true, false, false, true, false⟩
  | 46 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, true, false, false, true, true⟩
  | 47 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, true, true, false, true, false⟩
  | 48 => ⟨0, 0, 1, 1, 2, false, false, false, false, true, true, false, false, false, false⟩
  | 49 => ⟨0, 0, 1, 1, 2, false, false, false, false, true, true, false, false, false, true⟩
  | 50 => ⟨0, 0, 1, 1, 2, false, false, false, false, true, true, false, false, true, true⟩
  | 51 => ⟨0, 0, 1, 1, 2, false, false, false, false, true, true, true, false, false, false⟩
  | 52 => ⟨0, 0, 1, 1, 2, false, false, false, true, false, false, true, false, true, true⟩
  | 53 => ⟨0, 0, 1, 1, 2, false, false, false, true, false, true, false, false, true, false⟩
  | 54 => ⟨0, 0, 1, 1, 2, false, false, false, true, false, true, false, false, true, true⟩
  | 55 => ⟨0, 0, 1, 1, 2, false, false, false, true, true, true, false, false, false, false⟩
  | 56 => ⟨0, 0, 1, 1, 2, false, false, false, true, true, true, false, false, false, true⟩
  | 57 => ⟨0, 0, 1, 1, 2, false, false, false, true, true, true, false, false, true, true⟩
  | 58 => ⟨0, 0, 1, 1, 2, false, false, false, true, true, true, true, false, false, false⟩
  | 59 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, false, false, false, false, false⟩
  | 60 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, false, false, false, false, true⟩
  | 61 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, false, false, false, true, true⟩
  | 62 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, false, true, false, false, true⟩
  | 63 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, true, false, false, false, false⟩
  | 64 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, true, false, false, false, true⟩
  | 65 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, true, false, false, true, false⟩
  | 66 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, true, false, false, true, true⟩
  | 67 => ⟨0, 0, 1, 1, 2, false, false, true, true, true, true, false, false, true, false⟩
  | 68 => ⟨0, 0, 1, 1, 2, false, true, true, false, true, true, false, false, false, false⟩
  | 69 => ⟨0, 0, 1, 1, 2, false, true, true, false, true, true, false, false, false, true⟩
  | 70 => ⟨0, 0, 1, 1, 2, false, true, true, false, true, true, false, false, true, true⟩
  | _ => ⟨0, 0, 0, 0, 0, false, false, false, false, false, false, false, false, false, false⟩
private def sortCol5 (c0 c1 c2 c3 c4 : Fin 3) : ColPerm3 × Perm5 × Fin 5 :=
  (match c0.val with | 0 => (match c1.val with | 0 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 1) | _ => (⟨0, 2, 1⟩, ⟨0, 1, 2, 3, 4⟩, 1)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 3)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 3) | _ => (⟨0, 2, 1⟩, ⟨0, 1, 2, 3, 4⟩, 2))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 3, 4, 2⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 3)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 4, 2, 3⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨2, 3, 4, 0, 1⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 4, 2, 3⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 1, 3, 4, 2⟩, 4))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 1, 3, 4, 2⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 3, 4, 2⟩, 3) | _ => (⟨0, 2, 1⟩, ⟨0, 1, 3, 2, 4⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 4, 3, 2⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 3, 4, 2⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 1, 4, 2, 3⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨0, 1, 2, 3, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨2, 3, 4, 0, 1⟩, 2)))) | 1 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 2, 3, 4, 1⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 2, 3, 1, 4⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 2, 3, 1, 4⟩, 3)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 2, 4, 1, 3⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨1, 3, 4, 0, 2⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 2, 4, 1, 3⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 2, 3, 4, 1⟩, 4))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 3, 4, 1, 2⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨1, 2, 4, 0, 3⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 3, 1, 2, 4⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨1, 2, 3, 0, 4⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨1, 2, 3, 4, 0⟩, 1) | _ => (⟨1, 0, 2⟩, ⟨1, 2, 3, 0, 4⟩, 3)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 4, 1, 2, 3⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨1, 2, 4, 0, 3⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨1, 2, 3, 4, 0⟩, 4))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 3, 4, 1, 2⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 3, 1, 4, 2⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 3, 2, 4, 1⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 4, 1, 3, 2⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨1, 3, 4, 0, 2⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨1, 3, 2, 4, 0⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 4, 2, 3, 1⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨1, 4, 2, 3, 0⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨2, 3, 4, 0, 1⟩, 3)))) | _ => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 2, 3, 4, 1⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 2, 3, 4, 1⟩, 3) | _ => (⟨0, 2, 1⟩, ⟨0, 2, 3, 1, 4⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 2, 4, 3, 1⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 2, 3, 4, 1⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 2, 4, 1, 3⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨0, 2, 1, 3, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 3, 4, 0, 2⟩, 2))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 3, 4, 2, 1⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 3, 2, 4, 1⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 3, 1, 4, 2⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 4, 2, 3, 1⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨2, 3, 4, 0, 1⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨2, 3, 1, 4, 0⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 4, 1, 3, 2⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨2, 4, 1, 3, 0⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 3, 4, 0, 2⟩, 3))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 3, 4, 1, 2⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨0, 3, 1, 2, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 2, 4, 0, 3⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 4, 1, 2, 3⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨3, 4, 1, 2, 0⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 2, 4, 0, 3⟩, 3)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨1, 2, 3, 0, 4⟩, 2) | 1 => (⟨1, 2, 0⟩, ⟨1, 2, 3, 0, 4⟩, 3) | _ => (⟨1, 2, 0⟩, ⟨1, 2, 3, 4, 0⟩, 1))))) | 1 => (match c1.val with | 0 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 2, 3, 4, 0⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨1, 2, 3, 0, 4⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨1, 2, 3, 0, 4⟩, 3)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 2, 4, 0, 3⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 3, 4, 1, 2⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 2, 4, 0, 3⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨1, 2, 3, 4, 0⟩, 4))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 3, 4, 0, 2⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 2, 4, 1, 3⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨1, 3, 0, 2, 4⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 2, 3, 1, 4⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 2, 3, 4, 1⟩, 1) | _ => (⟨1, 0, 2⟩, ⟨0, 2, 3, 1, 4⟩, 3)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 4, 0, 2, 3⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 2, 4, 1, 3⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 2, 3, 4, 1⟩, 4))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 3, 4, 0, 2⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨1, 3, 0, 4, 2⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨1, 3, 2, 4, 0⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 4, 0, 3, 2⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 3, 4, 1, 2⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 3, 2, 4, 1⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 4, 2, 3, 0⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 4, 2, 3, 1⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨2, 3, 4, 1, 0⟩, 3)))) | 1 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 3, 4, 0, 1⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 4, 2, 3⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨2, 3, 0, 1, 4⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 1, 3, 2, 4⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 3, 4, 2⟩, 1) | _ => (⟨1, 0, 2⟩, ⟨0, 1, 3, 2, 4⟩, 3)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 4, 0, 1, 3⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 4, 2, 3⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 1, 3, 4, 2⟩, 4))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 1, 2, 3, 4⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 2, 4, 3⟩, 1) | _ => (⟨1, 0, 2⟩, ⟨0, 1, 2, 3, 4⟩, 3)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 1, 2, 3, 4⟩, 1) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) | _ => (⟨2, 0, 1⟩, ⟨0, 1, 2, 3, 4⟩, 1)) | _ => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 1, 2, 4, 3⟩, 3) | 1 => (⟨2, 0, 1⟩, ⟨0, 1, 2, 4, 3⟩, 1) | _ => (⟨2, 0, 1⟩, ⟨0, 1, 2, 3, 4⟩, 2))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨3, 4, 0, 1, 2⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 4, 3, 2⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 1, 2, 4, 3⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 1, 3, 4, 2⟩, 3) | 1 => (⟨2, 0, 1⟩, ⟨0, 1, 3, 4, 2⟩, 1) | _ => (⟨2, 0, 1⟩, ⟨0, 1, 3, 2, 4⟩, 2)) | _ => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨0, 1, 2, 3, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 1, 4, 2, 3⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨2, 3, 4, 0, 1⟩, 2)))) | _ => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 3, 4, 0, 1⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨2, 3, 0, 4, 1⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨2, 3, 1, 4, 0⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 4, 0, 3, 1⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 3, 4, 2, 1⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 3, 1, 4, 2⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨2, 4, 1, 3, 0⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 4, 1, 3, 2⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 3, 4, 2, 0⟩, 3))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨3, 4, 0, 2, 1⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 2, 4, 3, 1⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 2, 1, 4, 3⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 2, 3, 4, 1⟩, 3) | 1 => (⟨2, 0, 1⟩, ⟨0, 2, 3, 4, 1⟩, 1) | _ => (⟨2, 0, 1⟩, ⟨0, 2, 3, 1, 4⟩, 2)) | _ => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨0, 2, 1, 3, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 2, 4, 1, 3⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨1, 3, 4, 0, 2⟩, 2))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨3, 4, 1, 2, 0⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 4, 1, 2, 3⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 2, 4, 3, 0⟩, 3)) | 1 => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨0, 3, 1, 2, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 3, 4, 1, 2⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨1, 2, 4, 0, 3⟩, 2)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨1, 2, 3, 4, 0⟩, 3) | 1 => (⟨2, 1, 0⟩, ⟨1, 2, 3, 0, 4⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨1, 2, 3, 4, 0⟩, 1))))) | _ => (match c1.val with | 0 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 2, 3, 4, 0⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨1, 2, 3, 4, 0⟩, 3) | _ => (⟨0, 2, 1⟩, ⟨1, 2, 3, 0, 4⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 2, 4, 3, 0⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨1, 2, 3, 4, 0⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 2, 4, 0, 3⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨1, 2, 0, 3, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 3, 4, 1, 2⟩, 2))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 3, 4, 2, 0⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨1, 3, 2, 4, 0⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨1, 3, 0, 4, 2⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 4, 2, 3, 0⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨2, 3, 4, 1, 0⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨2, 3, 0, 4, 1⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 4, 0, 3, 2⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨2, 4, 0, 3, 1⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 3, 4, 1, 2⟩, 3))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 3, 4, 0, 2⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨1, 3, 0, 2, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 2, 4, 1, 3⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 4, 0, 2, 3⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨3, 4, 0, 2, 1⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 2, 4, 1, 3⟩, 3)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 2, 3, 1, 4⟩, 2) | 1 => (⟨1, 2, 0⟩, ⟨0, 2, 3, 1, 4⟩, 3) | _ => (⟨1, 2, 0⟩, ⟨0, 2, 3, 4, 1⟩, 1)))) | 1 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 3, 4, 1, 0⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨2, 3, 1, 4, 0⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨2, 3, 0, 4, 1⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 4, 1, 3, 0⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨1, 3, 4, 2, 0⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨1, 3, 0, 4, 2⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨2, 4, 0, 3, 1⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨1, 4, 0, 3, 2⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 3, 4, 2, 1⟩, 3))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨3, 4, 1, 2, 0⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨1, 2, 4, 3, 0⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨1, 2, 0, 4, 3⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨1, 2, 3, 4, 0⟩, 3) | 1 => (⟨2, 0, 1⟩, ⟨1, 2, 3, 4, 0⟩, 1) | _ => (⟨2, 0, 1⟩, ⟨1, 2, 3, 0, 4⟩, 2)) | _ => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨1, 2, 0, 3, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨1, 2, 4, 0, 3⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 3, 4, 1, 2⟩, 2))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨3, 4, 0, 2, 1⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨1, 4, 0, 2, 3⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 2, 4, 3, 1⟩, 3)) | 1 => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨1, 3, 0, 2, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨1, 3, 4, 0, 2⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 2, 4, 1, 3⟩, 2)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 2, 3, 4, 1⟩, 3) | 1 => (⟨2, 1, 0⟩, ⟨0, 2, 3, 1, 4⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 2, 3, 4, 1⟩, 1)))) | _ => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨2, 3, 4, 0, 1⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨2, 3, 0, 1, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 4, 2, 3⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨2, 4, 0, 1, 3⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨3, 4, 0, 1, 2⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 4, 2, 3⟩, 3)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 1, 3, 2, 4⟩, 2) | 1 => (⟨1, 2, 0⟩, ⟨0, 1, 3, 2, 4⟩, 3) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 3, 4, 2⟩, 1))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨3, 4, 0, 1, 2⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨2, 4, 0, 1, 3⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 4, 3, 2⟩, 3)) | 1 => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨2, 3, 0, 1, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨2, 3, 4, 0, 1⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 1, 4, 2, 3⟩, 2)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 1, 3, 4, 2⟩, 3) | 1 => (⟨2, 1, 0⟩, ⟨0, 1, 3, 2, 4⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 1, 3, 4, 2⟩, 1))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 1, 2, 3, 4⟩, 2) | 1 => (⟨1, 2, 0⟩, ⟨0, 1, 2, 3, 4⟩, 3) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 2, 4, 3⟩, 1)) | 1 => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 1, 2, 4, 3⟩, 3) | 1 => (⟨2, 1, 0⟩, ⟨0, 1, 2, 3, 4⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 1, 2, 4, 3⟩, 1)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 1, 2, 3, 4⟩, 1) | 1 => (⟨2, 1, 0⟩, ⟨0, 1, 2, 3, 4⟩, 1) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 2, 3, 4⟩, 0))))))
lemma sortCol5_ok :
    ∀ c0 c1 c2 c3 c4 : Fin 3,
      let r := sortCol5 c0 c1 c2 c3 c4
      let cp := r.1; let vp := r.2.1; let pid := r.2.2
      let colAt : Fin 5 → Fin 3 := fun i => match i.val with
        | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4
      cp.isBij = true ∧ vp.isBij = true ∧
      (cp.apply (colAt vp.p0), cp.apply (colAt vp.p1), cp.apply (colAt vp.p2),
       cp.apply (colAt vp.p3), cp.apply (colAt vp.p4)) = partCols pid := by
  decide +kernel
private def partBuild0 : CG5 := ⟨0, 0, 0, 0, 0, false, false, false, false, false, false, false, false, false, false⟩
private def partCanon0 : ColPerm3 × Perm5 × Nat := (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0)
lemma partCanon0_ok : isValidCG5 partBuild0 = true →
    partCanon0.1.isBij = true ∧ partCanon0.2.1.isBij = true ∧ partCanon0.2.2 < 71 ∧
    permCG5 partCanon0.1 partCanon0.2.1 partBuild0 = canon71 partCanon0.2.2 := by decide +kernel
private def partBuild1 (b0 b1 b2 b3 : Bool) : CG5 := ⟨0, 0, 0, 0, 1, false, false, false, b0, false, false, b1, false, b2, b3⟩
private def partCanon1 (b0 b1 b2 b3 : Bool) : ColPerm3 × Perm5 × Nat :=
  (if b0 then (if b1 then (if b2 then (if b3 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 5) else (⟨0, 1, 2⟩, ⟨3, 0, 1, 2, 4⟩, 4)) else (if b3 then (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 4) else (⟨0, 1, 2⟩, ⟨2, 3, 0, 1, 4⟩, 3))) else (if b2 then (if b3 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 4) else (⟨0, 1, 2⟩, ⟨1, 3, 0, 2, 4⟩, 3)) else (if b3 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 3) else (⟨0, 1, 2⟩, ⟨1, 2, 3, 0, 4⟩, 2)))) else (if b1 then (if b2 then (if b3 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 4) else (⟨0, 1, 2⟩, ⟨0, 3, 1, 2, 4⟩, 3)) else (if b3 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 3) else (⟨0, 1, 2⟩, ⟨0, 2, 3, 1, 4⟩, 2))) else (if b2 then (if b3 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 3) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 2)) else (if b3 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 2) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 1)))))
lemma partCanon1_ok : ∀ b0 b1 b2 b3 : Bool,
    isValidCG5 (partBuild1 b0 b1 b2 b3) = true →
    let r := partCanon1 b0 b1 b2 b3
    r.1.isBij = true ∧ r.2.1.isBij = true ∧ r.2.2 < 71 ∧
    permCG5 r.1 r.2.1 (partBuild1 b0 b1 b2 b3) = canon71 r.2.2 := by decide +kernel
private def partBuild2 (b0 b1 b2 b3 b4 b5 : Bool) : CG5 := ⟨0, 0, 0, 1, 1, false, false, b0, b1, false, b2, b3, b4, b5, false⟩
private def partCanon2 (b0 b1 b2 b3 b4 b5 : Bool) : ColPerm3 × Perm5 × Nat :=
  (if b0 then (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 18) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 4, 3⟩, 17)) else (if b5 then (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 17) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 12))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 4, 3⟩, 17) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 15)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 16) else (⟨0, 1, 2⟩, ⟨2, 1, 0, 4, 3⟩, 11)))) else (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 17) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 16)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 15) else (⟨0, 1, 2⟩, ⟨2, 1, 0, 3, 4⟩, 11))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 12) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 11)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 11) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 8))))) else (if b2 then (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 17) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 15)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 16) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 4, 3⟩, 11))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 15) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 13)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 14) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 4, 3⟩, 9)))) else (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 16) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 14)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 14) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 4, 3⟩, 10))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 4, 3⟩, 11) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 4, 3⟩, 9)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 4, 3⟩, 10) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 7)))))) else (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 17) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 16)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 15) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 11))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 16) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 14)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 14) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 10)))) else (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 15) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 14)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 13) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 9))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 11) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 10)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 9) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 7))))) else (if b2 then (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 12) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 11)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 11) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 8))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 11) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 9)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 10) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 7)))) else (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 11) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 10)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 9) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 7))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 8) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 7)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 7) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 6)))))))
lemma partCanon2_ok : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    isValidCG5 (partBuild2 b0 b1 b2 b3 b4 b5) = true →
    let r := partCanon2 b0 b1 b2 b3 b4 b5
    r.1.isBij = true ∧ r.2.1.isBij = true ∧ r.2.2 < 71 ∧
    permCG5 r.1 r.2.1 (partBuild2 b0 b1 b2 b3 b4 b5) = canon71 r.2.2 := by decide +kernel
private def partBuild3 (b0 b1 b2 b3 b4 b5 b6 : Bool) : CG5 := ⟨0, 0, 0, 1, 2, false, false, b0, b1, false, b2, b3, b4, b5, b6⟩
private def partCanon3 (b0 b1 b2 b3 b4 b5 b6 : Bool) : ColPerm3 × Perm5 × Nat :=
  (if b0 then (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 37)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨2, 0, 1, 4, 3⟩, 36))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 36)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 29)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨1, 0, 2, 4, 3⟩, 36)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 34))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 1, 0, 3, 4⟩, 35)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨2, 1, 0, 4, 3⟩, 28))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 36)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 35))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 34)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 1, 0, 3, 4⟩, 28)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 29)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 28))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 28)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 23)))))) else (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 36)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 34))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 35)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨2, 0, 1, 4, 3⟩, 28)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 34)) else (if b6 then (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 31) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 30))) else (if b5 then (if b6 then (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 33) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 32)) else (if b6 then (⟨0, 2, 1⟩, ⟨2, 0, 1, 4, 3⟩, 25) else (⟨0, 2, 1⟩, ⟨2, 0, 1, 4, 3⟩, 24))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 35)) else (if b6 then (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 33) else (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 32))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 33) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 32)) else (if b6 then (⟨0, 1, 2⟩, ⟨2, 1, 0, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨2, 1, 0, 3, 4⟩, 26)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨1, 0, 2, 4, 3⟩, 28)) else (if b6 then (⟨0, 2, 1⟩, ⟨1, 0, 2, 4, 3⟩, 25) else (⟨0, 2, 1⟩, ⟨1, 0, 2, 4, 3⟩, 24))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 26)) else (if b6 then (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 22) else (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 21))))))) else (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 36)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 35))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 34)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 28)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 35)) else (if b6 then (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 33) else (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 32))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 33) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 32)) else (if b6 then (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 26))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 34)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 33) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 32))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 31) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 30)) else (if b6 then (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 25) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 24)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 28)) else (if b6 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 26))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 25) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 24)) else (if b6 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 22) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 21)))))) else (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 29)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 28))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 28)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 23)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 28)) else (if b6 then (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 25) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 24))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 26)) else (if b6 then (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 22) else (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 21))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 28)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 26))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 25) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 24)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 22) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 21)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 23)) else (if b6 then (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 22) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 21))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 22) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 21)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 20) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 19))))))))
lemma partCanon3_ok : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    isValidCG5 (partBuild3 b0 b1 b2 b3 b4 b5 b6) = true →
    let r := partCanon3 b0 b1 b2 b3 b4 b5 b6
    r.1.isBij = true ∧ r.2.1.isBij = true ∧ r.2.2 < 71 ∧
    permCG5 r.1 r.2.1 (partBuild3 b0 b1 b2 b3 b4 b5 b6) = canon71 r.2.2 := by decide +kernel
private def partBuild4 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : CG5 := ⟨0, 0, 1, 1, 2, false, b0, b1, b2, b3, b4, b5, false, b6, b7⟩
private def partCanon4 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ColPerm3 × Perm5 × Nat :=
  (if b0 then (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 70))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 69)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 66))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 64))))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 66))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 64)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 58))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 51)))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 69))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 70) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 69)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 69) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 68)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 67) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 65))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 66) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 64)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 65) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 63))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 67)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 65))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 66) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 65)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 64) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 63)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 57) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 56)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 56) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 55))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 50) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 49)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 49) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 48))))))) else (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 66))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 67) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 65)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 57) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 50))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 56) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 49))))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 61))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 62) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 60)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 54) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 46))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 47) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 44)))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 64))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 66) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 64)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 65) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 63)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 56) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 49))) else (if b6 then (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 58) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 51)) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 55) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 48))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 62)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 60))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 61) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 60)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 60) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 59)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 54) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 47)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 53) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 45))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 46) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 44)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 45) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 43)))))))) else (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 66))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 67)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 65)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 61))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 62)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 60))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 57)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 50))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 56)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 49)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 54)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 46))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 47)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 44)))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 64))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 66) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 65)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 64) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 63)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 62) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 60))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 61) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 60)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 60) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 59))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 56)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 49))) else (if b6 then (if b7 then (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 58) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 55)) else (if b7 then (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 51) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 48)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 54) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 53)) else (if b7 then (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 47) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 45))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 46) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 45)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 44) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 43))))))) else (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 58))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 57) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 56)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 56) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 55)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 54) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 46))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 54) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 47)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 53) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 45))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 54)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 46))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 54) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 53)) else (if b7 then (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 47) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 45)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 52) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 42)) else (if b7 then (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 42) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 40))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 42) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 41)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 41) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 39)))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 51))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 50) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 49)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 49) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 48)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 47) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 44))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 46) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 44)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 45) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 43))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 47)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 44))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 46) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 45)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 44) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 43)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 42) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 41)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 41) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 39))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 40) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 39)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 39) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 38)))))))))
lemma partCanon4_ok : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    isValidCG5 (partBuild4 b0 b1 b2 b3 b4 b5 b6 b7) = true →
    let r := partCanon4 b0 b1 b2 b3 b4 b5 b6 b7
    r.1.isBij = true ∧ r.2.1.isBij = true ∧ r.2.2 < 71 ∧
    permCG5 r.1 r.2.1 (partBuild4 b0 b1 b2 b3 b4 b5 b6 b7) = canon71 r.2.2 := by decide +kernel
lemma allColPerms3_nodup : allColPerms3.Nodup := by decide +kernel
lemma allColPerms3_length : allColPerms3.length = 6 := by decide +kernel
lemma allColPerms3_isBij : ∀ p ∈ allColPerms3, p.isBij = true := by decide +kernel
lemma allPerms5_nodup : allPerms5.Nodup := by decide +kernel
lemma allPerms5_length : allPerms5.length = 120 := by decide +kernel
lemma allPerms5_isBij : ∀ p ∈ allPerms5, p.isBij = true := by decide +kernel
lemma colPerm3_apply_inj (p : ColPerm3) (hp : p.isBij = true) : Function.Injective p.apply := by
  rcases p with ⟨q0, q1, q2⟩
  simp only [ColPerm3.isBij, Bool.and_eq_true, bne_iff_ne] at hp
  rcases hp with ⟨⟨h01, h02⟩, h12⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [ColPerm3.apply] at hij
  all_goals first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h12 | exact absurd hij.symm h12
lemma colPerm3_apply_bij_of_isBij (p : ColPerm3) (hp : p.isBij = true) :
    Function.Bijective p.apply :=
  (Finite.injective_iff_bijective).mp (colPerm3_apply_inj p hp)
lemma ColPerm3.ofEquiv_apply (π : Equiv.Perm (Fin 3)) (c : Fin 3) :
    (ColPerm3.ofEquiv π).apply c = π c := by
  fin_cases c <;> rfl
lemma ColPerm3.ofEquiv_inj : Function.Injective ColPerm3.ofEquiv := by
  intro π ρ h
  apply Equiv.ext; intro c
  have h1 := congrArg (fun p => p.apply c) h
  simpa only [ColPerm3.ofEquiv_apply] using h1
lemma colPerm3_ext {p q : ColPerm3} (h : ∀ c : Fin 3, p.apply c = q.apply c) : p = q := by
  cases p; cases q
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [ColPerm3.apply] at h0 h1 h2
  subst h0; subst h1; subst h2; rfl
lemma allColPerms3_toFinset_eq_image :
    allColPerms3.toFinset = (Finset.univ : Finset (Equiv.Perm (Fin 3))).image ColPerm3.ofEquiv := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    have hbij := colPerm3_apply_bij_of_isBij p (allColPerms3_isBij p (List.mem_toFinset.mp hp))
    refine Finset.mem_image.mpr ⟨Equiv.ofBijective p.apply hbij, Finset.mem_univ _, ?_⟩
    apply colPerm3_ext; intro c
    simp [ColPerm3.ofEquiv_apply]
  · rw [Finset.card_image_of_injective _ ColPerm3.ofEquiv_inj, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, List.toFinset_card_of_nodup allColPerms3_nodup, allColPerms3_length]
    decide
lemma perm5_apply_inj (p : Perm5) (hp : p.isBij = true) : Function.Injective p.apply := by
  rcases p with ⟨p0, p1, p2, p3, p4⟩
  simp only [Perm5.isBij, Bool.and_eq_true, bne_iff_ne] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Perm5.apply] at hij
  all_goals first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h03 | exact absurd hij.symm h03
    | exact absurd hij h04 | exact absurd hij.symm h04
    | exact absurd hij h12 | exact absurd hij.symm h12
    | exact absurd hij h13 | exact absurd hij.symm h13
    | exact absurd hij h14 | exact absurd hij.symm h14
    | exact absurd hij h23 | exact absurd hij.symm h23
    | exact absurd hij h24 | exact absurd hij.symm h24
    | exact absurd hij h34 | exact absurd hij.symm h34
lemma perm5_apply_bij_of_isBij (p : Perm5) (hp : p.isBij = true) :
    Function.Bijective p.apply :=
  (Finite.injective_iff_bijective).mp (perm5_apply_inj p hp)
lemma Perm5.ofEquiv_apply (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    (Perm5.ofEquiv σ).apply i = σ i := by
  fin_cases i <;> rfl
lemma Perm5.ofEquiv_inj : Function.Injective Perm5.ofEquiv := by
  intro σ τ h
  apply Equiv.ext; intro i
  have h1 := congrArg (fun p => p.apply i) h
  simpa only [Perm5.ofEquiv_apply] using h1
lemma perm5_ext {p q : Perm5} (h : ∀ i : Fin 5, p.apply i = q.apply i) : p = q := by
  cases p; cases q
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [Perm5.apply] at h0 h1 h2 h3 h4
  subst h0; subst h1; subst h2; subst h3; subst h4; rfl
lemma allPerms5_toFinset_eq_image :
    allPerms5.toFinset = (Finset.univ : Finset (Equiv.Perm (Fin 5))).image Perm5.ofEquiv := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    have hbij := perm5_apply_bij_of_isBij p (allPerms5_isBij p (List.mem_toFinset.mp hp))
    refine Finset.mem_image.mpr ⟨Equiv.ofBijective p.apply hbij, Finset.mem_univ _, ?_⟩
    apply perm5_ext; intro i
    simp [Perm5.ofEquiv_apply]
  · rw [Finset.card_image_of_injective _ Perm5.ofEquiv_inj, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, List.toFinset_card_of_nodup allPerms5_nodup, allPerms5_length]
    decide
private def symEval720 (F : CG5 → ℤ) (g : CG5) : ℤ :=
  allColPerms3.foldl (fun acc cp =>
    allPerms5.foldl (fun acc2 vp => acc2 + F (permCG5 cp vp g)) acc) 0
lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    ring
lemma symEval720_eq_sum_equiv (F : CG5 → ℤ) (g : CG5) :
    symEval720 F g =
      ∑ π : Equiv.Perm (Fin 3), ∑ σ : Equiv.Perm (Fin 5),
        F (permCG5 (ColPerm3.ofEquiv π) (Perm5.ofEquiv σ) g) := by
  dsimp [symEval720]
  have hinner : ∀ cp : ColPerm3, ∀ acc : ℤ,
      allPerms5.foldl (fun acc2 vp => acc2 + F (permCG5 cp vp g)) acc =
        acc + (allPerms5.map (fun vp => F (permCG5 cp vp g))).sum :=
    fun cp acc => foldl_add_eq_sum allPerms5 (fun vp => F (permCG5 cp vp g)) acc
  simp_rw [hinner]
  rw [foldl_add_eq_sum, zero_add]
  have hsum5 : ∀ cp : ColPerm3,
      (allPerms5.map (fun vp => F (permCG5 cp vp g))).sum =
        ∑ σ : Equiv.Perm (Fin 5), F (permCG5 cp (Perm5.ofEquiv σ) g) := by
    intro cp
    rw [← List.sum_toFinset _ allPerms5_nodup, allPerms5_toFinset_eq_image,
      Finset.sum_image (fun a _ b _ h => Perm5.ofEquiv_inj h)]
  rw [← List.sum_toFinset _ allColPerms3_nodup, allColPerms3_toFinset_eq_image,
    Finset.sum_image (fun a _ b _ h => ColPerm3.ofEquiv_inj h)]
  refine Finset.sum_congr rfl (fun π _ => hsum5 (ColPerm3.ofEquiv π))
lemma symEval720_permMask {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (F : CG5 → ℤ) (col : V → Fin 3) (v : Fin 5 → V)
    (cp : ColPerm3) (hcp : cp.isBij = true) (vp : Perm5) (hvp : vp.isBij = true) :
    symEval720 F (permCG5 cp vp (maskCG5 H col v)) = symEval720 F (maskCG5 H col v) := by
  rw [symEval720_eq_sum_equiv, symEval720_eq_sum_equiv]
  let ρ : Equiv.Perm (Fin 3) := Equiv.ofBijective cp.apply (colPerm3_apply_bij_of_isBij cp hcp)
  let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective vp.apply (perm5_apply_bij_of_isBij vp hvp)
  refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ (fun π => ?_)
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
  rw [permCG5_maskCG5, permCG5_maskCG5, permCG5_maskCG5]
  have hcol_eq : ((ColPerm3.ofEquiv π).apply ∘ (cp.apply ∘ col)) =
      ((ColPerm3.ofEquiv (π * ρ)).apply ∘ col) := by
    funext x
    simp only [Function.comp_apply, ColPerm3.ofEquiv_apply, Equiv.Perm.mul_apply, ρ,
      Equiv.ofBijective_apply]
  have hv_eq : ((v ∘ vp.apply) ∘ (Perm5.ofEquiv σ).apply) =
      (v ∘ (Perm5.ofEquiv (τ * σ)).apply) := by
    funext i
    simp only [Function.comp_apply, Perm5.ofEquiv_apply, Equiv.Perm.mul_apply, τ,
      Equiv.ofBijective_apply]
  rw [hcol_eq, hv_eq]; rfl
lemma sum_symEval720 {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (F : CG5 → ℤ) :
    (∑ v : Fin 5 → V, symEval720 F (maskCG5 H col v)) =
      120 * ∑ π : Equiv.Perm (Fin 3), ∑ v : Fin 5 → V, F (maskCG5 H (π ∘ col) v) := by
  simp_rw [symEval720_eq_sum_equiv]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [Finset.sum_comm]
  have h2 : ∀ σ : Equiv.Perm (Fin 5),
      (∑ v : Fin 5 → V, F (permCG5 (ColPerm3.ofEquiv π) (Perm5.ofEquiv σ) (maskCG5 H col v))) =
        ∑ v : Fin 5 → V, F (maskCG5 H (π ∘ col) v) := by
    intro σ
    let eFun : (Fin 5 → V) ≃ (Fin 5 → V) := Equiv.arrowCongr σ.symm (Equiv.refl V)
    refine Fintype.sum_equiv eFun _ _ (fun v => ?_)
    rw [permCG5_maskCG5]
    have hc : (ColPerm3.ofEquiv π).apply ∘ col = (π ∘ col) := by
      funext x; simp [ColPerm3.ofEquiv_apply]
    have hv : v ∘ (Perm5.ofEquiv σ).apply = eFun v := by
      funext i
      simp [eFun, Equiv.arrowCongr_apply, Perm5.ofEquiv_apply]
    rw [hc, hv]
  simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
    Fintype.card_fin]
  norm_num
lemma symEval720_neg_of_valid {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (F : CG5 → ℤ) (hneg : ∀ k : Fin 71, symEval720 F (canon71 k.val) < 0)
    (v : Fin 5 → V) : symEval720 F (maskCG5 H col v) < 0 := by
  let r1 := sortCol5 (col (v 0)) (col (v 1)) (col (v 2)) (col (v 3)) (col (v 4))
  have hr1 := sortCol5_ok (col (v 0)) (col (v 1)) (col (v 2)) (col (v 3)) (col (v 4))
  dsimp only at hr1
  rcases hr1 with ⟨hcp1, hvp1, hcols1⟩
  have heq1 : symEval720 F (maskCG5 H col v) =
      symEval720 F (permCG5 r1.1 r1.2.1 (maskCG5 H col v)) :=
    (symEval720_permMask H F col v r1.1 hcp1 r1.2.1 hvp1).symm
  rw [heq1, permCG5_maskCG5]
  set col1 : V → Fin 3 := r1.1.apply ∘ col
  set v1 : Fin 5 → V := v ∘ r1.2.1.apply
  have hcol1 : ∀ u w : V, H.Adj u w → col1 u ≠ col1 w := by
    intro u w hadj heq
    exact hcol u w hadj (colPerm3_apply_inj r1.1 hcp1 heq)
  have hval1 : isValidCG5 (maskCG5 H col1 v1) = true := isValidCG5_maskCG5 H hTF col1 hcol1 v1
  have hc_match : (col1 (v1 0), col1 (v1 1), col1 (v1 2), col1 (v1 3), col1 (v1 4)) =
      partCols r1.2.2 := by
    have h0 : col1 (v1 0) = r1.1.apply (col (v r1.2.1.p0)) := rfl
    have h1 : col1 (v1 1) = r1.1.apply (col (v r1.2.1.p1)) := rfl
    have h2 : col1 (v1 2) = r1.1.apply (col (v r1.2.1.p2)) := rfl
    have h3 : col1 (v1 3) = r1.1.apply (col (v r1.2.1.p3)) := rfl
    have h4 : col1 (v1 4) = r1.1.apply (col (v r1.2.1.p4)) := rfl
    let colAt : Fin 5 → Fin 3 := fun i => match i.val with
      | 0 => col (v 0) | 1 => col (v 1) | 2 => col (v 2) | 3 => col (v 3) | _ => col (v 4)
    have ha : ∀ i : Fin 5, colAt i = col (v i) := fun i => by fin_cases i <;> rfl
    have hcols1' : (r1.1.apply (colAt r1.2.1.p0), r1.1.apply (colAt r1.2.1.p1),
        r1.1.apply (colAt r1.2.1.p2), r1.1.apply (colAt r1.2.1.p3),
        r1.1.apply (colAt r1.2.1.p4)) = partCols r1.2.2 := hcols1
    simpa only [h0, h1, h2, h3, h4, ha] using hcols1'
  have hno_edge : ∀ i j : Fin 5, col1 (v1 i) = col1 (v1 j) →
      decide (H.Adj (v1 i) (v1 j)) = false := by
    intro i j hc
    exact decide_eq_false (fun hadj => hcol1 _ _ hadj hc)
  generalize hpid : r1.2.2 = pid
  rw [hpid] at hc_match
  fin_cases pid
  · simp only [partCols, Prod.mk.injEq] at hc_match
    rcases hc_match with ⟨hc0, hc1, hc2, hc3, hc4⟩
    have hmask_eq : maskCG5 H col1 v1 = partBuild0 := by
      simp only [maskCG5, partBuild0, hc0, hc1, hc2, hc3, hc4,
        hno_edge 0 1 (by omega), hno_edge 0 2 (by omega), hno_edge 0 3 (by omega),
        hno_edge 0 4 (by omega), hno_edge 1 2 (by omega), hno_edge 1 3 (by omega),
        hno_edge 1 4 (by omega), hno_edge 2 3 (by omega), hno_edge 2 4 (by omega),
        hno_edge 3 4 (by omega)]
    have hok := partCanon0_ok (hmask_eq ▸ hval1)
    rw [← symEval720_permMask H F col1 v1 partCanon0.1 hok.1 partCanon0.2.1 hok.2.1,
      hmask_eq, hok.2.2.2]
    exact hneg ⟨partCanon0.2.2, hok.2.2.1⟩
  · simp only [partCols, Prod.mk.injEq] at hc_match
    rcases hc_match with ⟨hc0, hc1, hc2, hc3, hc4⟩
    have hmask_eq : maskCG5 H col1 v1 =
        partBuild1 (decide (H.Adj (v1 0) (v1 4))) (decide (H.Adj (v1 1) (v1 4)))
          (decide (H.Adj (v1 2) (v1 4))) (decide (H.Adj (v1 3) (v1 4))) := by
      simp only [maskCG5, partBuild1, hc0, hc1, hc2, hc3, hc4,
        hno_edge 0 1 (by omega), hno_edge 0 2 (by omega), hno_edge 0 3 (by omega),
        hno_edge 1 2 (by omega), hno_edge 1 3 (by omega), hno_edge 2 3 (by omega)]
    have hok := partCanon1_ok _ _ _ _ (hmask_eq ▸ hval1)
    dsimp only at hok
    rw [← symEval720_permMask H F col1 v1 _ hok.1 _ hok.2.1, hmask_eq, hok.2.2.2]
    exact hneg ⟨_, hok.2.2.1⟩
  · simp only [partCols, Prod.mk.injEq] at hc_match
    rcases hc_match with ⟨hc0, hc1, hc2, hc3, hc4⟩
    have hmask_eq : maskCG5 H col1 v1 =
        partBuild2 (decide (H.Adj (v1 0) (v1 3))) (decide (H.Adj (v1 0) (v1 4)))
          (decide (H.Adj (v1 1) (v1 3))) (decide (H.Adj (v1 1) (v1 4)))
          (decide (H.Adj (v1 2) (v1 3))) (decide (H.Adj (v1 2) (v1 4))) := by
      simp only [maskCG5, partBuild2, hc0, hc1, hc2, hc3, hc4,
        hno_edge 0 1 (by omega), hno_edge 0 2 (by omega), hno_edge 1 2 (by omega),
        hno_edge 3 4 (by omega)]
    have hok := partCanon2_ok _ _ _ _ _ _ (hmask_eq ▸ hval1)
    dsimp only at hok
    rw [← symEval720_permMask H F col1 v1 _ hok.1 _ hok.2.1, hmask_eq, hok.2.2.2]
    exact hneg ⟨_, hok.2.2.1⟩
  · simp only [partCols, Prod.mk.injEq] at hc_match
    rcases hc_match with ⟨hc0, hc1, hc2, hc3, hc4⟩
    have hmask_eq : maskCG5 H col1 v1 =
        partBuild3 (decide (H.Adj (v1 0) (v1 3))) (decide (H.Adj (v1 0) (v1 4)))
          (decide (H.Adj (v1 1) (v1 3))) (decide (H.Adj (v1 1) (v1 4)))
          (decide (H.Adj (v1 2) (v1 3))) (decide (H.Adj (v1 2) (v1 4)))
          (decide (H.Adj (v1 3) (v1 4))) := by
      simp only [maskCG5, partBuild3, hc0, hc1, hc2, hc3, hc4,
        hno_edge 0 1 (by omega), hno_edge 0 2 (by omega), hno_edge 1 2 (by omega)]
    have hok := partCanon3_ok _ _ _ _ _ _ _ (hmask_eq ▸ hval1)
    dsimp only at hok
    rw [← symEval720_permMask H F col1 v1 _ hok.1 _ hok.2.1, hmask_eq, hok.2.2.2]
    exact hneg ⟨_, hok.2.2.1⟩
  · simp only [partCols, Prod.mk.injEq] at hc_match
    rcases hc_match with ⟨hc0, hc1, hc2, hc3, hc4⟩
    have hmask_eq : maskCG5 H col1 v1 =
        partBuild4 (decide (H.Adj (v1 0) (v1 2))) (decide (H.Adj (v1 0) (v1 3)))
          (decide (H.Adj (v1 0) (v1 4))) (decide (H.Adj (v1 1) (v1 2)))
          (decide (H.Adj (v1 1) (v1 3))) (decide (H.Adj (v1 1) (v1 4)))
          (decide (H.Adj (v1 2) (v1 4))) (decide (H.Adj (v1 3) (v1 4))) := by
      simp only [maskCG5, partBuild4, hc0, hc1, hc2, hc3, hc4,
        hno_edge 0 1 (by omega), hno_edge 2 3 (by omega)]
    have hok := partCanon4_ok _ _ _ _ _ _ _ _ (hmask_eq ▸ hval1)
    dsimp only at hok
    rw [← symEval720_permMask H F col1 v1 _ hok.1 _ hok.2.1, hmask_eq, hok.2.2.2]
    exact hneg ⟨_, hok.2.2.1⟩
lemma flag5_3col_refute {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3) (hn : 0 < Fintype.card V)
    (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (F : CG5 → ℤ)
    (hneg : ∀ k : Fin 71, symEval720 F (canon71 k.val) < 0)
    (hpos : ∀ π : Equiv.Perm (Fin 3), 0 ≤ ∑ v : Fin 5 → V, F (maskCG5 H (π ∘ col) v)) :
    False := by
  have hsum_neg : ∑ v : Fin 5 → V, symEval720 F (maskCG5 H col v) < 0 := by
    have : Nonempty V := Fintype.card_pos_iff.mp hn
    have hne : (Finset.univ : Finset (Fin 5 → V)).Nonempty := Finset.univ_nonempty
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun v _ =>
      symEval720_neg_of_valid H hTF col hcol F hneg v)
    simpa using hlt
  have hsum_nn : 0 ≤ ∑ v : Fin 5 → V, symEval720 F (maskCG5 H col v) := by
    rw [sum_symEval720]
    have h1 : 0 ≤ ∑ π : Equiv.Perm (Fin 3), ∑ v : Fin 5 → V, F (maskCG5 H (π ∘ col) v) :=
      Finset.sum_nonneg (fun π _ => hpos π)
    omega
  omega
lemma sum_fin5_maskCG5 {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (F : CG5 → ℤ) :
    (∑ v : Fin 5 → V, F (maskCG5 H col v)) =
      ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
        F ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := by
  let e5 : (Fin 5 → V) ≃ V × V × V × V × V :=
    { toFun := fun v => (v 0, v 1, v 2, v 3, v 4)
      invFun := fun t i => match i.val with
        | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2.1 | _ => t.2.2.2.2
      left_inv := fun v => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  refine (Fintype.sum_equiv e5 (fun v => F (maskCG5 H col v))
    (fun t => F ⟨col t.1, col t.2.1, col t.2.2.1, col t.2.2.2.1, col t.2.2.2.2,
      decide (H.Adj t.1 t.2.1), decide (H.Adj t.1 t.2.2.1), decide (H.Adj t.1 t.2.2.2.1),
      decide (H.Adj t.1 t.2.2.2.2), decide (H.Adj t.2.1 t.2.2.1), decide (H.Adj t.2.1 t.2.2.2.1),
      decide (H.Adj t.2.1 t.2.2.2.2), decide (H.Adj t.2.2.1 t.2.2.2.1),
      decide (H.Adj t.2.2.1 t.2.2.2.2), decide (H.Adj t.2.2.2.1 t.2.2.2.2)⟩) (fun _ => rfl)).trans ?_
  simp only [Fintype.sum_prod_type]
private def q0_kern (b1 b2 e : Bool) : ℤ :=
  (if b1 && b2 && e then 25 else 0) - (if b1 && b2 then 8 else 0) +
  (if b1 then 2 else 0) + (if b2 then 2 else 0) - 1
private def q3a_kern (b1 b2 e : Bool) : ℤ :=
  (if b1 && b2 && e then 100 else 0) - (if b1 && b2 then 48 else 0) +
  (if b1 then 17 else 0) + (if b2 then 17 else 0) - 9
private def q3b_kern (b1 b2 e : Bool) : ℤ :=
  (if b1 && b2 && e then 50 else 0) - (if b1 then 11 else 0) - (if b2 then 11 else 0) + 11
lemma sum_pair_q_kernels {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (P : V → Prop) [DecidablePred P] :
    let W : Set V := {v : V | P v}
    let n : ℤ := (Fintype.card V : ℤ)
    let w : ℤ := (W.ncard : ℤ)
    let eW : ℤ := ((H.induce W).edgeSet.ncard : ℤ)
    (∑ d : V, ∑ e : V, q0_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) =
      50 * eW - (8 * w ^ 2 - 4 * w * n + n ^ 2)) ∧
    (∑ d : V, ∑ e : V, q3a_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) =
      200 * eW - (48 * w ^ 2 - 34 * w * n + 9 * n ^ 2)) ∧
    (∑ d : V, ∑ e : V, q3b_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) =
      100 * eW - (22 * w * n - 11 * n ^ 2)) := by
  classical
  dsimp only
  set W : Set V := {v : V | P v}
  have hw_eq : (∑ d : V, if P d then (1 : ℤ) else 0) = (W.ncard : ℤ) := by
    have h1 : (Finset.univ.filter P).card = W.ncard := by
      have : (Finset.univ.filter P : Set V) = W := by ext v; simp [W]
      rw [← this, Set.ncard_coe_finset]
    rw [← h1, Finset.card_filter]
    push_cast; rfl
  have he_eq : (∑ d : V, ∑ e : V, if P d ∧ P e ∧ H.Adj d e then (1 : ℤ) else 0) =
      2 * ((H.induce W).edgeSet.ncard : ℤ) := by
    let Wf : Finset V := Finset.univ.filter P
    have hWf : (Wf : Set V) = W := by ext v; simp [Wf, W]
    have h1 := two_mul_induce_edgeSet_ncard H Wf
    rw [hWf] at h1
    have h2 : (∑ d : V, ∑ e : V, if P d ∧ P e ∧ H.Adj d e then (1 : ℕ) else 0) =
        ∑ d ∈ Wf, ∑ e ∈ Wf, if H.Adj d e then 1 else 0 := by
      calc (∑ d : V, ∑ e : V, if P d ∧ P e ∧ H.Adj d e then (1 : ℕ) else 0)
          = ∑ d : V, if P d then (∑ e : V, if P e then (if H.Adj d e then 1 else 0) else 0) else 0 := by
              refine Finset.sum_congr rfl (fun d _ => ?_)
              by_cases hd : P d
              · simp only [hd, true_and, ↓reduceIte]
                refine Finset.sum_congr rfl (fun e _ => ?_)
                by_cases he : P e <;> simp [he]
              · simp [hd]
        _ = ∑ d ∈ Wf, ∑ e ∈ Wf, if H.Adj d e then 1 else 0 := by
              simp only [Wf, Finset.sum_filter]
    have h2' : ∑ d ∈ Wf, ∑ e ∈ Wf, (if H.Adj d e then (1 : ℕ) else 0) =
        2 * (H.induce W).edgeSet.ncard := by
      rw [h1]
      refine Finset.sum_congr rfl (fun d _ => (Finset.card_filter _ _).symm)
    have hnat_eq : (∑ d : V, ∑ e : V, if P d ∧ P e ∧ H.Adj d e then (1 : ℕ) else 0) =
        2 * (H.induce W).edgeSet.ncard := h2.trans h2'
    exact_mod_cast hnat_eq
  have hww_eq : (∑ d : V, ∑ e : V, if P d ∧ P e then (1 : ℤ) else 0) = (W.ncard : ℤ) ^ 2 := by
    have h1 : (∑ d : V, ∑ e : V, if P d ∧ P e then (1 : ℤ) else 0) =
        (∑ d : V, if P d then (1 : ℤ) else 0) * (∑ e : V, if P e then (1 : ℤ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hd : P d <;> by_cases he : P e <;> simp [hd, he]
    rw [h1, hw_eq, sq]
  have hwn_eq : (∑ d : V, ∑ _e : V, if P d then (1 : ℤ) else 0) = (W.ncard : ℤ) * (Fintype.card V : ℤ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hw_eq]; ring
  have hnw_eq : (∑ _d : V, ∑ e : V, if P e then (1 : ℤ) else 0) = (Fintype.card V : ℤ) * (W.ncard : ℤ) := by
    simp only [hw_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_simp : ∀ (A B C D E : ℤ),
      (∑ d : V, ∑ e : V,
        ((if decide (P d) && decide (P e) && decide (H.Adj d e) then A else 0) +
         (if decide (P d) && decide (P e) then B else 0) +
         (if decide (P d) then C else 0) +
         (if decide (P e) then D else 0) + E)) =
      A * (2 * ((H.induce W).edgeSet.ncard : ℤ)) + B * (W.ncard : ℤ) ^ 2 +
      C * ((W.ncard : ℤ) * (Fintype.card V : ℤ)) + D * ((Fintype.card V : ℤ) * (W.ncard : ℤ)) +
      E * (Fintype.card V : ℤ) ^ 2 := by
    intro A B C D E
    simp only [Finset.sum_add_distrib]
    have s1 : (∑ d : V, ∑ e : V, if decide (P d) && decide (P e) && decide (H.Adj d e) then A else 0) =
        A * (2 * ((H.induce W).edgeSet.ncard : ℤ)) := by
      rw [← he_eq, Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases h1 : P d <;> by_cases h2 : P e <;> by_cases h3 : H.Adj d e <;> simp [h1, h2, h3]
    have s2 : (∑ d : V, ∑ e : V, if decide (P d) && decide (P e) then B else 0) = B * (W.ncard : ℤ) ^ 2 := by
      rw [← hww_eq, Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases h1 : P d <;> by_cases h2 : P e <;> simp [h1, h2]
    have s3 : (∑ d : V, ∑ e : V, if decide (P d) then C else 0) = C * ((W.ncard : ℤ) * (Fintype.card V : ℤ)) := by
      rw [← hwn_eq, Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases h1 : P d <;> simp [h1]
    have s4 : (∑ d : V, ∑ e : V, if decide (P e) then D else 0) = D * ((Fintype.card V : ℤ) * (W.ncard : ℤ)) := by
      rw [← hnw_eq, Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases h2 : P e <;> simp [h2]
    have s5 : (∑ _d : V, ∑ _e : V, E) = E * (Fintype.card V : ℤ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [s1, s2, s3, s4, s5]
  refine ⟨?_, ?_, ?_⟩
  · have h := hsum_simp 25 (-8) 2 2 (-1)
    have heq : (∑ d : V, ∑ e : V, q0_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V,
          ((if decide (P d) && decide (P e) && decide (H.Adj d e) then (25 : ℤ) else 0) +
           (if decide (P d) && decide (P e) then (-8 : ℤ) else 0) +
           (if decide (P d) then (2 : ℤ) else 0) +
           (if decide (P e) then (2 : ℤ) else 0) + (-1 : ℤ)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      dsimp [q0_kern]; split_ifs <;> ring
    rw [heq, h]; ring
  · have h := hsum_simp 100 (-48) 17 17 (-9)
    have heq : (∑ d : V, ∑ e : V, q3a_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V,
          ((if decide (P d) && decide (P e) && decide (H.Adj d e) then (100 : ℤ) else 0) +
           (if decide (P d) && decide (P e) then (-48 : ℤ) else 0) +
           (if decide (P d) then (17 : ℤ) else 0) +
           (if decide (P e) then (17 : ℤ) else 0) + (-9 : ℤ)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      dsimp [q3a_kern]; split_ifs <;> ring
    rw [heq, h]; ring
  · have h := hsum_simp 50 0 (-11) (-11) 11
    have heq : (∑ d : V, ∑ e : V, q3b_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V,
          ((if decide (P d) && decide (P e) && decide (H.Adj d e) then (50 : ℤ) else 0) +
           (if decide (P d) && decide (P e) then (0 : ℤ) else 0) +
           (if decide (P d) then (-11 : ℤ) else 0) +
           (if decide (P e) then (-11 : ℤ) else 0) + (11 : ℤ)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      dsimp [q3b_kern]; split_ifs <;> ring
    rw [heq, h]; ring
lemma sum_sub_union2 {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (a b : V) :
    (∑ e : V, (1 - 2 * (if decide (H.Adj a e) || decide (H.Adj b e) then (1 : ℤ) else 0))) =
      (Fintype.card V : ℤ) - 2 * ((H.neighborSet a ∪ H.neighborSet b).ncard : ℤ) := by
  have hcard : (∑ e : V, if decide (H.Adj a e) || decide (H.Adj b e) then (1 : ℤ) else 0) =
      ((H.neighborSet a ∪ H.neighborSet b).ncard : ℤ) := by
    have h1 : (Finset.univ.filter (fun e : V => H.Adj a e ∨ H.Adj b e) : Set V) =
        H.neighborSet a ∪ H.neighborSet b := by
      ext e; simp [SimpleGraph.mem_neighborSet]
    have h2 : #(Finset.univ.filter (fun e : V => H.Adj a e ∨ H.Adj b e)) =
        (H.neighborSet a ∪ H.neighborSet b).ncard := by
      rw [← h1, Set.ncard_coe_finset]
    rw [← h2, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h1 : H.Adj a e <;> by_cases h2 : H.Adj b e <;> simp [h1, h2]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hcard, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
lemma sum_sub_union3 {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (a b c : V) :
    (∑ d : V, (1 - 2 * (if decide (H.Adj a d) || decide (H.Adj b d) || decide (H.Adj c d) then (1 : ℤ) else 0))) =
      (Fintype.card V : ℤ) - 2 * ((H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard : ℤ) := by
  have hcard : (∑ d : V, if decide (H.Adj a d) || decide (H.Adj b d) || decide (H.Adj c d) then (1 : ℤ) else 0) =
      ((H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard : ℤ) := by
    have h1 : (Finset.univ.filter (fun d : V => H.Adj a d ∨ H.Adj b d ∨ H.Adj c d) : Set V) =
        H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c := by
      ext d; simp [SimpleGraph.mem_neighborSet, or_assoc]
    have h2 : #(Finset.univ.filter (fun d : V => H.Adj a d ∨ H.Adj b d ∨ H.Adj c d)) =
        (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard := by
      rw [← h1, Set.ncard_coe_finset]
    rw [← h2, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> by_cases h3 : H.Adj c d <;> simp [h1, h2, h3]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hcard, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
lemma sum_deg_lin {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (a : V) (num den : ℤ) :
    (∑ e : V, (if decide (H.Adj a e) then den - num else -num)) =
      den * ((H.neighborSet a).ncard : ℤ) - num * (Fintype.card V : ℤ) := by
  classical
  have h1 : (∑ e : V, if decide (H.Adj a e) then den - num else -num) =
      (∑ e : V, if H.Adj a e then den else 0) - (∑ _e : V, num) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : H.Adj a e <;> simp [h]
  rw [h1]
  have h2 : (∑ e : V, if H.Adj a e then den else 0) = den * ((H.neighborSet a).ncard : ℤ) := by
    rw [ncard_neighborSet_eq_card_filter H a, Finset.card_filter]
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : H.Adj a e <;> simp [h]
  rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
lemma ncard_compl_eq {V : Type} [Fintype V] (S : Set V) :
    (Set.univ \ S).ncard = Fintype.card V - S.ncard := by
  have h1 : (Set.univ \ S : Set V) ∪ S = Set.univ := Set.sdiff_union_of_subset (Set.subset_univ S)
  have h2 : Disjoint (Set.univ \ S) S := Set.disjoint_sdiff_left
  have h3 := Set.ncard_union_eq h2 (Set.toFinite _) (Set.toFinite _)
  rw [h1, Set.ncard_univ, Nat.card_eq_fintype_card] at h3
  omega
private def t_e_ge (num den : ℤ) (g : CG5) : ℤ :=
  if g.ab then den - 2 * num else -2 * num
private def t_floor (r3 r4 : Fin 3) (rde : Bool) (g : CG5) : ℤ :=
  if g.c3 == r3 && g.c4 == r4 && g.de == rde then
    25 * (if g.c0 == 0 then -1 else 1) * (if g.c1 == 0 && g.c2 == 1 && g.bc then 1 else 0) -
    (if g.c0 == 1 then 1 else 0)
  else 0
private def t_b3_q0 (r0 r1 r2 : Fin 3) (g : CG5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && g.c0 == r0 && g.c1 == r1 && g.c2 == r2 then
    q0_kern (!g.ad && !g.bd && !g.cd) (!g.ae && !g.be && !g.ce) g.de
  else 0
private def t_b3_q3a (r0 r1 r2 : Fin 3) (g : CG5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && g.c0 == r0 && g.c1 == r1 && g.c2 == r2 then
    q3a_kern (!g.ad && !g.bd && !g.cd) (!g.ae && !g.be && !g.ce) g.de
  else 0
lemma sum_t_e_ge_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (num den : ℤ)
    (he : num * (Fintype.card V : ℤ) ^ 2 ≤ den * (H.edgeSet.ncard : ℤ)) :
    0 ≤ ∑ v : Fin 5 → V, t_e_ge num den (maskCG5 H col v) := by
  classical
  rw [sum_fin5_maskCG5]
  have hinner : ∀ a b : V,
      (∑ _c : V, ∑ _d : V, ∑ _e : V, (if decide (H.Adj a b) then den - 2 * num else -2 * num)) =
      (Fintype.card V : ℤ) ^ 3 * (if H.Adj a b then den - 2 * num else -2 * num) := by
    intro a b
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases h : H.Adj a b <;> simp [h] <;> ring
  simp only [t_e_ge]
  simp_rw [hinner, ← Finset.mul_sum]
  have hab : (∑ a : V, ∑ b : V, if H.Adj a b then den - 2 * num else -2 * num) =
      2 * (den * (H.edgeSet.ncard : ℤ) - num * (Fintype.card V : ℤ) ^ 2) := by
    have h1 : (∑ a : V, ∑ b : V, if H.Adj a b then den - 2 * num else -2 * num) =
        (∑ a : V, ∑ b : V, if H.Adj a b then den else 0) - (∑ _a : V, ∑ _b : V, 2 * num) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      by_cases h : H.Adj a b <;> simp [h]
    rw [h1]
    have h2 : (∑ a : V, ∑ b : V, if H.Adj a b then den else 0) = den * (2 * (H.edgeSet.ncard : ℤ)) := by
      have h4 : (∑ a : V, ∑ b : V, if H.Adj a b then (1 : ℤ) else 0) = 2 * (H.edgeSet.ncard : ℤ) := by
        have hnat : (∑ a : V, ∑ b : V, if H.Adj a b then (1 : ℕ) else 0) = 2 * H.edgeSet.ncard := by
          rw [two_mul_edgeSet_ncard H]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [ncard_neighborSet_eq_card_filter H a, Finset.card_filter]
        exact_mod_cast hnat
      rw [← h4, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases h : H.Adj a b <;> simp [h]
    rw [h2]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hab]
  have hn3 : (0 : ℤ) ≤ (Fintype.card V : ℤ) ^ 3 := by positivity
  nlinarith
lemma sum_t_floor_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (r3 r4 : Fin 3) (rde : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_floor r3 r4 rde (maskCG5 H col v) := by
  classical
  rw [sum_fin5_maskCG5]
  have hP0_ind : H.IsIndepSet {v : V | col v = 0} := fun x hx y hy _ hxy =>
    hcol x y hxy (hx.trans hy.symm)
  have hP0_lt : 2 * ({v : V | col v = 0} : Set V).ncard < Fintype.card V := by
    have := hα _ hP0_ind; omega
  have hbase_nn : 0 ≤ ∑ a : V, ∑ b : V, ∑ c : V,
      (25 * (if col a == (0 : Fin 3) then (-1 : ℤ) else 1) *
        (if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) -
       (if col a == (1 : Fin 3) then (1 : ℤ) else 0)) := by
    have hA : (∑ a : V, if col a == (0 : Fin 3) then (-1 : ℤ) else 1) =
        (Fintype.card V : ℤ) - 2 * (({v : V | col v = 0} : Set V).ncard : ℤ) := by
      have h1 : (∑ a : V, if col a = (0 : Fin 3) then (1 : ℤ) else 0) =
          (({v : V | col v = 0} : Set V).ncard : ℤ) := by
        have : (Finset.univ.filter (fun a : V => col a = 0) : Set V) = {v : V | col v = 0} := by
          ext v; simp
        rw [← this, Set.ncard_coe_finset, Finset.card_filter]; push_cast; rfl
      have h2 : (∑ a : V, if col a == (0 : Fin 3) then (-1 : ℤ) else 1) =
          (∑ _a : V, (1 : ℤ)) - 2 * (∑ a : V, if col a = (0 : Fin 3) then (1 : ℤ) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        by_cases h : col a = 0 <;> simp [h]
      rw [h2, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hA1 : (∑ a : V, if col a == (1 : Fin 3) then (1 : ℤ) else 0) =
        (({v : V | col v = 1} : Set V).ncard : ℤ) := by
      have : (Finset.univ.filter (fun a : V => col a = 1) : Set V) = {v : V | col v = 1} := by
        ext v; simp
      rw [← this, Set.ncard_coe_finset, Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases h : col a = 1 <;> simp [h]
    have hBC : (∑ b : V, ∑ c : V,
        if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) =
        ((H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard : ℤ) := by
      let W01 : Finset V := Finset.univ.filter (fun v : V => col v = 0 ∨ col v = 1)
      have hW01 : (W01 : Set V) = {v : V | col v = 0} ∪ {v : V | col v = 1} := by
        ext v; simp [W01]
      have h2 := two_mul_induce_edgeSet_ncard H W01
      rw [hW01] at h2
      have hdouble : 2 * (∑ b : V, ∑ c : V,
          if col b = 0 ∧ col c = 1 ∧ H.Adj b c then (1 : ℤ) else 0) =
          2 * ((H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard : ℤ) := by
        have htot : (∑ b : V, ∑ c : V,
            if (col b = 0 ∨ col b = 1) ∧ (col c = 0 ∨ col c = 1) ∧ H.Adj b c then (1 : ℤ) else 0) =
            2 * ((H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard : ℤ) := by
          have hnat : (∑ b : V, ∑ c : V,
              if (col b = 0 ∨ col b = 1) ∧ (col c = 0 ∨ col c = 1) ∧ H.Adj b c then (1 : ℕ) else 0) =
              ∑ b ∈ W01, ∑ c ∈ W01, if H.Adj b c then 1 else 0 := by
            calc (∑ b : V, ∑ c : V,
                if (col b = 0 ∨ col b = 1) ∧ (col c = 0 ∨ col c = 1) ∧ H.Adj b c then (1 : ℕ) else 0)
                = ∑ b : V, if col b = 0 ∨ col b = 1 then
                    (∑ c : V, if col c = 0 ∨ col c = 1 then (if H.Adj b c then 1 else 0) else 0) else 0 := by
                    refine Finset.sum_congr rfl (fun b _ => ?_)
                    by_cases hb : col b = 0 ∨ col b = 1
                    · simp only [hb, true_and, ↓reduceIte]
                      refine Finset.sum_congr rfl (fun c _ => ?_)
                      by_cases hc : col c = 0 ∨ col c = 1 <;> simp [hc]
                    · simp [hb]
              _ = ∑ b ∈ W01, ∑ c ∈ W01, if H.Adj b c then 1 else 0 := by
                    simp only [W01, Finset.sum_filter]
          have h2' : ∑ b ∈ W01, ∑ c ∈ W01, (if H.Adj b c then (1 : ℕ) else 0) =
              2 * (H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard := by
            rw [h2]
            refine Finset.sum_congr rfl (fun b _ => (Finset.card_filter _ _).symm)
          have hnat_eq : (∑ b : V, ∑ c : V,
              if (col b = 0 ∨ col b = 1) ∧ (col c = 0 ∨ col c = 1) ∧ H.Adj b c then (1 : ℕ) else 0) =
              2 * (H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard := hnat.trans h2'
          exact_mod_cast hnat_eq
        rw [← htot]
        have hsym : (∑ b : V, ∑ c : V, if col b = 1 ∧ col c = 0 ∧ H.Adj b c then (1 : ℤ) else 0) =
            ∑ b : V, ∑ c : V, if col b = 0 ∧ col c = 1 ∧ H.Adj b c then (1 : ℤ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
          by_cases h1 : col b = 0 <;> by_cases h2 : col c = 1 <;> by_cases h3 : H.Adj b c
          · simp [h1, h2, h3, h3.symm]
          · simp [h1, h2, h3, show ¬ H.Adj c b from fun hh => h3 hh.symm]
          all_goals simp [h1, h2, h3]
        have hsplit : (∑ b : V, ∑ c : V,
            if (col b = 0 ∨ col b = 1) ∧ (col c = 0 ∨ col c = 1) ∧ H.Adj b c then (1 : ℤ) else 0) =
            (∑ b : V, ∑ c : V, if col b = 0 ∧ col c = 1 ∧ H.Adj b c then (1 : ℤ) else 0) +
            (∑ b : V, ∑ c : V, if col b = 1 ∧ col c = 0 ∧ H.Adj b c then (1 : ℤ) else 0) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
          by_cases hbc : H.Adj b c
          · have hne := hcol b c hbc
            by_cases hb0 : col b = 0 <;> by_cases hb1 : col b = 1 <;>
              by_cases hc0 : col c = 0 <;> by_cases hc1 : col c = 1 <;>
              simp_all
          · simp [hbc]
        linarith
      have heq_bc : (∑ b : V, ∑ c : V,
          if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) =
          ∑ b : V, ∑ c : V, if col b = 0 ∧ col c = 1 ∧ H.Adj b c then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
        by_cases h1 : col b = 0 <;> by_cases h2 : col c = 1 <;> by_cases h3 : H.Adj b c <;> simp [h1, h2, h3]
      linarith
    have hfactor : (∑ a : V, ∑ b : V, ∑ c : V,
        (25 * (if col a == (0 : Fin 3) then (-1 : ℤ) else 1) *
          (if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) -
         (if col a == (1 : Fin 3) then (1 : ℤ) else 0))) =
        25 * ((Fintype.card V : ℤ) - 2 * (({v : V | col v = 0} : Set V).ncard : ℤ)) *
          ((H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard : ℤ) -
        (({v : V | col v = 1} : Set V).ncard : ℤ) * (Fintype.card V : ℤ) ^ 2 := by
      simp only [Finset.sum_sub_distrib]
      have hL : (∑ a : V, ∑ b : V, ∑ c : V,
          25 * (if col a == (0 : Fin 3) then (-1 : ℤ) else 1) *
            (if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0)) =
          25 * (∑ a : V, if col a == (0 : Fin 3) then (-1 : ℤ) else 1) *
            (∑ b : V, ∑ c : V, if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
      have hR : (∑ a : V, ∑ _b : V, ∑ _c : V, if col a == (1 : Fin 3) then (1 : ℤ) else 0) =
          (∑ a : V, if col a == (1 : Fin 3) then (1 : ℤ) else 0) * (Fintype.card V : ℤ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring
      rw [hL, hR, hA, hA1, hBC]
    rw [hfactor]
    have hp01 := hpair 0 1 (by decide)
    have hp01Z : (({v : V | col v = 1} : Set V).ncard : ℤ) * (Fintype.card V : ℤ) ^ 2 <
        25 * ((Fintype.card V : ℤ) - 2 * (({v : V | col v = 0} : Set V).ncard : ℤ)) *
          ((H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard : ℤ) := by
      have hle : 2 * ({v : V | col v = 0} : Set V).ncard ≤ Fintype.card V := hP0_lt.le
      zify [hle] at hp01; linarith
    linarith
  have hmatch : (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      t_floor r3 r4 rde ⟨col a, col b, col c, col d, col e,
        decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
        decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
        decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩) =
      (∑ d : V, ∑ e : V, if (col d == r3) && (col e == r4) && (decide (H.Adj d e) == rde) then (1 : ℤ) else 0) *
      (∑ a : V, ∑ b : V, ∑ c : V,
        (25 * (if col a == (0 : Fin 3) then (-1 : ℤ) else 1) *
          (if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) -
         (if col a == (1 : Fin 3) then (1 : ℤ) else 0))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [t_floor]
    by_cases h : ((col d == r3) && (col e == r4) && (decide (H.Adj d e) == rde)) = true
    · simp [h]
    · simp [h]
  rw [hmatch]
  have hde_nn : 0 ≤ ∑ d : V, ∑ e : V,
      if (col d == r3) && (col e == r4) && (decide (H.Adj d e) == rde) then (1 : ℤ) else 0 := by
    refine Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun e _ => ?_))
    split_ifs <;> norm_num
  exact mul_nonneg hde_nn hbase_nn
lemma sum_t_b3_q0_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r0 r1 r2 : Fin 3)
    (hb3 : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col a = r0 → col b = r1 → col c = r2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ)) :
    0 ≤ ∑ v : Fin 5 → V, t_b3_q0 r0 r1 r2 (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  simp only [t_b3_q0]
  by_cases hcond : (!decide (H.Adj a b) && !decide (H.Adj a c) && !decide (H.Adj b c) &&
      (col a == r0) && (col b == r1) && (col c == r2)) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, ha⟩, hb⟩, hc⟩
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x ∧ ¬ H.Adj c x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or, and_assoc]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hb3 a b c hab hac hbc ha hb hc; omega
    have hker := (sum_pair_q_kernels H P).1
    have hmatch : (∑ d : V, ∑ e : V,
        q0_kern (!decide (H.Adj a d) && !decide (H.Adj b d) && !decide (H.Adj c d))
          (!decide (H.Adj a e) && !decide (H.Adj b e) && !decide (H.Adj c e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q0_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d) && !decide (H.Adj c d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> by_cases h3 : H.Adj c d <;> simp [P, h1, h2, h3]
      have he : (!decide (H.Adj a e) && !decide (H.Adj b e) && !decide (H.Adj c e)) = decide (P e) := by
        by_cases h1 : H.Adj a e <;> by_cases h2 : H.Adj b e <;> by_cases h3 : H.Adj c e <;> simp [P, h1, h2, h3]
      rw [hd, he]
    rw [hmatch, hker]
    linarith [hQ0 {x : V | P x} hW_ge]
  · simp [hcond]
lemma sum_t_b3_q3a_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r0 r1 r2 : Fin 3)
    (hb3 : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col a = r0 → col b = r1 → col c = r2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V)
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ)) :
    0 ≤ ∑ v : Fin 5 → V, t_b3_q3a r0 r1 r2 (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  simp only [t_b3_q3a]
  by_cases hcond : (!decide (H.Adj a b) && !decide (H.Adj a c) && !decide (H.Adj b c) &&
      (col a == r0) && (col b == r1) && (col c == r2)) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, ha⟩, hb⟩, hc⟩
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x ∧ ¬ H.Adj c x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or, and_assoc]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hb3 a b c hab hac hbc ha hb hc; omega
    have hker := (sum_pair_q_kernels H P).2.1
    have hmatch : (∑ d : V, ∑ e : V,
        q3a_kern (!decide (H.Adj a d) && !decide (H.Adj b d) && !decide (H.Adj c d))
          (!decide (H.Adj a e) && !decide (H.Adj b e) && !decide (H.Adj c e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q3a_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d) && !decide (H.Adj c d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> by_cases h3 : H.Adj c d <;> simp [P, h1, h2, h3]
      have he : (!decide (H.Adj a e) && !decide (H.Adj b e) && !decide (H.Adj c e)) = decide (P e) := by
        by_cases h1 : H.Adj a e <;> by_cases h2 : H.Adj b e <;> by_cases h3 : H.Adj c e <;> simp [P, h1, h2, h3]
      rw [hd, he]
    rw [hmatch, hker]
    linarith [hQ3a {x : V | P x} hW_ge]
  · simp [hcond]
private def idx_r1_0 (cb cc : Fin 3) (eab eac ebc : Bool) : Nat :=
  (match cb.val with | 0 => (match cc.val with | 0 => 0 | 1 => (if eab then 0 else (if eac then (if ebc then 4 else 3) else (if ebc then 2 else 1))) | _ => (if eab then 0 else (if eac then (if ebc then 8 else 7) else (if ebc then 6 else 5)))) | 1 => (match cc.val with | 0 => (if eab then (if eac then 0 else (if ebc then 4 else 3)) else (if eac then 0 else (if ebc then 2 else 1))) | 1 => (if eab then (if eac then (if ebc then 0 else 11) else (if ebc then 0 else 10)) else (if eac then (if ebc then 0 else 10) else (if ebc then 0 else 9))) | _ => (if eab then (if eac then (if ebc then 0 else 18) else (if ebc then 17 else 16)) else (if eac then (if ebc then 15 else 14) else (if ebc then 13 else 12)))) | _ => (match cc.val with | 0 => (if eab then (if eac then 0 else (if ebc then 8 else 7)) else (if eac then 0 else (if ebc then 6 else 5))) | 1 => (if eab then (if eac then (if ebc then 0 else 18) else (if ebc then 15 else 14)) else (if eac then (if ebc then 17 else 16) else (if ebc then 13 else 12))) | _ => (if eab then (if eac then (if ebc then 0 else 21) else (if ebc then 0 else 20)) else (if eac then (if ebc then 0 else 20) else (if ebc then 0 else 19)))))
private def idx_cb_r2_00 (rc : Fin 3) (rac rbc : Bool) : Nat :=
  (match rc.val with | 0 => 0 | 1 => (if rac then (if rbc then 4 else 3) else (if rbc then 2 else 1)) | _ => (if rac then (if rbc then 8 else 7) else (if rbc then 6 else 5)))
private def idx_cb_r2_01 (rc : Fin 3) (rac rbc : Bool) : Nat :=
  (match rc.val with | 0 => (if rac then 0 else (if rbc then 1 else 0)) | 1 => (if rac then (if rbc then 0 else 3) else (if rbc then 0 else 2)) | _ => (if rac then (if rbc then 7 else 6) else (if rbc then 5 else 4)))
private def idx_deg_r2_00_0 (rc : Fin 3) (rac rbc : Bool) : Nat :=
  (match rc.val with | 0 => 0 | 1 => (if rac then (if rbc then 4 else 3) else (if rbc then 2 else 1)) | _ => (if rac then (if rbc then 8 else 7) else (if rbc then 6 else 5)))
private def idx_deg_r2_01_0 (rc : Fin 3) (rac rbc : Bool) : Nat :=
  (match rc.val with | 0 => (if rac then 0 else (if rbc then 1 else 0)) | 1 => (if rac then (if rbc then 0 else 3) else (if rbc then 0 else 2)) | _ => (if rac then (if rbc then 7 else 6) else (if rbc then 5 else 4)))
private def idx_deg_r2_01_1 (rc : Fin 3) (rac rbc : Bool) : Nat :=
  (match rc.val with | 0 => (if rac then 0 else (if rbc then 1 else 0)) | 1 => (if rac then (if rbc then 0 else 3) else (if rbc then 0 else 2)) | _ => (if rac then (if rbc then 0 else 6) else (if rbc then 5 else 4)))
private def idx_r3_000_000 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => 0 | 1 => (if rad then (if rbd then (if rcd then 8 else 7) else (if rcd then 6 else 5)) else (if rbd then (if rcd then 4 else 3) else (if rcd then 2 else 1))) | _ => (if rad then (if rbd then (if rcd then 16 else 15) else (if rcd then 14 else 13)) else (if rbd then (if rcd then 12 else 11) else (if rcd then 10 else 9))))
private def idx_r3_001_000 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then 0 else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then (if rcd then 0 else 5) else (if rcd then 0 else 4)) else (if rbd then (if rcd then 0 else 3) else (if rcd then 0 else 2))) | _ => (if rad then (if rbd then (if rcd then 13 else 12) else (if rcd then 11 else 10)) else (if rbd then (if rcd then 9 else 8) else (if rcd then 7 else 6))))
private def idx_r3_001_001 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then 0 else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then (if rcd then 0 else 5) else (if rcd then 0 else 4)) else (if rbd then (if rcd then 0 else 3) else (if rcd then 0 else 2))) | _ => (if rad then (if rbd then (if rcd then 0 else 11) else (if rcd then 10 else 9)) else (if rbd then (if rcd then 0 else 8) else (if rcd then 7 else 6))))
private def idx_r3_001_011 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then 0 else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then (if rcd then 0 else 5) else (if rcd then 0 else 4)) else (if rbd then (if rcd then 0 else 3) else (if rcd then 0 else 2))) | _ => (if rad then (if rbd then (if rcd then 0 else 10) else (if rcd then 0 else 9)) else (if rbd then (if rcd then 0 else 8) else (if rcd then 7 else 6))))
private def idx_r3_012_000 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then (if rcd then 3 else 2) else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then 0 else (if rcd then 7 else 6)) else (if rbd then 0 else (if rcd then 5 else 4))) | _ => (if rad then (if rbd then (if rcd then 0 else 11) else (if rcd then 0 else 10)) else (if rbd then (if rcd then 0 else 9) else (if rcd then 0 else 8))))
private def idx_r3_012_001 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then (if rcd then 0 else 2) else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then 0 else (if rcd then 6 else 5)) else (if rbd then 0 else (if rcd then 4 else 3))) | _ => (if rad then (if rbd then (if rcd then 0 else 10) else (if rcd then 0 else 9)) else (if rbd then (if rcd then 0 else 8) else (if rcd then 0 else 7))))
private def idx_r3_012_011 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then (if rcd then 0 else 2) else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then 0 else (if rcd then 0 else 5)) else (if rbd then 0 else (if rcd then 4 else 3))) | _ => (if rad then (if rbd then (if rcd then 0 else 9) else (if rcd then 0 else 8)) else (if rbd then (if rcd then 0 else 7) else (if rcd then 0 else 6))))
private def idx_u2_one (ca cb : Fin 3) (eab : Bool) : Nat :=
  (match ca.val with | 0 => (match cb.val with | 0 => 0 | 1 => (if eab then 2 else 1) | _ => (if eab then 4 else 3)) | 1 => (match cb.val with | 0 => (if eab then 2 else 1) | 1 => (if eab then 0 else 5) | _ => (if eab then 7 else 6)) | _ => (match cb.val with | 0 => (if eab then 4 else 3) | 1 => (if eab then 7 else 6) | _ => (if eab then 0 else 8)))
private def evalPairs (ws : List (ℤ × (Nat → ℤ))) (i j : Nat) : ℤ :=
  ws.foldl (fun acc p => acc + p.1 * (p.2 i * p.2 j)) 0
lemma evalPairs_eq_sum (ws : List (ℤ × (Nat → ℤ))) (i j : Nat) :
    evalPairs ws i j = (ws.map (fun p => p.1 * (p.2 i * p.2 j))).sum := by
  dsimp [evalPairs]
  rw [foldl_add_eq_sum, zero_add]
private def t_sos_r1_0_list (ws : List (ℤ × (Nat → ℤ))) (g : CG5) : ℤ :=
  if g.c0 == 0 then
    evalPairs ws (idx_r1_0 g.c1 g.c2 g.ab g.ac g.bc) (idx_r1_0 g.c3 g.c4 g.ad g.ae g.de)
  else 0
private def t_sos_r3_list (r0 r1 r2 : Fin 3) (rab rac rbc : Bool)
    (idx : Fin 3 → Bool → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (g : CG5) : ℤ :=
  if g.c0 == r0 && g.c1 == r1 && g.c2 == r2 && g.ab == rab && g.ac == rac && g.bc == rbc then
    evalPairs ws (idx g.c3 g.ad g.bd g.cd) (idx g.c4 g.ae g.be g.ce)
  else 0
private def t_sos_cb_r2_list (r0 r1 : Fin 3)
    (idx : Fin 3 → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (g : CG5) : ℤ :=
  if g.c0 == r0 && g.c1 == r1 && !g.ab then
    (1 - 2 * (if g.ae || g.be then 1 else 0)) *
      evalPairs ws (idx g.c2 g.ac g.bc) (idx g.c3 g.ad g.bd)
  else 0
private def t_sos_deg_r2_list (r0 r1 : Fin 3) (rab : Bool)
    (idx : Fin 3 → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (g : CG5) : ℤ :=
  if g.c0 == r0 && g.c1 == r1 && g.ab == rab then
    (2 - 5 * (if g.ae then 1 else 0)) *
      evalPairs ws (idx g.c2 g.ac g.bc) (idx g.c3 g.ad g.bd)
  else 0
private def t_sos_u2_one_list (ws : List (ℤ × (Nat → ℤ))) (g : CG5) : ℤ :=
  evalPairs ws (idx_u2_one g.c0 g.c1 g.ab) (idx_u2_one g.c2 g.c3 g.cd)
lemma sum_t_sos_r1_0_list_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (ws : List (ℤ × (Nat → ℤ))) (hws : ∀ p ∈ ws, 0 ≤ p.1) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_r1_0_list ws (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => ?_)
  simp only [t_sos_r1_0_list]
  by_cases ha : (col a == 0) = true
  · simp only [ha, ↓reduceIte, evalPairs_eq_sum]
    induction ws with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      have hp : 0 ≤ p.1 := hws p (by simp)
      have hrest := ih (fun q hq => hws q (List.mem_cons_of_mem _ hq))
      let f : V → V → ℤ := fun x y => p.2 (idx_r1_0 (col x) (col y) (decide (H.Adj a x)) (decide (H.Adj a y)) (decide (H.Adj x y)))
      have hfac : (∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, p.1 * (f b c * f d e)) =
          p.1 * (∑ b : V, ∑ c : V, f b c) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      exact add_nonneg (hfac ▸ mul_nonneg hp (sq_nonneg _)) hrest
  · simp [ha]
lemma sum_t_sos_r3_list_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r0 r1 r2 : Fin 3) (rab rac rbc : Bool)
    (idx : Fin 3 → Bool → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (hws : ∀ p ∈ ws, 0 ≤ p.1) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_r3_list r0 r1 r2 rab rac rbc idx ws (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  simp only [t_sos_r3_list]
  by_cases hcond : ((col a == r0) && (col b == r1) && (col c == r2) &&
      (decide (H.Adj a b) == rab) && (decide (H.Adj a c) == rac) && (decide (H.Adj b c) == rbc)) = true
  · simp only [hcond, ↓reduceIte, evalPairs_eq_sum]
    induction ws with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      have hp : 0 ≤ p.1 := hws p (by simp)
      have hrest := ih (fun q hq => hws q (List.mem_cons_of_mem _ hq))
      let f : V → ℤ := fun x => p.2 (idx (col x) (decide (H.Adj a x)) (decide (H.Adj b x)) (decide (H.Adj c x)))
      have hfac : (∑ d : V, ∑ e : V, p.1 * (f d * f e)) = p.1 * (∑ d : V, f d) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      exact add_nonneg (hfac ▸ mul_nonneg hp (sq_nonneg _)) hrest
  · simp [hcond]
lemma sum_t_sos_cb_r2_list_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, col u ≠ col w → ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (r0 r1 : Fin 3) (h01 : r0 ≠ r1) (idx : Fin 3 → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (hws : ∀ p ∈ ws, 0 ≤ p.1) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_cb_r2_list r0 r1 idx ws (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
  simp only [t_sos_cb_r2_list]
  by_cases hcond : ((col a == r0) && (col b == r1) && !decide (H.Adj a b)) = true
  · simp only [hcond, ↓reduceIte, evalPairs_eq_sum]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.2
    let g : V → ℤ := fun e => 1 - 2 * (if decide (H.Adj a e) || decide (H.Adj b e) then 1 else 0)
    have hcab : col a ≠ col b := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [hcond.1.1, hcond.1.2]; exact h01
    have hg : 0 ≤ ∑ e : V, g e := by
      dsimp only [g]; rw [sum_sub_union2 H a b]; have := hCaseB a b hcab hna; omega
    induction ws with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      have hp : 0 ≤ p.1 := hws p (by simp)
      have hrest := ih (fun q hq => hws q (List.mem_cons_of_mem _ hq))
      let f : V → ℤ := fun x => p.2 (idx (col x) (decide (H.Adj a x)) (decide (H.Adj b x)))
      have hfac : (∑ c : V, ∑ d : V, ∑ e : V, g e * (p.1 * (f c * f d))) =
          p.1 * ((∑ e : V, g e) * (∑ c : V, f c) ^ 2) := by
        have h1 : ∀ c d : V, (∑ e : V, g e * (p.1 * (f c * f d))) = (∑ e : V, g e) * (p.1 * (f c * f d)) :=
          fun c d => (Finset.sum_mul _ _ _).symm
        simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
      exact add_nonneg (hfac ▸ mul_nonneg hp (mul_nonneg hg (sq_nonneg _))) hrest
  · simp [hcond]
lemma sum_t_sos_deg_r2_list_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (r0 r1 : Fin 3) (rab : Bool) (idx : Fin 3 → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (hws : ∀ p ∈ ws, 0 ≤ p.1) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_deg_r2_list r0 r1 rab idx ws (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
  simp only [t_sos_deg_r2_list]
  by_cases hcond : ((col a == r0) && (col b == r1) && (decide (H.Adj a b) == rab)) = true
  · simp only [hcond, ↓reduceIte, evalPairs_eq_sum]
    let g : V → ℤ := fun e => 2 - 5 * (if decide (H.Adj a e) then 1 else 0)
    have hg : 0 ≤ ∑ e : V, g e := by
      have h2 : (∑ e : V, g e) = -(∑ e : V, (if decide (H.Adj a e) then (5 - 2 : ℤ) else (-2 : ℤ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        dsimp only [g]; by_cases h : H.Adj a e <;> simp [h]
      rw [h2, sum_deg_lin H a 2 5]
      have := hdeg a; omega
    induction ws with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      have hp : 0 ≤ p.1 := hws p (by simp)
      have hrest := ih (fun q hq => hws q (List.mem_cons_of_mem _ hq))
      let f : V → ℤ := fun x => p.2 (idx (col x) (decide (H.Adj a x)) (decide (H.Adj b x)))
      have hfac : (∑ c : V, ∑ d : V, ∑ e : V, g e * (p.1 * (f c * f d))) =
          p.1 * ((∑ e : V, g e) * (∑ c : V, f c) ^ 2) := by
        have h1 : ∀ c d : V, (∑ e : V, g e * (p.1 * (f c * f d))) = (∑ e : V, g e) * (p.1 * (f c * f d)) :=
          fun c d => (Finset.sum_mul _ _ _).symm
        simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
      exact add_nonneg (hfac ▸ mul_nonneg hp (mul_nonneg hg (sq_nonneg _))) hrest
  · simp [hcond]
lemma sum_t_sos_u2_one_list_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (ws : List (ℤ × (Nat → ℤ))) (hws : ∀ p ∈ ws, 0 ≤ p.1) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_u2_one_list ws (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  simp only [t_sos_u2_one_list, evalPairs_eq_sum]
  induction ws with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    have hp : 0 ≤ p.1 := hws p (by simp)
    have hrest := ih (fun q hq => hws q (List.mem_cons_of_mem _ hq))
    let f : V → V → ℤ := fun x y => p.2 (idx_u2_one (col x) (col y) (decide (H.Adj x y)))
    have hfac : (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ _e : V, p.1 * (f a b * f c d)) =
        p.1 * ((Fintype.card V : ℤ) * (∑ a : V, ∑ b : V, f a b) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
    exact add_nonneg (hfac ▸ mul_nonneg hp (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) hrest
lemma sum_add_nonneg {α : Type*} [Fintype α] {f g : α → ℤ}
    (hf : 0 ≤ ∑ x : α, f x) (hg : 0 ≤ ∑ x : α, g x) :
    0 ≤ ∑ x : α, (f x + g x) := by
  rw [Finset.sum_add_distrib]; linarith
lemma sum_const_mul_nonneg {α : Type*} [Fintype α] {c : ℤ} {f : α → ℤ}
    (hc : 0 ≤ c) (hf : 0 ≤ ∑ x : α, f x) :
    0 ≤ ∑ x : α, c * f x := by
  rw [← Finset.mul_sum]; exact mul_nonneg hc hf
lemma sum_zero_nonneg {α : Type*} [Fintype α] :
    (0 : ℤ) ≤ ∑ _x : α, (0 : ℤ) := by simp
private def Perm5.comp (p q : Perm5) : Perm5 :=
  ⟨p.apply q.p0, p.apply q.p1, p.apply q.p2, p.apply q.p3, p.apply q.p4⟩
private def swap01 : Perm5 := ⟨1, 0, 2, 3, 4⟩
private def swap12 : Perm5 := ⟨0, 2, 1, 3, 4⟩
private def swap23 : Perm5 := ⟨0, 1, 3, 2, 4⟩
private def swap34 : Perm5 := ⟨0, 1, 2, 4, 3⟩
private def stab8_u2 : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨1, 0, 2, 3, 4⟩, ⟨0, 1, 3, 2, 4⟩, ⟨1, 0, 3, 2, 4⟩,
  ⟨2, 3, 0, 1, 4⟩, ⟨3, 2, 0, 1, 4⟩, ⟨2, 3, 1, 0, 4⟩, ⟨3, 2, 1, 0, 4⟩
]
private def stab8_r1 : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 2, 1, 3, 4⟩, ⟨0, 1, 2, 4, 3⟩, ⟨0, 2, 1, 4, 3⟩,
  ⟨0, 3, 4, 1, 2⟩, ⟨0, 4, 3, 1, 2⟩, ⟨0, 3, 4, 2, 1⟩, ⟨0, 4, 3, 2, 1⟩
]
private def stab2_de : List Perm5 := [⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 4, 3⟩]
private def stab2_cd : List Perm5 := [⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 3, 2, 4⟩]
private def reps15_u2 : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 4, 3⟩, ⟨0, 1, 3, 4, 2⟩, ⟨0, 2, 1, 3, 4⟩, ⟨0, 2, 1, 4, 3⟩, ⟨0, 2, 3, 4, 1⟩,
  ⟨0, 3, 1, 2, 4⟩, ⟨0, 3, 1, 4, 2⟩, ⟨0, 3, 2, 4, 1⟩, ⟨0, 4, 1, 2, 3⟩, ⟨0, 4, 1, 3, 2⟩, ⟨0, 4, 2, 3, 1⟩,
  ⟨1, 2, 3, 4, 0⟩, ⟨1, 3, 2, 4, 0⟩, ⟨1, 4, 2, 3, 0⟩
]
private def reps15_r1 : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 3, 2, 4⟩, ⟨0, 1, 4, 2, 3⟩, ⟨1, 0, 2, 3, 4⟩, ⟨1, 0, 3, 2, 4⟩, ⟨1, 0, 4, 2, 3⟩,
  ⟨2, 0, 1, 3, 4⟩, ⟨2, 0, 3, 1, 4⟩, ⟨2, 0, 4, 1, 3⟩, ⟨3, 0, 1, 2, 4⟩, ⟨3, 0, 2, 1, 4⟩, ⟨3, 0, 4, 1, 2⟩,
  ⟨4, 0, 1, 2, 3⟩, ⟨4, 0, 2, 1, 3⟩, ⟨4, 0, 3, 1, 2⟩
]
private def reps60_de : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 3, 2, 4⟩, ⟨0, 1, 4, 2, 3⟩, ⟨0, 2, 1, 3, 4⟩, ⟨0, 2, 3, 1, 4⟩, ⟨0, 2, 4, 1, 3⟩,
  ⟨0, 3, 1, 2, 4⟩, ⟨0, 3, 2, 1, 4⟩, ⟨0, 3, 4, 1, 2⟩, ⟨0, 4, 1, 2, 3⟩, ⟨0, 4, 2, 1, 3⟩, ⟨0, 4, 3, 1, 2⟩,
  ⟨1, 0, 2, 3, 4⟩, ⟨1, 0, 3, 2, 4⟩, ⟨1, 0, 4, 2, 3⟩, ⟨1, 2, 0, 3, 4⟩, ⟨1, 2, 3, 0, 4⟩, ⟨1, 2, 4, 0, 3⟩,
  ⟨1, 3, 0, 2, 4⟩, ⟨1, 3, 2, 0, 4⟩, ⟨1, 3, 4, 0, 2⟩, ⟨1, 4, 0, 2, 3⟩, ⟨1, 4, 2, 0, 3⟩, ⟨1, 4, 3, 0, 2⟩,
  ⟨2, 0, 1, 3, 4⟩, ⟨2, 0, 3, 1, 4⟩, ⟨2, 0, 4, 1, 3⟩, ⟨2, 1, 0, 3, 4⟩, ⟨2, 1, 3, 0, 4⟩, ⟨2, 1, 4, 0, 3⟩,
  ⟨2, 3, 0, 1, 4⟩, ⟨2, 3, 1, 0, 4⟩, ⟨2, 3, 4, 0, 1⟩, ⟨2, 4, 0, 1, 3⟩, ⟨2, 4, 1, 0, 3⟩, ⟨2, 4, 3, 0, 1⟩,
  ⟨3, 0, 1, 2, 4⟩, ⟨3, 0, 2, 1, 4⟩, ⟨3, 0, 4, 1, 2⟩, ⟨3, 1, 0, 2, 4⟩, ⟨3, 1, 2, 0, 4⟩, ⟨3, 1, 4, 0, 2⟩,
  ⟨3, 2, 0, 1, 4⟩, ⟨3, 2, 1, 0, 4⟩, ⟨3, 2, 4, 0, 1⟩, ⟨3, 4, 0, 1, 2⟩, ⟨3, 4, 1, 0, 2⟩, ⟨3, 4, 2, 0, 1⟩,
  ⟨4, 0, 1, 2, 3⟩, ⟨4, 0, 2, 1, 3⟩, ⟨4, 0, 3, 1, 2⟩, ⟨4, 1, 0, 2, 3⟩, ⟨4, 1, 2, 0, 3⟩, ⟨4, 1, 3, 0, 2⟩,
  ⟨4, 2, 0, 1, 3⟩, ⟨4, 2, 1, 0, 3⟩, ⟨4, 2, 3, 0, 1⟩, ⟨4, 3, 0, 1, 2⟩, ⟨4, 3, 1, 0, 2⟩, ⟨4, 3, 2, 0, 1⟩
]
private def reps60_cd : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 4, 3⟩, ⟨0, 1, 3, 4, 2⟩, ⟨0, 2, 1, 3, 4⟩, ⟨0, 2, 1, 4, 3⟩, ⟨0, 2, 3, 4, 1⟩,
  ⟨0, 3, 1, 2, 4⟩, ⟨0, 3, 1, 4, 2⟩, ⟨0, 3, 2, 4, 1⟩, ⟨0, 4, 1, 2, 3⟩, ⟨0, 4, 1, 3, 2⟩, ⟨0, 4, 2, 3, 1⟩,
  ⟨1, 0, 2, 3, 4⟩, ⟨1, 0, 2, 4, 3⟩, ⟨1, 0, 3, 4, 2⟩, ⟨1, 2, 0, 3, 4⟩, ⟨1, 2, 0, 4, 3⟩, ⟨1, 2, 3, 4, 0⟩,
  ⟨1, 3, 0, 2, 4⟩, ⟨1, 3, 0, 4, 2⟩, ⟨1, 3, 2, 4, 0⟩, ⟨1, 4, 0, 2, 3⟩, ⟨1, 4, 0, 3, 2⟩, ⟨1, 4, 2, 3, 0⟩,
  ⟨2, 0, 1, 3, 4⟩, ⟨2, 0, 1, 4, 3⟩, ⟨2, 0, 3, 4, 1⟩, ⟨2, 1, 0, 3, 4⟩, ⟨2, 1, 0, 4, 3⟩, ⟨2, 1, 3, 4, 0⟩,
  ⟨2, 3, 0, 1, 4⟩, ⟨2, 3, 0, 4, 1⟩, ⟨2, 3, 1, 4, 0⟩, ⟨2, 4, 0, 1, 3⟩, ⟨2, 4, 0, 3, 1⟩, ⟨2, 4, 1, 3, 0⟩,
  ⟨3, 0, 1, 2, 4⟩, ⟨3, 0, 1, 4, 2⟩, ⟨3, 0, 2, 4, 1⟩, ⟨3, 1, 0, 2, 4⟩, ⟨3, 1, 0, 4, 2⟩, ⟨3, 1, 2, 4, 0⟩,
  ⟨3, 2, 0, 1, 4⟩, ⟨3, 2, 0, 4, 1⟩, ⟨3, 2, 1, 4, 0⟩, ⟨3, 4, 0, 1, 2⟩, ⟨3, 4, 0, 2, 1⟩, ⟨3, 4, 1, 2, 0⟩,
  ⟨4, 0, 1, 2, 3⟩, ⟨4, 0, 1, 3, 2⟩, ⟨4, 0, 2, 3, 1⟩, ⟨4, 1, 0, 2, 3⟩, ⟨4, 1, 0, 3, 2⟩, ⟨4, 1, 2, 3, 0⟩,
  ⟨4, 2, 0, 1, 3⟩, ⟨4, 2, 0, 3, 1⟩, ⟨4, 2, 1, 3, 0⟩, ⟨4, 3, 0, 1, 2⟩, ⟨4, 3, 0, 2, 1⟩, ⟨4, 3, 1, 2, 0⟩
]
private def perm5Code (p : Perm5) : Nat :=
  p.p4.val + 5 * (p.p3.val + 5 * (p.p2.val + 5 * (p.p1.val + 5 * p.p0.val)))
private def perm5LE (a b : Perm5) : Bool := Nat.ble (perm5Code a) (perm5Code b)
private def insPerm5 (le : Perm5 → Perm5 → Bool) (x : Perm5) : List Perm5 → List Perm5
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insPerm5 le x ys
private def isortPerm5 (le : Perm5 → Perm5 → Bool) : List Perm5 → List Perm5
  | [] => []
  | x :: xs => insPerm5 le x (isortPerm5 le xs)
lemma insPerm5_perm (le : Perm5 → Perm5 → Bool) (x : Perm5) :
    ∀ l : List Perm5, (insPerm5 le x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insPerm5]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (insPerm5_perm le x ys)).trans (List.Perm.swap x y ys)
lemma isortPerm5_perm (le : Perm5 → Perm5 → Bool) :
    ∀ l : List Perm5, (isortPerm5 le l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insPerm5_perm le x (isortPerm5 le xs)).trans (List.Perm.cons x (isortPerm5_perm le xs))
lemma coset_u2_ok :
    isortPerm5 perm5LE (reps15_u2.flatMap (fun p => stab8_u2.map (Perm5.comp p))) = allPerms5 := by decide +kernel
lemma coset_r1_ok :
    isortPerm5 perm5LE (reps15_r1.flatMap (fun p => stab8_r1.map (Perm5.comp p))) = allPerms5 := by decide +kernel
lemma coset_de_ok :
    isortPerm5 perm5LE (reps60_de.flatMap (fun p => stab2_de.map (Perm5.comp p))) = allPerms5 := by decide +kernel
lemma coset_cd_ok :
    isortPerm5 perm5LE (reps60_cd.flatMap (fun p => stab2_cd.map (Perm5.comp p))) = allPerms5 := by decide +kernel
lemma edgeCG5_symm (g : CG5) (i j : Fin 5) : edgeCG5 g i j = edgeCG5 g j i := by
  fin_cases i <;> fin_cases j <;> rfl
private def swap34CG5 (g : CG5) : CG5 :=
  ⟨g.c0, g.c1, g.c2, g.c4, g.c3, g.ab, g.ac, g.ae, g.ad, g.bc, g.be, g.bd, g.ce, g.cd, g.de⟩
private def swap23CG5 (g : CG5) : CG5 :=
  ⟨g.c0, g.c1, g.c3, g.c2, g.c4, g.ab, g.ad, g.ac, g.ae, g.bd, g.bc, g.be, g.cd, g.de, g.ce⟩
lemma permCG5_comp_swap34 (cp : ColPerm3) (p : Perm5) (g : CG5) :
    permCG5 cp (p.comp swap34) g = swap34CG5 (permCG5 cp p g) := by
  simp only [permCG5, Perm5.comp, Perm5.apply, swap34, swap34CG5]
  congr 1; exact edgeCG5_symm g p.p4 p.p3
lemma permCG5_comp_swap23 (cp : ColPerm3) (p : Perm5) (g : CG5) :
    permCG5 cp (p.comp swap23) g = swap23CG5 (permCG5 cp p g) := by
  simp only [permCG5, Perm5.comp, Perm5.apply, swap23, swap23CG5]
  congr 1; exact edgeCG5_symm g p.p3 p.p2
lemma Perm5.apply_0 (p : Perm5) : p.apply 0 = p.p0 := rfl
lemma Perm5.apply_1 (p : Perm5) : p.apply 1 = p.p1 := rfl
lemma Perm5.apply_2 (p : Perm5) : p.apply 2 = p.p2 := rfl
lemma Perm5.apply_3 (p : Perm5) : p.apply 3 = p.p3 := rfl
lemma Perm5.apply_4 (p : Perm5) : p.apply 4 = p.p4 := rfl
lemma sum_allPerms5_coset (reps stab : List Perm5) (f : Perm5 → ℤ)
    (hok : isortPerm5 perm5LE (reps.flatMap (fun p => stab.map (Perm5.comp p))) = allPerms5) :
    (allPerms5.map f).sum = (reps.map (fun p => (stab.map (fun q => f (p.comp q))).sum)).sum := by
  have hperm : allPerms5.Perm (reps.flatMap (fun p => stab.map (Perm5.comp p))) :=
    hok ▸ isortPerm5_perm perm5LE _
  rw [(hperm.map f).sum_eq, List.map_flatMap]
  have hflat : ∀ (rs : List Perm5),
      (rs.flatMap (fun p => (stab.map (Perm5.comp p)).map f)).sum =
      (rs.map (fun p => (stab.map (fun q => f (p.comp q))).sum)).sum := by
    intro rs
    induction rs with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
      rw [List.map_map]; rfl
  exact hflat reps
lemma foldr_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) :
    l.foldr (fun x acc => Int.add (f x) acc) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]; rfl
lemma symEval720_eq_vp_outer (F : CG5 → ℤ) (g : CG5) :
    symEval720 F g = (allPerms5.map (fun vp => (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum)).sum := by
  rw [symEval720_eq_sum_equiv, Finset.sum_comm]
  rw [← List.sum_toFinset _ allPerms5_nodup, allPerms5_toFinset_eq_image,
    Finset.sum_image (fun a _ b _ h => Perm5.ofEquiv_inj h)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← List.sum_toFinset _ allColPerms3_nodup, allColPerms3_toFinset_eq_image,
    Finset.sum_image (fun a _ b _ h => ColPerm3.ofEquiv_inj h)]
lemma symEval720_add (F G : CG5 → ℤ) (g : CG5) :
    symEval720 (fun x => F x + G x) g = symEval720 F g + symEval720 G g := by
  simp only [symEval720_eq_sum_equiv, Finset.sum_add_distrib]
lemma symEval720_const_mul (c : ℤ) (F : CG5 → ℤ) (g : CG5) :
    symEval720 (fun x => c * F x) g = c * symEval720 F g := by
  simp only [symEval720_eq_sum_equiv, Finset.mul_sum]
lemma symEval720_zero (g : CG5) : symEval720 (fun _ => 0) g = 0 := by
  simp only [symEval720_eq_sum_equiv, Finset.sum_const_zero]
lemma symEval720_congr {F G : CG5 → ℤ} (h : ∀ x : CG5, F x = G x) (g : CG5) :
    symEval720 F g = symEval720 G g := by
  simp only [symEval720_eq_sum_equiv, h]
private def eCount (g : CG5) : ℤ :=
  (if g.ab then 1 else 0) + (if g.ac then 1 else 0) + (if g.ad then 1 else 0) + (if g.ae then 1 else 0) +
  (if g.bc then 1 else 0) + (if g.bd then 1 else 0) + (if g.be then 1 else 0) +
  (if g.cd then 1 else 0) + (if g.ce then 1 else 0) + (if g.de then 1 else 0)
lemma count_edge_pair_allPerms5 :
    ∀ i j : Fin 5, i < j →
      (allPerms5.map (fun vp => if (vp.p0 == i && vp.p1 == j) || (vp.p0 == j && vp.p1 == i) then (1 : ℤ) else 0)).sum = 12 := by
  decide +kernel
lemma sum_allPerms5_edge01 (g : CG5) :
    (allPerms5.map (fun vp => if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0)).sum = 12 * eCount g := by
  have hpt : ∀ vp : Perm5, (if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) =
      (if (vp.p0 == 0 && vp.p1 == 1) || (vp.p0 == 1 && vp.p1 == 0) then (1 : ℤ) else 0) * (if g.ab then 1 else 0) +
      (if (vp.p0 == 0 && vp.p1 == 2) || (vp.p0 == 2 && vp.p1 == 0) then (1 : ℤ) else 0) * (if g.ac then 1 else 0) +
      (if (vp.p0 == 0 && vp.p1 == 3) || (vp.p0 == 3 && vp.p1 == 0) then (1 : ℤ) else 0) * (if g.ad then 1 else 0) +
      (if (vp.p0 == 0 && vp.p1 == 4) || (vp.p0 == 4 && vp.p1 == 0) then (1 : ℤ) else 0) * (if g.ae then 1 else 0) +
      (if (vp.p0 == 1 && vp.p1 == 2) || (vp.p0 == 2 && vp.p1 == 1) then (1 : ℤ) else 0) * (if g.bc then 1 else 0) +
      (if (vp.p0 == 1 && vp.p1 == 3) || (vp.p0 == 3 && vp.p1 == 1) then (1 : ℤ) else 0) * (if g.bd then 1 else 0) +
      (if (vp.p0 == 1 && vp.p1 == 4) || (vp.p0 == 4 && vp.p1 == 1) then (1 : ℤ) else 0) * (if g.be then 1 else 0) +
      (if (vp.p0 == 2 && vp.p1 == 3) || (vp.p0 == 3 && vp.p1 == 2) then (1 : ℤ) else 0) * (if g.cd then 1 else 0) +
      (if (vp.p0 == 2 && vp.p1 == 4) || (vp.p0 == 4 && vp.p1 == 2) then (1 : ℤ) else 0) * (if g.ce then 1 else 0) +
      (if (vp.p0 == 3 && vp.p1 == 4) || (vp.p0 == 4 && vp.p1 == 3) then (1 : ℤ) else 0) * (if g.de then 1 else 0) := by
    intro ⟨p0, p1, _, _, _⟩
    fin_cases p0 <;> fin_cases p1 <;> simp [edgeCG5]
  have hmap_add : ∀ (l : List Perm5) (f1 f2 : Perm5 → ℤ),
      (l.map (fun x => f1 x + f2 x)).sum = (l.map f1).sum + (l.map f2).sum := by
    intro l f1 f2; induction l with | nil => simp | cons a t ih => simp [ih]; ring
  have hmap_mul : ∀ (l : List Perm5) (f1 : Perm5 → ℤ) (c : ℤ),
      (l.map (fun x => f1 x * c)).sum = (l.map f1).sum * c := by
    intro l f1 c; induction l with | nil => simp | cons a t ih => simp [ih]; ring
  rw [List.map_congr_left (fun vp _ => hpt vp)]
  simp only [hmap_add, hmap_mul,
    count_edge_pair_allPerms5 0 1 (by decide), count_edge_pair_allPerms5 0 2 (by decide),
    count_edge_pair_allPerms5 0 3 (by decide), count_edge_pair_allPerms5 0 4 (by decide),
    count_edge_pair_allPerms5 1 2 (by decide), count_edge_pair_allPerms5 1 3 (by decide),
    count_edge_pair_allPerms5 1 4 (by decide), count_edge_pair_allPerms5 2 3 (by decide),
    count_edge_pair_allPerms5 2 4 (by decide), count_edge_pair_allPerms5 3 4 (by decide)]
  dsimp only [eCount]; ring
lemma symEval720_t_e_ge (num den : ℤ) (g : CG5) :
    symEval720 (t_e_ge num den) g = 72 * eCount g * den - 1440 * num := by
  have hsplit : ∀ x : CG5, t_e_ge num den x = den * (if x.ab then 1 else 0) + (-2 * num) := by
    intro x; dsimp only [t_e_ge]; cases x.ab <;> simp; ring
  rw [symEval720_congr hsplit g, symEval720_add, symEval720_const_mul]
  have hc : symEval720 (fun _ => -2 * num) g = -1440 * num := by
    rw [symEval720_eq_sum_equiv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num; ring
  have he : symEval720 (fun x => if x.ab then (1 : ℤ) else 0) g = 72 * eCount g := by
    rw [symEval720_eq_vp_outer]
    have h6 : ∀ vp : Perm5, (allColPerms3.map (fun cp => if (permCG5 cp vp g).ab then (1 : ℤ) else 0)).sum =
        6 * (if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) := by
      intro vp
      change (if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) +
        ((if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) +
        ((if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) +
        ((if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) +
        ((if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) +
        ((if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) + 0))))) =
        6 * (if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0)
      ring
    rw [List.map_congr_left (fun vp _ => h6 vp)]
    have hmul : ∀ (l : List Perm5) (f : Perm5 → ℤ), (l.map (fun x => 6 * f x)).sum = 6 * (l.map f).sum := by
      intro l f; induction l with | nil => simp | cons a t ih => simp [ih]; ring
    rw [hmul, sum_allPerms5_edge01]; ring
  rw [hc, he]; ring
private def forceF3 (x : Fin 3) (k : Fin 3 → ℤ) : ℤ :=
  match x.val with | 0 => k 0 | 1 => k 1 | _ => k 2
private def forceB (b : Bool) (k : Bool → ℤ) : ℤ := if b then k true else k false
lemma forceF3_eq (x : Fin 3) (k : Fin 3 → ℤ) : forceF3 x k = k x := by
  fin_cases x <;> rfl
lemma forceB_eq (b : Bool) (k : Bool → ℤ) : forceB b k = k b := by
  cases b <;> rfl
private def cpOf0 (u0 : Fin 3) (flip : Bool) : ColPerm3 :=
  match u0.val with
  | 0 => if flip then ⟨0, 2, 1⟩ else ⟨0, 1, 2⟩
  | 1 => if flip then ⟨2, 0, 1⟩ else ⟨1, 0, 2⟩
  | _ => if flip then ⟨2, 1, 0⟩ else ⟨1, 2, 0⟩
private def cpOf01 (u0 u1 : Fin 3) : ColPerm3 :=
  match u0.val with
  | 0 => match u1.val with | 1 => ⟨0, 1, 2⟩ | _ => ⟨0, 2, 1⟩
  | 1 => match u1.val with | 0 => ⟨1, 0, 2⟩ | _ => ⟨2, 0, 1⟩
  | _ => match u1.val with | 0 => ⟨1, 2, 0⟩ | _ => ⟨2, 1, 0⟩
private def withCP (cp : ColPerm3) (u0 u1 u2 u3 u4 : Fin 3)
    (ab ac ad ae bc bd be cd ce de : Bool) (F : CG5 → ℤ) : ℤ :=
  forceF3 (cp.apply u0) fun c0 => forceF3 (cp.apply u1) fun c1 =>
  forceF3 (cp.apply u2) fun c2 => forceF3 (cp.apply u3) fun c3 =>
  forceF3 (cp.apply u4) fun c4 =>
  F ⟨c0, c1, c2, c3, c4, ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩
lemma withCP_eq (cp : ColPerm3) (vp : Perm5) (g : CG5) (F : CG5 → ℤ) :
    withCP cp (colCG5 g vp.p0) (colCG5 g vp.p1) (colCG5 g vp.p2) (colCG5 g vp.p3) (colCG5 g vp.p4)
      (edgeCG5 g vp.p0 vp.p1) (edgeCG5 g vp.p0 vp.p2) (edgeCG5 g vp.p0 vp.p3) (edgeCG5 g vp.p0 vp.p4)
      (edgeCG5 g vp.p1 vp.p2) (edgeCG5 g vp.p1 vp.p3) (edgeCG5 g vp.p1 vp.p4)
      (edgeCG5 g vp.p2 vp.p3) (edgeCG5 g vp.p2 vp.p4) (edgeCG5 g vp.p3 vp.p4) F =
    F (permCG5 cp vp g) := by
  simp only [withCP, forceF3_eq, permCG5]
lemma int_add_eq (a b : ℤ) : Int.add a b = a + b := rfl
lemma int_mul_eq (a b : ℤ) : Int.mul a b = a * b := rfl
lemma int_neg_eq (a : ℤ) : Int.neg a = -a := rfl
private def cpOf1 (u : Fin 3) (flip : Bool) : ColPerm3 :=
  match u.val with
  | 0 => if flip then ⟨1, 2, 0⟩ else ⟨1, 0, 2⟩
  | 1 => if flip then ⟨2, 1, 0⟩ else ⟨0, 1, 2⟩
  | _ => if flip then ⟨2, 0, 1⟩ else ⟨0, 2, 1⟩
lemma sum_colPerms_c0 (F : CG5 → ℤ) (h0 : ∀ x : CG5, x.c0 ≠ 0 → F x = 0)
    (vp : Perm5) (g : CG5) :
    (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
      F (permCG5 (cpOf0 (colCG5 g vp.p0) false) vp g) +
      F (permCG5 (cpOf0 (colCG5 g vp.p0) true) vp g) := by
  have hstep : ∀ (u0 : Fin 3), colCG5 g vp.p0 = u0 →
      (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
        F (permCG5 (cpOf0 u0 false) vp g) + F (permCG5 (cpOf0 u0 true) vp g) := by
    intro u0 hu0
    have hzero : ∀ cp : ColPerm3, cp.apply u0 ≠ 0 → F (permCG5 cp vp g) = 0 := fun cp hne =>
      h0 _ (by simp only [permCG5, hu0]; exact hne)
    fin_cases u0 <;>
      simp only [allColPerms3, cpOf0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Bool.false_eq_true, ↓reduceIte, add_zero]
    · rw [hzero ⟨1,0,2⟩ (by decide), hzero ⟨1,2,0⟩ (by decide), hzero ⟨2,0,1⟩ (by decide), hzero ⟨2,1,0⟩ (by decide)]; ring
    · rw [hzero ⟨0,1,2⟩ (by decide), hzero ⟨0,2,1⟩ (by decide), hzero ⟨1,2,0⟩ (by decide), hzero ⟨2,1,0⟩ (by decide)]; ring
    · rw [hzero ⟨0,1,2⟩ (by decide), hzero ⟨0,2,1⟩ (by decide), hzero ⟨1,0,2⟩ (by decide), hzero ⟨2,0,1⟩ (by decide)]; ring
  exact hstep (colCG5 g vp.p0) rfl
lemma sum_colPerms_c00 (F : CG5 → ℤ) (h00 : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) → F x = 0)
    (vp : Perm5) (g : CG5) :
    (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
      if Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val then
        F (permCG5 (cpOf0 (colCG5 g vp.p0) false) vp g) +
        F (permCG5 (cpOf0 (colCG5 g vp.p0) true) vp g)
      else 0 := by
  have hstep : ∀ (u0 u1 : Fin 3), colCG5 g vp.p0 = u0 → colCG5 g vp.p1 = u1 →
      (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
        if Nat.beq u0.val u1.val then
          F (permCG5 (cpOf0 u0 false) vp g) + F (permCG5 (cpOf0 u0 true) vp g)
        else 0 := by
    intro u0 u1 hu0 hu1
    have hz : ∀ cp : ColPerm3, (cp.apply u0 ≠ 0 ∨ cp.apply u1 ≠ 0) → F (permCG5 cp vp g) = 0 :=
      fun cp h => h00 _ (by simp only [permCG5, hu0, hu1]; exact h)
    fin_cases u0 <;> fin_cases u1 <;>
      simp only [allColPerms3, cpOf0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Bool.false_eq_true, ↓reduceIte, add_zero]
    all_goals first
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨2,0,1⟩ (by decide)]; simp)
  exact hstep (colCG5 g vp.p0) (colCG5 g vp.p1) rfl rfl
lemma sum_colPerms_c01 (F : CG5 → ℤ) (h01 : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) → F x = 0)
    (vp : Perm5) (g : CG5) :
    (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
      if Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val then 0
      else F (permCG5 (cpOf01 (colCG5 g vp.p0) (colCG5 g vp.p1)) vp g) := by
  have hstep : ∀ (u0 u1 : Fin 3), colCG5 g vp.p0 = u0 → colCG5 g vp.p1 = u1 →
      (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
        if Nat.beq u0.val u1.val then 0 else F (permCG5 (cpOf01 u0 u1) vp g) := by
    intro u0 u1 hu0 hu1
    have hz : ∀ cp : ColPerm3, (cp.apply u0 ≠ 0 ∨ cp.apply u1 ≠ 1) → F (permCG5 cp vp g) = 0 :=
      fun cp h => h01 _ (by simp only [permCG5, hu0, hu1]; exact h)
    fin_cases u0 <;> fin_cases u1 <;>
      simp only [allColPerms3, cpOf01, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    all_goals first
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide)]; simp)
  exact hstep (colCG5 g vp.p0) (colCG5 g vp.p1) rfl rfl
lemma idx_r1_0_lt : ∀ cb cc : Fin 3, ∀ eab eac ebc : Bool, idx_r1_0 cb cc eab eac ebc < 22 := by decide +kernel
lemma idx_r1_0_comm : ∀ cb cc : Fin 3, ∀ eab eac ebc : Bool, idx_r1_0 cc cb eac eab ebc = idx_r1_0 cb cc eab eac ebc := by decide +kernel
lemma idx_u2_one_lt : ∀ ca cb : Fin 3, ∀ eab : Bool, idx_u2_one ca cb eab < 9 := by decide +kernel
lemma idx_u2_one_comm : ∀ ca cb : Fin 3, ∀ eab : Bool, idx_u2_one cb ca eab = idx_u2_one ca cb eab := by decide +kernel
lemma idx_cb_r2_00_lt : ∀ rc : Fin 3, ∀ rac rbc : Bool, idx_cb_r2_00 rc rac rbc < 9 := by decide +kernel
lemma idx_cb_r2_01_lt : ∀ rc : Fin 3, ∀ rac rbc : Bool, idx_cb_r2_01 rc rac rbc < 8 := by decide +kernel
lemma idx_deg_r2_00_0_lt : ∀ rc : Fin 3, ∀ rac rbc : Bool, idx_deg_r2_00_0 rc rac rbc < 9 := by decide +kernel
lemma idx_deg_r2_01_0_lt : ∀ rc : Fin 3, ∀ rac rbc : Bool, idx_deg_r2_01_0 rc rac rbc < 8 := by decide +kernel
lemma idx_deg_r2_01_1_lt : ∀ rc : Fin 3, ∀ rac rbc : Bool, idx_deg_r2_01_1 rc rac rbc < 7 := by decide +kernel
lemma idx_r3_000_000_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_000_000 rc rad rbd rcd < 17 := by decide +kernel
lemma idx_r3_001_000_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_001_000 rc rad rbd rcd < 14 := by decide +kernel
lemma idx_r3_001_001_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_001_001 rc rad rbd rcd < 12 := by decide +kernel
lemma idx_r3_001_011_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_001_011 rc rad rbd rcd < 11 := by decide +kernel
lemma idx_r3_012_000_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_012_000 rc rad rbd rcd < 12 := by decide +kernel
lemma idx_r3_012_001_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_012_001 rc rad rbd rcd < 11 := by decide +kernel
lemma idx_r3_012_011_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_012_011 rc rad rbd rcd < 10 := by decide +kernel
private def t_sos_u2_one_mat (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  Q (idx_u2_one g.c0 g.c1 g.ab) (idx_u2_one g.c2 g.c3 g.cd)
private def t_sos_r1_0_mat (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val 0 then
    Q (idx_r1_0 g.c1 g.c2 g.ab g.ac g.bc) (idx_r1_0 g.c3 g.c4 g.ad g.ae g.de)
  else 0
private def t_sos_r3_mat (r0 r1 r2 : Fin 3) (rab rac rbc : Bool)
    (idx : Fin 3 → Bool → Bool → Bool → Nat) (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && Nat.beq g.c2.val r2.val &&
     g.ab == rab && g.ac == rac && g.bc == rbc then
    Q (idx g.c3 g.ad g.bd g.cd) (idx g.c4 g.ae g.be g.ce)
  else 0
private def t_sos_cb_r2_mat (r0 r1 : Fin 3)
    (idx : Fin 3 → Bool → Bool → Nat) (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && !g.ab then
    (if g.ae || g.be then -1 else 1) * Q (idx g.c2 g.ac g.bc) (idx g.c3 g.ad g.bd)
  else 0
private def t_sos_deg_r2_mat (r0 r1 : Fin 3) (rab : Bool)
    (idx : Fin 3 → Bool → Bool → Nat) (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && g.ab == rab then
    (if g.ae then -3 else 2) * Q (idx g.c2 g.ac g.bc) (idx g.c3 g.ad g.bd)
  else 0
lemma fin3_beq_eq_nat_beq (a b : Fin 3) : (a == b) = Nat.beq a.val b.val := by
  fin_cases a <;> fin_cases b <;> rfl
lemma fin3_beq_zero (a : Fin 3) : (a == (0 : Fin 3)) = Nat.beq a.val 0 := by
  fin_cases a <;> rfl
lemma fin3_beq_one (a : Fin 3) : (a == (1 : Fin 3)) = Nat.beq a.val 1 := by
  fin_cases a <;> rfl
lemma t_sos_u2_one_mat_eq (ws : List (ℤ × (Nat → ℤ))) (Q : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin 9, evalPairs ws i.val j.val = Q i.val j.val) (g : CG5) :
    t_sos_u2_one_list ws g = t_sos_u2_one_mat Q g :=
  hQ ⟨_, idx_u2_one_lt g.c0 g.c1 g.ab⟩ ⟨_, idx_u2_one_lt g.c2 g.c3 g.cd⟩
lemma t_sos_r1_0_mat_eq (ws : List (ℤ × (Nat → ℤ))) (Q : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin 22, evalPairs ws i.val j.val = Q i.val j.val) (g : CG5) :
    t_sos_r1_0_list ws g = t_sos_r1_0_mat Q g := by
  dsimp only [t_sos_r1_0_list, t_sos_r1_0_mat]
  rw [fin3_beq_zero g.c0]
  split_ifs
  · exact hQ ⟨_, idx_r1_0_lt g.c1 g.c2 g.ab g.ac g.bc⟩ ⟨_, idx_r1_0_lt g.c3 g.c4 g.ad g.ae g.de⟩
  · rfl
lemma t_sos_r3_mat_eq (r0 r1 r2 : Fin 3) (rab rac rbc : Bool) (m : Nat)
    (idx : Fin 3 → Bool → Bool → Bool → Nat) (hidx : ∀ rc rad rbd rcd, idx rc rad rbd rcd < m)
    (ws : List (ℤ × (Nat → ℤ))) (Q : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin m, evalPairs ws i.val j.val = Q i.val j.val) (g : CG5) :
    t_sos_r3_list r0 r1 r2 rab rac rbc idx ws g = t_sos_r3_mat r0 r1 r2 rab rac rbc idx Q g := by
  dsimp only [t_sos_r3_list, t_sos_r3_mat]
  rw [fin3_beq_eq_nat_beq g.c0 r0, fin3_beq_eq_nat_beq g.c1 r1, fin3_beq_eq_nat_beq g.c2 r2]
  split_ifs
  · exact hQ ⟨_, hidx g.c3 g.ad g.bd g.cd⟩ ⟨_, hidx g.c4 g.ae g.be g.ce⟩
  · rfl
lemma t_sos_cb_r2_mat_eq (r0 r1 : Fin 3) (m : Nat)
    (idx : Fin 3 → Bool → Bool → Nat) (hidx : ∀ rc rac rbc, idx rc rac rbc < m)
    (ws : List (ℤ × (Nat → ℤ))) (Q : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin m, evalPairs ws i.val j.val = Q i.val j.val) (g : CG5) :
    t_sos_cb_r2_list r0 r1 idx ws g = t_sos_cb_r2_mat r0 r1 idx Q g := by
  dsimp only [t_sos_cb_r2_list, t_sos_cb_r2_mat]
  rw [fin3_beq_eq_nat_beq g.c0 r0, fin3_beq_eq_nat_beq g.c1 r1]
  by_cases hcond : (Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && !g.ab) = true
  · simp only [hcond, ↓reduceIte]
    have hw : (1 - 2 * (if (g.ae || g.be) = true then (1 : ℤ) else 0)) =
        (if (g.ae || g.be) = true then -1 else 1) := by cases g.ae <;> cases g.be <;> decide
    rw [hw, hQ ⟨_, hidx g.c2 g.ac g.bc⟩ ⟨_, hidx g.c3 g.ad g.bd⟩]
  · have hf : (Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && !g.ab) = false := Bool.eq_false_iff.mpr hcond
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
lemma t_sos_deg_r2_mat_eq (r0 r1 : Fin 3) (rab : Bool) (m : Nat)
    (idx : Fin 3 → Bool → Bool → Nat) (hidx : ∀ rc rac rbc, idx rc rac rbc < m)
    (ws : List (ℤ × (Nat → ℤ))) (Q : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin m, evalPairs ws i.val j.val = Q i.val j.val) (g : CG5) :
    t_sos_deg_r2_list r0 r1 rab idx ws g = t_sos_deg_r2_mat r0 r1 rab idx Q g := by
  dsimp only [t_sos_deg_r2_list, t_sos_deg_r2_mat]
  rw [fin3_beq_eq_nat_beq g.c0 r0, fin3_beq_eq_nat_beq g.c1 r1]
  by_cases hcond : (Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && g.ab == rab) = true
  · simp only [hcond, ↓reduceIte]
    have hw : (2 - 5 * (if g.ae = true then (1 : ℤ) else 0)) =
        (if g.ae = true then -3 else 2) := by cases g.ae <;> decide
    rw [hw, hQ ⟨_, hidx g.c2 g.ac g.bc⟩ ⟨_, hidx g.c3 g.ad g.bd⟩]
  · have hf : (Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && g.ab == rab) = false := Bool.eq_false_iff.mpr hcond
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
private def sum_u2_fast (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  8 * reps15_u2.foldr (fun vp acc =>
    Int.add (
      forceF3 (colCG5 g vp.p0) fun u0 => forceF3 (colCG5 g vp.p1) fun u1 =>
      forceF3 (colCG5 g vp.p2) fun u2 => forceF3 (colCG5 g vp.p3) fun u3 =>
      forceB (edgeCG5 g vp.p0 vp.p1) fun ab => forceB (edgeCG5 g vp.p2 vp.p3) fun cd =>
      allColPerms3.foldr (fun cp acc2 =>
        Int.add (
          forceF3 (cp.apply u0) fun c0 => forceF3 (cp.apply u1) fun c1 =>
          forceF3 (cp.apply u2) fun c2 => forceF3 (cp.apply u3) fun c3 =>
          Q (idx_u2_one c0 c1 ab) (idx_u2_one c2 c3 cd)) acc2) 0) acc) 0
lemma symEval720_u2_mat (Q : Nat → Nat → ℤ)
    (hQsym : ∀ i j : Fin 9, Q i.val j.val = Q j.val i.val) (g : CG5) :
    symEval720 (t_sos_u2_one_mat Q) g = sum_u2_fast Q g := by
  rw [symEval720_eq_vp_outer, sum_allPerms5_coset reps15_u2 stab8_u2 _ coset_u2_ok]
  have hinv : ∀ (p : Perm5) (q : Perm5), q ∈ stab8_u2 → ∀ cp : ColPerm3,
      t_sos_u2_one_mat Q (permCG5 cp (p.comp q) g) = t_sos_u2_one_mat Q (permCG5 cp p g) := by
    intro p q hq cp
    have hqsym : ∀ i j : Nat, i < 9 → j < 9 → Q i j = Q j i := fun i j hi hj => hQsym ⟨i, hi⟩ ⟨j, hj⟩
    simp only [stab8_u2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [t_sos_u2_one_mat, permCG5, Perm5.comp, Perm5.apply_0, Perm5.apply_1, Perm5.apply_2, Perm5.apply_3, Perm5.apply_4]
    · rw [edgeCG5_symm g p.p1 p.p0, idx_u2_one_comm]
    · rw [edgeCG5_symm g p.p3 p.p2, idx_u2_one_comm (cp.apply (colCG5 g p.p2))]
    · rw [edgeCG5_symm g p.p1 p.p0, edgeCG5_symm g p.p3 p.p2, idx_u2_one_comm, idx_u2_one_comm (cp.apply (colCG5 g p.p2))]
    · exact hqsym _ _ (idx_u2_one_lt _ _ _) (idx_u2_one_lt _ _ _)
    · rw [edgeCG5_symm g p.p3 p.p2, idx_u2_one_comm (cp.apply (colCG5 g p.p2))]
      exact hqsym _ _ (idx_u2_one_lt _ _ _) (idx_u2_one_lt _ _ _)
    · rw [edgeCG5_symm g p.p1 p.p0, idx_u2_one_comm (cp.apply (colCG5 g p.p0))]
      exact hqsym _ _ (idx_u2_one_lt _ _ _) (idx_u2_one_lt _ _ _)
    · rw [edgeCG5_symm g p.p1 p.p0, edgeCG5_symm g p.p3 p.p2, idx_u2_one_comm (cp.apply (colCG5 g p.p0)), idx_u2_one_comm (cp.apply (colCG5 g p.p2))]
      exact hqsym _ _ (idx_u2_one_lt _ _ _) (idx_u2_one_lt _ _ _)
  have h8 : ∀ p : Perm5,
      (stab8_u2.map (fun q => (allColPerms3.map (fun cp => t_sos_u2_one_mat Q (permCG5 cp (p.comp q) g))).sum)).sum =
      8 * (allColPerms3.map (fun cp => t_sos_u2_one_mat Q (permCG5 cp p g))).sum := by
    intro p
    have hcongr : ∀ q ∈ stab8_u2,
        (allColPerms3.map (fun cp => t_sos_u2_one_mat Q (permCG5 cp (p.comp q) g))).sum =
        (allColPerms3.map (fun cp => t_sos_u2_one_mat Q (permCG5 cp p g))).sum := fun q hq => by
      congr 1; exact List.map_congr_left (fun cp _ => hinv p q hq cp)
    rw [List.map_congr_left hcongr]
    simp only [stab8_u2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [List.map_congr_left (fun p _ => h8 p)]
  have hmul : ∀ (l : List Perm5) (f : Perm5 → ℤ), (l.map (fun x => 8 * f x)).sum = 8 * (l.map f).sum := by
    intro l f; induction l with | nil => simp | cons a t ih => simp [ih]; ring
  rw [hmul]
  dsimp only [sum_u2_fast]
  rw [foldr_add_eq_sum]
  congr 1; congr 1
  refine List.map_congr_left (fun vp _ => ?_)
  simp only [forceF3_eq, forceB_eq, foldr_add_eq_sum, t_sos_u2_one_mat, permCG5]
private def sum_r1_fast (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  8 * reps15_r1.foldr (fun vp acc =>
    Int.add (
      forceF3 (colCG5 g vp.p0) fun u0 => forceF3 (colCG5 g vp.p1) fun u1 =>
      forceF3 (colCG5 g vp.p2) fun u2 => forceF3 (colCG5 g vp.p3) fun u3 => forceF3 (colCG5 g vp.p4) fun u4 =>
      forceB (edgeCG5 g vp.p0 vp.p1) fun ab => forceB (edgeCG5 g vp.p0 vp.p2) fun ac =>
      forceB (edgeCG5 g vp.p0 vp.p3) fun ad => forceB (edgeCG5 g vp.p0 vp.p4) fun ae =>
      forceB (edgeCG5 g vp.p1 vp.p2) fun bc => forceB (edgeCG5 g vp.p3 vp.p4) fun de =>
      let cpA := cpOf0 u0 false
      let cpB := cpOf0 u0 true
      Int.add
        (forceF3 (cpA.apply u1) fun a1 => forceF3 (cpA.apply u2) fun a2 =>
         forceF3 (cpA.apply u3) fun a3 => forceF3 (cpA.apply u4) fun a4 =>
         Q (idx_r1_0 a1 a2 ab ac bc) (idx_r1_0 a3 a4 ad ae de))
        (forceF3 (cpB.apply u1) fun b1 => forceF3 (cpB.apply u2) fun b2 =>
         forceF3 (cpB.apply u3) fun b3 => forceF3 (cpB.apply u4) fun b4 =>
         Q (idx_r1_0 b1 b2 ab ac bc) (idx_r1_0 b3 b4 ad ae de))) acc) 0
lemma symEval720_r1_mat (Q : Nat → Nat → ℤ)
    (hQsym : ∀ i j : Fin 22, Q i.val j.val = Q j.val i.val) (g : CG5) :
    symEval720 (t_sos_r1_0_mat Q) g = sum_r1_fast Q g := by
  rw [symEval720_eq_vp_outer, sum_allPerms5_coset reps15_r1 stab8_r1 _ coset_r1_ok]
  have hinv : ∀ (p : Perm5) (q : Perm5), q ∈ stab8_r1 → ∀ cp : ColPerm3,
      t_sos_r1_0_mat Q (permCG5 cp (p.comp q) g) = t_sos_r1_0_mat Q (permCG5 cp p g) := by
    intro p q hq cp
    have hqsym : ∀ i j : Nat, i < 22 → j < 22 → Q i j = Q j i := fun i j hi hj => hQsym ⟨i, hi⟩ ⟨j, hj⟩
    simp only [stab8_r1, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t_sos_r1_0_mat, permCG5, Perm5.comp]; refine if_congr Iff.rfl ?_ rfl;
       simp only [Perm5.apply_0, Perm5.apply_1, Perm5.apply_2, Perm5.apply_3, Perm5.apply_4])
    · rw [edgeCG5_symm g p.p2 p.p1, idx_r1_0_comm]
    · rw [edgeCG5_symm g p.p4 p.p3, idx_r1_0_comm (cp.apply (colCG5 g p.p3))]
    · rw [edgeCG5_symm g p.p2 p.p1, edgeCG5_symm g p.p4 p.p3, idx_r1_0_comm, idx_r1_0_comm (cp.apply (colCG5 g p.p3))]
    · exact hqsym _ _ (idx_r1_0_lt _ _ _ _ _) (idx_r1_0_lt _ _ _ _ _)
    · rw [edgeCG5_symm g p.p4 p.p3, idx_r1_0_comm (cp.apply (colCG5 g p.p3))]
      exact hqsym _ _ (idx_r1_0_lt _ _ _ _ _) (idx_r1_0_lt _ _ _ _ _)
    · rw [edgeCG5_symm g p.p2 p.p1, idx_r1_0_comm (cp.apply (colCG5 g p.p1))]
      exact hqsym _ _ (idx_r1_0_lt _ _ _ _ _) (idx_r1_0_lt _ _ _ _ _)
    · rw [edgeCG5_symm g p.p2 p.p1, edgeCG5_symm g p.p4 p.p3, idx_r1_0_comm (cp.apply (colCG5 g p.p1)), idx_r1_0_comm (cp.apply (colCG5 g p.p3))]
      exact hqsym _ _ (idx_r1_0_lt _ _ _ _ _) (idx_r1_0_lt _ _ _ _ _)
  have h8 : ∀ p : Perm5,
      (stab8_r1.map (fun q => (allColPerms3.map (fun cp => t_sos_r1_0_mat Q (permCG5 cp (p.comp q) g))).sum)).sum =
      8 * (allColPerms3.map (fun cp => t_sos_r1_0_mat Q (permCG5 cp p g))).sum := by
    intro p
    have hcongr : ∀ q ∈ stab8_r1,
        (allColPerms3.map (fun cp => t_sos_r1_0_mat Q (permCG5 cp (p.comp q) g))).sum =
        (allColPerms3.map (fun cp => t_sos_r1_0_mat Q (permCG5 cp p g))).sum := fun q hq => by
      congr 1; exact List.map_congr_left (fun cp _ => hinv p q hq cp)
    rw [List.map_congr_left hcongr]
    simp only [stab8_r1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [List.map_congr_left (fun p _ => h8 p)]
  have hmul : ∀ (l : List Perm5) (f : Perm5 → ℤ), (l.map (fun x => 8 * f x)).sum = 8 * (l.map f).sum := by
    intro l f; induction l with | nil => simp | cons a t ih => simp [ih]; ring
  rw [hmul]
  have h0 : ∀ x : CG5, x.c0 ≠ 0 → t_sos_r1_0_mat Q x = 0 := by
    intro x hx; dsimp only [t_sos_r1_0_mat]
    have : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact beq_false_of_ne hx
    simp [this]
  have hcp0_ok : ∀ (u0 : Fin 3) (fl : Bool), ((cpOf0 u0 fl).apply u0).val = 0 := by
    intro u0 fl; fin_cases u0 <;> cases fl <;> rfl
  dsimp only [sum_r1_fast]
  rw [foldr_add_eq_sum]
  congr 1; congr 1
  refine List.map_congr_left (fun vp _ => ?_)
  rw [sum_colPerms_c0 _ h0 vp g]
  simp only [forceF3_eq, forceB_eq, t_sos_r1_0_mat, permCG5, hcp0_ok]
  rfl
private def sum_de_fast (F_c00_sym F_c00_asym F_c01_sym F_c01_asym : CG5 → ℤ) (g : CG5) : ℤ :=
  reps60_de.foldr (fun vp acc =>
    Int.add (
      forceF3 (colCG5 g vp.p0) fun u0 => forceF3 (colCG5 g vp.p1) fun u1 =>
      forceF3 (colCG5 g vp.p2) fun u2 => forceF3 (colCG5 g vp.p3) fun u3 => forceF3 (colCG5 g vp.p4) fun u4 =>
      forceB (edgeCG5 g vp.p0 vp.p1) fun ab => forceB (edgeCG5 g vp.p0 vp.p2) fun ac =>
      forceB (edgeCG5 g vp.p0 vp.p3) fun ad => forceB (edgeCG5 g vp.p0 vp.p4) fun ae =>
      forceB (edgeCG5 g vp.p1 vp.p2) fun bc => forceB (edgeCG5 g vp.p1 vp.p3) fun bd => forceB (edgeCG5 g vp.p1 vp.p4) fun be =>
      forceB (edgeCG5 g vp.p2 vp.p3) fun cd => forceB (edgeCG5 g vp.p2 vp.p4) fun ce => forceB (edgeCG5 g vp.p3 vp.p4) fun de =>
      if Nat.beq u0.val u1.val then
        let f00 (x : CG5) : ℤ := Int.add (Int.mul 2 (F_c00_sym x)) (Int.add (F_c00_asym x) (F_c00_asym (swap34CG5 x)))
        Int.add (withCP (cpOf0 u0 false) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f00)
                (withCP (cpOf0 u0 true) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f00)
      else
        let f01 (x : CG5) : ℤ := Int.add (Int.mul 2 (F_c01_sym x)) (Int.add (F_c01_asym x) (F_c01_asym (swap34CG5 x)))
        withCP (cpOf01 u0 u1) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f01) acc) 0
lemma symEval720_de_fast
    (F_c00_sym F_c00_asym F_c01_sym F_c01_asym : CG5 → ℤ)
    (h00s : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) → F_c00_sym x = 0)
    (h00a : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) → F_c00_asym x = 0)
    (h01s : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) → F_c01_sym x = 0)
    (h01a : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) → F_c01_asym x = 0)
    (hsym00 : ∀ x : CG5, F_c00_sym (swap34CG5 x) = F_c00_sym x)
    (hsym01 : ∀ x : CG5, F_c01_sym (swap34CG5 x) = F_c01_sym x) (g : CG5) :
    symEval720 (fun x => (F_c00_sym x + F_c00_asym x) + (F_c01_sym x + F_c01_asym x)) g =
      sum_de_fast F_c00_sym F_c00_asym F_c01_sym F_c01_asym g := by
  rw [symEval720_eq_vp_outer, sum_allPerms5_coset reps60_de stab2_de _ coset_de_ok]
  dsimp only [sum_de_fast]
  rw [foldr_add_eq_sum]
  refine congrArg List.sum (List.map_congr_left fun vp _ => ?_)
  simp only [forceF3_eq, forceB_eq]
  have hcomp_id : vp.comp ⟨0, 1, 2, 3, 4⟩ = vp := by rcases vp with ⟨_,_,_,_,_⟩; rfl
  simp only [stab2_de, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcomp_id]
  have hswap : ∀ cp : ColPerm3, permCG5 cp (vp.comp ⟨0, 1, 2, 4, 3⟩) g = swap34CG5 (permCG5 cp vp g) :=
    fun cp => permCG5_comp_swap34 cp vp g
  simp_rw [hswap]
  have hcomb : ∀ (l : List ColPerm3) (f1 f2 : ColPerm3 → ℤ),
      (l.map f1).sum + (l.map f2).sum =
      (l.map (fun cp => f1 cp + f2 cp)).sum := by
    intro l f1 f2; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
  rw [hcomb allColPerms3]
  have hsplit : ∀ cp : ColPerm3,
      let x := permCG5 cp vp g
      ((F_c00_sym x + F_c00_asym x) + (F_c01_sym x + F_c01_asym x)) +
      ((F_c00_sym (swap34CG5 x) + F_c00_asym (swap34CG5 x)) +
        (F_c01_sym (swap34CG5 x) + F_c01_asym (swap34CG5 x))) =
      (2 * F_c00_sym x + (F_c00_asym x + F_c00_asym (swap34CG5 x))) +
      (2 * F_c01_sym x + (F_c01_asym x + F_c01_asym (swap34CG5 x))) := by
    intro cp; dsimp only; rw [hsym00, hsym01]; ring
  rw [List.map_congr_left (fun cp _ => hsplit cp), ← hcomb allColPerms3]
  have hf00_zero : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) →
      2 * F_c00_sym x + (F_c00_asym x + F_c00_asym (swap34CG5 x)) = 0 := fun x hx => by
    have hsw : (swap34CG5 x).c0 ≠ 0 ∨ (swap34CG5 x).c1 ≠ 0 := hx
    rw [h00s x hx, h00a x hx, h00a (swap34CG5 x) hsw]; ring
  have hf01_zero : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) →
      2 * F_c01_sym x + (F_c01_asym x + F_c01_asym (swap34CG5 x)) = 0 := fun x hx => by
    have hsw : (swap34CG5 x).c0 ≠ 0 ∨ (swap34CG5 x).c1 ≠ 1 := hx
    rw [h01s x hx, h01a x hx, h01a (swap34CG5 x) hsw]; ring
  rw [sum_colPerms_c00 _ hf00_zero vp g, sum_colPerms_c01 _ hf01_zero vp g]
  simp only [withCP_eq]
  by_cases hbeq : Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val = true
  · simp only [hbeq, ↓reduceIte, int_add_eq, int_mul_eq]; ring
  · have hbf : Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val = false := Bool.eq_false_iff.mpr hbeq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, int_add_eq, int_mul_eq]; ring
private def sum_cd_fast (F_c00_sym F_c00_asym F_c01_sym F_c01_asym : CG5 → ℤ) (g : CG5) : ℤ :=
  reps60_cd.foldr (fun vp acc =>
    Int.add (
      forceF3 (colCG5 g vp.p0) fun u0 => forceF3 (colCG5 g vp.p1) fun u1 =>
      forceF3 (colCG5 g vp.p2) fun u2 => forceF3 (colCG5 g vp.p3) fun u3 => forceF3 (colCG5 g vp.p4) fun u4 =>
      forceB (edgeCG5 g vp.p0 vp.p1) fun ab => forceB (edgeCG5 g vp.p0 vp.p2) fun ac =>
      forceB (edgeCG5 g vp.p0 vp.p3) fun ad => forceB (edgeCG5 g vp.p0 vp.p4) fun ae =>
      forceB (edgeCG5 g vp.p1 vp.p2) fun bc => forceB (edgeCG5 g vp.p1 vp.p3) fun bd => forceB (edgeCG5 g vp.p1 vp.p4) fun be =>
      forceB (edgeCG5 g vp.p2 vp.p3) fun cd => forceB (edgeCG5 g vp.p2 vp.p4) fun ce => forceB (edgeCG5 g vp.p3 vp.p4) fun de =>
      if Nat.beq u0.val u1.val then
        let f00 (x : CG5) : ℤ := Int.add (Int.mul 2 (F_c00_sym x)) (Int.add (F_c00_asym x) (F_c00_asym (swap23CG5 x)))
        Int.add (withCP (cpOf0 u0 false) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f00)
                (withCP (cpOf0 u0 true) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f00)
      else
        let f01 (x : CG5) : ℤ := Int.add (Int.mul 2 (F_c01_sym x)) (Int.add (F_c01_asym x) (F_c01_asym (swap23CG5 x)))
        withCP (cpOf01 u0 u1) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f01) acc) 0
lemma symEval720_cd_fast
    (F_c00_sym F_c00_asym F_c01_sym F_c01_asym : CG5 → ℤ)
    (h00s : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) → F_c00_sym x = 0)
    (h00a : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) → F_c00_asym x = 0)
    (h01s : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) → F_c01_sym x = 0)
    (h01a : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) → F_c01_asym x = 0)
    (hsym00 : ∀ x : CG5, F_c00_sym (swap23CG5 x) = F_c00_sym x)
    (hsym01 : ∀ x : CG5, F_c01_sym (swap23CG5 x) = F_c01_sym x) (g : CG5) :
    symEval720 (fun x => (F_c00_sym x + F_c00_asym x) + (F_c01_sym x + F_c01_asym x)) g =
      sum_cd_fast F_c00_sym F_c00_asym F_c01_sym F_c01_asym g := by
  rw [symEval720_eq_vp_outer, sum_allPerms5_coset reps60_cd stab2_cd _ coset_cd_ok]
  dsimp only [sum_cd_fast]
  rw [foldr_add_eq_sum]
  refine congrArg List.sum (List.map_congr_left fun vp _ => ?_)
  simp only [forceF3_eq, forceB_eq]
  have hcomp_id : vp.comp ⟨0, 1, 2, 3, 4⟩ = vp := by rcases vp with ⟨_,_,_,_,_⟩; rfl
  simp only [stab2_cd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcomp_id]
  have hswap : ∀ cp : ColPerm3, permCG5 cp (vp.comp ⟨0, 1, 3, 2, 4⟩) g = swap23CG5 (permCG5 cp vp g) :=
    fun cp => permCG5_comp_swap23 cp vp g
  simp_rw [hswap]
  have hcomb : ∀ (l : List ColPerm3) (f1 f2 : ColPerm3 → ℤ),
      (l.map f1).sum + (l.map f2).sum =
      (l.map (fun cp => f1 cp + f2 cp)).sum := by
    intro l f1 f2; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
  rw [hcomb allColPerms3]
  have hsplit : ∀ cp : ColPerm3,
      let x := permCG5 cp vp g
      ((F_c00_sym x + F_c00_asym x) + (F_c01_sym x + F_c01_asym x)) +
      ((F_c00_sym (swap23CG5 x) + F_c00_asym (swap23CG5 x)) +
        (F_c01_sym (swap23CG5 x) + F_c01_asym (swap23CG5 x))) =
      (2 * F_c00_sym x + (F_c00_asym x + F_c00_asym (swap23CG5 x))) +
      (2 * F_c01_sym x + (F_c01_asym x + F_c01_asym (swap23CG5 x))) := by
    intro cp; dsimp only; rw [hsym00, hsym01]; ring
  rw [List.map_congr_left (fun cp _ => hsplit cp), ← hcomb allColPerms3]
  have hf00_zero : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) →
      2 * F_c00_sym x + (F_c00_asym x + F_c00_asym (swap23CG5 x)) = 0 := fun x hx => by
    have hsw : (swap23CG5 x).c0 ≠ 0 ∨ (swap23CG5 x).c1 ≠ 0 := hx
    rw [h00s x hx, h00a x hx, h00a (swap23CG5 x) hsw]; ring
  have hf01_zero : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) →
      2 * F_c01_sym x + (F_c01_asym x + F_c01_asym (swap23CG5 x)) = 0 := fun x hx => by
    have hsw : (swap23CG5 x).c0 ≠ 0 ∨ (swap23CG5 x).c1 ≠ 1 := hx
    rw [h01s x hx, h01a x hx, h01a (swap23CG5 x) hsw]; ring
  rw [sum_colPerms_c00 _ hf00_zero vp g, sum_colPerms_c01 _ hf01_zero vp g]
  simp only [withCP_eq]
  by_cases hbeq : Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val = true
  · simp only [hbeq, ↓reduceIte, int_add_eq, int_mul_eq]; ring
  · have hbf : Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val = false := Bool.eq_false_iff.mpr hbeq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, int_add_eq, int_mul_eq]; ring
private def t_cb_tree (r1 : Fin 3) (coeff : Fin 3 → Fin 3 → Bool → Bool → Bool → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if !g.ab && Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    (if g.ae || g.be then -1 else 1) * coeff g.c2 g.c3 g.ac g.ad g.bc g.bd g.cd
  else 0
lemma sum_t_cb_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, col u ≠ col w → ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (r1 : Fin 3) (h01 : (0 : Fin 3) ≠ r1) (coeff : Fin 3 → Fin 3 → Bool → Bool → Bool → Bool → Bool → ℤ)
    (hnn : ∀ c2 c3 ac ad bc bd cd, 0 ≤ coeff c2 c3 ac ad bc bd cd) :
    0 ≤ ∑ v : Fin 5 → V, t_cb_tree r1 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => ?_
  simp only [t_cb_tree]
  by_cases hcond : (!decide (H.Adj a b) && Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.sum_mul]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1
    have hsum_e : (∑ e : V, if (decide (H.Adj a e) || decide (H.Adj b e)) = true then (-1 : ℤ) else 1) =
        (Fintype.card V : ℤ) - 2 * ((H.neighborSet a ∪ H.neighborSet b).ncard : ℤ) := by
      rw [← sum_sub_union2 H a b]
      refine Finset.sum_congr rfl fun e _ => ?_
      cases decide (H.Adj a e) <;> cases decide (H.Adj b e) <;> decide
    rw [hsum_e]
    have hcab : col a ≠ col b := by
      simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
      intro heq; apply h01
      exact Fin.ext (hcond.1.2.symm.trans ((congrArg Fin.val heq).trans hcond.2))
    have := hCaseB a b hcab hna
    exact mul_nonneg (by omega) (hnn _ _ _ _ _ _ _)
  · simp [hcond]
private def t_mindeg_tree (r1 : Fin 3) (num den : ℤ) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    (if g.ae then den - num else -num) * coeff g.c2 g.ab g.ac g.bc
  else 0
lemma sum_t_mindeg_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r1 : Fin 3) (num den : ℤ)
    (hmd : ∀ a : V, num * (Fintype.card V : ℤ) ≤ den * ((H.neighborSet a).ncard : ℤ))
    (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (hnn : ∀ c2 ab ac bc, 0 ≤ coeff c2 ab ac bc) :
    0 ≤ ∑ v : Fin 5 → V, t_mindeg_tree r1 num den coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun _d _ => ?_
  simp only [t_mindeg_tree]
  by_cases hcond : (Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.sum_mul]
    rw [sum_deg_lin H a num den]
    exact mul_nonneg (by linarith [hmd a]) (hnn _ _ _ _)
  · simp [hcond]
private def t_floor_tree (coeff : Fin 3 → Fin 3 → ℤ) (g : CG5) : ℤ :=
  if !g.de then
    coeff g.c3 g.c4 *
      (25 * (if Nat.beq g.c0.val 0 then -1 else 1) *
        (if Nat.beq g.c1.val 0 && Nat.beq g.c2.val 1 && g.bc then 1 else 0) -
       (if Nat.beq g.c0.val 1 then 1 else 0))
  else 0
private def floor_sum6 (coeff : Fin 3 → Fin 3 → ℤ) (u0 u1 u2 u3 u4 : Fin 3) (bc : Bool) : ℤ :=
  let csym (cp : ColPerm3) : ℤ :=
    forceF3 (cp.apply u3) fun a3 => forceF3 (cp.apply u4) fun a4 =>
    Int.add (coeff a3 a4) (coeff a4 a3)
  let t1 : ℤ := Int.neg (Int.add (csym (cpOf1 u0 false)) (csym (cpOf1 u0 true)))
  let t2 : ℤ := if bc && !Nat.beq u1.val u2.val then
    let cp := cpOf01 u1 u2
    Int.mul (if Nat.beq (cp.apply u0).val 0 then -25 else 25) (csym cp)
    else 0
  Int.add t2 t1
lemma sum_allColPerms3_ind (f : ColPerm3 → ℤ) (p : ColPerm3) (hp : p ∈ allColPerms3) (c : ℤ) :
    (allColPerms3.map (fun cp => f cp * (if cp == p then c else 0))).sum = c * f p := by
  have h1 : ∀ a b : ColPerm3, (if a == b then c else 0) = if a = b then c else 0 := fun a b => by
    by_cases h : a = b <;> simp [h]
  simp_rw [h1]
  rw [← List.sum_toFinset _ allColPerms3_nodup, Finset.sum_eq_single p]
  · simp [mul_comm]
  · intro b _ hne; simp [hne]
  · intro hnot; exact absurd (List.mem_toFinset.mpr hp) hnot
lemma cpOf1_mem (u : Fin 3) (fl : Bool) : cpOf1 u fl ∈ allColPerms3 := by
  fin_cases u <;> cases fl <;> decide
lemma cpOf01_mem (u0 u1 : Fin 3) : cpOf01 u0 u1 ∈ allColPerms3 := by
  fin_cases u0 <;> fin_cases u1 <;> decide
private def floorCoeffLHS (cp : ColPerm3) (u0 u1 u2 : Fin 3) (bc : Bool) : ℤ :=
  25 * (if Nat.beq (cp.apply u0).val 0 then -1 else 1) *
    (if Nat.beq (cp.apply u1).val 0 && Nat.beq (cp.apply u2).val 1 && bc then 1 else 0) -
  (if Nat.beq (cp.apply u0).val 1 then 1 else 0)
private def floorCoeffRHS (cp : ColPerm3) (u0 u1 u2 : Fin 3) (bc : Bool) : ℤ :=
  (if cp == cpOf01 u1 u2 then
    (if bc && !Nat.beq u1.val u2.val then (if Nat.beq ((cpOf01 u1 u2).apply u0).val 0 then -25 else 25) else 0)
   else 0) -
  (if cp == cpOf1 u0 false then 1 else 0) -
  (if cp == cpOf1 u0 true then 1 else 0)
lemma floorCoeff_eq : ∀ cp ∈ allColPerms3, ∀ u0 u1 u2 : Fin 3, ∀ bc : Bool,
    floorCoeffLHS cp u0 u1 u2 bc = floorCoeffRHS cp u0 u1 u2 bc := by decide +kernel
lemma floor_sum6_aux (f : ColPerm3 → ℤ) (u0 u1 u2 : Fin 3) (bc : Bool) :
    (allColPerms3.map (fun cp => f cp * floorCoeffLHS cp u0 u1 u2 bc)).sum =
    (if bc && !Nat.beq u1.val u2.val then
      let cp := cpOf01 u1 u2
      (if Nat.beq (cp.apply u0).val 0 then -25 else 25) * f cp
     else 0) + (-(f (cpOf1 u0 false) + f (cpOf1 u0 true))) := by
  have hcongr : ∀ cp ∈ allColPerms3, f cp * floorCoeffLHS cp u0 u1 u2 bc =
      f cp * (if cp == cpOf01 u1 u2 then
        (if bc && !Nat.beq u1.val u2.val then (if Nat.beq ((cpOf01 u1 u2).apply u0).val 0 then -25 else 25) else 0)
       else 0) +
      (f cp * (if cp == cpOf1 u0 false then (-1 : ℤ) else 0) +
       f cp * (if cp == cpOf1 u0 true then (-1 : ℤ) else 0)) := fun cp hcp => by
    rw [floorCoeff_eq cp hcp u0 u1 u2 bc]; dsimp only [floorCoeffRHS]
    cases h1 : (cp == cpOf01 u1 u2) <;>
    cases h2 : (cp == cpOf1 u0 false) <;>
    cases h3 : (cp == cpOf1 u0 true) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [List.map_congr_left hcongr]
  have hadd : ∀ (l : List ColPerm3) (g1 g2 : ColPerm3 → ℤ),
      (l.map (fun cp => g1 cp + g2 cp)).sum = (l.map g1).sum + (l.map g2).sum := by
    intro l g1 g2; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hadd, hadd,
    sum_allColPerms3_ind f (cpOf01 u1 u2) (cpOf01_mem u1 u2),
    sum_allColPerms3_ind f (cpOf1 u0 false) (cpOf1_mem u0 false),
    sum_allColPerms3_ind f (cpOf1 u0 true) (cpOf1_mem u0 true)]
  by_cases h : (bc && !Nat.beq u1.val u2.val) = true
  · simp only [h, ↓reduceIte]; ring
  · have hf : (bc && !Nat.beq u1.val u2.val) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]; ring
lemma floor_sum6_eq (coeff : Fin 3 → Fin 3 → ℤ) (u0 u1 u2 u3 u4 : Fin 3) (bc : Bool) :
    (allColPerms3.map (fun cp =>
      (coeff (cp.apply u3) (cp.apply u4) + coeff (cp.apply u4) (cp.apply u3)) *
      (25 * (if Nat.beq (cp.apply u0).val 0 then -1 else 1) *
        (if Nat.beq (cp.apply u1).val 0 && Nat.beq (cp.apply u2).val 1 && bc then 1 else 0) -
       (if Nat.beq (cp.apply u0).val 1 then 1 else 0)))).sum =
    floor_sum6 coeff u0 u1 u2 u3 u4 bc := by
  have h := floor_sum6_aux (fun cp => coeff (cp.apply u3) (cp.apply u4) + coeff (cp.apply u4) (cp.apply u3)) u0 u1 u2 bc
  dsimp only [floorCoeffLHS] at h
  rw [h]
  dsimp only [floor_sum6]
  simp only [forceF3_eq, int_add_eq, int_mul_eq, int_neg_eq]
private def sum_floor_fast (coeff : Fin 3 → Fin 3 → ℤ) (g : CG5) : ℤ :=
  reps60_de.foldr (fun vp acc =>
    Int.add (
      if edgeCG5 g vp.p3 vp.p4 then 0 else
      forceF3 (colCG5 g vp.p0) fun u0 => forceF3 (colCG5 g vp.p1) fun u1 =>
      forceF3 (colCG5 g vp.p2) fun u2 => forceF3 (colCG5 g vp.p3) fun u3 =>
      forceF3 (colCG5 g vp.p4) fun u4 =>
      forceB (edgeCG5 g vp.p1 vp.p2) fun bc =>
      floor_sum6 coeff u0 u1 u2 u3 u4 bc) acc) 0
lemma symEval720_floor_tree (coeff : Fin 3 → Fin 3 → ℤ) (g : CG5) :
    symEval720 (t_floor_tree coeff) g = sum_floor_fast coeff g := by
  rw [symEval720_eq_vp_outer, sum_allPerms5_coset reps60_de stab2_de _ coset_de_ok]
  dsimp only [sum_floor_fast]
  rw [foldr_add_eq_sum]
  refine congrArg List.sum (List.map_congr_left fun vp _ => ?_)
  have hcomp_id : vp.comp ⟨0, 1, 2, 3, 4⟩ = vp := by rcases vp with ⟨_,_,_,_,_⟩; rfl
  simp only [stab2_de, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcomp_id]
  have hswap : ∀ cp : ColPerm3, permCG5 cp (vp.comp ⟨0, 1, 2, 4, 3⟩) g = swap34CG5 (permCG5 cp vp g) :=
    fun cp => permCG5_comp_swap34 cp vp g
  simp_rw [hswap]
  cases hde : edgeCG5 g vp.p3 vp.p4
  · simp only [Bool.false_eq_true, ↓reduceIte, forceF3_eq, forceB_eq]
    have hcomb : ∀ (l : List ColPerm3) (f1 f2 : ColPerm3 → ℤ),
        (l.map f1).sum + (l.map f2).sum = (l.map (fun cp => f1 cp + f2 cp)).sum := by
      intro l f1 f2; induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    rw [hcomb allColPerms3]
    have hpt : ∀ cp ∈ allColPerms3,
        t_floor_tree coeff (permCG5 cp vp g) + t_floor_tree coeff (swap34CG5 (permCG5 cp vp g)) =
        (coeff (cp.apply (colCG5 g vp.p3)) (cp.apply (colCG5 g vp.p4)) +
         coeff (cp.apply (colCG5 g vp.p4)) (cp.apply (colCG5 g vp.p3))) *
        (25 * (if Nat.beq (cp.apply (colCG5 g vp.p0)).val 0 then -1 else 1) *
          (if Nat.beq (cp.apply (colCG5 g vp.p1)).val 0 && Nat.beq (cp.apply (colCG5 g vp.p2)).val 1 && edgeCG5 g vp.p1 vp.p2 then 1 else 0) -
         (if Nat.beq (cp.apply (colCG5 g vp.p0)).val 1 then 1 else 0)) := fun cp _ => by
      dsimp only [t_floor_tree, swap34CG5, permCG5]
      rw [hde]; simp only [Bool.not_false, ↓reduceIte]; ring
    rw [List.map_congr_left hpt, floor_sum6_eq]
  · simp only [↓reduceIte]
    have hz1 : ∀ cp ∈ allColPerms3, t_floor_tree coeff (permCG5 cp vp g) = 0 := fun cp _ => by
      dsimp only [t_floor_tree, permCG5]; rw [hde]; rfl
    have hz2 : ∀ cp ∈ allColPerms3, t_floor_tree coeff (swap34CG5 (permCG5 cp vp g)) = 0 := fun cp _ => by
      dsimp only [t_floor_tree, swap34CG5, permCG5]; rw [hde]; rfl
    rw [List.map_congr_left hz1, List.map_congr_left hz2]; simp [allColPerms3]
lemma sum_t_floor_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (coeff : Fin 3 → Fin 3 → ℤ) (hnn : ∀ r3 r4 : Fin 3, 0 ≤ coeff r3 r4) :
    0 ≤ ∑ v : Fin 5 → V, t_floor_tree coeff (maskCG5 H col v) := by
  have hpt : ∀ g : CG5, t_floor_tree coeff g =
      ∑ r3 : Fin 3, ∑ r4 : Fin 3, coeff r3 r4 * t_floor r3 r4 false g := by
    intro g
    dsimp only [t_floor_tree, t_floor]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, fin3_beq_eq_nat_beq]
    rcases g with ⟨c0, c1, c2, c3, c4, ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩
    dsimp only
    fin_cases c3 <;> fin_cases c4 <;> cases de <;> simp
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun r3 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun r4 _ => ?_
  rw [← Finset.mul_sum]
  exact mul_nonneg (hnn r3 r4) (sum_t_floor_nonneg H col hcol hpair hα r3 r4 false)
private def t_q0_ab_tree (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if !g.ab && Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    coeff g.c4 g.ae g.be * q0_kern (!g.ac && !g.bc) (!g.ad && !g.bd) g.cd
  else 0
private def t_q3a_ab_tree (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if !g.ab && Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    coeff g.c4 g.ae g.be * q3a_kern (!g.ac && !g.bc) (!g.ad && !g.bd) g.cd
  else 0
private def t_q3a_a_tree (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    coeff g.c2 g.ab g.ac g.bc * q3a_kern (!g.ad) (!g.ae) g.de
  else 0
private def t_q3b_a_tree (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    coeff g.c2 g.ab g.ac g.bc * q3b_kern (!g.ad) (!g.ae) g.de
  else 0
private def t_b3_ts_tree (r1 r2 : Fin 3) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val && Nat.beq g.c2.val r2.val then
    (if g.ad || g.bd || g.cd then -1 else 1) * coeff g.c4 g.ae g.be g.ce
  else 0
lemma sum_t_q0_ab_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, col u ≠ col w → ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 : Fin 3) (h01 : (0 : Fin 3) ≠ r1) (coeff : Fin 3 → Bool → Bool → ℤ) (hnn : ∀ re rae rbe, 0 ≤ coeff re rae rbe) :
    0 ≤ ∑ v : Fin 5 → V, t_q0_ab_tree r1 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hswap : (∑ c : V, ∑ d : V, ∑ e : V,
      t_q0_ab_tree r1 coeff ⟨col a, col b, col c, col d, col e,
        decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
        decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
        decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩) =
      ∑ e : V, ∑ c : V, ∑ d : V,
        t_q0_ab_tree r1 coeff ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := by
    calc _ = ∑ c : V, ∑ e : V, ∑ d : V, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg fun e _ => ?_
  simp only [t_q0_ab_tree]
  by_cases hcond : (!decide (H.Adj a b) && Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.mul_sum]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1
    have hcab : col a ≠ col b := by
      simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
      intro heq; apply h01
      exact Fin.ext (hcond.1.2.symm.trans ((congrArg Fin.val heq).trans hcond.2))
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hCaseB a b hcab hna; omega
    have hker := (sum_pair_q_kernels H P).1
    have hmatch : (∑ c : V, ∑ d : V, q0_kern (!decide (H.Adj a c) && !decide (H.Adj b c))
        (!decide (H.Adj a d) && !decide (H.Adj b d)) (decide (H.Adj c d))) =
        ∑ c : V, ∑ d : V, q0_kern (decide (P c)) (decide (P d)) (decide (H.Adj c d)) := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      have hc : (!decide (H.Adj a c) && !decide (H.Adj b c)) = decide (P c) := by
        by_cases h1 : H.Adj a c <;> by_cases h2 : H.Adj b c <;> simp [P, h1, h2]
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> simp [P, h1, h2]
      rw [hc, hd]
    rw [hmatch, hker]
    exact mul_nonneg (hnn _ _ _) (by linarith [hQ0 {x : V | P x} hW_ge])
  · simp [hcond]
lemma sum_t_q3a_ab_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, col u ≠ col w → ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 : Fin 3) (h01 : (0 : Fin 3) ≠ r1) (coeff : Fin 3 → Bool → Bool → ℤ) (hnn : ∀ re rae rbe, 0 ≤ coeff re rae rbe) :
    0 ≤ ∑ v : Fin 5 → V, t_q3a_ab_tree r1 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hswap : (∑ c : V, ∑ d : V, ∑ e : V,
      t_q3a_ab_tree r1 coeff ⟨col a, col b, col c, col d, col e,
        decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
        decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
        decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩) =
      ∑ e : V, ∑ c : V, ∑ d : V,
        t_q3a_ab_tree r1 coeff ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := by
    calc _ = ∑ c : V, ∑ e : V, ∑ d : V, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg fun e _ => ?_
  simp only [t_q3a_ab_tree]
  by_cases hcond : (!decide (H.Adj a b) && Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.mul_sum]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1
    have hcab : col a ≠ col b := by
      simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
      intro heq; apply h01
      exact Fin.ext (hcond.1.2.symm.trans ((congrArg Fin.val heq).trans hcond.2))
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hCaseB a b hcab hna; omega
    have hker := (sum_pair_q_kernels H P).2.1
    have hmatch : (∑ c : V, ∑ d : V, q3a_kern (!decide (H.Adj a c) && !decide (H.Adj b c))
        (!decide (H.Adj a d) && !decide (H.Adj b d)) (decide (H.Adj c d))) =
        ∑ c : V, ∑ d : V, q3a_kern (decide (P c)) (decide (P d)) (decide (H.Adj c d)) := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      have hc : (!decide (H.Adj a c) && !decide (H.Adj b c)) = decide (P c) := by
        by_cases h1 : H.Adj a c <;> by_cases h2 : H.Adj b c <;> simp [P, h1, h2]
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> simp [P, h1, h2]
      rw [hc, hd]
    rw [hmatch, hker]
    exact mul_nonneg (hnn _ _ _) (by linarith [hQ3a {x : V | P x} hW_ge])
  · simp [hcond]
lemma sum_t_q3a_a_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (hnn : ∀ r2 rab rac rbc, 0 ≤ coeff r2 rab rac rbc) :
    0 ≤ ∑ v : Fin 5 → V, t_q3a_a_tree r1 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  simp only [t_q3a_a_tree]
  by_cases hcond : (Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.mul_sum]
    let P : V → Prop := fun x => ¬ H.Adj a x
    have hW_eq : {x : V | P x} = Set.univ \ H.neighborSet a := by ext x; simp [P, SimpleGraph.mem_neighborSet]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hdeg a; omega
    have hker := (sum_pair_q_kernels H P).2.1
    have hmatch : (∑ d : V, ∑ e : V, q3a_kern (!decide (H.Adj a d)) (!decide (H.Adj a e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q3a_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      have hd : (!decide (H.Adj a d)) = decide (P d) := by by_cases h : H.Adj a d <;> simp [P, h]
      have he : (!decide (H.Adj a e)) = decide (P e) := by by_cases h : H.Adj a e <;> simp [P, h]
      rw [hd, he]
    rw [hmatch, hker]
    exact mul_nonneg (hnn _ _ _ _) (by linarith [hQ3a {x : V | P x} hW_ge])
  · simp [hcond]
lemma sum_t_q3b_a_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (hnn : ∀ r2 rab rac rbc, 0 ≤ coeff r2 rab rac rbc) :
    0 ≤ ∑ v : Fin 5 → V, t_q3b_a_tree r1 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  simp only [t_q3b_a_tree]
  by_cases hcond : (Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.mul_sum]
    let P : V → Prop := fun x => ¬ H.Adj a x
    have hW_eq : {x : V | P x} = Set.univ \ H.neighborSet a := by ext x; simp [P, SimpleGraph.mem_neighborSet]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hdeg a; omega
    have hker := (sum_pair_q_kernels H P).2.2
    have hmatch : (∑ d : V, ∑ e : V, q3b_kern (!decide (H.Adj a d)) (!decide (H.Adj a e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q3b_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      have hd : (!decide (H.Adj a d)) = decide (P d) := by by_cases h : H.Adj a d <;> simp [P, h]
      have he : (!decide (H.Adj a e)) = decide (P e) := by by_cases h : H.Adj a e <;> simp [P, h]
      rw [hd, he]
    rw [hmatch, hker]
    exact mul_nonneg (hnn _ _ _ _) (by linarith [hQ3b {x : V | P x} hW_ge])
  · simp [hcond]
lemma sum_t_b3_ts_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r1 r2 : Fin 3)
    (hb3 : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col a = 0 → col b = r1 → col c = r2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V)
    (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (hnn : ∀ re rae rbe rce, 0 ≤ coeff re rae rbe rce) :
    0 ≤ ∑ v : Fin 5 → V, t_b3_ts_tree r1 r2 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun e _ => ?_
  simp only [t_b3_ts_tree]
  by_cases hcond : (!decide (H.Adj a b) && !decide (H.Adj a c) && !decide (H.Adj b c) &&
      Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val && Nat.beq (col c).val r2.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.sum_mul]
    have hsum_d : (∑ d : V, if (decide (H.Adj a d) || decide (H.Adj b d) || decide (H.Adj c d)) = true then (-1 : ℤ) else 1) =
        (Fintype.card V : ℤ) - 2 * ((H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard : ℤ) := by
      rw [← sum_sub_union3 H a b c]
      refine Finset.sum_congr rfl fun d _ => ?_
      cases decide (H.Adj a d) <;> cases decide (H.Adj b d) <;> cases decide (H.Adj c d) <;> decide
    rw [hsum_d]
    rw [← fin3_beq_zero (col a), ← fin3_beq_eq_nat_beq (col b) r1, ← fin3_beq_eq_nat_beq (col c) r2] at hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, ha⟩, hb⟩, hc⟩
    have := hb3 a b c hab hac hbc ha hb hc
    exact mul_nonneg (by omega) (hnn _ _ _ _)
  · simp [hcond]
lemma q0_kern_comm (b1 b2 e : Bool) : q0_kern b1 b2 e = q0_kern b2 b1 e := by
  cases b1 <;> cases b2 <;> cases e <;> rfl
lemma q3a_kern_comm (b1 b2 e : Bool) : q3a_kern b1 b2 e = q3a_kern b2 b1 e := by
  cases b1 <;> cases b2 <;> cases e <;> rfl
lemma q3b_kern_comm (b1 b2 e : Bool) : q3b_kern b1 b2 e = q3b_kern b2 b1 e := by
  cases b1 <;> cases b2 <;> cases e <;> rfl
lemma fin71_of_chunks (P : Nat → Prop)
    (h0 : ∀ i : Fin 10, P i.val) (h1 : ∀ i : Fin 10, P (10 + i.val))
    (h2 : ∀ i : Fin 10, P (20 + i.val)) (h3 : ∀ i : Fin 10, P (30 + i.val))
    (h4 : ∀ i : Fin 10, P (40 + i.val)) (h5 : ∀ i : Fin 10, P (50 + i.val))
    (h6 : ∀ i : Fin 11, P (60 + i.val)) :
    ∀ k : Fin 71, P k.val := by
  intro ⟨k, hk⟩
  by_cases c10 : k < 10
  · exact h0 ⟨k, c10⟩
  · by_cases c20 : k < 20
    · simpa [Nat.add_sub_cancel' (show 10 ≤ k by omega)] using h1 ⟨k - 10, by omega⟩
    · by_cases c30 : k < 30
      · simpa [Nat.add_sub_cancel' (show 20 ≤ k by omega)] using h2 ⟨k - 20, by omega⟩
      · by_cases c40 : k < 40
        · simpa [Nat.add_sub_cancel' (show 30 ≤ k by omega)] using h3 ⟨k - 30, by omega⟩
        · by_cases c50 : k < 50
          · simpa [Nat.add_sub_cancel' (show 40 ≤ k by omega)] using h4 ⟨k - 40, by omega⟩
          · by_cases c60 : k < 60
            · simpa [Nat.add_sub_cancel' (show 50 ≤ k by omega)] using h5 ⟨k - 50, by omega⟩
            · simpa [Nat.add_sub_cancel' (show 60 ≤ k by omega)] using h6 ⟨k - 60, by omega⟩

private def t_e_le (num den : ℤ) (g : CG5) : ℤ := (-1 : ℤ) * t_e_ge num den g

lemma symEval720_t_e_le (num den : ℤ) (g : CG5) :
    symEval720 (t_e_le num den) g = 1440 * num - 72 * eCount g * den := by
  rw [show t_e_le num den = fun x => (-1 : ℤ) * t_e_ge num den x from rfl,
      symEval720_const_mul, symEval720_t_e_ge]
  ring

lemma sum_t_e_le_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (num den : ℤ)
    (he : den * (H.edgeSet.ncard : ℤ) ≤ num * (Fintype.card V : ℤ) ^ 2) :
    0 ≤ ∑ v : Fin 5 → V, t_e_le num den (maskCG5 H col v) := by
  classical
  have hpos : ∑ v : Fin 5 → V, t_e_ge num den (maskCG5 H col v) ≤ 0 := by
    rw [sum_fin5_maskCG5]
    have hinner : ∀ a b : V,
        (∑ _c : V, ∑ _d : V, ∑ _e : V, (if decide (H.Adj a b) then den - 2 * num else -2 * num)) =
        (Fintype.card V : ℤ) ^ 3 * (if H.Adj a b then den - 2 * num else -2 * num) := by
      intro a b; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases h : H.Adj a b <;> simp [h] <;> ring
    simp only [t_e_ge]
    simp_rw [hinner, ← Finset.mul_sum]
    have hab : (∑ a : V, ∑ b : V, if H.Adj a b then den - 2 * num else -2 * num) =
        2 * (den * (H.edgeSet.ncard : ℤ) - num * (Fintype.card V : ℤ) ^ 2) := by
      have h1 : (∑ a : V, ∑ b : V, if H.Adj a b then den - 2 * num else -2 * num) =
          (∑ a : V, ∑ b : V, if H.Adj a b then den else 0) - (∑ _a : V, ∑ _b : V, 2 * num) := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        by_cases h : H.Adj a b <;> simp [h]
      rw [h1]
      have h2 : (∑ a : V, ∑ b : V, if H.Adj a b then den else 0) = den * (2 * (H.edgeSet.ncard : ℤ)) := by
        have h4 : (∑ a : V, ∑ b : V, if H.Adj a b then (1 : ℤ) else 0) = 2 * (H.edgeSet.ncard : ℤ) := by
          have hnat : (∑ a : V, ∑ b : V, if H.Adj a b then (1 : ℕ) else 0) = 2 * H.edgeSet.ncard := by
            rw [two_mul_edgeSet_ncard H]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [ncard_neighborSet_eq_card_filter H a, Finset.card_filter]
          exact_mod_cast hnat
        rw [← h4, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases h : H.Adj a b <;> simp [h]
      rw [h2]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hab]
    have hn3 : (0 : ℤ) ≤ (Fintype.card V : ℤ) ^ 3 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hn3 (by linarith)
  have hrew : (∑ v : Fin 5 → V, t_e_le num den (maskCG5 H col v)) =
      -(∑ v : Fin 5 → V, t_e_ge num den (maskCG5 H col v)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    dsimp only [t_e_le]; ring
  rw [hrew]; omega

private def posList : List (ℤ × (Nat → ℤ)) → Bool
  | [] => true
  | p :: rest => decide (0 ≤ p.1) && posList rest

private lemma posList_ok (ws : List (ℤ × (Nat → ℤ))) (h : posList ws = true) :
    ∀ p ∈ ws, 0 ≤ p.1 := by
  induction ws with
  | nil => intro p hp; cases hp
  | cons a rest ih =>
    simp only [posList, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact h.1
    · exact ih h.2 p hmem

private def symQ (Qu : Nat → Nat → ℤ) (i j : Nat) : ℤ :=
  if i ≤ j then Qu i j else Qu j i

private lemma symQ_sym (Qu : Nat → Nat → ℤ) (m : Nat) :
    ∀ i j : Fin m, symQ Qu i.val j.val = symQ Qu j.val i.val := by
  intro i j; dsimp only [symQ]
  split_ifs with h1 h2
  · rw [Nat.le_antisymm h1 h2]
  · rfl
  · rfl
  · omega

private lemma evalPairs_comm (ws : List (ℤ × (Nat → ℤ))) (i j : Nat) :
    evalPairs ws i j = evalPairs ws j i := by
  simp only [evalPairs_eq_sum]
  congr 1; apply List.map_congr_left
  intro p _; ring

private lemma symQ_eq_of_upper (ws : List (ℤ × (Nat → ℤ))) (Qu : Nat → Nat → ℤ) (m : Nat)
    (h : ∀ i j : Fin m, i.val ≤ j.val → evalPairs ws i.val j.val = Qu i.val j.val) :
    ∀ i j : Fin m, evalPairs ws i.val j.val = symQ Qu i.val j.val := by
  intro i j; dsimp only [symQ]
  split_ifs with hij
  · exact h i j hij
  · rw [evalPairs_comm]; exact h j i (by omega)

private lemma sos_u2_nn {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (ws : List (ℤ × (Nat → ℤ))) (Qu : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin 9, evalPairs ws i.val j.val = symQ Qu i.val j.val)
    (hws : posList ws = true) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_u2_one_mat (symQ Qu) (maskCG5 H col v) := by
  have h := sum_t_sos_u2_one_list_nonneg H col ws (posList_ok ws hws)
  simpa only [t_sos_u2_one_mat_eq ws (symQ Qu) hQ] using h

private lemma sos_r1_nn {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (ws : List (ℤ × (Nat → ℤ))) (Qu : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin 22, evalPairs ws i.val j.val = symQ Qu i.val j.val)
    (hws : posList ws = true) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_r1_0_mat (symQ Qu) (maskCG5 H col v) := by
  have h := sum_t_sos_r1_0_list_nonneg H col ws (posList_ok ws hws)
  simpa only [t_sos_r1_0_mat_eq ws (symQ Qu) hQ] using h

private lemma sos_r3_nn {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r0 r1 r2 : Fin 3) (rab rac rbc : Bool) (m : Nat)
    (idx : Fin 3 → Bool → Bool → Bool → Nat) (hidx : ∀ rc rad rbd rcd, idx rc rad rbd rcd < m)
    (ws : List (ℤ × (Nat → ℤ))) (Qu : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin m, evalPairs ws i.val j.val = symQ Qu i.val j.val)
    (hws : posList ws = true) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_r3_mat r0 r1 r2 rab rac rbc idx (symQ Qu) (maskCG5 H col v) := by
  have h := sum_t_sos_r3_list_nonneg H col r0 r1 r2 rab rac rbc idx ws (posList_ok ws hws)
  simpa only [t_sos_r3_mat_eq r0 r1 r2 rab rac rbc m idx hidx ws (symQ Qu) hQ] using h

private lemma sos_cb_nn {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, col u ≠ col w → ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (r0 r1 : Fin 3) (h01 : r0 ≠ r1) (m : Nat)
    (idx : Fin 3 → Bool → Bool → Nat) (hidx : ∀ rc rac rbc, idx rc rac rbc < m)
    (ws : List (ℤ × (Nat → ℤ))) (Qu : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin m, evalPairs ws i.val j.val = symQ Qu i.val j.val)
    (hws : posList ws = true) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_cb_r2_mat r0 r1 idx (symQ Qu) (maskCG5 H col v) := by
  have h := sum_t_sos_cb_r2_list_nonneg H col hCaseB r0 r1 h01 idx ws (posList_ok ws hws)
  simpa only [t_sos_cb_r2_mat_eq r0 r1 m idx hidx ws (symQ Qu) hQ] using h

private lemma sos_deg_nn {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (r0 r1 : Fin 3) (rab : Bool) (m : Nat)
    (idx : Fin 3 → Bool → Bool → Nat) (hidx : ∀ rc rac rbc, idx rc rac rbc < m)
    (ws : List (ℤ × (Nat → ℤ))) (Qu : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin m, evalPairs ws i.val j.val = symQ Qu i.val j.val)
    (hws : posList ws = true) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_deg_r2_mat r0 r1 rab idx (symQ Qu) (maskCG5 H col v) := by
  have h := sum_t_sos_deg_r2_list_nonneg H col hdeg r0 r1 rab idx ws (posList_ok ws hws)
  simpa only [t_sos_deg_r2_mat_eq r0 r1 rab m idx hidx ws (symQ Qu) hQ] using h

end FlagEngine

open FlagEngine

private def all_k_ws : Nat → List (ℤ × (Nat → ℤ))
  | 0 => [(42, (fun | 0=> -500| 1=> -19| 2=>500| 3=>19| 5=>63| 6=> -63| _=>0)), (1637, (fun | 0=> -175| 1=>413| 2=> -175| 3=>413| 4=>336| 5=>500| 6=>500| 7=>258| _=>0)), (88271, (fun | 0=> -41| 1=>500| 2=>41| 3=> -500| 5=> -175| 6=>175| _=>0)), (127350, (fun | 0=> -36| 1=> -500| 2=> -36| 3=> -500| 4=>21| 5=>396| 6=>396| 7=> -13| _=>0)), (397317, (fun | 0=> -56| 1=> -179| 2=>56| 3=>179| 5=> -500| 6=>500| _=>0))]
  | 1 => [(240, (fun | 1=> -106| 2=> -99| 3=> -159| 4=> -250| 5=>106| 6=>99| 7=>159| 8=>250| _=>0)), (41167, (fun | 1=> -220| 2=>140| 3=>500| 4=> -281| 5=>220| 6=> -140| 7=> -500| 8=>281| _=>0))]
  | 2 => [(45029, (fun | 0=>108| 1=> -110| 2=>61| 3=>196| 4=> -278| 5=> -11| 6=>500| 7=> -342| _=>0))]
  | 3 => [(689, (fun | 0=>500| 1=>222| 2=>44| 3=> -350| 4=> -126| 5=> -425| 6=> -102| _=>0)), (4241, (fun | 0=> -49| 1=>462| 2=> -500| 3=> -189| 4=> -348| 5=>310| 6=>333| _=>0)), (128609, (fun | 0=> -55| 1=> -5| 2=>132| 3=> -500| 4=>304| 5=>276| 6=> -27| _=>0))]
  | 4 => [(109, (fun | 1=> -459| 2=> -130| 3=> -145| 4=>50| 5=>459| 6=>130| 7=>145| 8=> -50| 9=>256| 10=> -384| 11=>37| 14=> -330| 15=>500| 16=>330| 17=> -500| 19=> -256| 20=>384| 21=> -37| _=>0)), (288, (fun | 0=> -188| 1=>219| 2=> -64| 3=>145| 4=> -147| 5=>219| 6=> -64| 7=>145| 8=> -147| 9=> -24| 10=>176| 11=>380| 12=> -354| 13=> -119| 14=>218| 15=> -149| 16=>218| 17=> -149| 18=> -500| 19=> -24| 20=>176| 21=>380| _=>0)), (1758, (fun | 0=> -149| 1=> -166| 2=>25| 3=>70| 4=>122| 5=> -166| 6=>25| 7=>70| 8=>122| 9=>6| 10=> -15| 11=>59| 12=>500| 13=> -202| 14=>121| 15=>116| 16=>121| 17=>116| 18=> -317| 19=>6| 20=> -15| 21=>59| _=>0)), (1264, (fun | 0=>500| 1=> -220| 2=> -183| 3=>358| 4=> -360| 5=> -220| 6=> -183| 7=>358| 8=> -360| 9=> -236| 10=> -62| 11=>125| 12=> -15| 13=>231| 14=> -185| 15=>355| 16=> -185| 17=>355| 18=> -162| 19=> -236| 20=> -62| 21=>125| _=>0)), (1182, (fun | 1=>500| 2=> -219| 3=>104| 4=>130| 5=> -500| 6=>219| 7=> -104| 8=> -130| 9=>398| 10=> -497| 11=> -252| 14=> -351| 15=> -380| 16=>351| 17=>380| 19=> -398| 20=>497| 21=>252| _=>0)), (5671, (fun | 0=> -250| 1=> -303| 2=>438| 3=>205| 4=>193| 5=> -303| 6=>438| 7=>205| 8=>193| 9=> -222| 10=> -83| 11=>40| 12=> -334| 13=>500| 14=>212| 15=> -20| 16=>212| 17=> -20| 18=>59| 19=> -222| 20=> -83| 21=>40| _=>0)), (19292, (fun | 0=> -216| 1=>145| 2=>41| 3=>500| 4=>155| 5=>145| 6=>41| 7=>500| 8=>155| 9=>145| 10=> -271| 11=> -111| 12=> -69| 13=> -189| 14=> -392| 15=> -168| 16=> -392| 17=> -168| 18=> -124| 19=>145| 20=> -271| 21=> -111| _=>0)), (18188, (fun | 1=>3| 2=> -290| 3=>177| 4=> -262| 5=> -3| 6=>290| 7=> -177| 8=>262| 9=>494| 10=>500| 11=>223| 14=> -172| 15=>5| 16=>172| 17=> -5| 19=> -494| 20=> -500| 21=> -223| _=>0)), (39691, (fun | 1=> -370| 2=> -91| 3=>303| 4=>223| 5=>370| 6=>91| 7=> -303| 8=> -223| 9=>240| 10=>66| 11=> -500| 14=>350| 15=> -103| 16=> -350| 17=>103| 19=> -240| 20=> -66| 21=>500| _=>0)), (34456, (fun | 0=>59| 1=> -500| 2=> -121| 3=>258| 4=> -2| 5=> -500| 6=> -121| 7=>258| 8=> -2| 9=>423| 10=>377| 11=> -90| 12=> -390| 13=> -475| 14=>137| 15=> -8| 16=>137| 17=> -8| 18=>321| 19=>423| 20=>377| 21=> -90| _=>0)), (152306, (fun | 0=> -79| 1=> -104| 2=>80| 3=>29| 4=> -157| 5=> -104| 6=>80| 7=>29| 8=> -157| 9=>31| 10=> -34| 11=>471| 12=>356| 13=>3| 14=> -134| 15=> -256| 16=> -134| 17=> -256| 18=>500| 19=>31| 20=> -34| 21=>471| _=>0))]
  | 5 => [(10925, (fun | 0=>54| 1=>500| 2=> -292| 3=> -54| 4=> -54| 5=> -32| 6=> -257| 7=>101| 8=> -373| 9=>123| 10=> -373| 11=>123| 12=> -83| 13=>92| _=>0)), (703274, (fun | 3=>165| 4=> -165| 8=> -203| 9=>500| 10=>203| 11=> -500| _=>0)), (395117, (fun | 0=> -145| 1=>88| 2=> -127| 3=>481| 4=>481| 5=>125| 6=> -226| 7=>211| 8=> -40| 9=> -500| 10=> -40| 11=> -500| 12=>183| 13=>122| _=>0))]
  | 6 => [(1503, (fun | 0=> -366| 1=> -99| 2=>60| 3=> -25| 4=> -357| 5=>167| 6=>233| 7=>300| 8=>500| 9=>11| 10=>254| 11=>284| _=>0)), (3329, (fun | 0=> -263| 1=> -140| 2=>335| 3=>123| 4=>289| 5=>500| 6=> -204| 7=> -37| 8=> -101| 9=> -430| 10=> -134| 11=>144| _=>0)), (28622, (fun | 0=>13| 1=>291| 2=>254| 3=> -295| 4=> -448| 5=>400| 6=> -500| 7=> -262| 8=>107| 9=>210| 10=>178| 11=> -429| _=>0)), (99403, (fun | 0=> -109| 1=>293| 2=> -355| 3=> -298| 4=>160| 5=> -17| 6=>43| 7=> -76| 8=> -72| 9=> -470| 10=>500| 11=> -37| _=>0)), (353203, (fun | 0=>206| 1=> -233| 2=>166| 3=>228| 4=> -229| 5=> -199| 6=>248| 7=> -486| 8=>380| 9=> -500| 10=> -32| 11=> -313| _=>0)), (699895, (fun | 0=> -60| 1=> -204| 2=> -328| 3=>216| 4=>241| 5=>125| 6=> -208| 7=> -500| 8=>246| 9=>310| 10=>215| 11=>233| _=>0))]
  | 7 => [(348, (fun | 0=> -61| 1=> -35| 2=> -211| 3=> -99| 4=> -439| 5=>442| 6=> -112| 7=> -4| 8=>500| 9=> -133| 10=>49| 11=>103| _=>0)), (15902, (fun | 0=> -11| 1=>357| 2=> -500| 3=>102| 4=>314| 5=>441| 6=> -27| 7=>265| 8=> -302| 9=> -329| 10=>59| 11=> -367| _=>0)), (3127, (fun | 0=>401| 1=> -98| 2=> -98| 3=> -500| 4=>401| 5=> -98| 6=> -98| 7=> -500| 8=>401| 9=> -98| 10=> -98| 11=> -500| _=>0)), (157075, (fun | 0=>419| 1=>140| 2=>183| 3=>398| 4=> -226| 5=>317| 6=> -494| 7=> -213| 8=> -192| 9=>354| 10=> -500| 11=> -185| _=>0)), (141742, (fun | 0=> -207| 1=>500| 2=>500| 3=> -362| 4=> -207| 5=>500| 6=>500| 7=> -362| 8=> -207| 9=>500| 10=>500| 11=> -362| _=>0))]
  | 8 => [(2118, (fun | 0=> -260| 1=> -500| 2=> -500| 3=>321| 4=> -27| 5=>303| 6=>284| 7=>321| 8=> -27| 9=>303| 10=>284| _=>0)), (30709, (fun | 1=> -30| 2=>30| 3=> -278| 4=> -197| 5=> -500| 6=> -238| 7=>278| 8=>197| 9=>500| 10=>238| _=>0)), (345888, (fun | 0=> -98| 1=> -66| 2=> -66| 3=>201| 4=> -59| 5=> -500| 6=>139| 7=>201| 8=> -59| 9=> -500| 10=>139| _=>0)), (9723967, (fun | 1=>125| 2=> -125| 3=> -42| 4=>107| 5=> -14| 6=> -26| 7=>42| 8=> -107| 9=>14| 10=>26| _=>0))]
  | 9 => [(106372, (fun | 0=>266| 1=> -387| 2=>180| 3=>266| 4=> -387| 5=>180| 6=>77| 7=> -132| 8=> -132| 9=>500| _=>0))]
  | 10 => [(786, (fun | 0=> -12| 1=> -4| 2=>12| 3=>4| 5=>7| 6=> -7| _=>0)), (2204, (fun | 0=> -2| 1=>12| 2=> -2| 3=>12| 4=>3| 7=>7| _=>0)), (3042, (fun | 0=> -5| 1=>5| 2=>5| 3=> -5| 5=> -6| 6=>6| _=>0)), (14760, (fun | 0=> -1| 1=> -4| 2=> -1| 3=> -4| 4=>1| 5=> -2| 6=> -2| 7=>12| _=>0)), (24403, (fun | 0=> -5| 1=> -2| 2=> -5| 3=> -2| 4=>1| 5=>12| 6=>12| 7=>2| _=>0)), (25414, (fun | 0=> -1| 1=> -12| 2=>1| 3=>12| 5=> -9| 6=>9| _=>0))]
  | 11 => [(3475, (fun | 1=>6| 2=> -11| 3=> -10| 4=>12| 5=> -6| 6=>11| 7=>10| 8=> -12| _=>0))]
  | 12 => [(5113, (fun | 0=>3| 1=> -2| 3=>1| 4=> -1| 5=>1| 6=>12| 7=> -7| _=>0))]
  | 13 => [(4795, (fun | 0=>6| 1=>3| 2=>5| 3=> -12| 4=>3| 5=>8| 6=> -12| _=>0))]
  | 14 => [(84, (fun | 2=>2| 3=>3| 4=> -4| 6=>2| 7=>3| 8=> -4| 9=> -6| 10=> -4| 11=>5| 12=>12| 13=> -5| 14=> -3| 15=>4| 16=> -3| 17=>4| 18=> -4| 19=> -6| 20=> -4| 21=>5| _=>0)), (568, (fun | 1=> -1| 2=> -3| 3=> -12| 4=> -6| 5=>1| 6=>3| 7=>12| 8=>6| 9=>2| 10=>12| 11=>7| 14=> -1| 15=> -7| 16=>1| 17=>7| 19=> -2| 20=> -12| 21=> -7| _=>0)), (899, (fun | 0=> -2| 1=> -9| 2=>10| 3=> -5| 4=>3| 5=> -9| 6=>10| 7=> -5| 8=>3| 9=>10| 12=>5| 13=> -3| 14=>2| 15=>2| 16=>2| 17=>2| 18=> -12| 19=>10| _=>0)), (795, (fun | 1=>10| 2=> -12| 3=>2| 4=>4| 5=> -10| 6=>12| 7=> -2| 8=> -4| 9=> -1| 10=>7| 14=>3| 15=>7| 16=> -3| 17=> -7| 19=>1| 20=> -7| _=>0)), (1681, (fun | 0=> -2| 1=> -4| 2=>1| 3=> -1| 4=>5| 5=> -4| 6=>1| 7=> -1| 8=>5| 9=> -5| 10=>2| 12=>12| 13=>4| 14=>6| 15=> -8| 16=>6| 17=> -8| 18=>6| 19=> -5| 20=>2| _=>0)), (1649, (fun | 0=> -1| 1=>9| 2=>7| 3=> -12| 4=> -3| 5=>9| 6=>7| 7=> -12| 8=> -3| 9=> -3| 10=>5| 11=>7| 12=> -2| 13=> -4| 14=> -2| 15=> -7| 16=> -2| 17=> -7| 18=> -2| 19=> -3| 20=>5| 21=>7| _=>0)), (1695, (fun | 1=>12| 2=>6| 3=> -5| 4=> -6| 5=> -12| 6=> -6| 7=>5| 8=>6| 9=> -9| 10=> -6| 11=>10| 14=> -9| 15=>6| 16=>9| 17=> -6| 19=>9| 20=>6| 21=> -10| _=>0)), (4680, (fun | 0=> -2| 1=> -9| 3=>5| 4=> -4| 5=> -9| 7=>5| 8=> -4| 9=>3| 10=>8| 11=>11| 12=> -6| 13=> -9| 14=> -1| 15=> -1| 16=> -1| 17=> -1| 18=>12| 19=>3| 20=>8| 21=>11| _=>0))]
  | 15 => [(333, (fun | 0=> -2| 1=> -7| 2=> -8| 3=> -8| 4=>12| 5=> -8| 6=>12| 7=>12| 8=>8| 9=> -7| 10=> -8| 11=> -8| 12=>12| 13=> -8| 14=>12| 15=>12| 16=>8| _=>0)), (1957, (fun | 1=> -11| 2=>5| 3=>5| 4=>3| 5=>5| 6=>3| 7=>3| 8=> -12| 9=>11| 10=> -5| 11=> -5| 12=> -3| 13=> -5| 14=> -3| 15=> -3| 16=>12| _=>0)), (5409, (fun | 2=>12| 3=> -1| 4=> -11| 5=> -11| 6=> -1| 7=>11| 10=> -12| 11=>1| 12=>11| 13=>11| 14=>1| 15=> -11| _=>0))]
  | 16 => [(2069, (fun | 0=> -3| 1=> -10| 2=>5| 3=>12| 4=>12| 5=>6| 6=>1| 7=> -7| 8=> -1| 9=> -11| 10=> -1| 11=> -11| 12=>4| 13=>2| _=>0)), (10938, (fun | 1=>5| 2=> -6| 3=>3| 4=>3| 5=> -12| 6=>5| 7=>5| 8=> -11| 9=> -4| 10=> -11| 11=> -4| 12=> -1| 13=>12| _=>0)), (39525, (fun | 3=>7| 4=> -7| 8=>2| 9=>12| 10=> -2| 11=> -12| _=>0))]
  | 17 => [(6458, (fun | 0=>4| 1=> -1| 2=>1| 3=>3| 4=> -2| 5=> -6| 6=>12| 7=>6| 8=>3| 9=> -4| 10=> -12| 11=>2| _=>0)), (97221, (fun | 0=> -5| 1=>6| 2=> -6| 3=> -6| 4=>7| 5=> -2| 6=>4| 7=>12| 8=> -8| 10=>4| 11=>5| _=>0))]
  | 18 => [(4909, (fun | 3=>11| 4=> -11| 8=>12| 9=> -12| _=>0))]
  | 19 => [(15903, (fun | 0=>1| 1=> -12| 2=> -12| 3=>8| 4=>1| 5=> -12| 6=> -12| 7=>8| 8=>1| 9=> -12| 10=> -12| 11=>8| _=>0)), (76218, (fun | 0=> -1| 2=>3| 3=> -5| 4=> -1| 6=>4| 7=> -7| 8=>3| 9=> -3| 10=> -4| 11=>12| _=>0))]
  | 20 => [(1293, (fun | 0=> -10| 1=> -1| 2=> -1| 3=>9| 4=>12| 5=> -2| 6=> -9| 7=>9| 8=>12| 9=> -2| 10=> -9| _=>0)), (16625, (fun | 1=>4| 2=> -4| 3=>7| 5=> -9| 6=>12| 7=> -7| 9=>9| 10=> -12| _=>0)), (36338, (fun | 0=> -12| 1=> -3| 2=> -3| 3=> -2| 4=>2| 5=>12| 6=>6| 7=> -2| 8=>2| 9=>12| 10=>6| _=>0)), (284164, (fun | 1=>2| 2=> -2| 3=> -3| 4=> -1| 5=> -4| 6=> -2| 7=>3| 8=>1| 9=>4| 10=>2| _=>0)), (30989, (fun | 0=> -5| 1=> -12| 2=> -12| 3=>10| 4=> -5| 5=> -7| 6=>9| 7=>10| 8=> -5| 9=> -7| 10=>9| _=>0)), (76704, (fun | 1=>10| 2=> -10| 3=> -3| 4=>12| 5=>4| 6=>1| 7=>3| 8=> -12| 9=> -4| 10=> -1| _=>0))]
  | 21 => [(22290, (fun | 0=>3| 1=> -8| 2=> -3| 3=>3| 4=> -8| 5=> -3| 6=>12| 7=>7| 8=>7| 9=>5| _=>0)), (29354, (fun | 0=> -10| 1=>10| 2=> -10| 3=> -10| 4=>10| 5=> -10| 6=>7| 7=>9| 8=>9| 9=> -12| _=>0))]
  | 22 => [(52, (fun | 0=>2| 1=>9| 2=> -12| 3=>9| 4=> -12| 5=>2| 6=>9| 7=> -12| 8=>2| _=>0))]
  | 23 => [(1502, (fun | 0=>4| 1=>16| 2=>4| 3=>16| 4=> -30| 5=> -7| 6=> -7| 7=> -3| _=>0)), (193, (fun | 0=> -3| 1=>5| 2=> -3| 3=>5| 4=> -8| 5=>30| 6=>30| 7=> -17| _=>0)), (14040, (fun | 0=>10| 1=>3| 2=> -10| 3=> -3| 5=> -4| 6=>4| _=>0)), (16065, (fun | 0=> -14| 1=>17| 2=> -14| 3=>17| 4=>10| 5=>5| 6=>5| 7=>30| _=>0))]
  | 24 => [(234, (fun | 1=> -16| 2=> -4| 3=> -3| 4=> -30| 5=>16| 6=>4| 7=>3| 8=>30| _=>0)), (393, (fun | 1=>1| 2=>23| 3=>30| 4=> -6| 5=> -1| 6=> -23| 7=> -30| 8=>6| _=>0))]
  | 25 => [(1566, (fun | 0=> -2| 1=>1| 2=>18| 3=> -6| 4=> -2| 5=> -1| 6=> -30| 7=> -18| _=>0))]
  | 26 => [(15, (fun | 0=> -3| 1=>28| 2=>1| 3=> -9| 4=> -20| 5=>30| 6=> -24| _=>0)), (739, (fun | 0=> -7| 1=> -1| 2=>18| 3=>30| 4=> -17| 5=> -19| 6=> -20| _=>0)), (1598, (fun | 0=> -26| 1=> -30| 2=>27| 3=> -5| 4=>16| 5=>26| 6=> -9| _=>0))]
  | 27 => [(40, (fun | 1=>4| 3=> -2| 4=> -1| 5=> -4| 7=>2| 8=>1| 9=>4| 10=>12| 11=> -30| 14=>7| 15=>2| 16=> -7| 17=> -2| 19=> -4| 20=> -12| 21=>30| _=>0)), (6, (fun | 1=> -7| 2=>2| 3=> -3| 4=> -29| 5=>7| 6=> -2| 7=>3| 8=>29| 9=> -30| 10=> -30| 11=> -12| 14=>22| 15=> -28| 16=> -22| 17=>28| 19=>30| 20=>30| 21=>12| _=>0)), (50, (fun | 0=> -21| 1=>19| 2=> -9| 3=> -24| 4=>20| 5=>19| 6=> -9| 7=> -24| 8=>20| 9=> -6| 10=>14| 11=>1| 12=>28| 13=> -19| 14=> -7| 15=> -30| 16=> -7| 17=> -30| 18=>19| 19=> -6| 20=>14| 21=>1| _=>0)), (27, (fun | 1=>22| 2=> -27| 3=> -8| 4=>11| 5=> -22| 6=>27| 7=>8| 8=> -11| 9=> -30| 10=> -1| 11=>1| 14=>5| 15=>19| 16=> -5| 17=> -19| 19=>30| 20=>1| 21=> -1| _=>0)), (49, (fun | 0=>6| 1=>4| 2=> -16| 3=>13| 5=>4| 6=> -16| 7=>13| 9=>4| 10=> -30| 12=>3| 13=>17| 14=>21| 15=> -25| 16=>21| 17=> -25| 18=>11| 19=>4| 20=> -30| _=>0)), (126, (fun | 1=> -7| 2=>30| 3=> -18| 4=>21| 5=>7| 6=> -30| 7=>18| 8=> -21| 9=> -16| 10=> -7| 11=> -7| 14=> -7| 15=>7| 16=>7| 17=> -7| 19=>16| 20=>7| 21=>7| _=>0)), (219, (fun | 0=>8| 1=>4| 2=> -19| 3=>4| 5=>4| 6=> -19| 7=>4| 9=> -2| 10=>13| 11=> -2| 12=> -4| 13=>30| 14=> -13| 15=> -8| 16=> -13| 17=> -8| 18=> -24| 19=> -2| 20=>13| 21=> -2| _=>0)), (83, (fun | 1=>30| 2=>15| 3=>29| 5=> -30| 6=> -15| 7=> -29| 9=> -2| 10=> -14| 11=> -7| 14=> -15| 15=> -1| 16=>15| 17=>1| 19=>2| 20=>14| 21=>7| _=>0)), (261, (fun | 1=>9| 2=>9| 3=> -14| 4=> -30| 5=> -9| 6=> -9| 7=>14| 8=>30| 9=> -14| 10=>25| 11=>5| 14=> -23| 15=> -1| 16=>23| 17=>1| 19=>14| 20=> -25| 21=> -5| _=>0)), (619, (fun | 0=> -2| 1=> -13| 2=> -3| 3=>3| 5=> -13| 6=> -3| 7=>3| 9=>30| 10=>5| 11=> -1| 12=> -1| 13=>2| 14=> -12| 15=> -5| 16=> -12| 17=> -5| 18=>18| 19=>30| 20=>5| 21=> -1| _=>0)), (1068, (fun | 0=> -1| 1=> -10| 2=> -14| 3=>7| 4=> -5| 5=> -10| 6=> -14| 7=>7| 8=> -5| 9=>2| 10=>7| 11=>7| 12=>30| 13=> -15| 14=>10| 15=>5| 16=>10| 17=>5| 18=> -12| 19=>2| 20=>7| 21=>7| _=>0)), (919, (fun | 1=>2| 2=>18| 3=>16| 4=> -2| 5=> -2| 6=> -18| 7=> -16| 8=>2| 9=> -11| 10=>19| 11=>14| 14=>30| 15=>9| 16=> -30| 17=> -9| 19=>11| 20=> -19| 21=> -14| _=>0)), (1337, (fun | 0=> -6| 1=>7| 2=>2| 3=>13| 4=> -6| 5=>7| 6=>2| 7=>13| 8=> -6| 9=> -8| 10=> -19| 11=>12| 12=>26| 13=>2| 14=> -30| 15=>6| 16=> -30| 17=>6| 18=>8| 19=> -8| 20=> -19| 21=>12| _=>0)), (1733, (fun | 1=>17| 2=> -28| 3=> -30| 4=> -10| 5=>17| 6=> -28| 7=> -30| 8=> -10| 9=>10| 10=> -10| 11=>12| 12=> -6| 13=>9| 14=>4| 15=>28| 16=>4| 17=>28| 18=>16| 19=>10| 20=> -10| 21=>12| _=>0)), (3156, (fun | 0=> -1| 1=>11| 2=> -12| 3=>8| 4=>16| 5=>11| 6=> -12| 7=>8| 8=>16| 9=>9| 10=> -12| 11=> -26| 12=> -7| 13=> -30| 14=> -8| 15=>9| 16=> -8| 17=>9| 18=> -19| 19=>9| 20=> -12| 21=> -26| _=>0))]
  | 28 => [(1962, (fun | 0=>4| 1=>30| 2=> -28| 3=> -28| 4=>5| 5=> -28| 6=>5| 7=>5| 8=> -28| 9=>30| 10=> -28| 11=> -28| 12=>5| 13=> -28| 14=>5| 15=>5| 16=> -28| _=>0))]
  | 29 => [(3620, (fun | 0=> -11| 1=> -28| 2=>30| 3=> -6| 4=> -6| 5=>3| 6=>14| 7=>20| 8=>2| 9=> -15| 10=>2| 11=> -15| 12=>1| 13=> -20| _=>0)), (8995, (fun | 0=> -1| 1=>10| 2=> -5| 3=>23| 4=>23| 5=>12| 6=> -30| 7=>15| 8=>5| 9=> -21| 10=>5| 11=> -21| 12=>4| 13=> -6| _=>0))]
  | 30 => [(415, (fun | 0=>15| 1=> -22| 2=> -20| 3=> -24| 4=>15| 5=>29| 6=>1| 7=>18| 8=>16| 9=> -30| 10=>22| 11=>24| _=>0)), (1458, (fun | 0=>30| 1=> -17| 2=> -14| 3=>7| 4=> -6| 5=> -9| 6=> -18| 7=> -4| 8=>4| 9=>14| 10=> -12| 11=>5| _=>0)), (8383, (fun | 0=> -8| 1=> -14| 2=>4| 3=>26| 4=>30| 5=>5| 6=> -1| 7=>8| 8=> -6| 9=> -11| 10=> -24| 11=>4| _=>0)), (8517, (fun | 0=> -8| 1=>9| 2=> -5| 3=> -10| 4=>3| 5=> -12| 6=> -1| 7=>30| 8=> -3| 9=>17| 10=> -7| 11=>19| _=>0)), (15146, (fun | 0=> -9| 1=> -10| 2=>8| 3=>5| 4=> -13| 5=>30| 6=> -6| 7=>13| 8=>17| 9=>20| 10=> -5| 11=> -11| _=>0)), (16731, (fun | 0=> -10| 1=> -25| 3=>13| 4=> -5| 5=> -23| 6=>30| 7=> -2| 8=>27| 9=>7| 10=>12| 11=>8| _=>0))]
  | 31 => [(2716, (fun | 0=>23| 1=> -17| 2=> -29| 3=>30| 4=> -5| 5=>22| 6=> -13| 7=> -6| 8=> -18| 9=>30| 10=>7| 11=> -24| _=>0)), (64197, (fun | 0=> -9| 1=>10| 2=>10| 3=>3| 4=> -9| 5=>10| 6=>10| 7=>3| 8=> -9| 9=>10| 10=>10| 11=>3| _=>0))]
  | 32 => [(1301, (fun | 0=>10| 1=>23| 2=>23| 3=> -19| 4=> -10| 5=>30| 6=> -12| 7=> -19| 8=> -10| 9=>30| 10=> -12| _=>0)), (700, (fun | 1=>8| 2=> -8| 3=>11| 4=>12| 5=>30| 6=>6| 7=> -11| 8=> -12| 9=> -30| 10=> -6| _=>0)), (562, (fun | 0=> -9| 1=> -27| 2=> -27| 3=>3| 4=>5| 5=>30| 6=>10| 7=>3| 8=>5| 9=>30| 10=>10| _=>0)), (15690, (fun | 1=> -19| 2=>19| 3=>22| 4=> -19| 5=> -2| 6=>30| 7=> -22| 8=>19| 9=>2| 10=> -30| _=>0))]
  | 33 => [(12963, (fun | 0=> -7| 1=> -24| 2=>2| 3=> -7| 4=> -24| 5=>2| 6=>15| 7=>26| 8=>26| 9=>30| _=>0))]
  | 34 => [(681, (fun | 0=>78| 1=> -60| 2=>78| 3=> -60| 4=> -95| 5=>41| 6=>41| 7=> -200| _=>0)), (3705, (fun | 0=> -38| 1=> -160| 2=> -38| 3=> -160| 4=>151| 5=>200| 6=>200| 7=>76| _=>0)), (71003, (fun | 0=>84| 1=> -51| 2=> -84| 3=>51| 5=>200| 6=> -200| _=>0)), (1179624, (fun | 0=> -4| 1=>47| 2=> -4| 3=>47| 4=> -100| 5=>66| 6=>66| 7=>44| _=>0))]
  | 35 => [(6374, (fun | 1=>129| 2=> -89| 3=> -200| 4=>77| 5=> -129| 6=>89| 7=>200| 8=> -77| _=>0))]
  | 36 => [(1151, (fun | 0=> -46| 1=> -29| 2=>200| 3=> -87| 4=> -27| 5=> -84| 6=> -40| _=>0)), (9464, (fun | 0=> -200| 1=> -94| 2=>68| 3=>87| 4=>21| 5=>181| 6=>56| _=>0)), (18390, (fun | 0=> -25| 1=>61| 2=> -24| 3=> -200| 4=>92| 5=>77| 6=>73| _=>0))]
  | 37 => [(206, (fun | 0=> -72| 1=>38| 2=> -198| 3=> -24| 4=> -16| 5=>38| 6=> -198| 7=> -24| 8=> -16| 9=>200| 10=>1| 11=>54| 13=>17| 14=>110| 15=> -64| 16=>110| 17=> -64| 18=>19| 19=>200| 20=>1| 21=>54| _=>0)), (200, (fun | 0=> -96| 1=>165| 2=>61| 3=> -71| 4=>8| 5=>165| 6=>61| 7=> -71| 8=>8| 9=> -32| 10=> -3| 11=> -60| 12=> -200| 13=> -153| 14=>83| 15=> -40| 16=>83| 17=> -40| 18=>6| 19=> -32| 20=> -3| 21=> -60| _=>0)), (1686, (fun | 0=> -200| 1=>15| 2=>56| 3=>14| 4=>132| 5=>15| 6=>56| 7=>14| 8=>132| 9=>36| 10=>93| 11=>25| 12=>26| 13=>89| 14=> -87| 15=> -107| 16=> -87| 17=> -107| 18=> -96| 19=>36| 20=>93| 21=>25| _=>0)), (1645, (fun | 0=> -57| 1=> -72| 2=>89| 3=>114| 4=>22| 5=> -72| 6=>89| 7=>114| 8=>22| 9=> -10| 10=> -78| 11=> -4| 12=> -41| 13=>136| 14=>200| 15=> -19| 16=>200| 17=> -19| 18=> -65| 19=> -10| 20=> -78| 21=> -4| _=>0)), (5855, (fun | 0=> -27| 1=> -9| 2=>36| 3=> -17| 4=> -10| 5=> -9| 6=>36| 7=> -17| 8=> -10| 9=> -35| 10=> -17| 11=>153| 12=>154| 13=> -200| 14=>49| 15=> -28| 16=>49| 17=> -28| 18=> -85| 19=> -35| 20=> -17| 21=>153| _=>0)), (6286, (fun | 0=> -55| 1=>28| 2=>7| 3=>120| 4=>55| 5=>28| 6=>7| 7=>120| 8=>55| 9=>34| 10=> -177| 11=> -53| 12=>87| 13=> -112| 14=> -72| 15=> -79| 16=> -72| 17=> -79| 18=>200| 19=>34| 20=> -177| 21=> -53| _=>0)), (17471, (fun | 0=>31| 1=> -172| 2=>103| 3=>44| 4=> -31| 5=> -172| 6=>103| 7=>44| 8=> -31| 9=>127| 10=>159| 11=> -32| 12=> -104| 13=> -200| 14=>22| 15=> -40| 16=>22| 17=> -40| 18=>152| 19=>127| 20=>159| 21=> -32| _=>0)), (87580, (fun | 0=> -9| 1=> -15| 2=> -53| 3=>64| 4=>72| 5=> -15| 6=> -53| 7=>64| 8=>72| 9=>39| 11=> -114| 12=>28| 13=> -143| 15=>96| 17=>96| 18=> -200| 19=>39| 21=> -114| _=>0))]
  | 38 => [(341, (fun | 1=>200| 2=> -145| 3=> -145| 4=> -60| 5=> -145| 6=> -60| 7=> -60| 8=>67| 9=> -200| 10=>145| 11=>145| 12=>60| 13=>145| 14=>60| 15=>60| 16=> -67| _=>0))]
  | 39 => [(5033, (fun | 0=> -61| 1=>155| 2=> -200| 3=> -29| 4=> -29| 5=>41| 6=>76| 7=>79| 8=>77| 9=>83| 10=>77| 11=>83| 12=>51| 13=>176| _=>0)), (52723, (fun | 0=>9| 1=>65| 2=> -141| 3=>162| 4=>162| 5=> -56| 6=>99| 7=>76| 8=> -200| 9=> -139| 10=> -200| 11=> -139| 12=>26| 13=>74| _=>0)), (167074, (fun | 0=> -6| 1=>63| 2=> -12| 3=>73| 4=>73| 5=>3| 6=> -182| 7=>141| 8=>192| 9=> -200| 10=>192| 11=> -200| 12=>11| 13=> -16| _=>0))]
  | 40 => [(1652, (fun | 0=> -35| 1=> -46| 2=> -67| 3=>96| 4=>199| 5=>37| 6=> -58| 7=>102| 8=>66| 9=> -200| 10=> -96| 11=>63| _=>0)), (19158, (fun | 0=>80| 1=>200| 2=> -75| 3=> -77| 4=> -45| 5=> -70| 6=> -115| 7=> -42| 8=> -4| 9=> -135| 10=> -15| 11=> -75| _=>0)), (263814, (fun | 0=> -15| 1=>58| 2=>15| 3=> -61| 4=> -62| 5=>38| 6=> -52| 7=>200| 8=> -11| 9=>77| 10=> -108| 11=>36| _=>0)), (165037, (fun | 0=>172| 1=> -113| 2=> -22| 3=>112| 4=> -95| 5=> -200| 6=>75| 7=>19| 8=> -163| 9=> -47| 10=> -171| 11=>35| _=>0)), (822641, (fun | 0=> -3| 1=>59| 2=> -199| 3=> -87| 4=>43| 5=> -62| 6=>200| 7=>68| 8=>9| 9=>13| 10=>75| 11=>90| _=>0))]
  | 41 => [(153359, (fun | 0=>37| 1=>91| 2=> -172| 3=>105| 4=>105| 5=> -116| 6=>136| 7=>145| 8=> -200| 9=> -200| 10=>7| _=>0))]
  | 42 => [(14996, (fun | 0=> -105| 1=> -61| 2=>186| 3=> -30| 4=> -27| 5=> -167| 6=>200| 7=> -8| 8=>133| 9=> -139| 10=> -19| 11=>37| _=>0)), (244993, (fun | 0=> -1| 1=> -51| 2=> -51| 3=>100| 4=> -1| 5=> -51| 6=> -51| 7=>100| 8=> -1| 9=> -51| 10=> -51| 11=>100| _=>0))]
  | 43 => [(35892, (fun | 1=>10| 2=> -10| 3=> -32| 4=>1| 5=>7| 6=>50| 7=>32| 8=> -1| 9=> -7| 10=> -50| _=>0)), (3328, (fun | 1=> -166| 2=>166| 3=> -37| 4=>200| 5=> -67| 6=>14| 7=>37| 8=> -200| 9=>67| 10=> -14| _=>0)), (2450, (fun | 0=> -200| 1=>121| 2=>121| 3=> -29| 4=>54| 5=> -164| 6=>135| 7=> -29| 8=>54| 9=> -164| 10=>135| _=>0)), (6379, (fun | 0=>200| 1=> -85| 2=> -85| 3=>57| 4=> -97| 5=> -174| 6=>64| 7=>57| 8=> -97| 9=> -174| 10=>64| _=>0)), (134196, (fun | 1=>8| 2=> -8| 3=> -55| 4=>68| 5=>200| 6=> -66| 7=>55| 8=> -68| 9=> -200| 10=>66| _=>0)), (111368, (fun | 0=> -161| 1=> -200| 2=> -200| 3=>83| 4=>13| 5=>96| 6=>189| 7=>83| 8=>13| 9=>96| 10=>189| _=>0)), (499253, (fun | 1=>36| 2=> -36| 3=> -200| 4=> -28| 5=> -87| 6=> -122| 7=>200| 8=>28| 9=>87| 10=>122| _=>0)), (606237, (fun | 1=> -200| 2=>200| 3=> -42| 4=> -157| 5=>52| 6=>9| 7=>42| 8=>157| 9=> -52| 10=> -9| _=>0))]
  | 44 => [(17968, (fun | 0=>124| 1=>82| 2=>22| 3=>124| 4=>82| 5=>22| 6=> -200| 7=> -92| 8=> -92| 9=> -149| _=>0)), (54824, (fun | 0=> -75| 1=>188| 2=> -195| 3=> -75| 4=>188| 5=> -195| 6=>103| 7=>68| 8=>68| 9=> -200| _=>0))]
  | 45 => [(111, (fun | 0=> -51| 1=> -80| 2=>51| 3=>80| 5=>3| 6=> -3| _=>0)), (1853, (fun | 0=>5| 1=> -9| 2=>5| 3=> -9| 4=>49| 5=> -80| 6=> -80| 7=>24| _=>0)), (7559, (fun | 0=> -19| 1=>9| 2=>19| 3=> -9| 5=> -80| 6=>80| _=>0))]
  | 46 => [(293, (fun | 0=> -8| 1=> -61| 2=>7| 3=>80| 4=> -3| 5=>2| 6=> -18| _=>0))]
  | 47 => [(11, (fun | 0=>80| 1=> -48| 2=> -28| 3=> -6| 4=> -34| 5=> -48| 6=> -28| 7=> -6| 8=> -34| 9=>7| 10=> -5| 11=> -22| 12=>5| 13=>60| 14=>40| 15=>30| 16=>40| 17=>30| 18=>28| 19=>7| 20=> -5| 21=> -22| _=>0)), (38, (fun | 1=>25| 2=> -24| 3=>16| 4=> -80| 5=> -25| 6=>24| 7=> -16| 8=>80| 9=> -4| 10=>11| 11=>9| 14=> -5| 15=> -15| 16=>5| 17=>15| 19=>4| 20=> -11| 21=> -9| _=>0)), (17, (fun | 1=>19| 2=>60| 3=>25| 4=> -12| 5=> -19| 6=> -60| 7=> -25| 8=>12| 9=> -58| 10=> -80| 11=> -45| 14=>16| 15=> -49| 16=> -16| 17=>49| 19=>58| 20=>80| 21=>45| _=>0)), (194, (fun | 0=> -18| 1=>17| 2=> -4| 3=>26| 4=> -25| 5=>17| 6=> -4| 7=>26| 8=> -25| 9=>4| 10=> -15| 11=>36| 12=> -32| 13=>80| 14=> -26| 15=>7| 16=> -26| 17=>7| 18=> -6| 19=>4| 20=> -15| 21=>36| _=>0)), (74, (fun | 0=> -9| 1=> -42| 2=> -24| 3=>34| 4=> -31| 5=> -42| 6=> -24| 7=>34| 8=> -31| 9=>8| 10=>52| 11=>80| 12=>61| 13=> -44| 14=>25| 15=> -10| 16=>25| 17=> -10| 18=> -58| 19=>8| 20=>52| 21=>80| _=>0)), (220, (fun | 1=>41| 2=>17| 3=> -80| 4=>7| 5=> -41| 6=> -17| 7=>80| 8=> -7| 9=> -31| 10=>48| 11=> -6| 14=> -1| 15=> -42| 16=>1| 17=>42| 19=>31| 20=> -48| 21=>6| _=>0)), (339, (fun | 0=> -10| 1=> -60| 2=>46| 3=>10| 4=>21| 5=> -60| 6=>46| 7=>10| 8=>21| 9=>48| 10=>64| 11=> -12| 12=> -80| 13=>14| 14=> -29| 16=> -29| 18=>15| 19=>48| 20=>64| 21=> -12| _=>0)), (2272, (fun | 0=> -3| 1=>4| 2=> -20| 3=>17| 4=>14| 5=>4| 6=> -20| 7=>17| 8=>14| 9=> -4| 10=>8| 11=> -27| 12=> -11| 13=> -5| 14=> -11| 15=>51| 16=> -11| 17=>51| 18=> -80| 19=> -4| 20=>8| 21=> -27| _=>0))]
  | 48 => [(188, (fun | 2=> -56| 3=>80| 4=> -13| 5=> -24| 6=>44| 7=> -31| 10=>56| 11=> -80| 12=>13| 13=>24| 14=> -44| 15=>31| _=>0)), (1380, (fun | 1=> -80| 2=>23| 3=>23| 4=>5| 5=>23| 6=>5| 7=>5| 8=> -8| 9=>80| 10=> -23| 11=> -23| 12=> -5| 13=> -23| 14=> -5| 15=> -5| 16=>8| _=>0))]
  | 49 => [(3853, (fun | 0=> -14| 2=>16| 3=>27| 4=>27| 5=>11| 6=> -7| 7=> -80| 8=>7| 9=> -16| 10=>7| 11=> -16| 12=>25| 13=> -9| _=>0)), (8263, (fun | 0=> -2| 1=>27| 2=>14| 3=> -58| 4=> -58| 5=>22| 6=>2| 7=> -80| 8=> -7| 9=>73| 10=> -7| 11=>73| 12=> -48| 13=>14| _=>0)), (45376, (fun | 0=> -5| 1=> -15| 2=> -14| 3=>18| 4=>18| 5=> -10| 6=>73| 7=> -9| 8=> -80| 9=>15| 10=> -80| 11=>15| 12=>23| 13=> -10| _=>0))]
  | 50 => [(605, (fun | 0=> -48| 1=> -26| 2=>15| 3=>13| 4=>44| 5=>8| 6=>18| 7=>78| 8=>32| 9=> -30| 10=>26| 11=> -80| _=>0)), (958, (fun | 0=> -29| 1=> -11| 2=>62| 3=>54| 4=> -58| 5=> -38| 6=>30| 7=>2| 8=> -46| 9=> -80| 10=>39| 11=>39| _=>0)), (2516, (fun | 0=> -78| 1=>80| 2=>24| 3=> -22| 4=>11| 5=>44| 6=> -9| 7=>22| 8=>19| 9=> -1| 10=> -13| 11=>54| _=>0)), (5059, (fun | 0=> -35| 1=> -9| 2=>40| 3=>32| 4=>4| 5=>5| 6=>52| 7=> -28| 8=> -25| 9=>80| 10=> -11| 11=> -20| _=>0)), (9885, (fun | 0=>21| 1=> -16| 2=>8| 3=>10| 4=> -31| 5=>5| 6=> -10| 7=>80| 8=> -26| 9=>23| 10=> -55| 11=>18| _=>0)), (31286, (fun | 0=> -5| 1=> -6| 2=> -76| 3=>10| 4=>27| 5=> -5| 6=>80| 7=>23| 8=> -8| 9=> -2| 10=>12| 11=>48| _=>0))]
  | 51 => [(37, (fun | 0=> -79| 1=>80| 2=> -50| 3=>52| 4=>52| 5=>11| 6=> -59| 7=>79| 8=>19| 9=>19| 10=> -73| _=>0)), (170, (fun | 0=> -48| 1=> -36| 2=> -46| 3=> -55| 4=> -55| 5=>45| 6=>38| 7=>80| 8=>34| 9=>34| 10=>46| _=>0)), (1725, (fun | 0=> -1| 1=> -25| 2=> -64| 3=>66| 4=>66| 5=>8| 6=>63| 7=>40| 8=> -80| 9=> -80| 10=>63| _=>0))]
  | 52 => [(27, (fun | 0=> -10| 1=> -44| 2=>28| 3=> -6| 4=> -26| 5=> -80| 6=> -15| 7=>13| 8=>36| 9=>59| 10=>52| 11=> -7| _=>0)), (1861897, (fun | 1=>1| 2=> -1| 5=> -1| 6=>1| 9=>1| 10=> -1| _=>0)), (2482, (fun | 0=> -5| 1=> -42| 2=> -42| 3=>80| 4=> -5| 5=> -42| 6=> -42| 7=>80| 8=> -5| 9=> -42| 10=> -42| 11=>80| _=>0)), (13986, (fun | 0=> -23| 1=> -42| 2=>11| 3=>2| 4=> -16| 5=> -1| 6=>80| 7=> -14| 8=>39| 9=> -38| 10=> -10| 11=>12| _=>0)), (16246, (fun | 0=> -33| 1=>17| 2=> -58| 3=>3| 4=>47| 5=> -22| 6=>18| 7=>5| 8=> -14| 9=> -35| 10=>80| 11=> -8| _=>0))]
  | 53 => [(391, (fun | 0=> -20| 1=> -36| 2=> -36| 3=>5| 4=>60| 5=>80| 6=> -45| 7=>5| 8=>60| 9=>80| 10=> -45| _=>0)), (2255, (fun | 0=> -80| 1=>28| 2=>28| 3=> -12| 4=>33| 5=> -17| 6=>8| 7=> -12| 8=>33| 9=> -17| 10=>8| _=>0)), (3254, (fun | 3=>13| 4=> -2| 5=>10| 6=> -80| 7=> -13| 8=>2| 9=> -10| 10=>80| _=>0)), (2784, (fun | 0=> -40| 1=> -80| 2=> -80| 3=>29| 4=>8| 5=> -7| 6=>75| 7=>29| 8=>8| 9=> -7| 10=>75| _=>0)), (9380, (fun | 3=>2| 4=> -37| 5=> -80| 6=> -9| 7=> -2| 8=>37| 9=>80| 10=>9| _=>0)), (18160, (fun | 1=>72| 2=> -72| 3=> -6| 4=>80| 5=> -37| 6=> -8| 7=>6| 8=> -80| 9=>37| 10=>8| _=>0)), (62986, (fun | 1=>10| 2=> -10| 3=>80| 4=> -1| 5=>1| 6=>13| 7=> -80| 8=>1| 9=> -1| 10=> -13| _=>0))]
  | 54 => [(345, (fun | 0=> -34| 2=>63| 3=> -34| 5=>63| 6=> -14| 7=>8| 8=>8| 9=> -80| _=>0)), (1504, (fun | 0=> -17| 1=>80| 2=> -28| 3=>17| 4=> -80| 5=>28| 7=>5| 8=> -5| _=>0)), (2135, (fun | 0=> -23| 1=> -73| 2=>32| 3=> -23| 4=> -73| 5=>32| 6=>19| 7=>64| 8=>64| 9=>80| _=>0)), (27348, (fun | 0=> -40| 1=> -11| 2=> -4| 3=>40| 4=>11| 5=>4| 7=>20| 8=> -20| _=>0)), (5936, (fun | 0=> -14| 1=>31| 2=> -45| 3=> -14| 4=>31| 5=> -45| 6=> -3| 7=>80| 8=>80| 9=> -43| _=>0))]
  | _ => []
section Cert_k1
private def k1_Qu_cb_r2_01 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>1620048388| 1=>4347534933| 2=> -1189690938| 3=>436717| 4=> -192532200| 5=>9798158325| 6=> -13715636525| 7=> -14310750| _=>0)| 1=>(match j with | 1=>66914920612| 2=>436717| 3=> -2681477706| 4=> -1110011784| 5=>2958849226| 6=> -52713368226| 7=>1002203898| _=>0)| 2=>(match j with | 2=>1620048388| 3=>4347534933| 4=> -192532200| 5=> -13715636525| 6=>9798158325| 7=> -14310750| _=>0)| 3=>(match j with | 3=>66914920612| 4=> -1110011784| 5=> -52713368226| 6=>2958849226| 7=>1002203898| _=>0)| 4=>(match j with | 4=>240972102| 5=>1334058600| 6=>1334058600| 7=>107141706| _=>0)| 5=>(match j with | 5=>122412483673| 6=> -81652948473| 7=> -444424800| _=>0)| 6=>(match j with | 6=>122412483673| 7=> -444424800| _=>0)| 7=>(match j with | 7=>130487418| _=>0)| _=>0
private lemma k1_hQeq_cb_r2_01 : ∀ i j : Fin 8, evalPairs (all_k_ws 0) i.val j.val = (symQ k1_Qu_cb_r2_01) i.val j.val := symQ_eq_of_upper (all_k_ws 0) k1_Qu_cb_r2_01 8 (by decide +kernel)
private def k1_Qu_deg_r2_00_0 (i j : Nat) : ℤ :=
  match i with | 1=>(match j with | 1=>1995179440| 2=> -1265425040| 3=> -4524325040| 4=>2551303940| 5=> -1995179440| 6=>1265425040| 7=>4524325040| 8=> -2551303940| _=>0)| 2=>(match j with | 2=>809225440| 3=>2885467840| 4=> -1613569780| 5=>1265425040| 6=> -809225440| 7=> -2885467840| 8=>1613569780| _=>0)| 3=>(match j with | 3=>10297817440| 4=> -5774423500| 5=>4524325040| 6=> -2885467840| 7=> -10297817440| 8=>5774423500| _=>0)| 4=>(match j with | 4=>3265587487| 5=> -2551303940| 6=>1613569780| 7=>5774423500| 8=> -3265587487| _=>0)| 5=>(match j with | 5=>1995179440| 6=> -1265425040| 7=> -4524325040| 8=>2551303940| _=>0)| 6=>(match j with | 6=>809225440| 7=>2885467840| 8=> -1613569780| _=>0)| 7=>(match j with | 7=>10297817440| 8=> -5774423500| _=>0)| 8=>(match j with | 8=>3265587487| _=>0)| _=>0
private lemma k1_hQeq_deg_r2_00_0 : ∀ i j : Fin 9, evalPairs (all_k_ws 1) i.val j.val = (symQ k1_Qu_deg_r2_00_0) i.val j.val := symQ_eq_of_upper (all_k_ws 1) k1_Qu_deg_r2_00_0 9 (by decide +kernel)
private def k1_Qu_deg_r2_01_0 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>525218256| 1=> -534944520| 2=>296651052| 3=>953173872| 4=> -1351950696| 5=> -53494452| 6=>2431566000| 7=> -1663191144| _=>0)| 1=>(match j with | 1=>544850900| 2=> -302144590| 3=> -970825240| 4=>1376986820| 5=>54485090| 6=> -2476595000| 7=>1693990980| _=>0)| 2=>(match j with | 2=>167552909| 3=>538366724| 4=> -763601782| 5=> -30214459| 6=>1373384500| 7=> -939394998| _=>0)| 3=>(match j with | 3=>1729834064| 4=> -2453540152| 5=> -97082524| 6=>4412842000| 7=> -3018383928| _=>0)| 4=>(match j with | 4=>3480021236| 5=>137698682| 6=> -6259031000| 7=>4281177204| _=>0)| 5=>(match j with | 5=>5448509| 6=> -247659500| 7=>169399098| _=>0)| 6=>(match j with | 6=>11257250000| 7=> -7699959000| _=>0)| 7=>(match j with | 7=>5266771956| _=>0)| _=>0
private lemma k1_hQeq_deg_r2_01_0 : ∀ i j : Fin 8, evalPairs (all_k_ws 2) i.val j.val = (symQ k1_Qu_deg_r2_01_0) i.val j.val := symQ_eq_of_upper (all_k_ws 2) k1_Qu_deg_r2_01_0 8 (by decide +kernel)
private def k1_Qu_deg_r2_01_1 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>571474866| 1=>15838717| 2=> -814638840| 3=>3455448401| 4=> -2121431948| 5=> -2163117910| 6=>86644968| _=>0)| 1=>(match j with | 1=>942387905| 2=> -1057822788| 3=> -102328438| 4=> -896609404| 5=>364908450| 6=>654221385| _=>0)| 2=>(match j with | 2=>3302467120| 3=> -8098030100| 4=>5894936136| 5=>4015243788| 6=> -1167581208| _=>0)| 3=>(match j with | 3=>32388145261| 4=> -19239244048| 5=> -17894033440| 6=>1493902983| _=>0)| 4=>(match j with | 4=>12410069972| 5=>10370186406| 6=> -1538231688| _=>0)| 5=>(match j with | 5=>10328929909| 6=> -490727688| _=>0)| 6=>(match j with | 6=>571204566| _=>0)| _=>0
private lemma k1_hQeq_deg_r2_01_1 : ∀ i j : Fin 7, evalPairs (all_k_ws 3) i.val j.val = (symQ k1_Qu_deg_r2_01_1) i.val j.val := symQ_eq_of_upper (all_k_ws 3) k1_Qu_deg_r2_01_1 7 (by decide +kernel)
private def k1_Qu_r1_0 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>2690216564| 1=> -47168258| 2=> -2119119090| 3=> -1998549384| 4=>713945844| 5=> -47168258| 6=> -2119119090| 7=> -1998549384| 8=>713945844| 9=>48011862| 10=>2377664272| 11=> -5401309620| 12=> -4436514060| 13=> -717676894| 14=>3063330014| 15=>3994438592| 16=>3063330014| 17=>3994438592| 18=> -4922731524| 19=>48011862| 20=>2377664272| 21=> -5401309620| _=>0)| 1=>(match j with | 1=>17063364472| 2=>1416675698| 3=> -8339979908| 4=> -536375869| 5=>5558712830| 6=> -978619182| 7=>402783466| 8=>5893367587| 9=> -10204232694| 10=> -7755629409| 11=>886934769| 12=>1296772450| 13=>6735133976| 14=> -7008956190| 15=>4878565238| 16=>3671644366| 17=>2351962578| 18=> -13792328191| 19=> -3653840454| 20=> -5322654777| 21=> -13521504481| _=>0)| 2=>(match j with | 2=>4561038339| 3=> -1952874799| 4=> -669173573| 5=> -978619182| 6=>727390393| 7=>2152838331| 8=> -1753403047| 9=> -5346398608| 10=> -5137680996| 11=>6786779304| 12=>5111424128| 13=>3049249768| 14=> -2204685238| 15=> -2905773737| 16=> -1681873934| 17=> -3779638103| 18=>4835160352| 19=>1811836040| 20=>345419884| 21=>5397918372| _=>0)| 3=>(match j with | 3=>11888490109| 4=>2707866138| 5=>402783466| 6=>2152838331| 7=>3430731893| 8=> -999376376| 9=>9452301404| 10=>2816466153| 11=> -4991081719| 12=> -2908463666| 13=> -5376445966| 14=>649112540| 15=> -3954156727| 16=> -6586053460| 17=> -1399686369| 18=>3801303789| 19=>409239148| 20=> -1880238891| 21=>5662619467| _=>0)| 4=>(match j with | 4=>7867800772| 5=>5893367587| 6=> -1753403047| 7=> -999376376| 8=>1382722550| 9=> -637344948| 10=> -1973548083| 11=> -17131541296| 12=> -8928652670| 13=> -200310974| 14=>6217303570| 15=>4476273729| 16=> -1506243274| 17=>6458583047| 18=> -12257462727| 19=> -302900420| 20=>1780287281| 21=> -6078102780| _=>0)| 5=>(match j with | 5=>17063364472| 6=>1416675698| 7=> -8339979908| 8=> -536375869| 9=> -3653840454| 10=> -5322654777| 11=> -13521504481| 12=>1296772450| 13=>6735133976| 14=>3671644366| 15=>2351962578| 16=> -7008956190| 17=>4878565238| 18=> -13792328191| 19=> -10204232694| 20=> -7755629409| 21=>886934769| _=>0)| 6=>(match j with | 6=>4561038339| 7=> -1952874799| 8=> -669173573| 9=>1811836040| 10=>345419884| 11=>5397918372| 12=>5111424128| 13=>3049249768| 14=> -1681873934| 15=> -3779638103| 16=> -2204685238| 17=> -2905773737| 18=>4835160352| 19=> -5346398608| 20=> -5137680996| 21=>6786779304| _=>0)| 7=>(match j with | 7=>11888490109| 8=>2707866138| 9=>409239148| 10=> -1880238891| 11=>5662619467| 12=> -2908463666| 13=> -5376445966| 14=> -6586053460| 15=> -1399686369| 16=>649112540| 17=> -3954156727| 18=>3801303789| 19=>9452301404| 20=>2816466153| 21=> -4991081719| _=>0)| 8=>(match j with | 8=>7867800772| 9=> -302900420| 10=>1780287281| 11=> -6078102780| 12=> -8928652670| 13=> -200310974| 14=> -1506243274| 15=>6458583047| 16=>6217303570| 17=>4476273729| 18=> -12257462727| 19=> -637344948| 20=> -1973548083| 21=> -17131541296| _=>0)| 9=>(match j with | 9=>13986381794| 10=>9574356686| 11=> -2364886430| 12=> -3763685048| 13=> -8137301994| 14=>1669893700| 15=> -2974768704| 16=> -1558735620| 17=> -772667024| 18=>6666570662| 19=>148171154| 20=> -178882538| 21=>3388735506| _=>0)| 10=>(match j with | 10=>11571260643| 11=> -2174067086| 12=> -6421577966| 13=> -5451781104| 14=>4018225136| 15=>2049015194| 16=>4872819268| 17=>2093104990| 18=>2196788139| 19=> -178882538| 20=>1515397967| 21=> -3903364558| _=>0)| 11=>(match j with | 11=>45283468077| 12=>26830208564| 13=>2208872042| 14=> -16683106052| 15=> -15753033388| 16=> -1602456944| 17=> -20112175268| 18=>35038351934| 19=>3388735506| 20=> -3903364558| 21=>23478604075| _=>0)| 12=>(match j with | 12=>25743769512| 13=>5680361308| 14=> -8898690592| 15=> -13401117704| 16=> -8898690592| 17=> -13401117704| 18=>22625635506| 19=> -3763685048| 20=> -6421577966| 21=>26830208564| _=>0)| 13=>(match j with | 13=>10025645390| 14=> -377476888| 15=>637378768| 16=> -377476888| 17=>637378768| 18=> -4323391424| 19=> -8137301994| 20=> -5451781104| 21=>2208872042| _=>0)| 14=>(match j with | 14=>12241275676| 15=>5058865362| 16=>1125845728| 17=>7672529502| 18=> -7741493610| 19=> -1558735620| 20=>4872819268| 21=> -1602456944| _=>0)| 15=>(match j with | 15=>11339309463| 16=>7672529502| 17=>10100374825| 18=> -19304333660| 19=> -772667024| 20=>2093104990| 21=> -20112175268| _=>0)| 16=>(match j with | 16=>12241275676| 17=>5058865362| 18=> -7741493610| 19=>1669893700| 20=>4018225136| 21=> -16683106052| _=>0)| 17=>(match j with | 17=>11339309463| 18=> -19304333660| 19=> -2974768704| 20=>2049015194| 21=> -15753033388| _=>0)| 18=>(match j with | 18=>42225087317| 19=>6666570662| 20=>2196788139| 21=>35038351934| _=>0)| 19=>(match j with | 19=>13986381794| 20=>9574356686| 21=> -2364886430| _=>0)| 20=>(match j with | 20=>11571260643| 21=> -2174067086| _=>0)| 21=>(match j with | 21=>45283468077| _=>0)| _=>0
private lemma k1_hQeq_r1_0 : ∀ i j : Fin 22, evalPairs (all_k_ws 4) i.val j.val = (symQ k1_Qu_r1_0) i.val j.val := symQ_eq_of_upper (all_k_ws 4) k1_Qu_r1_0 22 (by decide +kernel)
private def k1_Qu_r3_001_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>8339192225| 1=> -4746717920| 2=>7103814155| 3=> -27589292465| 4=> -27589292465| 5=> -7180374025| 6=>12796366940| 7=> -12029019665| 8=>2071627250| 9=>28718546350| 10=>2071627250| 11=>28718546350| 12=> -10533395445| 13=> -6935344330| _=>0)| 1=>(match j with | 1=>5791036048| 2=> -6010877592| 3=>16429537376| 4=>16429537376| 5=>4171487000| 6=> -9261949396| 7=>7888244956| 8=> -3428324340| 9=> -16713260500| 10=> -3428324340| 11=> -16713260500| 12=>5909576668| 13=>4744526112| _=>0)| 2=>(match j with | 2=>7304351293| 3=> -23964246779| 4=> -23964246779| 5=> -6170399175| 6=>12160503834| 7=> -10910150349| 8=>3197101660| 9=>24697547200| 10=>3197101660| 11=>24697547200| 12=> -8918135897| 13=> -6415431998| _=>0)| 3=>(match j with | 3=>110593156187| 4=>72299886887| 5=>23775288025| 6=> -42799971452| 7=>40041234497| 8=> -30938162360| 9=> -37078097350| 10=>16174162900| 11=> -153118307350| 12=>34828349541| 13=>23131980394| _=>0)| 4=>(match j with | 4=>110593156187| 5=>23775288025| 6=> -42799971452| 7=>40041234497| 8=>16174162900| 9=> -153118307350| 10=> -30938162360| 11=> -37078097350| 12=>34828349541| 13=>23131980394| _=>0)| 5=>(match j with | 5=>6184890325| 6=> -11072208050| 7=>10385901275| 8=> -1845184200| 9=> -24737813300| 10=> -1845184200| 11=> -24737813300| 12=>9067318175| 13=>5993371050| _=>0)| 6=>(match j with | 6=>20902581217| 7=> -19125129487| 8=>4619139105| 9=>44302870825| 10=>4619139105| 11=>44302870825| 12=> -16108207711| 13=> -11152476624| _=>0)| 7=>(match j with | 7=>17702449882| 8=> -3746365005| 9=> -41549122225| 10=> -3746365005| 11=> -41549122225| 12=>15165068446| 13=>10272616914| _=>0)| 8=>(match j with | 8=>31133389791| 9=> -63981199075| 10=> -26829046741| 11=>78783422925| 12=> -2554029365| 13=> -2303073260| _=>0)| 9=>(match j with | 9=>274763034325| 10=>78783422925| 11=> -76873965675| 12=> -36264738825| 13=> -23978509700| _=>0)| 10=>(match j with | 10=>31133389791| 11=> -63981199075| 12=> -2554029365| 13=> -2303073260| _=>0)| 11=>(match j with | 11=>274763034325| 12=> -36264738825| 13=> -23978509700| _=>0)| 12=>(match j with | 12=>13307335538| 13=>8737958842| _=>0)| 13=>(match j with | 13=>5973390628| _=>0)| _=>0
private lemma k1_hQeq_r3_001_000 : ∀ i j : Fin 14, evalPairs (all_k_ws 5) i.val j.val = (symQ k1_Qu_r3_001_000) i.val j.val := symQ_eq_of_upper (all_k_ws 5) k1_Qu_r3_001_000 14 (by decide +kernel)
private def k1_Qu_r3_001_001 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>19125588138| 1=> -11275645897| 2=>29466664892| 3=>10543704809| 4=> -28739405187| 5=> -19925017989| 6=>26177614277| 7=> -13771088529| 8=>17951587813| 9=> -43856976718| 10=> -16730596142| 11=> -32599391449| _=>0)| 1=>(match j with | 1=>59339235019| 2=>24781294149| 3=> -60793664039| 4=> -14716736376| 5=>1108236359| 6=>6436746424| 7=>106962191906| 8=> -67629253214| 9=> -14854137977| 10=> -11994153674| 11=> -12268808322| _=>0)| 2=>(match j with | 2=>99783213400| 3=> -27712019961| 4=> -77364900951| 5=> -36282843037| 6=>56931424869| 7=>87050721901| 8=> -30941999839| 9=> -82847635040| 10=> -67709317462| 11=> -73467461321| _=>0)| 3=>(match j with | 3=>62384723250| 4=>17167197802| 5=>196276557| 6=> -8617663413| 7=> -110289327279| 8=>68960322311| 9=>18572594345| 10=>13547753864| 11=>14784903304| _=>0)| 4=>(match j with | 4=>67931783962| 5=>32172145371| 6=> -48369506263| 7=> -43073745723| 8=>7875647477| 9=>82143438479| 10=>44257930353| 11=>69516342530| _=>0)| 5=>(match j with | 5=>30405466012| 6=> -41706682816| 7=> -12441205682| 8=> -3883362738| 9=>64750133731| 10=>22092546983| 11=>37846358707| _=>0)| 6=>(match j with | 6=>59563086770| 7=>33773048804| 8=> -4121715112| 9=> -93644774161| 10=> -34332564818| 11=> -55353808313| _=>0)| 7=>(match j with | 7=>261077593485| 8=> -151337180499| 9=> -20621578990| 10=> -74726795254| 11=> -24202338066| _=>0)| 8=>(match j with | 8=>94610066579| 9=> -9574798470| 10=>29925060368| 11=> -2777400260| _=>0)| 9=>(match j with | 9=>179396726363| 10=>30205451472| 11=>104778311232| _=>0)| 10=>(match j with | 10=>58628678767| 11=>34618516633| _=>0)| 11=>(match j with | 11=>78193504683| _=>0)| _=>0
private lemma k1_hQeq_r3_001_001 : ∀ i j : Fin 12, evalPairs (all_k_ws 6) i.val j.val = (symQ k1_Qu_r3_001_001) i.val j.val := symQ_eq_of_upper (all_k_ws 6) k1_Qu_r3_001_001 12 (by decide +kernel)
private def k1_Qu_r3_012_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>34155790810| 1=> -5640866520| 2=> -2657201963| 3=>36172732206| 4=> -8343338781| 5=>5983467501| 6=> -47298407366| 7=> -4070410415| 8=> -6017829471| 9=>8565497266| 10=> -47711754916| 11=> -2119327207| _=>0)| 1=>(match j with | 1=>40571322006| 2=>36653856188| 3=> -16169598752| 4=> -17975105430| 5=>44934699822| 6=>24450309490| 7=> -28681598070| 8=> -20735906074| 9=>41384051042| 10=>24804628714| 11=> -31655040178| _=>0)| 2=>(match j with | 2=>44716809691| 3=> -14865411078| 4=> -23753868804| 5=>41038763357| 6=>21488538494| 7=> -33731426713| 8=> -17947681046| 9=>48266809282| 10=>20620462236| 11=> -27909399209| _=>0)| 3=>(match j with | 3=>44406352104| 4=> -3609816888| 5=> -4984478570| 6=> -56424844384| 7=>6470281466| 8=> -2515782880| 9=> -3900525300| 10=> -56665993912| 11=>7191932374| _=>0)| 4=>(match j with | 4=>16234030885| 5=> -23911860672| 6=>2625592762| 7=>18879424386| 8=>11807785229| 9=> -28982263482| 10=>3243407778| 11=>14713387086| _=>0)| 5=>(match j with | 5=>54410464917| 6=>10661328352| 7=> -34250168109| 8=> -26394346810| 9=>50764511252| 10=>10990435330| 11=> -37271590321| _=>0)| 6=>(match j with | 6=>73813444278| 7=> -9087956256| 8=>215244662| 9=>8143325282| 10=>74235814998| 11=> -10993436360| _=>0)| 7=>(match j with | 7=>27599247841| 8=>15144737668| 9=> -38732078884| 10=> -8525031938| 11=>23999036637| _=>0)| 8=>(match j with | 8=>13904066493| 9=> -23912406530| 10=>11202318| 11=>17354039796| _=>0)| 9=>(match j with | 9=>56876946562| 10=>7352315070| 11=> -33873632816| _=>0)| 10=>(match j with | 10=>74790472118| 11=> -11315211150| _=>0)| 11=>(match j with | 11=>26877596933| _=>0)| _=>0
private lemma k1_hQeq_r3_012_000 : ∀ i j : Fin 12, evalPairs (all_k_ws 7) i.val j.val = (symQ k1_Qu_r3_012_000) i.val j.val := symQ_eq_of_upper (all_k_ws 7) k1_Qu_r3_012_000 12 (by decide +kernel)
private def k1_Qu_r3_012_001 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>3465085152| 1=>2512543584| 2=>2512543584| 3=> -6990070104| 4=>2014792776| 5=>16781655960| 6=> -4868079456| 7=> -6990070104| 8=>2014792776| 9=>16781655960| 10=> -4868079456| _=>0)| 1=>(match j with | 1=>154000810603| 2=> -149928434347| 3=> -55723202898| 4=>131615029687| 5=> -5462880250| 6=> -34857563002| 7=>45866224482| 8=> -128864067943| 9=>27649734250| 10=>27909697978| _=>0)| 2=>(match j with | 2=>154000810603| 3=>45866224482| 4=> -128864067943| 5=>27649734250| 6=>27909697978| 7=> -55723202898| 8=>131615029687| 9=> -5462880250| 10=> -34857563002| _=>0)| 3=>(match j with | 3=>33718854070| 4=> -46137941102| 5=> -24569497370| 6=>22507252424| 7=> -5333930218| 8=>37897456106| 9=> -44541984562| 10=> -2793552056| _=>0)| 4=>(match j with | 4=>113727063914| 5=> -1355297424| 6=> -28465122332| 7=>37897456106| 8=> -111315903614| 9=>21728034708| 10=>22759385708| _=>0)| 5=>(match j with | 5=>96249598994| 6=> -16663062876| 7=> -44541984562| 8=>21728034708| 9=>77083303930| 10=> -31050852852| _=>0)| 6=>(match j with | 6=>15166613744| 7=> -2793552056| 8=>22759385708| 9=> -31050852852| 10=> -1459150832| _=>0)| 7=>(match j with | 7=>33718854070| 8=> -46137941102| 9=> -24569497370| 10=>22507252424| _=>0)| 8=>(match j with | 8=>113727063914| 9=> -1355297424| 10=> -28465122332| _=>0)| 9=>(match j with | 9=>96249598994| 10=> -16663062876| _=>0)| 10=>(match j with | 10=>15166613744| _=>0)| _=>0
private lemma k1_hQeq_r3_012_001 : ∀ i j : Fin 11, evalPairs (all_k_ws 8) i.val j.val = (symQ k1_Qu_r3_012_001) i.val j.val := symQ_eq_of_upper (all_k_ws 8) k1_Qu_r3_012_001 11 (by decide +kernel)
private def k1_Qu_r3_012_011 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>7526457232| 1=> -10950146424| 2=>5093091360| 3=>7526457232| 4=> -10950146424| 5=>5093091360| 6=>2178711304| 7=> -3734933664| 8=> -3734933664| 9=>14147476000| _=>0)| 1=>(match j with | 1=>15931228068| 2=> -7409873520| 3=> -10950146424| 4=>15931228068| 5=> -7409873520| 6=> -3169779228| 7=>5433907248| 8=>5433907248| 9=> -20582982000| _=>0)| 2=>(match j with | 2=>3446452800| 3=>5093091360| 4=> -7409873520| 5=>3446452800| 6=>1474315920| 7=> -2527398720| 8=> -2527398720| 9=>9573480000| _=>0)| 3=>(match j with | 3=>7526457232| 4=> -10950146424| 5=>5093091360| 6=>2178711304| 7=> -3734933664| 8=> -3734933664| 9=>14147476000| _=>0)| 4=>(match j with | 4=>15931228068| 5=> -7409873520| 6=> -3169779228| 7=>5433907248| 8=>5433907248| 9=> -20582982000| _=>0)| 5=>(match j with | 5=>3446452800| 6=>1474315920| 7=> -2527398720| 8=> -2527398720| 9=>9573480000| _=>0)| 6=>(match j with | 6=>630679588| 7=> -1081165008| 8=> -1081165008| 9=>4095322000| _=>0)| 7=>(match j with | 7=>1853425728| 8=>1853425728| 9=> -7020552000| _=>0)| 8=>(match j with | 8=>1853425728| 9=> -7020552000| _=>0)| 9=>(match j with | 9=>26593000000| _=>0)| _=>0
private lemma k1_hQeq_r3_012_011 : ∀ i j : Fin 10, evalPairs (all_k_ws 9) i.val j.val = (symQ k1_Qu_r3_012_011) i.val j.val := symQ_eq_of_upper (all_k_ws 9) k1_Qu_r3_012_011 10 (by decide +kernel)
private def k1_c_floor (r3 : Fin 3) (r4 : Fin 3) : ℤ :=
  match r3, r4 with | 1,1=>1138309| _,_=>0
private lemma hnn_k1_c_floor : ∀ (r3 : Fin 3) (r4 : Fin 3), 0 ≤ k1_c_floor r3 r4 := by decide +kernel
private def k1_c_q0ab01 (re : Fin 3) (rae : Bool) (rbe : Bool) : ℤ :=
  match re, rae, rbe with | 0,false,true=>1099397120| 2,false,true=>659865682| _,_,_=>0
private lemma hnn_k1_c_q0ab01 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool), 0 ≤ k1_c_q0ab01 re rae rbe := by decide +kernel
private def k1_c_q3aab01 (re : Fin 3) (rae : Bool) (rbe : Bool) : ℤ :=
  match re, rae, rbe with | 0,false,false=>594136951| 0,false,true=>201976588| 2,false,true=>2695916030| 2,true,true=>6539113047| _,_,_=>0
private lemma hnn_k1_c_q3aab01 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool), 0 ≤ k1_c_q3aab01 re rae rbe := by decide +kernel
private def k1_c_cb01 (r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool) : ℤ :=
  match r2, r3, rac, rad, rbc, rbd, rcd with | 0,1,false,false,true,false,false=>179324836960| 0,1,false,false,true,false,true=>18185148768| 0,1,false,true,true,false,true=>85527878541| 0,2,false,false,false,true,true=>103507504053| 0,2,false,false,true,false,false=>439237613965| 0,2,false,false,true,false,true=>228270983429| 0,2,false,false,true,true,false=>406240174| 0,2,false,true,true,false,true=>207897184278| 0,2,false,true,true,true,false=>89739790946| 2,2,false,false,false,true,false=>50921645435| 2,2,false,false,true,true,false=>1384113752| 2,2,false,true,true,false,false=>1511073401| _,_,_,_,_,_,_=>0
private lemma hnn_k1_c_cb01 : ∀ (r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool), 0 ≤ k1_c_cb01 r2 r3 rac rad rbc rbd rcd := by decide +kernel
private def k1_c_q3aa_0 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 1,false,true,true=>357445| _,_,_,_=>0
private lemma hnn_k1_c_q3aa_0 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k1_c_q3aa_0 r2 rab rac rbc := by decide +kernel
private def k1_c_q3aa_1 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 1,true,true,false=>813681214| 2,true,true,false=>822036| _,_,_,_=>0
private lemma hnn_k1_c_q3aa_1 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k1_c_q3aa_1 r2 rab rac rbc := by decide +kernel
private def k1_de00s (g : CG5) : ℤ := t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k1_Qu_r3_001_000) g + t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k1_Qu_r3_001_001) g + t_q3a_a_tree 0 k1_c_q3aa_0 g
private lemma k1_de00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k1_de00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k1_de00s, t_q3a_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k1_de00s, t_q3a_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k1_de00s_sym (x : CG5) : k1_de00s (swap34CG5 x) = k1_de00s x := by
  dsimp only [k1_de00s]
  have hs_0 : t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k1_Qu_r3_001_000) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k1_Qu_r3_001_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k1_Qu_r3_001_000 14 ⟨_, idx_r3_001_000_lt _ _ _ _⟩ ⟨_, idx_r3_001_000_lt _ _ _ _⟩
  have hs_1 : t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k1_Qu_r3_001_001) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k1_Qu_r3_001_001) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k1_Qu_r3_001_001 12 ⟨_, idx_r3_001_001_lt _ _ _ _⟩ ⟨_, idx_r3_001_001_lt _ _ _ _⟩
  have hs_2 : t_q3a_a_tree 0 k1_c_q3aa_0 (swap34CG5 x) = t_q3a_a_tree 0 k1_c_q3aa_0 x := by
    dsimp only [t_q3a_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2]
private def k1_de00a (_g : CG5) : ℤ := 0
private lemma k1_de00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k1_de00a x = 0 := rfl
private def k1_de01s (g : CG5) : ℤ := t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k1_Qu_r3_012_000) g + t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k1_Qu_r3_012_001) g + t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k1_Qu_r3_012_011) g + t_q3a_a_tree 1 k1_c_q3aa_1 g
private lemma k1_de01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k1_de01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k1_de01s, t_q3a_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k1_de01s, t_q3a_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k1_de01s_sym (x : CG5) : k1_de01s (swap34CG5 x) = k1_de01s x := by
  dsimp only [k1_de01s]
  have hs_0 : t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k1_Qu_r3_012_000) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k1_Qu_r3_012_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k1_Qu_r3_012_000 12 ⟨_, idx_r3_012_000_lt _ _ _ _⟩ ⟨_, idx_r3_012_000_lt _ _ _ _⟩
  have hs_1 : t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k1_Qu_r3_012_001) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k1_Qu_r3_012_001) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k1_Qu_r3_012_001 11 ⟨_, idx_r3_012_001_lt _ _ _ _⟩ ⟨_, idx_r3_012_001_lt _ _ _ _⟩
  have hs_2 : t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k1_Qu_r3_012_011) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k1_Qu_r3_012_011) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k1_Qu_r3_012_011 10 ⟨_, idx_r3_012_011_lt _ _ _ _⟩ ⟨_, idx_r3_012_011_lt _ _ _ _⟩
  have hs_3 : t_q3a_a_tree 1 k1_c_q3aa_1 (swap34CG5 x) = t_q3a_a_tree 1 k1_c_q3aa_1 x := by
    dsimp only [t_q3a_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3]
private def k1_de01a (_g : CG5) : ℤ := 0
private lemma k1_de01a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k1_de01a x = 0 := rfl
private def k1_cd00s (g : CG5) : ℤ := t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k1_Qu_deg_r2_00_0) g
private lemma k1_cd00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k1_cd00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k1_cd00s, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k1_cd00s, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k1_cd00s_sym (x : CG5) : k1_cd00s (swap23CG5 x) = k1_cd00s x := by
  dsimp only [k1_cd00s]
  have hs_0 : t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k1_Qu_deg_r2_00_0) (swap23CG5 x) = t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k1_Qu_deg_r2_00_0) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k1_Qu_deg_r2_00_0 9 ⟨_, idx_deg_r2_00_0_lt _ _ _⟩ ⟨_, idx_deg_r2_00_0_lt _ _ _⟩)
  rw [hs_0]
private def k1_cd00a (_g : CG5) : ℤ := 0
private lemma k1_cd00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k1_cd00a x = 0 := rfl
private def k1_cd01s (g : CG5) : ℤ := t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k1_Qu_cb_r2_01) g + t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 (symQ k1_Qu_deg_r2_01_0) g + t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k1_Qu_deg_r2_01_1) g + t_q0_ab_tree 1 k1_c_q0ab01 g + t_q3a_ab_tree 1 k1_c_q3aab01 g
private lemma k1_cd01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k1_cd01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k1_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k1_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k1_cd01s_sym (x : CG5) : k1_cd01s (swap23CG5 x) = k1_cd01s x := by
  dsimp only [k1_cd01s]
  have hs_0 : t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k1_Qu_cb_r2_01) (swap23CG5 x) = t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k1_Qu_cb_r2_01) x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k1_Qu_cb_r2_01 8 ⟨_, idx_cb_r2_01_lt _ _ _⟩ ⟨_, idx_cb_r2_01_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 (symQ k1_Qu_deg_r2_01_0) (swap23CG5 x) = t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 (symQ k1_Qu_deg_r2_01_0) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k1_Qu_deg_r2_01_0 8 ⟨_, idx_deg_r2_01_0_lt _ _ _⟩ ⟨_, idx_deg_r2_01_0_lt _ _ _⟩)
  have hs_2 : t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k1_Qu_deg_r2_01_1) (swap23CG5 x) = t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k1_Qu_deg_r2_01_1) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k1_Qu_deg_r2_01_1 7 ⟨_, idx_deg_r2_01_1_lt _ _ _⟩ ⟨_, idx_deg_r2_01_1_lt _ _ _⟩)
  have hs_3 : t_q0_ab_tree 1 k1_c_q0ab01 (swap23CG5 x) = t_q0_ab_tree 1 k1_c_q0ab01 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_4 : t_q3a_ab_tree 1 k1_c_q3aab01 (swap23CG5 x) = t_q3a_ab_tree 1 k1_c_q3aab01 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private def k1_cd01a (g : CG5) : ℤ := t_cb_tree 1 k1_c_cb01 g
private lemma k1_cd01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k1_cd01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k1_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k1_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def cert_k1 (g : CG5) : ℤ := (5533217 : ℤ) * t_e_ge 81 500 g + t_sos_r1_0_mat (symQ k1_Qu_r1_0) g + t_floor_tree k1_c_floor g + ((k1_de00s g + k1_de00a g) + (k1_de01s g + k1_de01a g)) + ((k1_cd00s g + k1_cd00a g) + (k1_cd01s g + k1_cd01a g))
private def symFast_k1 (g : CG5) : ℤ := (5533217 : ℤ) * (72 * eCount g * 500 - 1440 * 81) + sum_r1_fast (symQ k1_Qu_r1_0) g + sum_floor_fast k1_c_floor g + sum_de_fast k1_de00s k1_de00a k1_de01s k1_de01a g + sum_cd_fast k1_cd00s k1_cd00a k1_cd01s k1_cd01a g
private lemma symEval720_cert_k1_eq (g : CG5) : symEval720 cert_k1 g = symFast_k1 g := by
  unfold cert_k1 symFast_k1
  rw [symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_const_mul]
  rw [symEval720_t_e_ge 81 500 g, symEval720_r1_mat (symQ k1_Qu_r1_0) (symQ_sym k1_Qu_r1_0 22) g, symEval720_floor_tree k1_c_floor g, symEval720_de_fast k1_de00s k1_de00a k1_de01s k1_de01a k1_de00s_zero k1_de00a_zero k1_de01s_zero k1_de01a_zero k1_de00s_sym k1_de01s_sym g, symEval720_cd_fast k1_cd00s k1_cd00a k1_cd01s k1_cd01a k1_cd00s_zero k1_cd00a_zero k1_cd01s_zero k1_cd01a_zero k1_cd00s_sym k1_cd01s_sym g]
private lemma cert_k1_neg_0 : ∀ i : Fin 10, symFast_k1 (canon71 (i.val)) < 0 := by decide +kernel
private lemma cert_k1_neg_1 : ∀ i : Fin 10, symFast_k1 (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_k1_neg_2 : ∀ i : Fin 10, symFast_k1 (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_k1_neg_3 : ∀ i : Fin 10, symFast_k1 (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_k1_neg_4 : ∀ i : Fin 10, symFast_k1 (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_k1_neg_5 : ∀ i : Fin 10, symFast_k1 (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_k1_neg_6 : ∀ i : Fin 11, symFast_k1 (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_k1_neg : ∀ k : Fin 71, symEval720 cert_k1 (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_k1 (canon71 n) < 0) cert_k1_neg_0 cert_k1_neg_1 cert_k1_neg_2 cert_k1_neg_3 cert_k1_neg_4 cert_k1_neg_5 cert_k1_neg_6
  intro k; rw [symEval720_cert_k1_eq]; exact h k
private lemma bichrom_e_lt_81_500 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hCaseB : ∀ u w : V, col u ≠ col w → ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ)) :
    500 * H.edgeSet.ncard < 81 * Fintype.card V ^ 2 := by
  classical
  by_contra hge; push Not at hge
  have he_ge : (81 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ (500 : ℤ) * (H.edgeSet.ncard : ℤ) := by exact_mod_cast hge
  refine flag5_3col_refute H hTF hn col hcol cert_k1 cert_k1_neg (fun π => ?_)
  set col' : V → Fin 3 := π ∘ col
  have hcol' : ∀ u v : V, H.Adj u v → col' u ≠ col' v := fun u v h heq => hcol u v h (π.injective heq)
  have hpair' : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col' v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col' v = i} : Set V).ncard) *
          (H.induce ({v : V | col' v = i} ∪ {v : V | col' v = j})).edgeSet.ncard := by
    intro i j hij
    have hset : ∀ k : Fin 3, {v : V | col' v = k} = {v : V | col v = π.symm k} := fun k => by
      ext v; simp only [col', Function.comp_apply, Set.mem_ofPred_eq, ← Equiv.eq_symm_apply]
    rw [hset i, hset j]
    exact hpair (π.symm i) (π.symm j) (fun heq => hij (π.symm.injective heq))
  have hCaseB' : ∀ u w : V, col' u ≠ col' w → ¬ H.Adj u w →
      2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V :=
    fun u w hne hna => hCaseB u w (fun heq => hne (congrArg π heq)) hna
  dsimp only [cert_k1]
  have h_e_ge : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sum_const_mul_nonneg (c := (5533217 : ℤ)) (by norm_num) (sum_t_e_ge_nonneg H col' 81 500 he_ge)
  have h_r1 : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sos_r1_nn H col' (all_k_ws 4) k1_Qu_r1_0 k1_hQeq_r1_0 rfl
  have h_floor : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sum_t_floor_tree_nonneg H col' hcol' hpair' hα k1_c_floor hnn_k1_c_floor
  have h_de :=
    sum_add_nonneg
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sos_r3_nn H col' 0 0 1 false false false 14 idx_r3_001_000 idx_r3_001_000_lt (all_k_ws 5) k1_Qu_r3_001_000 k1_hQeq_r3_001_000 rfl)
            (sos_r3_nn H col' 0 0 1 false false true 12 idx_r3_001_001 idx_r3_001_001_lt (all_k_ws 6) k1_Qu_r3_001_001 k1_hQeq_r3_001_001 rfl))
          (sum_t_q3a_a_tree_nonneg H col' hdeg hQ3a 0 k1_c_q3aa_0 hnn_k1_c_q3aa_0))
        (sum_zero_nonneg (α := Fin 5 → V)))
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sos_r3_nn H col' 0 1 2 false false false 12 idx_r3_012_000 idx_r3_012_000_lt (all_k_ws 7) k1_Qu_r3_012_000 k1_hQeq_r3_012_000 rfl)
              (sos_r3_nn H col' 0 1 2 false false true 11 idx_r3_012_001 idx_r3_012_001_lt (all_k_ws 8) k1_Qu_r3_012_001 k1_hQeq_r3_012_001 rfl))
            (sos_r3_nn H col' 0 1 2 false true true 10 idx_r3_012_011 idx_r3_012_011_lt (all_k_ws 9) k1_Qu_r3_012_011 k1_hQeq_r3_012_011 rfl))
          (sum_t_q3a_a_tree_nonneg H col' hdeg hQ3a 1 k1_c_q3aa_1 hnn_k1_c_q3aa_1))
        (sum_zero_nonneg (α := Fin 5 → V)))
  have h_cd :=
    sum_add_nonneg
      (sum_add_nonneg
        (sos_deg_nn H col' hdeg 0 0 false 9 idx_deg_r2_00_0 idx_deg_r2_00_0_lt (all_k_ws 1) k1_Qu_deg_r2_00_0 k1_hQeq_deg_r2_00_0 rfl)
        (sum_zero_nonneg (α := Fin 5 → V)))
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sum_add_nonneg
                (sos_cb_nn H col' hCaseB' 0 1 (by decide) 8 idx_cb_r2_01 idx_cb_r2_01_lt (all_k_ws 0) k1_Qu_cb_r2_01 k1_hQeq_cb_r2_01 rfl)
                (sos_deg_nn H col' hdeg 0 1 false 8 idx_deg_r2_01_0 idx_deg_r2_01_0_lt (all_k_ws 2) k1_Qu_deg_r2_01_0 k1_hQeq_deg_r2_01_0 rfl))
              (sos_deg_nn H col' hdeg 0 1 true 7 idx_deg_r2_01_1 idx_deg_r2_01_1_lt (all_k_ws 3) k1_Qu_deg_r2_01_1 k1_hQeq_deg_r2_01_1 rfl))
            (sum_t_q0_ab_tree_nonneg H col' hCaseB' hQ0 1 (by decide) k1_c_q0ab01 hnn_k1_c_q0ab01))
          (sum_t_q3a_ab_tree_nonneg H col' hCaseB' hQ3a 1 (by decide) k1_c_q3aab01 hnn_k1_c_q3aab01))
        (sum_t_cb_tree_nonneg H col' hCaseB' 1 (by decide) k1_c_cb01 hnn_k1_c_cb01))
  exact sum_add_nonneg (sum_add_nonneg (sum_add_nonneg (sum_add_nonneg h_e_ge h_r1) h_floor) h_de) h_cd
end Cert_k1
section Cert_k2
private def k2_Qu_cb_r2_01 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>848299| 1=>516820| 2=>419003| 3=> -16472| 4=> -149999| 5=> -1180698| 6=> -1688622| 7=> -452006| _=>0)| 1=>(match j with | 1=>4399390| 2=> -16472| 3=> -3097094| 4=> -28502| 5=>2163852| 6=> -3099036| 7=> -620956| _=>0)| 2=>(match j with | 2=>848299| 3=>516820| 4=> -149999| 5=> -1688622| 6=> -1180698| 7=> -452006| _=>0)| 3=>(match j with | 3=>4399390| 4=> -28502| 5=> -3099036| 6=>2163852| 7=> -620956| _=>0)| 4=>(match j with | 4=>58999| 5=>263316| 6=>263316| 7=>272210| _=>0)| 5=>(match j with | 5=>5779632| 6=>1366512| 7=>231432| _=>0)| 6=>(match j with | 6=>5779632| 7=>231432| _=>0)| 7=>(match j with | 7=>2331048| _=>0)| _=>0
private lemma k2_hQeq_cb_r2_01 : ∀ i j : Fin 8, evalPairs (all_k_ws 10) i.val j.val = (symQ k2_Qu_cb_r2_01) i.val j.val := symQ_eq_of_upper (all_k_ws 10) k2_Qu_cb_r2_01 8 (by decide +kernel)
private def k2_Qu_deg_r2_00_0 (i j : Nat) : ℤ :=
  match i with | 1=>(match j with | 1=>125100| 2=> -229350| 3=> -208500| 4=>250200| 5=> -125100| 6=>229350| 7=>208500| 8=> -250200| _=>0)| 2=>(match j with | 2=>420475| 3=>382250| 4=> -458700| 5=>229350| 6=> -420475| 7=> -382250| 8=>458700| _=>0)| 3=>(match j with | 3=>347500| 4=> -417000| 5=>208500| 6=> -382250| 7=> -347500| 8=>417000| _=>0)| 4=>(match j with | 4=>500400| 5=> -250200| 6=>458700| 7=>417000| 8=> -500400| _=>0)| 5=>(match j with | 5=>125100| 6=> -229350| 7=> -208500| 8=>250200| _=>0)| 6=>(match j with | 6=>420475| 7=>382250| 8=> -458700| _=>0)| 7=>(match j with | 7=>347500| 8=> -417000| _=>0)| 8=>(match j with | 8=>500400| _=>0)| _=>0
private lemma k2_hQeq_deg_r2_00_0 : ∀ i j : Fin 9, evalPairs (all_k_ws 11) i.val j.val = (symQ k2_Qu_deg_r2_00_0) i.val j.val := symQ_eq_of_upper (all_k_ws 11) k2_Qu_deg_r2_00_0 9 (by decide +kernel)
private def k2_Qu_deg_r2_01_0 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>46017| 1=> -30678| 3=>15339| 4=> -15339| 5=>15339| 6=>184068| 7=> -107373| _=>0)| 1=>(match j with | 1=>20452| 3=> -10226| 4=>10226| 5=> -10226| 6=> -122712| 7=>71582| _=>0)| 3=>(match j with | 3=>5113| 4=> -5113| 5=>5113| 6=>61356| 7=> -35791| _=>0)| 4=>(match j with | 4=>5113| 5=> -5113| 6=> -61356| 7=>35791| _=>0)| 5=>(match j with | 5=>5113| 6=>61356| 7=> -35791| _=>0)| 6=>(match j with | 6=>736272| 7=> -429492| _=>0)| 7=>(match j with | 7=>250537| _=>0)| _=>0
private lemma k2_hQeq_deg_r2_01_0 : ∀ i j : Fin 8, evalPairs (all_k_ws 12) i.val j.val = (symQ k2_Qu_deg_r2_01_0) i.val j.val := symQ_eq_of_upper (all_k_ws 12) k2_Qu_deg_r2_01_0 8 (by decide +kernel)
private def k2_Qu_deg_r2_01_1 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>172620| 1=>86310| 2=>143850| 3=> -345240| 4=>86310| 5=>230160| 6=> -345240| _=>0)| 1=>(match j with | 1=>43155| 2=>71925| 3=> -172620| 4=>43155| 5=>115080| 6=> -172620| _=>0)| 2=>(match j with | 2=>119875| 3=> -287700| 4=>71925| 5=>191800| 6=> -287700| _=>0)| 3=>(match j with | 3=>690480| 4=> -172620| 5=> -460320| 6=>690480| _=>0)| 4=>(match j with | 4=>43155| 5=>115080| 6=> -172620| _=>0)| 5=>(match j with | 5=>306880| 6=> -460320| _=>0)| 6=>(match j with | 6=>690480| _=>0)| _=>0
private lemma k2_hQeq_deg_r2_01_1 : ∀ i j : Fin 7, evalPairs (all_k_ws 13) i.val j.val = (symQ k2_Qu_deg_r2_01_1) i.val j.val := symQ_eq_of_upper (all_k_ws 13) k2_Qu_deg_r2_01_1 7 (by decide +kernel)
private def k2_Qu_r1_0 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>30689| 1=>99029| 2=> -32885| 3=> -14660| 4=>20183| 5=>99029| 6=> -32885| 7=> -14660| 8=>20183| 9=> -24303| 10=> -89849| 11=> -114503| 12=>10124| 13=>82782| 14=> -11110| 15=>44203| 16=> -11110| 17=>44203| 18=> -107618| 19=> -24303| 20=> -89849| 21=> -114503| _=>0)| 1=>(match j with | 1=>936512| 2=>44597| 3=> -420497| 4=> -20768| 5=>288216| 6=> -12091| 7=> -262529| 8=>152896| 9=> -410319| 10=> -349409| 11=> -160009| 12=>101895| 13=>317093| 14=> -202730| 15=>157509| 16=>114554| 17=> -205823| 18=> -478374| 19=> -26027| 20=> -202997| 21=> -558857| _=>0)| 2=>(match j with | 2=>353330| 3=> -234125| 4=> -88882| 5=> -12091| 6=> -7894| 7=> -135161| 8=>89030| 9=> -39540| 10=> -87843| 11=>171413| 12=>44052| 13=> -67258| 14=> -113970| 15=> -69429| 16=>122922| 17=> -81765| 18=> -121552| 19=>131256| 20=>208653| 21=> -8131| _=>0)| 3=>(match j with | 3=>506715| 4=>40972| 5=> -262529| 6=> -135161| 7=>252021| 8=> -155240| 9=>152560| 10=>64078| 11=> -12318| 12=> -140447| 13=> -125947| 14=>84205| 15=>128574| 16=> -91517| 17=>112590| 18=>363222| 19=>30454| 20=>103702| 21=>252606| _=>0)| 4=>(match j with | 4=>235369| 5=>152896| 6=>89030| 7=> -155240| 8=>46993| 9=>27176| 10=> -113957| 11=> -367785| 12=>232527| 13=>215477| 14=>189924| 15=> -24745| 16=> -19032| 17=>5063| 18=> -195336| 19=> -135892| 20=> -198725| 21=> -116673| _=>0)| 5=>(match j with | 5=>936512| 6=>44597| 7=> -420497| 8=> -20768| 9=> -26027| 10=> -202997| 11=> -558857| 12=>101895| 13=>317093| 14=>114554| 15=> -205823| 16=> -202730| 17=>157509| 18=> -478374| 19=> -410319| 20=> -349409| 21=> -160009| _=>0)| 6=>(match j with | 6=>353330| 7=> -234125| 8=> -88882| 9=>131256| 10=>208653| 11=> -8131| 12=>44052| 13=> -67258| 14=>122922| 15=> -81765| 16=> -113970| 17=> -69429| 18=> -121552| 19=> -39540| 20=> -87843| 21=>171413| _=>0)| 7=>(match j with | 7=>506715| 8=>40972| 9=>30454| 10=>103702| 11=>252606| 12=> -140447| 13=> -125947| 14=> -91517| 15=>112590| 16=>84205| 17=>128574| 18=>363222| 19=>152560| 20=>64078| 21=> -12318| _=>0)| 8=>(match j with | 8=>235369| 9=> -135892| 10=> -198725| 11=> -116673| 12=>232527| 13=>215477| 14=> -19032| 15=>5063| 16=>189924| 17=> -24745| 18=> -195336| 19=>27176| 20=> -113957| 21=> -367785| _=>0)| 9=>(match j with | 9=>332272| 10=>172388| 11=> -27307| 12=> -136304| 13=> -164642| 14=>98690| 15=> -1254| 16=> -168858| 17=>208840| 18=>22080| 19=>51548| 20=> -26806| 21=>261889| _=>0)| 10=>(match j with | 10=>530580| 11=>413887| 12=> -204818| 13=> -354812| 14=>68659| 15=> -193172| 16=> -134159| 17=> -53618| 18=>454306| 19=> -26806| 20=>167046| 21=>521863| _=>0)| 11=>(match j with | 11=>846513| 12=> -326926| 13=> -511592| 14=> -232352| 15=> -56733| 16=>80700| 17=> -204469| 18=>592994| 19=>261889| 20=>521863| 21=>451849| _=>0)| 12=>(match j with | 12=>451711| 13=>328075| 14=>161674| 15=> -97188| 16=>161674| 17=> -97188| 18=> -267304| 19=> -136304| 20=> -204818| 21=> -326926| _=>0)| 13=>(match j with | 13=>442551| 14=>91522| 15=>27426| 16=>91522| 17=>27426| 18=> -417860| 19=> -164642| 20=> -354812| 21=> -511592| _=>0)| 14=>(match j with | 14=>221162| 15=> -121193| 16=> -68874| 17=>20525| 18=> -9616| 19=> -168858| 20=> -134159| 21=>80700| _=>0)| 15=>(match j with | 15=>325812| 16=>20525| 17=>70198| 18=> -136682| 19=>208840| 20=> -53618| 21=> -204469| _=>0)| 16=>(match j with | 16=>221162| 17=> -121193| 18=> -9616| 19=>98690| 20=>68659| 21=> -232352| _=>0)| 17=>(match j with | 17=>325812| 18=> -136682| 19=> -1254| 20=> -193172| 21=> -56733| _=>0)| 18=>(match j with | 18=>871832| 19=>22080| 20=>454306| 21=>592994| _=>0)| 19=>(match j with | 19=>332272| 20=>172388| 21=> -27307| _=>0)| 20=>(match j with | 20=>530580| 21=>413887| _=>0)| 21=>(match j with | 21=>846513| _=>0)| _=>0
private lemma k2_hQeq_r1_0 : ∀ i j : Fin 22, evalPairs (all_k_ws 14) i.val j.val = (symQ k2_Qu_r1_0) i.val j.val := symQ_eq_of_upper (all_k_ws 14) k2_Qu_r1_0 22 (by decide +kernel)
private def k2_Qu_r3_000_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>1332| 1=>4662| 2=>5328| 3=>5328| 4=> -7992| 5=>5328| 6=> -7992| 7=> -7992| 8=> -5328| 9=>4662| 10=>5328| 11=>5328| 12=> -7992| 13=>5328| 14=> -7992| 15=> -7992| 16=> -5328| _=>0)| 1=>(match j with | 1=>253114| 2=> -88987| 3=> -88987| 4=> -92553| 5=> -88987| 6=> -92553| 7=> -92553| 8=>239676| 9=> -220480| 10=>126283| 11=>126283| 12=>36609| 13=>126283| 14=>36609| 15=>36609| 16=> -276972| _=>0)| 2=>(match j with | 2=>849133| 3=>5329| 4=> -716601| 5=> -643751| 6=> -67521| 7=>711375| 8=> -138732| 9=>126283| 10=> -806509| 11=>37295| 12=>652665| 13=>686375| 14=>3585| 15=> -775311| 16=>96108| _=>0)| 3=>(match j with | 3=>75646| 4=>56886| 5=>129736| 6=>2796| 7=> -62112| 8=> -138732| 9=>126283| 10=>37295| 11=> -33022| 12=> -120822| 13=> -87112| 14=> -66732| 15=> -1824| 16=>96108| _=>0)| 4=>(match j with | 4=>720054| 5=>651876| 6=>125064| 7=> -588924| 8=> -38484| 9=>36609| 10=>652665| 11=> -120822| 12=> -624150| 13=> -715812| 14=> -29160| 15=>684828| 16=>102420| _=>0)| 5=>(match j with | 5=>724726| 6=>56886| 7=> -657102| 8=> -138732| 9=>126283| 10=>686375| 11=> -87112| 12=> -715812| 13=> -682102| 14=> -120822| 15=>593166| 16=>96108| _=>0)| 6=>(match j with | 6=>70974| 7=>6066| 8=> -38484| 9=>36609| 10=>3585| 11=> -66732| 12=> -29160| 13=> -120822| 14=>24930| 15=>89838| 16=>102420| _=>0)| 7=>(match j with | 7=>720054| 8=> -38484| 9=>36609| 10=> -775311| 11=> -1824| 12=>684828| 13=>593166| 14=>89838| 15=> -624150| 16=>102420| _=>0)| 8=>(match j with | 8=>303120| 9=> -276972| 10=>96108| 11=>96108| 12=>102420| 13=>96108| 14=>102420| 15=>102420| 16=> -260496| _=>0)| 9=>(match j with | 9=>253114| 10=> -88987| 11=> -88987| 12=> -92553| 13=> -88987| 14=> -92553| 15=> -92553| 16=>239676| _=>0)| 10=>(match j with | 10=>849133| 11=>5329| 12=> -716601| 13=> -643751| 14=> -67521| 15=>711375| 16=> -138732| _=>0)| 11=>(match j with | 11=>75646| 12=>56886| 13=>129736| 14=>2796| 15=> -62112| 16=> -138732| _=>0)| 12=>(match j with | 12=>720054| 13=>651876| 14=>125064| 15=> -588924| 16=> -38484| _=>0)| 13=>(match j with | 13=>724726| 14=>56886| 15=> -657102| 16=> -138732| _=>0)| 14=>(match j with | 14=>70974| 15=>6066| 16=> -38484| _=>0)| 15=>(match j with | 15=>720054| 16=> -38484| _=>0)| 16=>(match j with | 16=>303120| _=>0)| _=>0
private lemma k2_hQeq_r3_000_000 : ∀ i j : Fin 17, evalPairs (all_k_ws 15) i.val j.val = (symQ k2_Qu_r3_000_000) i.val j.val := symQ_eq_of_upper (all_k_ws 15) k2_Qu_r3_000_000 17 (by decide +kernel)
private def k2_Qu_r3_001_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>18621| 1=>62070| 2=> -31035| 3=> -74484| 4=> -74484| 5=> -37242| 6=> -6207| 7=>43449| 8=>6207| 9=>68277| 10=>6207| 11=>68277| 12=> -24828| 13=> -12414| _=>0)| 1=>(match j with | 1=>480350| 2=> -431590| 3=> -84210| 4=> -84210| 5=> -780420| 6=>252760| 7=>418280| 8=> -580900| 9=>8830| 10=> -580900| 11=>8830| 12=> -137450| 13=>614900| _=>0)| 2=>(match j with | 2=>445493| 3=> -72744| 4=> -72744| 5=>849606| 6=> -317795| 7=> -400555| 8=>711563| 9=>148717| 10=>711563| 11=>148717| 12=>107008| 13=> -766846| _=>0)| 3=>(match j with | 3=>2333103| 4=> -1540347| 5=> -244800| 6=>188898| 7=> -9726| 8=>167568| 9=>2915736| 10=> -939132| 11=> -3724464| 12=>66498| 13=>443424| _=>0)| 4=>(match j with | 4=>2333103| 5=> -244800| 6=>188898| 7=> -9726| 8=> -939132| 9=> -3724464| 10=>167568| 11=>2915736| 12=>66498| 13=>443424| _=>0)| 5=>(match j with | 5=>1649556| 6=> -643866| 7=> -743178| 8=>1431402| 9=>388470| 10=>1431402| 11=>388470| 12=>180912| 13=> -1550244| _=>0)| 6=>(match j with | 6=>275519| 7=>258967| 8=> -603659| 9=> -241519| 10=> -603659| 11=> -241519| 12=> -46414| 13=>660418| _=>0)| 7=>(match j with | 7=>374831| 8=> -587107| 9=> -59447| 10=> -587107| 11=> -59447| 12=> -112622| 13=>627314| _=>0)| 8=>(match j with | 8=>1483667| 9=>1452631| 10=>1167467| 11=> -444569| 12=>112042| 13=> -1447954| _=>0)| 9=>(match j with | 9=>6116957| 10=> -444569| 11=> -5266243| 12=> -47284| 13=> -570542| _=>0)| 10=>(match j with | 10=>1483667| 11=>1452631| 12=>112042| 13=> -1447954| _=>0)| 11=>(match j with | 11=>6116957| 12=> -47284| 13=> -570542| _=>0)| 12=>(match j with | 12=>44042| 13=> -114704| _=>0)| 13=>(match j with | 13=>1583348| _=>0)| _=>0
private lemma k2_hQeq_r3_001_000 : ∀ i j : Fin 14, evalPairs (all_k_ws 16) i.val j.val = (symQ k2_Qu_r3_001_000) i.val j.val := symQ_eq_of_upper (all_k_ws 16) k2_Qu_r3_001_000 14 (by decide +kernel)
private def k2_Qu_r3_001_001 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>2533853| 1=> -2942462| 2=>2942462| 3=>2994126| 4=> -3454399| 5=>817218| 6=> -1634436| 7=> -5678268| 8=>3966336| 9=> -103328| 10=> -2254404| 11=> -2378861| _=>0)| 1=>(match j with | 1=>3506414| 2=> -3506414| 3=> -3519330| 4=>4096198| 5=> -1127904| 6=>2255808| 7=>6961164| 8=> -4685982| 9=>25832| 10=>2410800| 11=>2903714| _=>0)| 2=>(match j with | 2=>3506414| 3=>3519330| 4=> -4096198| 5=>1127904| 6=> -2255808| 7=> -6961164| 8=>4685982| 9=> -25832| 10=> -2410800| 11=> -2903714| _=>0)| 3=>(match j with | 3=>3558078| 4=> -4122030| 5=>1050408| 6=> -2100816| 7=> -6883668| 8=>4724730| 9=> -77496| 10=> -2565792| 11=> -2877882| _=>0)| 4=>(match j with | 4=>4789661| 5=> -1283598| 6=>2567196| 7=>8089068| 8=> -5483124| 9=>51664| 10=>2877180| 11=>3376903| _=>0)| 5=>(match j with | 5=>621372| 6=> -1242744| 7=> -2565792| 8=>1439292| 9=>154992| 10=> -312792| 11=> -1049706| _=>0)| 6=>(match j with | 6=>2485488| 7=>5131584| 8=> -2878584| 9=> -309984| 10=>625584| 11=>2099412| _=>0)| 7=>(match j with | 7=>14232312| 8=> -9216972| 9=> -154992| 10=>4201632| 11=>5910756| _=>0)| 8=>(match j with | 8=>6280266| 9=> -77496| 10=> -3343560| 11=> -3850092| _=>0)| 9=>(match j with | 9=>103328| 10=>309984| 11=> -51664| _=>0)| 10=>(match j with | 10=>2485488| 11=>1789428| _=>0)| 11=>(match j with | 11=>2456357| _=>0)| _=>0
private lemma k2_hQeq_r3_001_001 : ∀ i j : Fin 12, evalPairs (all_k_ws 17) i.val j.val = (symQ k2_Qu_r3_001_001) i.val j.val := symQ_eq_of_upper (all_k_ws 17) k2_Qu_r3_001_001 12 (by decide +kernel)
private def k2_Qu_r3_001_011 (i j : Nat) : ℤ :=
  match i with | 3=>(match j with | 3=>593989| 4=> -593989| 8=>647988| 9=> -647988| _=>0)| 4=>(match j with | 4=>593989| 8=> -647988| 9=>647988| _=>0)| 8=>(match j with | 8=>706896| 9=> -706896| _=>0)| 9=>(match j with | 9=>706896| _=>0)| _=>0
private lemma k2_hQeq_r3_001_011 : ∀ i j : Fin 11, evalPairs (all_k_ws 18) i.val j.val = (symQ k2_Qu_r3_001_011) i.val j.val := symQ_eq_of_upper (all_k_ws 18) k2_Qu_r3_001_011 11 (by decide +kernel)
private def k2_Qu_r3_012_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>92121| 1=> -190836| 2=> -419490| 3=>508314| 4=>92121| 5=> -190836| 6=> -495708| 7=>660750| 8=> -212751| 9=>37818| 10=>114036| 11=> -787392| _=>0)| 1=>(match j with | 1=>2290032| 2=>2290032| 3=> -1526688| 4=> -190836| 5=>2290032| 6=>2290032| 7=> -1526688| 8=> -190836| 9=>2290032| 10=>2290032| 11=> -1526688| _=>0)| 2=>(match j with | 2=>2975994| 3=> -2669958| 4=> -419490| 5=>2290032| 6=>3204648| 7=> -3127266| 8=>495126| 9=>1604070| 10=>1375416| 11=>1217160| _=>0)| 3=>(match j with | 3=>2923242| 4=>508314| 5=> -1526688| 6=> -3051048| 7=>3685422| 8=> -1016046| 9=> -383418| 10=> -2328| 11=> -3555288| _=>0)| 4=>(match j with | 4=>92121| 5=> -190836| 6=> -495708| 7=>660750| 8=> -212751| 9=>37818| 10=>114036| 11=> -787392| _=>0)| 5=>(match j with | 5=>2290032| 6=>2290032| 7=> -1526688| 8=> -190836| 9=>2290032| 10=>2290032| 11=> -1526688| _=>0)| 6=>(match j with | 6=>3509520| 7=> -3660792| 8=>723780| 9=>1375416| 10=>1070544| 11=>2131776| _=>0)| 7=>(match j with | 7=>4752474| 8=> -1473354| 9=>73890| 10=>607416| 11=> -5384520| _=>0)| 8=>(match j with | 8=>701865| 9=> -876798| 10=> -1105452| 11=>2871072| _=>0)| 9=>(match j with | 9=>2975994| 10=>3204648| 11=> -4270536| _=>0)| 10=>(match j with | 10=>3509520| 11=> -5185152| _=>0)| 11=>(match j with | 11=>11993184| _=>0)| _=>0
private lemma k2_hQeq_r3_012_000 : ∀ i j : Fin 12, evalPairs (all_k_ws 19) i.val j.val = (symQ k2_Qu_r3_012_000) i.val j.val := symQ_eq_of_upper (all_k_ws 19) k2_Qu_r3_012_000 12 (by decide +kernel)
private def k2_Qu_r3_012_001 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>6136697| 1=>3180438| 2=>3180438| 3=> -793708| 4=> -252547| 5=> -4122197| 6=> -3894471| 7=> -793708| 8=> -252547| 9=> -4122197| 10=> -3894471| _=>0)| 1=>(match j with | 1=>13863807| 2=> -4282305| 3=> -7052893| 4=>10261948| 5=>1493842| 6=> -3560875| 7=>28315| 8=> -7010356| 9=>1101146| 10=> -4417643| _=>0)| 2=>(match j with | 2=>13863807| 3=>28315| 4=> -7010356| 5=>1101146| 6=> -4417643| 7=> -7052893| 8=>10261948| 9=>1493842| 10=> -3560875| _=>0)| 3=>(match j with | 3=>7411422| 4=> -3464010| 5=> -1622471| 6=>5119593| 7=> -713452| 8=>353694| 9=> -4506761| 10=> -623151| _=>0)| 4=>(match j with | 4=>12435809| 5=>6744143| 6=>390683| 7=>353694| 8=> -10223271| 9=> -2892753| 10=> -2586869| _=>0)| 5=>(match j with | 5=>13876818| 6=>1471931| 7=> -4506761| 8=> -2892753| 9=> -364208| 10=> -97325| _=>0)| 6=>(match j with | 6=>7530370| 7=> -623151| 8=> -2586869| 9=> -97325| 10=>315650| _=>0)| 7=>(match j with | 7=>7411422| 8=> -3464010| 9=> -1622471| 10=>5119593| _=>0)| 8=>(match j with | 8=>12435809| 9=>6744143| 10=>390683| _=>0)| 9=>(match j with | 9=>13876818| 10=>1471931| _=>0)| 10=>(match j with | 10=>7530370| _=>0)| _=>0
private lemma k2_hQeq_r3_012_001 : ∀ i j : Fin 11, evalPairs (all_k_ws 20) i.val j.val = (symQ k2_Qu_r3_012_001) i.val j.val := symQ_eq_of_upper (all_k_ws 20) k2_Qu_r3_012_001 11 (by decide +kernel)
private def k2_Qu_r3_012_011 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>3136010| 1=> -3470360| 2=>2734790| 3=>3136010| 4=> -3470360| 5=>2734790| 6=> -1252340| 7=> -2173770| 8=> -2173770| 9=>3856830| _=>0)| 1=>(match j with | 1=>4361960| 2=> -2400440| 3=> -3470360| 4=>4361960| 5=> -2400440| 6=> -85060| 7=>1393620| 8=>1393620| 9=> -4414080| _=>0)| 2=>(match j with | 2=>3136010| 3=>2734790| 4=> -2400440| 5=>3136010| 6=> -2857220| 7=> -3109950| 8=> -3109950| 9=>3188130| _=>0)| 3=>(match j with | 3=>3136010| 4=> -3470360| 5=>2734790| 6=> -1252340| 7=> -2173770| 8=> -2173770| 9=>3856830| _=>0)| 4=>(match j with | 4=>4361960| 5=> -2400440| 6=> -85060| 7=>1393620| 8=>1393620| 9=> -4414080| _=>0)| 5=>(match j with | 5=>3136010| 6=> -2857220| 7=> -3109950| 8=> -3109950| 9=>3188130| _=>0)| 6=>(match j with | 6=>4648106| 7=>3721662| 8=>3721662| 9=> -1128336| _=>0)| 7=>(match j with | 7=>3469884| 8=>3469884| 9=> -2390082| _=>0)| 8=>(match j with | 8=>3469884| 9=> -2390082| _=>0)| 9=>(match j with | 9=>4784226| _=>0)| _=>0
private lemma k2_hQeq_r3_012_011 : ∀ i j : Fin 10, evalPairs (all_k_ws 21) i.val j.val = (symQ k2_Qu_r3_012_011) i.val j.val := symQ_eq_of_upper (all_k_ws 21) k2_Qu_r3_012_011 10 (by decide +kernel)
private def k2_Qu_u2_one (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>208| 1=>936| 2=> -1248| 3=>936| 4=> -1248| 5=>208| 6=>936| 7=> -1248| 8=>208| _=>0)| 1=>(match j with | 1=>4212| 2=> -5616| 3=>4212| 4=> -5616| 5=>936| 6=>4212| 7=> -5616| 8=>936| _=>0)| 2=>(match j with | 2=>7488| 3=> -5616| 4=>7488| 5=> -1248| 6=> -5616| 7=>7488| 8=> -1248| _=>0)| 3=>(match j with | 3=>4212| 4=> -5616| 5=>936| 6=>4212| 7=> -5616| 8=>936| _=>0)| 4=>(match j with | 4=>7488| 5=> -1248| 6=> -5616| 7=>7488| 8=> -1248| _=>0)| 5=>(match j with | 5=>208| 6=>936| 7=> -1248| 8=>208| _=>0)| 6=>(match j with | 6=>4212| 7=> -5616| 8=>936| _=>0)| 7=>(match j with | 7=>7488| 8=> -1248| _=>0)| 8=>(match j with | 8=>208| _=>0)| _=>0
private lemma k2_hQeq_u2_one : ∀ i j : Fin 9, evalPairs (all_k_ws 22) i.val j.val = (symQ k2_Qu_u2_one) i.val j.val := symQ_eq_of_upper (all_k_ws 22) k2_Qu_u2_one 9 (by decide +kernel)
private def k2_c_q0ab01 (re : Fin 3) (rae : Bool) (rbe : Bool) : ℤ :=
  match re, rae, rbe with | 0,false,false=>238112| 0,false,true=>694806| 2,false,true=>455778| 2,true,true=>530269| _,_,_=>0
private lemma hnn_k2_c_q0ab01 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool), 0 ≤ k2_c_q0ab01 re rae rbe := by decide +kernel
private def k2_c_q3aab01 (re : Fin 3) (rae : Bool) (rbe : Bool) : ℤ :=
  match re, rae, rbe with | 0,false,false=>80421| 2,false,false=>117984| 2,false,true=>97090| 2,true,true=>17054| _,_,_=>0
private lemma hnn_k2_c_q3aab01 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool), 0 ≤ k2_c_q3aab01 re rae rbe := by decide +kernel
private def k2_c_cb01 (r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool) : ℤ :=
  match r2, r3, rac, rad, rbc, rbd, rcd with | 0,1,false,false,true,false,false=>2801515| 0,1,false,true,true,false,true=>7606413| 0,2,false,false,false,false,false=>44077180| 0,2,false,false,false,false,true=>45949829| 0,2,false,false,true,false,false=>39707913| 0,2,false,false,true,false,true=>36621936| 0,2,false,false,true,true,false=>792612| 0,2,false,true,false,true,false=>332778| 0,2,false,true,true,false,true=>6507851| 0,2,false,true,true,true,false=>5548131| 2,2,false,false,false,false,false=>11010345| 2,2,false,false,false,true,false=>23437997| 2,2,false,true,false,true,false=>5815753| 2,2,false,true,true,false,false=>2520525| _,_,_,_,_,_,_=>0
private lemma hnn_k2_c_cb01 : ∀ (r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool), 0 ≤ k2_c_cb01 r2 r3 rac rad rbc rbd rcd := by decide +kernel
private def k2_c_md_0 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 0,false,false,false=>538| 1,false,false,true=>54866| _,_,_,_=>0
private lemma hnn_k2_c_md_0 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k2_c_md_0 r2 rab rac rbc := by decide +kernel
private def k2_c_md_1 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 1,false,false,false=>2239| 1,false,true,false=>18097| 1,true,true,false=>683| 2,false,false,false=>235246| 2,true,true,false=>8091| _,_,_,_=>0
private lemma hnn_k2_c_md_1 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k2_c_md_1 r2 rab rac rbc := by decide +kernel
private def k2_de00s (g : CG5) : ℤ := t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k2_Qu_r3_000_000) g + t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k2_Qu_r3_001_000) g + t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k2_Qu_r3_001_001) g + t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 (symQ k2_Qu_r3_001_011) g
private lemma k2_de00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k2_de00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k2_de00s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k2_de00s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k2_de00s_sym (x : CG5) : k2_de00s (swap34CG5 x) = k2_de00s x := by
  dsimp only [k2_de00s]
  have hs_0 : t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k2_Qu_r3_000_000) (swap34CG5 x) = t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k2_Qu_r3_000_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k2_Qu_r3_000_000 17 ⟨_, idx_r3_000_000_lt _ _ _ _⟩ ⟨_, idx_r3_000_000_lt _ _ _ _⟩
  have hs_1 : t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k2_Qu_r3_001_000) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k2_Qu_r3_001_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k2_Qu_r3_001_000 14 ⟨_, idx_r3_001_000_lt _ _ _ _⟩ ⟨_, idx_r3_001_000_lt _ _ _ _⟩
  have hs_2 : t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k2_Qu_r3_001_001) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k2_Qu_r3_001_001) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k2_Qu_r3_001_001 12 ⟨_, idx_r3_001_001_lt _ _ _ _⟩ ⟨_, idx_r3_001_001_lt _ _ _ _⟩
  have hs_3 : t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 (symQ k2_Qu_r3_001_011) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 (symQ k2_Qu_r3_001_011) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k2_Qu_r3_001_011 11 ⟨_, idx_r3_001_011_lt _ _ _ _⟩ ⟨_, idx_r3_001_011_lt _ _ _ _⟩
  rw [hs_0, hs_1, hs_2, hs_3]
private def k2_de00a (_g : CG5) : ℤ := 0
private lemma k2_de00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k2_de00a x = 0 := rfl
private def k2_de01s (g : CG5) : ℤ := t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k2_Qu_r3_012_000) g + t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k2_Qu_r3_012_001) g + t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k2_Qu_r3_012_011) g
private lemma k2_de01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k2_de01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k2_de01s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k2_de01s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k2_de01s_sym (x : CG5) : k2_de01s (swap34CG5 x) = k2_de01s x := by
  dsimp only [k2_de01s]
  have hs_0 : t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k2_Qu_r3_012_000) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k2_Qu_r3_012_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k2_Qu_r3_012_000 12 ⟨_, idx_r3_012_000_lt _ _ _ _⟩ ⟨_, idx_r3_012_000_lt _ _ _ _⟩
  have hs_1 : t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k2_Qu_r3_012_001) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k2_Qu_r3_012_001) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k2_Qu_r3_012_001 11 ⟨_, idx_r3_012_001_lt _ _ _ _⟩ ⟨_, idx_r3_012_001_lt _ _ _ _⟩
  have hs_2 : t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k2_Qu_r3_012_011) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k2_Qu_r3_012_011) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k2_Qu_r3_012_011 10 ⟨_, idx_r3_012_011_lt _ _ _ _⟩ ⟨_, idx_r3_012_011_lt _ _ _ _⟩
  rw [hs_0, hs_1, hs_2]
private def k2_de01a (_g : CG5) : ℤ := 0
private lemma k2_de01a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k2_de01a x = 0 := rfl
private def k2_cd00s (g : CG5) : ℤ := t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k2_Qu_deg_r2_00_0) g
private lemma k2_cd00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k2_cd00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k2_cd00s, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k2_cd00s, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k2_cd00s_sym (x : CG5) : k2_cd00s (swap23CG5 x) = k2_cd00s x := by
  dsimp only [k2_cd00s]
  have hs_0 : t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k2_Qu_deg_r2_00_0) (swap23CG5 x) = t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k2_Qu_deg_r2_00_0) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k2_Qu_deg_r2_00_0 9 ⟨_, idx_deg_r2_00_0_lt _ _ _⟩ ⟨_, idx_deg_r2_00_0_lt _ _ _⟩)
  rw [hs_0]
private def k2_cd00a (g : CG5) : ℤ := t_mindeg_tree 0 61 200 k2_c_md_0 g
private lemma k2_cd00a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k2_cd00a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k2_cd00a, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k2_cd00a, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def k2_cd01s (g : CG5) : ℤ := t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k2_Qu_cb_r2_01) g + t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 (symQ k2_Qu_deg_r2_01_0) g + t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k2_Qu_deg_r2_01_1) g + t_q0_ab_tree 1 k2_c_q0ab01 g + t_q3a_ab_tree 1 k2_c_q3aab01 g
private lemma k2_cd01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k2_cd01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k2_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k2_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k2_cd01s_sym (x : CG5) : k2_cd01s (swap23CG5 x) = k2_cd01s x := by
  dsimp only [k2_cd01s]
  have hs_0 : t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k2_Qu_cb_r2_01) (swap23CG5 x) = t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k2_Qu_cb_r2_01) x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k2_Qu_cb_r2_01 8 ⟨_, idx_cb_r2_01_lt _ _ _⟩ ⟨_, idx_cb_r2_01_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 (symQ k2_Qu_deg_r2_01_0) (swap23CG5 x) = t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 (symQ k2_Qu_deg_r2_01_0) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k2_Qu_deg_r2_01_0 8 ⟨_, idx_deg_r2_01_0_lt _ _ _⟩ ⟨_, idx_deg_r2_01_0_lt _ _ _⟩)
  have hs_2 : t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k2_Qu_deg_r2_01_1) (swap23CG5 x) = t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k2_Qu_deg_r2_01_1) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k2_Qu_deg_r2_01_1 7 ⟨_, idx_deg_r2_01_1_lt _ _ _⟩ ⟨_, idx_deg_r2_01_1_lt _ _ _⟩)
  have hs_3 : t_q0_ab_tree 1 k2_c_q0ab01 (swap23CG5 x) = t_q0_ab_tree 1 k2_c_q0ab01 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_4 : t_q3a_ab_tree 1 k2_c_q3aab01 (swap23CG5 x) = t_q3a_ab_tree 1 k2_c_q3aab01 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private def k2_cd01a (g : CG5) : ℤ := t_cb_tree 1 k2_c_cb01 g + t_mindeg_tree 1 61 200 k2_c_md_1 g
private lemma k2_cd01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k2_cd01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k2_cd01a, t_cb_tree, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k2_cd01a, t_cb_tree, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def cert_k2 (g : CG5) : ℤ := t_sos_u2_one_mat (symQ k2_Qu_u2_one) g + t_sos_r1_0_mat (symQ k2_Qu_r1_0) g + ((k2_de00s g + k2_de00a g) + (k2_de01s g + k2_de01a g)) + ((k2_cd00s g + k2_cd00a g) + (k2_cd01s g + k2_cd01a g))
private def symFast_k2 (g : CG5) : ℤ := sum_u2_fast (symQ k2_Qu_u2_one) g + sum_r1_fast (symQ k2_Qu_r1_0) g + sum_de_fast k2_de00s k2_de00a k2_de01s k2_de01a g + sum_cd_fast k2_cd00s k2_cd00a k2_cd01s k2_cd01a g
private lemma symEval720_cert_k2_eq (g : CG5) : symEval720 cert_k2 g = symFast_k2 g := by
  unfold cert_k2 symFast_k2
  rw [symEval720_add, symEval720_add, symEval720_add]
  rw [symEval720_u2_mat (symQ k2_Qu_u2_one) (symQ_sym k2_Qu_u2_one 9) g, symEval720_r1_mat (symQ k2_Qu_r1_0) (symQ_sym k2_Qu_r1_0 22) g, symEval720_de_fast k2_de00s k2_de00a k2_de01s k2_de01a k2_de00s_zero k2_de00a_zero k2_de01s_zero k2_de01a_zero k2_de00s_sym k2_de01s_sym g, symEval720_cd_fast k2_cd00s k2_cd00a k2_cd01s k2_cd01a k2_cd00s_zero k2_cd00a_zero k2_cd01s_zero k2_cd01a_zero k2_cd00s_sym k2_cd01s_sym g]
private lemma cert_k2_neg_0 : ∀ i : Fin 10, symFast_k2 (canon71 (i.val)) < 0 := by decide +kernel
private lemma cert_k2_neg_1 : ∀ i : Fin 10, symFast_k2 (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_k2_neg_2 : ∀ i : Fin 10, symFast_k2 (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_k2_neg_3 : ∀ i : Fin 10, symFast_k2 (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_k2_neg_4 : ∀ i : Fin 10, symFast_k2 (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_k2_neg_5 : ∀ i : Fin 10, symFast_k2 (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_k2_neg_6 : ∀ i : Fin 11, symFast_k2 (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_k2_neg : ∀ k : Fin 71, symEval720 cert_k2 (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_k2 (canon71 n) < 0) cert_k2_neg_0 cert_k2_neg_1 cert_k2_neg_2 cert_k2_neg_3 cert_k2_neg_4 cert_k2_neg_5 cert_k2_neg_6
  intro k; rw [symEval720_cert_k2_eq]; exact h k
private lemma bichrom_mindeg_lt_61_200 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hCaseB : ∀ u w : V, col u ≠ col w → ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ))
    (h3e : 3 * Fintype.card V ^ 2 < 25 * H.edgeSet.ncard) :
    ∃ v : V, 200 * (H.neighborSet v).ncard < 61 * Fintype.card V := by
  classical
  by_contra hmdN; push Not at hmdN
  have hmd : ∀ v : V, (61 : ℤ) * (Fintype.card V : ℤ) ≤ (200 : ℤ) * ((H.neighborSet v).ncard : ℤ) := fun v => by exact_mod_cast hmdN v
  have he_ge : (3 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ (25 : ℤ) * (H.edgeSet.ncard : ℤ) := by exact_mod_cast le_of_lt h3e
  refine flag5_3col_refute H hTF hn col hcol cert_k2 cert_k2_neg (fun π => ?_)
  set col' : V → Fin 3 := π ∘ col
  have hcol' : ∀ u v : V, H.Adj u v → col' u ≠ col' v := fun u v h heq => hcol u v h (π.injective heq)
  have hCaseB' : ∀ u w : V, col' u ≠ col' w → ¬ H.Adj u w →
      2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V :=
    fun u w hne hna => hCaseB u w (fun heq => hne (congrArg π heq)) hna
  dsimp only [cert_k2]
  have h_u2 : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sos_u2_nn H col' (all_k_ws 22) k2_Qu_u2_one k2_hQeq_u2_one rfl
  have h_r1 : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sos_r1_nn H col' (all_k_ws 14) k2_Qu_r1_0 k2_hQeq_r1_0 rfl
  have h_de :=
    sum_add_nonneg
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sos_r3_nn H col' 0 0 0 false false false 17 idx_r3_000_000 idx_r3_000_000_lt (all_k_ws 15) k2_Qu_r3_000_000 k2_hQeq_r3_000_000 rfl)
              (sos_r3_nn H col' 0 0 1 false false false 14 idx_r3_001_000 idx_r3_001_000_lt (all_k_ws 16) k2_Qu_r3_001_000 k2_hQeq_r3_001_000 rfl))
            (sos_r3_nn H col' 0 0 1 false false true 12 idx_r3_001_001 idx_r3_001_001_lt (all_k_ws 17) k2_Qu_r3_001_001 k2_hQeq_r3_001_001 rfl))
          (sos_r3_nn H col' 0 0 1 false true true 11 idx_r3_001_011 idx_r3_001_011_lt (all_k_ws 18) k2_Qu_r3_001_011 k2_hQeq_r3_001_011 rfl))
        (sum_zero_nonneg (α := Fin 5 → V)))
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sos_r3_nn H col' 0 1 2 false false false 12 idx_r3_012_000 idx_r3_012_000_lt (all_k_ws 19) k2_Qu_r3_012_000 k2_hQeq_r3_012_000 rfl)
            (sos_r3_nn H col' 0 1 2 false false true 11 idx_r3_012_001 idx_r3_012_001_lt (all_k_ws 20) k2_Qu_r3_012_001 k2_hQeq_r3_012_001 rfl))
          (sos_r3_nn H col' 0 1 2 false true true 10 idx_r3_012_011 idx_r3_012_011_lt (all_k_ws 21) k2_Qu_r3_012_011 k2_hQeq_r3_012_011 rfl))
        (sum_zero_nonneg (α := Fin 5 → V)))
  have h_cd :=
    sum_add_nonneg
      (sum_add_nonneg
        (sos_deg_nn H col' hdeg 0 0 false 9 idx_deg_r2_00_0 idx_deg_r2_00_0_lt (all_k_ws 11) k2_Qu_deg_r2_00_0 k2_hQeq_deg_r2_00_0 rfl)
        (sum_t_mindeg_tree_nonneg H col' 0 61 200 hmd k2_c_md_0 hnn_k2_c_md_0))
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sum_add_nonneg
                (sos_cb_nn H col' hCaseB' 0 1 (by decide) 8 idx_cb_r2_01 idx_cb_r2_01_lt (all_k_ws 10) k2_Qu_cb_r2_01 k2_hQeq_cb_r2_01 rfl)
                (sos_deg_nn H col' hdeg 0 1 false 8 idx_deg_r2_01_0 idx_deg_r2_01_0_lt (all_k_ws 12) k2_Qu_deg_r2_01_0 k2_hQeq_deg_r2_01_0 rfl))
              (sos_deg_nn H col' hdeg 0 1 true 7 idx_deg_r2_01_1 idx_deg_r2_01_1_lt (all_k_ws 13) k2_Qu_deg_r2_01_1 k2_hQeq_deg_r2_01_1 rfl))
            (sum_t_q0_ab_tree_nonneg H col' hCaseB' hQ0 1 (by decide) k2_c_q0ab01 hnn_k2_c_q0ab01))
          (sum_t_q3a_ab_tree_nonneg H col' hCaseB' hQ3a 1 (by decide) k2_c_q3aab01 hnn_k2_c_q3aab01))
        (sum_add_nonneg
          (sum_t_cb_tree_nonneg H col' hCaseB' 1 (by decide) k2_c_cb01 hnn_k2_c_cb01)
          (sum_t_mindeg_tree_nonneg H col' 1 61 200 hmd k2_c_md_1 hnn_k2_c_md_1)))
  exact sum_add_nonneg (sum_add_nonneg (sum_add_nonneg h_u2 h_r1) h_de) h_cd
end Cert_k2
section Cert_k3
private def k3_Qu_cb_r2_01 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>4578509| 1=> -3309037| 2=>1770509| 3=> -4151437| 4=> -2424708| 5=> -1745576| 6=> -622376| 7=> -6755481| _=>0)| 1=>(match j with | 1=>5158482| 2=> -4151437| 3=>4905762| 4=>2002370| 5=>1057771| 6=>1394731| 7=>8104649| _=>0)| 2=>(match j with | 2=>4578509| 3=> -3309037| 4=> -2424708| 5=> -622376| 6=> -1745576| 7=> -6755481| _=>0)| 3=>(match j with | 3=>5158482| 4=>2002370| 5=>1394731| 6=>1057771| 7=>8104649| _=>0)| 4=>(match j with | 4=>2970652| 5=>1072350| 6=>1072350| 7=>4980928| _=>0)| 5=>(match j with | 5=>873563| 6=>424283| 7=>2342862| _=>0)| 6=>(match j with | 6=>873563| 7=>2342862| _=>0)| 7=>(match j with | 7=>14527795| _=>0)| _=>0
private lemma k3_hQeq_cb_r2_01 : ∀ i j : Fin 8, evalPairs (all_k_ws 23) i.val j.val = (symQ k3_Qu_cb_r2_01) i.val j.val := symQ_eq_of_upper (all_k_ws 23) k3_Qu_cb_r2_01 8 (by decide +kernel)
private def k3_Qu_deg_r2_00_0 (i j : Nat) : ℤ :=
  match i with | 1=>(match j with | 1=>60297| 2=>24015| 3=>23022| 4=>109962| 5=> -60297| 6=> -24015| 7=> -23022| 8=> -109962| _=>0)| 2=>(match j with | 2=>211641| 3=>273978| 4=> -26154| 5=> -24015| 6=> -211641| 7=> -273978| 8=>26154| _=>0)| 3=>(match j with | 3=>355806| 4=> -49680| 5=> -23022| 6=> -273978| 7=> -355806| 8=>49680| _=>0)| 4=>(match j with | 4=>224748| 5=> -109962| 6=>26154| 7=>49680| 8=> -224748| _=>0)| 5=>(match j with | 5=>60297| 6=>24015| 7=>23022| 8=>109962| _=>0)| 6=>(match j with | 6=>211641| 7=>273978| 8=> -26154| _=>0)| 7=>(match j with | 7=>355806| 8=> -49680| _=>0)| 8=>(match j with | 8=>224748| _=>0)| _=>0
private lemma k3_hQeq_deg_r2_00_0 : ∀ i j : Fin 9, evalPairs (all_k_ws 24) i.val j.val = (symQ k3_Qu_deg_r2_00_0) i.val j.val := symQ_eq_of_upper (all_k_ws 24) k3_Qu_deg_r2_00_0 9 (by decide +kernel)
private def k3_Qu_deg_r2_01_0 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>6264| 1=> -3132| 2=> -56376| 3=>18792| 4=>6264| 5=>3132| 6=>93960| 7=>56376| _=>0)| 1=>(match j with | 1=>1566| 2=>28188| 3=> -9396| 4=> -3132| 5=> -1566| 6=> -46980| 7=> -28188| _=>0)| 2=>(match j with | 2=>507384| 3=> -169128| 4=> -56376| 5=> -28188| 6=> -845640| 7=> -507384| _=>0)| 3=>(match j with | 3=>56376| 4=>18792| 5=>9396| 6=>281880| 7=>169128| _=>0)| 4=>(match j with | 4=>6264| 5=>3132| 6=>93960| 7=>56376| _=>0)| 5=>(match j with | 5=>1566| 6=>46980| 7=>28188| _=>0)| 6=>(match j with | 6=>1409400| 7=>845640| _=>0)| 7=>(match j with | 7=>507384| _=>0)| _=>0
private lemma k3_hQeq_deg_r2_01_0 : ∀ i j : Fin 8, evalPairs (all_k_ws 25) i.val j.val = (symQ k3_Qu_deg_r2_01_0) i.val j.val := symQ_eq_of_upper (all_k_ws 25) k3_Qu_deg_r2_01_0 8 (by decide +kernel)
private def k3_Qu_deg_r2_01_1 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>1116594| 1=>1250353| 2=> -1214955| 3=>52955| 4=> -575927| 5=> -983311| 6=>478472| _=>0)| 1=>(match j with | 1=>1450699| 2=> -1307262| 3=>213750| 4=> -762877| 5=> -1219799| 6=>436160| _=>0)| 2=>(match j with | 2=>1404393| 3=>183195| 4=>463902| 5=>869508| 6=> -654714| _=>0)| 3=>(match j with | 3=>706265| 4=> -502030| 5=> -633020| 6=> -368250| _=>0)| 4=>(match j with | 4=>628659| 5=>894465| 6=>28348| _=>0)| 5=>(match j with | 5=>1360527| 6=> -103912| _=>0)| 6=>(match j with | 6=>433678| _=>0)| _=>0
private lemma k3_hQeq_deg_r2_01_1 : ∀ i j : Fin 7, evalPairs (all_k_ws 26) i.val j.val = (symQ k3_Qu_deg_r2_01_1) i.val j.val := symQ_eq_of_upper (all_k_ws 26) k3_Qu_deg_r2_01_1 7 (by decide +kernel)
private def k3_Qu_r1_0 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>92662| 1=> -75862| 2=>11952| 3=> -104694| 4=> -18024| 5=> -75862| 6=>11952| 7=> -104694| 8=> -18024| 9=>468| 10=>175880| 11=> -25000| 12=> -252808| 13=>169688| 14=>260832| 15=> -65552| 16=>260832| 17=> -65552| 18=> -72444| 19=>468| 20=>175880| 21=> -25000| _=>0)| 1=>(match j with | 1=>1301668| 2=> -1028458| 3=> -520422| 4=>192016| 5=>1062282| 6=> -1126444| 7=> -679746| 8=>362168| 9=>202852| 10=> -917663| 11=> -481772| 12=> -465113| 13=> -601945| 14=> -491709| 15=>1158244| 16=> -437915| 17=>1121622| 18=> -130860| 19=>322636| 20=> -1052757| 21=> -526810| _=>0)| 2=>(match j with | 2=>2599715| 3=>1266882| 4=> -103537| 5=> -1126444| 6=>1658357| 7=>855588| 8=> -38455| 9=> -1181516| 10=>1067578| 11=>546822| 12=>180761| 13=>795750| 14=>335920| 15=> -1525006| 16=> -451514| 17=> -1840120| 18=>193264| 19=> -668900| 20=>408574| 21=>132252| _=>0)| 3=>(match j with | 3=>2485114| 4=>789012| 5=> -679746| 6=>855588| 7=>1687136| 8=>727392| 9=> -425472| 10=>93780| 11=> -835220| 12=>774340| 13=> -1239105| 14=> -365612| 15=> -969093| 16=> -1371406| 17=> -1196987| 18=> -1265607| 19=> -280644| 20=> -246220| 21=> -1213246| _=>0)| 4=>(match j with | 4=>1378563| 5=>362168| 6=> -38455| 7=>727392| 8=>773573| 9=>412312| 10=> -548365| 11=> -1733319| 12=> -590264| 13=> -1625794| 14=> -189223| 15=> -115363| 16=> -396833| 17=> -155853| 18=> -1217800| 19=>245008| 20=> -58863| 21=> -1573681| _=>0)| 5=>(match j with | 5=>1301668| 6=> -1028458| 7=> -520422| 8=>192016| 9=>322636| 10=> -1052757| 11=> -526810| 12=> -465113| 13=> -601945| 14=> -437915| 15=>1121622| 16=> -491709| 17=>1158244| 18=> -130860| 19=>202852| 20=> -917663| 21=> -481772| _=>0)| 6=>(match j with | 6=>2599715| 7=>1266882| 8=> -103537| 9=> -668900| 10=>408574| 11=>132252| 12=>180761| 13=>795750| 14=> -451514| 15=> -1840120| 16=>335920| 17=> -1525006| 18=>193264| 19=> -1181516| 20=>1067578| 21=>546822| _=>0)| 7=>(match j with | 7=>2485114| 8=>789012| 9=> -280644| 10=> -246220| 11=> -1213246| 12=>774340| 13=> -1239105| 14=> -1371406| 15=> -1196987| 16=> -365612| 17=> -969093| 18=> -1265607| 19=> -425472| 20=>93780| 21=> -835220| _=>0)| 8=>(match j with | 8=>1378563| 9=>245008| 10=> -58863| 11=> -1573681| 12=> -590264| 13=> -1625794| 14=> -396833| 15=> -155853| 16=> -189223| 17=> -115363| 18=> -1217800| 19=>412312| 20=> -548365| 21=> -1733319| _=>0)| 9=>(match j with | 9=>1304619| 10=> -477751| 11=> -809910| 12=> -541454| 13=> -716550| 14=> -236118| 15=>490831| 16=>182914| 17=>713437| 18=> -32368| 19=>854053| 20=>39959| 21=> -513966| _=>0)| 10=>(match j with | 10=>1797652| 11=>795239| 12=> -66407| 13=>870554| 14=>1357209| 15=> -812528| 16=>563961| 17=> -1114726| 18=>133864| 19=>39959| 20=>740626| 21=>236999| _=>0)| 11=>(match j with | 11=>2863194| 12=>1094811| 13=>2553464| 14=>706849| 15=>91552| 16=> -15161| 17=> -126498| 18=>1930760| 19=> -513966| 20=>236999| 21=>2395632| _=>0)| 12=>(match j with | 12=>2125808| 13=>106483| 14=> -575213| 15=> -156772| 16=> -575213| 17=> -156772| 18=>185095| 19=> -541454| 20=> -66407| 21=>1094811| _=>0)| 13=>(match j with | 13=>3458208| 14=>503285| 15=> -530535| 16=>503285| 17=> -530535| 18=>2117821| 19=> -716550| 20=>870554| 21=>2553464| _=>0)| 14=>(match j with | 14=>2685575| 15=>72928| 16=>694461| 17=> -424338| 18=>80877| 19=>182914| 20=>563961| 21=> -15161| _=>0)| 15=>(match j with | 15=>1889824| 16=> -424338| 17=>1698688| 18=>181167| 19=>713437| 20=> -1114726| 21=> -126498| _=>0)| 16=>(match j with | 16=>2685575| 17=>72928| 18=>80877| 19=> -236118| 20=>1357209| 21=>706849| _=>0)| 17=>(match j with | 17=>1889824| 18=>181167| 19=>490831| 20=> -812528| 21=>91552| _=>0)| 18=>(match j with | 18=>2173003| 19=> -32368| 20=>133864| 21=>1930760| _=>0)| 19=>(match j with | 19=>1304619| 20=> -477751| 21=> -809910| _=>0)| 20=>(match j with | 20=>1797652| 21=>795239| _=>0)| 21=>(match j with | 21=>2863194| _=>0)| _=>0
private lemma k3_hQeq_r1_0 : ∀ i j : Fin 22, evalPairs (all_k_ws 27) i.val j.val = (symQ k3_Qu_r1_0) i.val j.val := symQ_eq_of_upper (all_k_ws 27) k3_Qu_r1_0 22 (by decide +kernel)
private def k3_Qu_r3_000_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>31392| 1=>235440| 2=> -219744| 3=> -219744| 4=>39240| 5=> -219744| 6=>39240| 7=>39240| 8=> -219744| 9=>235440| 10=> -219744| 11=> -219744| 12=>39240| 13=> -219744| 14=>39240| 15=>39240| 16=> -219744| _=>0)| 1=>(match j with | 1=>1765800| 2=> -1648080| 3=> -1648080| 4=>294300| 5=> -1648080| 6=>294300| 7=>294300| 8=> -1648080| 9=>1765800| 10=> -1648080| 11=> -1648080| 12=>294300| 13=> -1648080| 14=>294300| 15=>294300| 16=> -1648080| _=>0)| 2=>(match j with | 2=>1538208| 3=>1538208| 4=> -274680| 5=>1538208| 6=> -274680| 7=> -274680| 8=>1538208| 9=> -1648080| 10=>1538208| 11=>1538208| 12=> -274680| 13=>1538208| 14=> -274680| 15=> -274680| 16=>1538208| _=>0)| 3=>(match j with | 3=>1538208| 4=> -274680| 5=>1538208| 6=> -274680| 7=> -274680| 8=>1538208| 9=> -1648080| 10=>1538208| 11=>1538208| 12=> -274680| 13=>1538208| 14=> -274680| 15=> -274680| 16=>1538208| _=>0)| 4=>(match j with | 4=>49050| 5=> -274680| 6=>49050| 7=>49050| 8=> -274680| 9=>294300| 10=> -274680| 11=> -274680| 12=>49050| 13=> -274680| 14=>49050| 15=>49050| 16=> -274680| _=>0)| 5=>(match j with | 5=>1538208| 6=> -274680| 7=> -274680| 8=>1538208| 9=> -1648080| 10=>1538208| 11=>1538208| 12=> -274680| 13=>1538208| 14=> -274680| 15=> -274680| 16=>1538208| _=>0)| 6=>(match j with | 6=>49050| 7=>49050| 8=> -274680| 9=>294300| 10=> -274680| 11=> -274680| 12=>49050| 13=> -274680| 14=>49050| 15=>49050| 16=> -274680| _=>0)| 7=>(match j with | 7=>49050| 8=> -274680| 9=>294300| 10=> -274680| 11=> -274680| 12=>49050| 13=> -274680| 14=>49050| 15=>49050| 16=> -274680| _=>0)| 8=>(match j with | 8=>1538208| 9=> -1648080| 10=>1538208| 11=>1538208| 12=> -274680| 13=>1538208| 14=> -274680| 15=> -274680| 16=>1538208| _=>0)| 9=>(match j with | 9=>1765800| 10=> -1648080| 11=> -1648080| 12=>294300| 13=> -1648080| 14=>294300| 15=>294300| 16=> -1648080| _=>0)| 10=>(match j with | 10=>1538208| 11=>1538208| 12=> -274680| 13=>1538208| 14=> -274680| 15=> -274680| 16=>1538208| _=>0)| 11=>(match j with | 11=>1538208| 12=> -274680| 13=>1538208| 14=> -274680| 15=> -274680| 16=>1538208| _=>0)| 12=>(match j with | 12=>49050| 13=> -274680| 14=>49050| 15=>49050| 16=> -274680| _=>0)| 13=>(match j with | 13=>1538208| 14=> -274680| 15=> -274680| 16=>1538208| _=>0)| 14=>(match j with | 14=>49050| 15=>49050| 16=> -274680| _=>0)| 15=>(match j with | 15=>49050| 16=> -274680| _=>0)| 16=>(match j with | 16=>1538208| _=>0)| _=>0
private lemma k3_hQeq_r3_000_000 : ∀ i j : Fin 17, evalPairs (all_k_ws 28) i.val j.val = (symQ k3_Qu_r3_000_000) i.val j.val := symQ_eq_of_upper (all_k_ws 28) k3_Qu_r3_000_000 17 (by decide +kernel)
private def k3_Qu_r3_001_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>447015| 1=>1025010| 2=> -1149625| 3=>32035| 4=>32035| 5=> -227400| 6=> -287630| 7=> -931325| 8=> -124615| 9=>786195| 10=> -124615| 11=>786195| 12=> -75800| 13=>850370| _=>0)| 1=>(match j with | 1=>3737580| 2=> -3490550| 3=>2677010| 4=>2677010| 5=>775320| 6=> -4117540| 7=> -677950| 8=>247030| 9=> -368550| 10=>247030| 11=> -368550| 12=>258440| 13=>1487500| _=>0)| 2=>(match j with | 2=>3482875| 3=> -1686025| 4=> -1686025| 5=> -213900| 6=>2869650| 7=>1497375| 8=> -7675| 9=> -684525| 10=> -7675| 11=> -684525| 12=> -71300| 13=> -1902150| _=>0)| 3=>(match j with | 3=>4888675| 4=>4888675| 5=>2417460| 6=> -6510630| 7=>2668875| 8=>990985| 9=> -4018785| 10=>990985| 11=> -4018785| 12=>805820| 13=> -806910| _=>0)| 4=>(match j with | 4=>4888675| 5=>2417460| 6=> -6510630| 7=>2668875| 8=>990985| 9=> -4018785| 10=>990985| 11=> -4018785| 12=>805820| 13=> -806910| _=>0)| 5=>(match j with | 5=>1327860| 6=> -3086160| 7=>1836300| 8=>561420| 9=> -2429640| 10=>561420| 11=> -2429640| 12=>442620| 13=> -864840| _=>0)| 6=>(match j with | 6=>8805020| 7=> -3034150| 8=> -1247890| 9=>4906650| 10=> -1247890| 11=>4906650| 12=> -1028720| 13=>605500| _=>0)| 7=>(match j with | 7=>3471875| 8=>819425| 9=> -3919425| 10=>819425| 11=> -3919425| 12=>612100| 13=> -2257550| _=>0)| 8=>(match j with | 8=>239355| 9=> -1053075| 10=>239355| 11=> -1053075| 12=>187140| 13=> -414650| _=>0)| 9=>(match j with | 9=>4781295| 10=> -1053075| 11=>4781295| 12=> -809880| 13=>2219370| _=>0)| 10=>(match j with | 10=>239355| 11=> -1053075| 12=>187140| 13=> -414650| _=>0)| 11=>(match j with | 11=>4781295| 12=> -809880| 13=>2219370| _=>0)| 12=>(match j with | 12=>147540| 13=> -288280| _=>0)| 13=>(match j with | 13=>1771820| _=>0)| _=>0
private lemma k3_hQeq_r3_001_000 : ∀ i j : Fin 14, evalPairs (all_k_ws 29) i.val j.val = (symQ k3_Qu_r3_001_000) i.val j.val := symQ_eq_of_upper (all_k_ws 29) k3_Qu_r3_001_000 14 (by decide +kernel)
private def k3_Qu_r3_001_001 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>5387101| 1=>4991032| 2=> -1754948| 3=> -3762124| 4=>223239| 5=>27887| 6=> -4847311| 7=> -4080964| 8=> -5953356| 9=> -3892448| 10=>372408| 11=> -1033766| _=>0)| 1=>(match j with | 1=>14926642| 2=> -1534789| 3=> -9967199| 4=>781220| 5=>3528183| 6=> -11161763| 7=>163068| 8=> -13639256| 9=> -3436146| 10=> -1885311| 11=> -1036231| _=>0)| 2=>(match j with | 2=>1768165| 3=>1959838| 4=> -699007| 5=>4256728| 6=> -358839| 7=>498138| 8=>1771971| 9=>1293795| 10=> -1050169| 11=> -2309095| _=>0)| 3=>(match j with | 3=>10035279| 4=>4000589| 5=> -999533| 6=>5744254| 7=> -482056| 8=>5989217| 9=> -366623| 10=> -2745008| 11=> -27414| _=>0)| 4=>(match j with | 4=>10745165| 5=> -2772780| 6=> -1441614| 7=>533128| 8=> -7126936| 9=> -7164790| 10=> -5992061| 11=>3093727| _=>0)| 5=>(match j with | 5=>24385235| 6=> -13962150| 7=>4214884| 8=> -2470297| 9=>3650618| 10=> -6757954| 11=> -9627670| _=>0)| 6=>(match j with | 6=>16092863| 7=> -2395376| 8=>11984731| 9=>1263548| 10=>7062409| 11=>4698461| _=>0)| 7=>(match j with | 7=>10986198| 8=>1371070| 9=>7003944| 10=> -4549816| 11=>2839492| _=>0)| 8=>(match j with | 8=>17082102| 9=>8313158| 10=>5595539| 11=>283453| _=>0)| 9=>(match j with | 9=>11013243| 10=>571549| 11=> -209785| _=>0)| 10=>(match j with | 10=>8444667| 11=>633317| _=>0)| 11=>(match j with | 11=>6387705| _=>0)| _=>0
private lemma k3_hQeq_r3_001_001 : ∀ i j : Fin 12, evalPairs (all_k_ws 30) i.val j.val = (symQ k3_Qu_r3_001_001) i.val j.val := symQ_eq_of_upper (all_k_ws 30) k3_Qu_r3_001_001 12 (by decide +kernel)
private def k3_Qu_r3_012_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>6636721| 1=> -6839686| 2=> -7589302| 3=>140721| 4=>4887617| 5=> -4403434| 6=> -6589814| 7=> -2108127| 8=>4075533| 9=> -3903690| 10=> -5340454| 11=> -3232551| _=>0)| 1=>(match j with | 1=>7204624| 2=>7758688| 3=>540750| 4=> -5546870| 5=>5403916| 6=>7019936| 7=>2202942| 8=> -4946634| 9=>5034540| 10=>6096496| 11=>3034038| _=>0)| 2=>(match j with | 2=>8703856| 3=> -437010| 4=> -5383910| 5=>4686892| 6=>7443632| 7=>2398494| 8=> -4359978| 9=>4056780| 10=>5868352| 11=>3816246| _=>0)| 3=>(match j with | 3=>3022173| 4=> -2140719| 5=>3718470| 6=>866670| 7=>88893| 8=> -3199959| 9=>4370310| 10=>2496270| 11=> -1377747| _=>0)| 4=>(match j with | 4=>5267857| 5=> -6076490| 6=> -5601190| 7=> -1651839| 8=>5444397| 9=> -6185130| 10=> -5872790| 11=> -1407399| _=>0)| 5=>(match j with | 5=>7734244| 6=>5642924| 7=>1567398| 8=> -6853266| 9=>8212260| 10=>6837964| 11=>491862| _=>0)| 6=>(match j with | 6=>6878704| 7=>2137758| 8=> -5142186| 9=>5360460| 10=>6172544| 11=>2773302| _=>0)| 7=>(match j with | 7=>675549| 8=> -1439991| 9=>1437030| 10=>1811838| 11=>968877| _=>0)| 8=>(match j with | 8=>6079941| 9=> -7244370| 10=> -6119946| 11=> -560007| _=>0)| 9=>(match j with | 9=>8864100| 10=>6990060| 11=> -29610| _=>0)| 10=>(match j with | 10=>6552784| 11=>1469622| _=>0)| 11=>(match j with | 11=>2142189| _=>0)| _=>0
private lemma k3_hQeq_r3_012_000 : ∀ i j : Fin 12, evalPairs (all_k_ws 31) i.val j.val = (symQ k3_Qu_r3_012_000) i.val j.val := symQ_eq_of_upper (all_k_ws 31) k3_Qu_r3_012_000 12 (by decide +kernel)
private def k3_Qu_r3_012_001 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>175622| 1=>435796| 2=>435796| 3=> -262364| 4=> -155390| 5=>238560| 6=> -206700| 7=> -262364| 8=> -155390| 9=>238560| 10=> -206700| _=>0)| 1=>(match j with | 1=>6806817| 2=> -4610963| 3=> -7110879| 4=>5356190| 5=>1206690| 6=> -9420516| 7=>5882761| 8=> -6106390| 9=> -321750| 10=>8398884| _=>0)| 2=>(match j with | 2=>6806817| 3=>5882761| 4=> -6106390| 5=> -321750| 6=>8398884| 7=> -7110879| 8=>5356190| 9=>1206690| 10=> -9420516| _=>0)| 3=>(match j with | 3=>8153379| 4=> -6210400| 5=> -1150350| 6=>10715088| 7=> -7203941| 8=>6721640| 9=> -231630| 10=> -10088112| _=>0)| 4=>(match j with | 4=>5909040| 5=>542220| 6=> -8708680| 7=>6721640| 8=> -5620740| 9=> -1154220| 10=>9077120| _=>0)| 5=>(match j with | 5=>2369460| 6=> -1115160| 7=> -231630| 8=> -1154220| 9=>983940| 10=>515640| _=>0)| 6=>(match j with | 6=>14389744| 7=> -10088112| 8=>9077120| 9=>515640| 10=> -13902656| _=>0)| 7=>(match j with | 7=>8153379| 8=> -6210400| 9=> -1150350| 10=>10715088| _=>0)| 8=>(match j with | 8=>5909040| 9=>542220| 10=> -8708680| _=>0)| 9=>(match j with | 9=>2369460| 10=> -1115160| _=>0)| 10=>(match j with | 10=>14389744| _=>0)| _=>0
private lemma k3_hQeq_r3_012_001 : ∀ i j : Fin 11, evalPairs (all_k_ws 32) i.val j.val = (symQ k3_Qu_r3_012_001) i.val j.val := symQ_eq_of_upper (all_k_ws 32) k3_Qu_r3_012_001 11 (by decide +kernel)
private def k3_Qu_r3_012_011 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>635187| 1=>2177784| 2=> -181482| 3=>635187| 4=>2177784| 5=> -181482| 6=> -1361115| 7=> -2359266| 8=> -2359266| 9=> -2722230| _=>0)| 1=>(match j with | 1=>7466688| 2=> -622224| 3=>2177784| 4=>7466688| 5=> -622224| 6=> -4666680| 7=> -8088912| 8=> -8088912| 9=> -9333360| _=>0)| 2=>(match j with | 2=>51852| 3=> -181482| 4=> -622224| 5=>51852| 6=>388890| 7=>674076| 8=>674076| 9=>777780| _=>0)| 3=>(match j with | 3=>635187| 4=>2177784| 5=> -181482| 6=> -1361115| 7=> -2359266| 8=> -2359266| 9=> -2722230| _=>0)| 4=>(match j with | 4=>7466688| 5=> -622224| 6=> -4666680| 7=> -8088912| 8=> -8088912| 9=> -9333360| _=>0)| 5=>(match j with | 5=>51852| 6=>388890| 7=>674076| 8=>674076| 9=>777780| _=>0)| 6=>(match j with | 6=>2916675| 7=>5055570| 8=>5055570| 9=>5833350| _=>0)| 7=>(match j with | 7=>8762988| 8=>8762988| 9=>10111140| _=>0)| 8=>(match j with | 8=>8762988| 9=>10111140| _=>0)| 9=>(match j with | 9=>11666700| _=>0)| _=>0
private lemma k3_hQeq_r3_012_011 : ∀ i j : Fin 10, evalPairs (all_k_ws 33) i.val j.val = (symQ k3_Qu_r3_012_011) i.val j.val := symQ_eq_of_upper (all_k_ws 33) k3_Qu_r3_012_011 10 (by decide +kernel)
private def k3_c_floor (r3 : Fin 3) (r4 : Fin 3) : ℤ :=
  match r3, r4 with | 0,0=>202897| 0,1=>1655853| 0,2=>143634| 1,1=>3197| 2,2=>331613| _,_=>0
private lemma hnn_k3_c_floor : ∀ (r3 : Fin 3) (r4 : Fin 3), 0 ≤ k3_c_floor r3 r4 := by decide +kernel
private def k3_c_q0ab01 (re : Fin 3) (rae : Bool) (rbe : Bool) : ℤ :=
  match re, rae, rbe with | 2,true,true=>649956| _,_,_=>0
private lemma hnn_k3_c_q0ab01 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool), 0 ≤ k3_c_q0ab01 re rae rbe := by decide +kernel
private def k3_c_q3aab01 (re : Fin 3) (rae : Bool) (rbe : Bool) : ℤ :=
  match re, rae, rbe with | 0,false,true=>54937| 2,true,true=>500416| _,_,_=>0
private lemma hnn_k3_c_q3aab01 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool), 0 ≤ k3_c_q3aab01 re rae rbe := by decide +kernel
private def k3_c_cb01 (r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool) : ℤ :=
  match r2, r3, rac, rad, rbc, rbd, rcd with | 0,1,false,true,true,false,true=>281582| _,_,_,_,_,_,_=>0
private lemma hnn_k3_c_cb01 : ∀ (r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool), 0 ≤ k3_c_cb01 r2 r3 rac rad rbc rbd rcd := by decide +kernel
private def k3_c_q3ba_0 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 0,false,false,false=>10775| _,_,_,_=>0
private lemma hnn_k3_c_q3ba_0 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k3_c_q3ba_0 r2 rab rac rbc := by decide +kernel
private def k3_c_q3aa_1 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 1,true,true,false=>91| 2,false,true,true=>16286| _,_,_,_=>0
private lemma hnn_k3_c_q3aa_1 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k3_c_q3aa_1 r2 rab rac rbc := by decide +kernel
private def k3_c_q3ba_1 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 1,true,true,false=>2746| 2,false,false,false=>8153| 2,false,true,true=>4182| 2,true,true,false=>391011| _,_,_,_=>0
private lemma hnn_k3_c_q3ba_1 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k3_c_q3ba_1 r2 rab rac rbc := by decide +kernel
private def k3_c_b3ts_01 (re : Fin 3) (rae : Bool) (rbe : Bool) (rce : Bool) : ℤ :=
  match re, rae, rbe, rce with | 0,false,false,true=>25870763| 1,false,false,false=>2719790| 1,true,true,false=>32856354| 2,false,true,false=>37485610| 2,false,true,true=>90793189| 2,true,true,false=>3063116| 2,true,true,true=>8959972| _,_,_,_=>0
private lemma hnn_k3_c_b3ts_01 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool) (rce : Bool), 0 ≤ k3_c_b3ts_01 re rae rbe rce := by decide +kernel
private def k3_de00s (g : CG5) : ℤ := t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k3_Qu_r3_000_000) g + t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k3_Qu_r3_001_000) g + t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k3_Qu_r3_001_001) g + t_q3b_a_tree 0 k3_c_q3ba_0 g + (764291 : ℤ) * t_b3_q0 0 0 1 g + (306773 : ℤ) * t_b3_q3a 0 0 1 g
private lemma k3_de00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k3_de00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k3_de00s, t_b3_q0, t_b3_q3a, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hb, hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k3_de00s, t_b3_q0, t_b3_q3a, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hb, hbn]
private lemma k3_de00s_sym (x : CG5) : k3_de00s (swap34CG5 x) = k3_de00s x := by
  dsimp only [k3_de00s]
  have hs_0 : t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k3_Qu_r3_000_000) (swap34CG5 x) = t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k3_Qu_r3_000_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k3_Qu_r3_000_000 17 ⟨_, idx_r3_000_000_lt _ _ _ _⟩ ⟨_, idx_r3_000_000_lt _ _ _ _⟩
  have hs_1 : t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k3_Qu_r3_001_000) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k3_Qu_r3_001_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k3_Qu_r3_001_000 14 ⟨_, idx_r3_001_000_lt _ _ _ _⟩ ⟨_, idx_r3_001_000_lt _ _ _ _⟩
  have hs_2 : t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k3_Qu_r3_001_001) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k3_Qu_r3_001_001) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k3_Qu_r3_001_001 12 ⟨_, idx_r3_001_001_lt _ _ _ _⟩ ⟨_, idx_r3_001_001_lt _ _ _ _⟩
  have hs_3 : t_q3b_a_tree 0 k3_c_q3ba_0 (swap34CG5 x) = t_q3b_a_tree 0 k3_c_q3ba_0 x := by
    dsimp only [t_q3b_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3b_kern_comm _ _ _)
  have hs_4 : (764291 : ℤ) * t_b3_q0 0 0 1 (swap34CG5 x) = (764291 : ℤ) * t_b3_q0 0 0 1 x := by
    dsimp only [t_b3_q0, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q0_kern_comm _ _ _
  have hs_5 : (306773 : ℤ) * t_b3_q3a 0 0 1 (swap34CG5 x) = (306773 : ℤ) * t_b3_q3a 0 0 1 x := by
    dsimp only [t_b3_q3a, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q3a_kern_comm _ _ _
  rw [hs_0, hs_1, hs_2, hs_3, hs_4, hs_5]
private def k3_de00a (g : CG5) : ℤ := t_b3_ts_tree 0 1 k3_c_b3ts_01 g
private lemma k3_de00a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k3_de00a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k3_de00a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k3_de00a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def k3_de01s (g : CG5) : ℤ := t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k3_Qu_r3_012_000) g + t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k3_Qu_r3_012_001) g + t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k3_Qu_r3_012_011) g + t_q3a_a_tree 1 k3_c_q3aa_1 g + t_q3b_a_tree 1 k3_c_q3ba_1 g
private lemma k3_de01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k3_de01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k3_de01s, t_q3a_a_tree, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k3_de01s, t_q3a_a_tree, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k3_de01s_sym (x : CG5) : k3_de01s (swap34CG5 x) = k3_de01s x := by
  dsimp only [k3_de01s]
  have hs_0 : t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k3_Qu_r3_012_000) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k3_Qu_r3_012_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k3_Qu_r3_012_000 12 ⟨_, idx_r3_012_000_lt _ _ _ _⟩ ⟨_, idx_r3_012_000_lt _ _ _ _⟩
  have hs_1 : t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k3_Qu_r3_012_001) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k3_Qu_r3_012_001) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k3_Qu_r3_012_001 11 ⟨_, idx_r3_012_001_lt _ _ _ _⟩ ⟨_, idx_r3_012_001_lt _ _ _ _⟩
  have hs_2 : t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k3_Qu_r3_012_011) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k3_Qu_r3_012_011) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k3_Qu_r3_012_011 10 ⟨_, idx_r3_012_011_lt _ _ _ _⟩ ⟨_, idx_r3_012_011_lt _ _ _ _⟩
  have hs_3 : t_q3a_a_tree 1 k3_c_q3aa_1 (swap34CG5 x) = t_q3a_a_tree 1 k3_c_q3aa_1 x := by
    dsimp only [t_q3a_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  have hs_4 : t_q3b_a_tree 1 k3_c_q3ba_1 (swap34CG5 x) = t_q3b_a_tree 1 k3_c_q3ba_1 x := by
    dsimp only [t_q3b_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3b_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private def k3_de01a (_g : CG5) : ℤ := 0
private lemma k3_de01a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k3_de01a x = 0 := rfl
private def k3_cd00s (g : CG5) : ℤ := t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k3_Qu_deg_r2_00_0) g
private lemma k3_cd00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k3_cd00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k3_cd00s, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k3_cd00s, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k3_cd00s_sym (x : CG5) : k3_cd00s (swap23CG5 x) = k3_cd00s x := by
  dsimp only [k3_cd00s]
  have hs_0 : t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k3_Qu_deg_r2_00_0) (swap23CG5 x) = t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k3_Qu_deg_r2_00_0) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k3_Qu_deg_r2_00_0 9 ⟨_, idx_deg_r2_00_0_lt _ _ _⟩ ⟨_, idx_deg_r2_00_0_lt _ _ _⟩)
  rw [hs_0]
private def k3_cd00a (_g : CG5) : ℤ := 0
private lemma k3_cd00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k3_cd00a x = 0 := rfl
private def k3_cd01s (g : CG5) : ℤ := t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k3_Qu_cb_r2_01) g + t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 (symQ k3_Qu_deg_r2_01_0) g + t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k3_Qu_deg_r2_01_1) g + t_q0_ab_tree 1 k3_c_q0ab01 g + t_q3a_ab_tree 1 k3_c_q3aab01 g
private lemma k3_cd01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k3_cd01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k3_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k3_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k3_cd01s_sym (x : CG5) : k3_cd01s (swap23CG5 x) = k3_cd01s x := by
  dsimp only [k3_cd01s]
  have hs_0 : t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k3_Qu_cb_r2_01) (swap23CG5 x) = t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k3_Qu_cb_r2_01) x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k3_Qu_cb_r2_01 8 ⟨_, idx_cb_r2_01_lt _ _ _⟩ ⟨_, idx_cb_r2_01_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 (symQ k3_Qu_deg_r2_01_0) (swap23CG5 x) = t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 (symQ k3_Qu_deg_r2_01_0) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k3_Qu_deg_r2_01_0 8 ⟨_, idx_deg_r2_01_0_lt _ _ _⟩ ⟨_, idx_deg_r2_01_0_lt _ _ _⟩)
  have hs_2 : t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k3_Qu_deg_r2_01_1) (swap23CG5 x) = t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k3_Qu_deg_r2_01_1) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k3_Qu_deg_r2_01_1 7 ⟨_, idx_deg_r2_01_1_lt _ _ _⟩ ⟨_, idx_deg_r2_01_1_lt _ _ _⟩)
  have hs_3 : t_q0_ab_tree 1 k3_c_q0ab01 (swap23CG5 x) = t_q0_ab_tree 1 k3_c_q0ab01 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_4 : t_q3a_ab_tree 1 k3_c_q3aab01 (swap23CG5 x) = t_q3a_ab_tree 1 k3_c_q3aab01 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private def k3_cd01a (g : CG5) : ℤ := t_cb_tree 1 k3_c_cb01 g
private lemma k3_cd01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k3_cd01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k3_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k3_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def cert_k3 (g : CG5) : ℤ := (154 : ℤ) * t_e_ge 3 25 g + t_sos_r1_0_mat (symQ k3_Qu_r1_0) g + t_floor_tree k3_c_floor g + ((k3_de00s g + k3_de00a g) + (k3_de01s g + k3_de01a g)) + ((k3_cd00s g + k3_cd00a g) + (k3_cd01s g + k3_cd01a g))
private def symFast_k3 (g : CG5) : ℤ := (154 : ℤ) * (72 * eCount g * 25 - 1440 * 3) + sum_r1_fast (symQ k3_Qu_r1_0) g + sum_floor_fast k3_c_floor g + sum_de_fast k3_de00s k3_de00a k3_de01s k3_de01a g + sum_cd_fast k3_cd00s k3_cd00a k3_cd01s k3_cd01a g
private lemma symEval720_cert_k3_eq (g : CG5) : symEval720 cert_k3 g = symFast_k3 g := by
  unfold cert_k3 symFast_k3
  rw [symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_const_mul]
  rw [symEval720_t_e_ge 3 25 g, symEval720_r1_mat (symQ k3_Qu_r1_0) (symQ_sym k3_Qu_r1_0 22) g, symEval720_floor_tree k3_c_floor g, symEval720_de_fast k3_de00s k3_de00a k3_de01s k3_de01a k3_de00s_zero k3_de00a_zero k3_de01s_zero k3_de01a_zero k3_de00s_sym k3_de01s_sym g, symEval720_cd_fast k3_cd00s k3_cd00a k3_cd01s k3_cd01a k3_cd00s_zero k3_cd00a_zero k3_cd01s_zero k3_cd01a_zero k3_cd00s_sym k3_cd01s_sym g]
private lemma cert_k3_neg_0 : ∀ i : Fin 10, symFast_k3 (canon71 (i.val)) < 0 := by decide +kernel
private lemma cert_k3_neg_1 : ∀ i : Fin 10, symFast_k3 (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_k3_neg_2 : ∀ i : Fin 10, symFast_k3 (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_k3_neg_3 : ∀ i : Fin 10, symFast_k3 (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_k3_neg_4 : ∀ i : Fin 10, symFast_k3 (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_k3_neg_5 : ∀ i : Fin 10, symFast_k3 (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_k3_neg_6 : ∀ i : Fin 11, symFast_k3 (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_k3_neg : ∀ k : Fin 71, symEval720 cert_k3 (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_k3 (canon71 n) < 0) cert_k3_neg_0 cert_k3_neg_1 cert_k3_neg_2 cert_k3_neg_3 cert_k3_neg_4 cert_k3_neg_5 cert_k3_neg_6
  intro k; rw [symEval720_cert_k3_eq]; exact h k
private lemma bichrom_exists_21_cov {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hCaseB : ∀ u w : V, col u ≠ col w → ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ))
    (h3e : 3 * Fintype.card V ^ 2 < 25 * H.edgeSet.ncard) :
    ∃ a b c : V, a ≠ b ∧ col a = col b ∧ col c ≠ col a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧
      Fintype.card V ≤ 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard := by
  classical
  by_contra hno21N; push Not at hno21N
  have hno21 : ∀ a b c : V, a ≠ b → col a = col b → col c ≠ col a → ¬ H.Adj a c → ¬ H.Adj b c → 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V := hno21N
  have he_ge : (3 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ (25 : ℤ) * (H.edgeSet.ncard : ℤ) := by exact_mod_cast le_of_lt h3e
  refine flag5_3col_refute H hTF hn col hcol cert_k3 cert_k3_neg (fun π => ?_)
  set col' : V → Fin 3 := π ∘ col
  have hcol' : ∀ u v : V, H.Adj u v → col' u ≠ col' v := fun u v h heq => hcol u v h (π.injective heq)
  have hpair' : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col' v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col' v = i} : Set V).ncard) *
          (H.induce ({v : V | col' v = i} ∪ {v : V | col' v = j})).edgeSet.ncard := by
    intro i j hij
    have hset : ∀ k : Fin 3, {v : V | col' v = k} = {v : V | col v = π.symm k} := fun k => by
      ext v; simp only [col', Function.comp_apply, Set.mem_ofPred_eq, ← Equiv.eq_symm_apply]
    rw [hset i, hset j]
    exact hpair (π.symm i) (π.symm j) (fun heq => hij (π.symm.injective heq))
  have hCaseB' : ∀ u w : V, col' u ≠ col' w → ¬ H.Adj u w →
      2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V :=
    fun u w hne hna => hCaseB u w (fun heq => hne (congrArg π heq)) hna
  have hb3_001' : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col' a = 0 → col' b = 0 → col' c = 1 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V := by
    intro a b c _ hnac hnbc ha hb hc
    by_cases hab : a = b
    · subst hab; rw [Set.union_self]
      have hc01 : col a ≠ col c := fun heq => by
        have h01 : (0 : Fin 3) = 1 := ha.symm.trans (congrArg π heq |>.trans hc)
        exact absurd h01 (by decide)
      exact hCaseB a c hc01 hnac
    · have hcol_ab : col a = col b := π.injective (ha.trans hb.symm)
      have hcol_ca : col c ≠ col a := fun heq => by
        have h10 : (1 : Fin 3) = 0 := hc.symm.trans (congrArg π heq |>.trans ha)
        exact absurd h10 (by decide)
      exact hno21 a b c hab hcol_ab hcol_ca hnac hnbc
  dsimp only [cert_k3]
  have h_e_ge : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sum_const_mul_nonneg (c := (154 : ℤ)) (by norm_num) (sum_t_e_ge_nonneg H col' 3 25 he_ge)
  have h_r1 : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sos_r1_nn H col' (all_k_ws 27) k3_Qu_r1_0 k3_hQeq_r1_0 rfl
  have h_floor : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sum_t_floor_tree_nonneg H col' hcol' hpair' hα k3_c_floor hnn_k3_c_floor
  have h_de :=
    sum_add_nonneg
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sum_add_nonneg
                (sum_add_nonneg
                  (sos_r3_nn H col' 0 0 0 false false false 17 idx_r3_000_000 idx_r3_000_000_lt (all_k_ws 28) k3_Qu_r3_000_000 k3_hQeq_r3_000_000 rfl)
                  (sos_r3_nn H col' 0 0 1 false false false 14 idx_r3_001_000 idx_r3_001_000_lt (all_k_ws 29) k3_Qu_r3_001_000 k3_hQeq_r3_001_000 rfl))
                (sos_r3_nn H col' 0 0 1 false false true 12 idx_r3_001_001 idx_r3_001_001_lt (all_k_ws 30) k3_Qu_r3_001_001 k3_hQeq_r3_001_001 rfl))
              (sum_t_q3b_a_tree_nonneg H col' hdeg hQ3b 0 k3_c_q3ba_0 hnn_k3_c_q3ba_0))
            (sum_const_mul_nonneg (c := (764291 : ℤ)) (by norm_num) (sum_t_b3_q0_nonneg H col' 0 0 1 hb3_001' hQ0)))
          (sum_const_mul_nonneg (c := (306773 : ℤ)) (by norm_num) (sum_t_b3_q3a_nonneg H col' 0 0 1 hb3_001' hQ3a)))
        (sum_t_b3_ts_tree_nonneg H col' 0 1 hb3_001' k3_c_b3ts_01 hnn_k3_c_b3ts_01))
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sum_add_nonneg
                (sos_r3_nn H col' 0 1 2 false false false 12 idx_r3_012_000 idx_r3_012_000_lt (all_k_ws 31) k3_Qu_r3_012_000 k3_hQeq_r3_012_000 rfl)
                (sos_r3_nn H col' 0 1 2 false false true 11 idx_r3_012_001 idx_r3_012_001_lt (all_k_ws 32) k3_Qu_r3_012_001 k3_hQeq_r3_012_001 rfl))
              (sos_r3_nn H col' 0 1 2 false true true 10 idx_r3_012_011 idx_r3_012_011_lt (all_k_ws 33) k3_Qu_r3_012_011 k3_hQeq_r3_012_011 rfl))
            (sum_t_q3a_a_tree_nonneg H col' hdeg hQ3a 1 k3_c_q3aa_1 hnn_k3_c_q3aa_1))
          (sum_t_q3b_a_tree_nonneg H col' hdeg hQ3b 1 k3_c_q3ba_1 hnn_k3_c_q3ba_1))
        (sum_zero_nonneg (α := Fin 5 → V)))
  have h_cd :=
    sum_add_nonneg
      (sum_add_nonneg
        (sos_deg_nn H col' hdeg 0 0 false 9 idx_deg_r2_00_0 idx_deg_r2_00_0_lt (all_k_ws 24) k3_Qu_deg_r2_00_0 k3_hQeq_deg_r2_00_0 rfl)
        (sum_zero_nonneg (α := Fin 5 → V)))
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sum_add_nonneg
                (sos_cb_nn H col' hCaseB' 0 1 (by decide) 8 idx_cb_r2_01 idx_cb_r2_01_lt (all_k_ws 23) k3_Qu_cb_r2_01 k3_hQeq_cb_r2_01 rfl)
                (sos_deg_nn H col' hdeg 0 1 false 8 idx_deg_r2_01_0 idx_deg_r2_01_0_lt (all_k_ws 25) k3_Qu_deg_r2_01_0 k3_hQeq_deg_r2_01_0 rfl))
              (sos_deg_nn H col' hdeg 0 1 true 7 idx_deg_r2_01_1 idx_deg_r2_01_1_lt (all_k_ws 26) k3_Qu_deg_r2_01_1 k3_hQeq_deg_r2_01_1 rfl))
            (sum_t_q0_ab_tree_nonneg H col' hCaseB' hQ0 1 (by decide) k3_c_q0ab01 hnn_k3_c_q0ab01))
          (sum_t_q3a_ab_tree_nonneg H col' hCaseB' hQ3a 1 (by decide) k3_c_q3aab01 hnn_k3_c_q3aab01))
        (sum_t_cb_tree_nonneg H col' hCaseB' 1 (by decide) k3_c_cb01 hnn_k3_c_cb01))
  exact sum_add_nonneg (sum_add_nonneg (sum_add_nonneg (sum_add_nonneg h_e_ge h_r1) h_floor) h_de) h_cd
end Cert_k3
section Cert_k4
private def k4_Qu_cb_r2_01 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>529364376| 1=> -506606844| 2=> -472629960| 3=>101746860| 4=>445544100| 5=>855449502| 6=> -1530251298| 7=> -228937464| _=>0)| 1=>(match j with | 1=>2887767819| 2=>101746860| 3=>2518410213| 4=> -5629863900| 5=>2814727788| 6=>4263188988| 7=>2402581632| _=>0)| 2=>(match j with | 2=>529364376| 3=> -506606844| 4=>445544100| 5=> -1530251298| 6=>855449502| 7=> -228937464| _=>0)| 3=>(match j with | 3=>2887767819| 4=> -5629863900| 5=>4263188988| 6=>2814727788| 7=>2402581632| _=>0)| 4=>(match j with | 4=>11886863730| 5=> -7676279895| 6=> -7676279895| 7=> -5134888020| _=>0)| 5=>(match j with | 5=>8127906905| 6=>2447666905| 7=>3476359896| _=>0)| 6=>(match j with | 6=>8127906905| 7=>3476359896| _=>0)| 7=>(match j with | 7=>2332392144| _=>0)| _=>0
private lemma k4_hQeq_cb_r2_01 : ∀ i j : Fin 8, evalPairs (all_k_ws 34) i.val j.val = (symQ k4_Qu_cb_r2_01) i.val j.val := symQ_eq_of_upper (all_k_ws 34) k4_Qu_cb_r2_01 8 (by decide +kernel)
private def k4_Qu_deg_r2_00_0 (i j : Nat) : ℤ :=
  match i with | 1=>(match j with | 1=>106069734| 2=> -73179894| 3=> -164449200| 4=>63312942| 5=> -106069734| 6=>73179894| 7=>164449200| 8=> -63312942| _=>0)| 2=>(match j with | 2=>50488454| 3=>113457200| 4=> -43681022| 5=>73179894| 6=> -50488454| 7=> -113457200| 8=>43681022| _=>0)| 3=>(match j with | 3=>254960000| 4=> -98159600| 5=>164449200| 6=> -113457200| 7=> -254960000| 8=>98159600| _=>0)| 4=>(match j with | 4=>37791446| 5=> -63312942| 6=>43681022| 7=>98159600| 8=> -37791446| _=>0)| 5=>(match j with | 5=>106069734| 6=> -73179894| 7=> -164449200| 8=>63312942| _=>0)| 6=>(match j with | 6=>50488454| 7=>113457200| 8=> -43681022| _=>0)| 7=>(match j with | 7=>254960000| 8=> -98159600| _=>0)| 8=>(match j with | 8=>37791446| _=>0)| _=>0
private lemma k4_hQeq_deg_r2_00_0 : ∀ i j : Fin 9, evalPairs (all_k_ws 35) i.val j.val = (symQ k4_Qu_deg_r2_00_0) i.val j.val := symQ_eq_of_upper (all_k_ws 35) k4_Qu_deg_r2_00_0 9 (by decide +kernel)
private def k4_Qu_deg_r2_01_1 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>392489266| 1=>151413884| 2=> -128265600| 3=> -68117298| 4=> -80616258| 5=> -373550086| 6=> -137440710| _=>0)| 1=>(match j with | 1=>153021085| 2=> -94092648| 3=> -298850619| 4=>85423977| 5=> -71838830| 6=>33407334| _=>0)| 2=>(match j with | 2=>100394176| 3=>124233624| 4=> -33305928| 5=>63161392| 6=> -5388368| _=>0)| 3=>(match j with | 3=>815944935| 4=> -318381573| 5=> -125764884| 6=> -218379912| _=>0)| 4=>(match j with | 4=>160665663| 5=>168857892| 6=>135879984| _=>0)| 5=>(match j with | 5=>427205870| 6=>203164654| _=>0)| 6=>(match j with | 6=>129521014| _=>0)| _=>0
private lemma k4_hQeq_deg_r2_01_1 : ∀ i j : Fin 7, evalPairs (all_k_ws 36) i.val j.val = (symQ k4_Qu_deg_r2_01_1) i.val j.val := symQ_eq_of_upper (all_k_ws 36) k4_Qu_deg_r2_01_1 7 (by decide +kernel)
private def k4_Qu_r1_0 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>122862765| 1=> -91628283| 2=>63986644| 3=> -79106633| 4=> -137465289| 5=> -91628283| 6=>63986644| 7=> -79106633| 8=> -137465289| 9=>18267352| 10=>125993052| 11=>58958665| 12=> -133903099| 13=>34656636| 14=>36419897| 15=> -26014927| 16=>36419897| 17=> -26014927| 18=>222327494| 19=>18267352| 20=>125993052| 21=>58958665| _=>0)| 1=>(match j with | 1=>556619537| 2=> -249216964| 3=> -209959525| 4=>9647714| 5=>556619537| 6=> -249216964| 7=> -209959525| 8=>9647714| 9=> -422437787| 10=> -496555391| 11=>228080147| 12=>281848894| 13=>760914650| 14=> -103653045| 15=> -20620554| 16=> -103653045| 17=> -20620554| 18=> -148723657| 19=> -422437787| 20=> -496555391| 21=>228080147| _=>0)| 2=>(match j with | 2=>466395718| 3=> -198071102| 4=> -373243843| 5=> -249216964| 6=>466395718| 7=> -198071102| 8=> -373243843| 9=>35015985| 10=>272034663| 11=>500331406| 12=> -286817567| 13=>282536104| 14=>64342090| 15=> -537727333| 16=>64342090| 17=> -537727333| 18=>1173476043| 19=>35015985| 20=>272034663| 21=>500331406| _=>0)| 3=>(match j with | 3=>507597763| 4=>429428038| 5=> -209959525| 6=> -198071102| 7=>507597763| 8=>429428038| 9=>343798277| 10=> -21989941| 11=> -718365659| 12=>123058488| 13=> -990160412| 14=> -8546315| 15=>445333978| 16=> -8546315| 17=>445333978| 18=> -859488047| 19=>343798277| 20=> -21989941| 21=> -718365659| _=>0)| 4=>(match j with | 4=>520643581| 5=>9647714| 6=> -373243843| 7=>429428038| 8=>520643581| 9=>197884955| 10=> -128446999| 11=> -723662192| 12=>257932156| 13=> -795987104| 14=> -52030516| 15=>576990000| 16=> -52030516| 17=>576990000| 18=> -1293122968| 19=>197884955| 20=> -128446999| 21=> -723662192| _=>0)| 5=>(match j with | 5=>556619537| 6=> -249216964| 7=> -209959525| 8=>9647714| 9=> -422437787| 10=> -496555391| 11=>228080147| 12=>281848894| 13=>760914650| 14=> -103653045| 15=> -20620554| 16=> -103653045| 17=> -20620554| 18=> -148723657| 19=> -422437787| 20=> -496555391| 21=>228080147| _=>0)| 6=>(match j with | 6=>466395718| 7=> -198071102| 8=> -373243843| 9=>35015985| 10=>272034663| 11=>500331406| 12=> -286817567| 13=>282536104| 14=>64342090| 15=> -537727333| 16=>64342090| 17=> -537727333| 18=>1173476043| 19=>35015985| 20=>272034663| 21=>500331406| _=>0)| 7=>(match j with | 7=>507597763| 8=>429428038| 9=>343798277| 10=> -21989941| 11=> -718365659| 12=>123058488| 13=> -990160412| 14=> -8546315| 15=>445333978| 16=> -8546315| 17=>445333978| 18=> -859488047| 19=>343798277| 20=> -21989941| 21=> -718365659| _=>0)| 8=>(match j with | 8=>520643581| 9=>197884955| 10=> -128446999| 11=> -723662192| 12=>257932156| 13=> -795987104| 14=> -52030516| 15=>576990000| 16=> -52030516| 17=>576990000| 18=> -1293122968| 19=>197884955| 20=> -128446999| 21=> -723662192| _=>0)| 9=>(match j with | 9=>440232286| 10=>325434708| 11=> -498871721| 12=> -144551524| 13=> -910304804| 14=>18814769| 15=>219437822| 16=>18814769| 17=>219437822| 18=> -289713557| 19=>440232286| 20=>325434708| 21=> -498871721| _=>0)| 10=>(match j with | 10=>664902940| 11=> -40672023| 12=> -391569502| 13=> -414456972| 14=>97014561| 15=> -34760122| 16=>97014561| 17=> -34760122| 18=>201463059| 19=>325434708| 20=>664902940| 21=> -40672023| _=>0)| 11=>(match j with | 11=>1313197819| 12=> -108675428| 13=>1402575834| 14=>50827317| 15=> -939492944| 16=>50827317| 17=> -939492944| 18=>1765589837| 19=> -498871721| 20=> -40672023| 21=>1313197819| _=>0)| 12=>(match j with | 12=>455969951| 13=> -228009420| 14=> -55790054| 15=>237834965| 16=> -55790054| 17=>237834965| 18=> -733959449| 19=> -144551524| 20=> -391569502| 21=> -108675428| _=>0)| 13=>(match j with | 13=>2851337064| 14=> -54026374| 15=> -993430298| 16=> -54026374| 17=> -993430298| 18=>1903334154| 19=> -910304804| 20=> -414456972| 21=>1402575834| _=>0)| 14=>(match j with | 14=>137532177| 15=>19676962| 16=>137532177| 17=>19676962| 18=> -63254839| 19=>18814769| 20=>97014561| 21=>50827317| _=>0)| 15=>(match j with | 15=>899972761| 16=>19676962| 17=>899972761| 18=> -1854091909| 19=>219437822| 20=> -34760122| 21=> -939492944| _=>0)| 16=>(match j with | 16=>137532177| 17=>19676962| 18=> -63254839| 19=>18814769| 20=>97014561| 21=>50827317| _=>0)| 17=>(match j with | 17=>899972761| 18=> -1854091909| 19=>219437822| 20=> -34760122| 21=> -939492944| _=>0)| 18=>(match j with | 18=>4223162226| 19=> -289713557| 20=>201463059| 21=>1765589837| _=>0)| 19=>(match j with | 19=>440232286| 20=>325434708| 21=> -498871721| _=>0)| 20=>(match j with | 20=>664902940| 21=> -40672023| _=>0)| 21=>(match j with | 21=>1313197819| _=>0)| _=>0
private lemma k4_hQeq_r1_0 : ∀ i j : Fin 22, evalPairs (all_k_ws 37) i.val j.val = (symQ k4_Qu_r1_0) i.val j.val := symQ_eq_of_upper (all_k_ws 37) k4_Qu_r1_0 22 (by decide +kernel)
private def k4_Qu_r3_000_000 (i j : Nat) : ℤ :=
  match i with | 1=>(match j with | 1=>13640000| 2=> -9889000| 3=> -9889000| 4=> -4092000| 5=> -9889000| 6=> -4092000| 7=> -4092000| 8=>4569400| 9=> -13640000| 10=>9889000| 11=>9889000| 12=>4092000| 13=>9889000| 14=>4092000| 15=>4092000| 16=> -4569400| _=>0)| 2=>(match j with | 2=>7169525| 3=>7169525| 4=>2966700| 5=>7169525| 6=>2966700| 7=>2966700| 8=> -3312815| 9=>9889000| 10=> -7169525| 11=> -7169525| 12=> -2966700| 13=> -7169525| 14=> -2966700| 15=> -2966700| 16=>3312815| _=>0)| 3=>(match j with | 3=>7169525| 4=>2966700| 5=>7169525| 6=>2966700| 7=>2966700| 8=> -3312815| 9=>9889000| 10=> -7169525| 11=> -7169525| 12=> -2966700| 13=> -7169525| 14=> -2966700| 15=> -2966700| 16=>3312815| _=>0)| 4=>(match j with | 4=>1227600| 5=>2966700| 6=>1227600| 7=>1227600| 8=> -1370820| 9=>4092000| 10=> -2966700| 11=> -2966700| 12=> -1227600| 13=> -2966700| 14=> -1227600| 15=> -1227600| 16=>1370820| _=>0)| 5=>(match j with | 5=>7169525| 6=>2966700| 7=>2966700| 8=> -3312815| 9=>9889000| 10=> -7169525| 11=> -7169525| 12=> -2966700| 13=> -7169525| 14=> -2966700| 15=> -2966700| 16=>3312815| _=>0)| 6=>(match j with | 6=>1227600| 7=>1227600| 8=> -1370820| 9=>4092000| 10=> -2966700| 11=> -2966700| 12=> -1227600| 13=> -2966700| 14=> -1227600| 15=> -1227600| 16=>1370820| _=>0)| 7=>(match j with | 7=>1227600| 8=> -1370820| 9=>4092000| 10=> -2966700| 11=> -2966700| 12=> -1227600| 13=> -2966700| 14=> -1227600| 15=> -1227600| 16=>1370820| _=>0)| 8=>(match j with | 8=>1530749| 9=> -4569400| 10=>3312815| 11=>3312815| 12=>1370820| 13=>3312815| 14=>1370820| 15=>1370820| 16=> -1530749| _=>0)| 9=>(match j with | 9=>13640000| 10=> -9889000| 11=> -9889000| 12=> -4092000| 13=> -9889000| 14=> -4092000| 15=> -4092000| 16=>4569400| _=>0)| 10=>(match j with | 10=>7169525| 11=>7169525| 12=>2966700| 13=>7169525| 14=>2966700| 15=>2966700| 16=> -3312815| _=>0)| 11=>(match j with | 11=>7169525| 12=>2966700| 13=>7169525| 14=>2966700| 15=>2966700| 16=> -3312815| _=>0)| 12=>(match j with | 12=>1227600| 13=>2966700| 14=>1227600| 15=>1227600| 16=> -1370820| _=>0)| 13=>(match j with | 13=>7169525| 14=>2966700| 15=>2966700| 16=> -3312815| _=>0)| 14=>(match j with | 14=>1227600| 15=>1227600| 16=> -1370820| _=>0)| 15=>(match j with | 15=>1227600| 16=> -1370820| _=>0)| 16=>(match j with | 16=>1530749| _=>0)| _=>0
private lemma k4_hQeq_r3_000_000 : ∀ i j : Fin 17, evalPairs (all_k_ws 38) i.val j.val = (symQ k4_Qu_r3_000_000) i.val j.val := symQ_eq_of_upper (all_k_ws 38) k4_Qu_r3_000_000 17 (by decide +kernel)
private def k4_Qu_r3_001_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>29013020| 1=> -79898032| 2=>6526441| 3=>12595099| 4=>12595099| 5=> -42167257| 6=>206088013| 7=> -129536099| 8=> -311010649| 9=>109050248| 10=> -311010649| 11=>109050248| 12=> -14347365| 13=> -2881666| _=>0)| 1=>(match j with | 1=>1006789206| 2=> -765537239| 3=>1300923181| 4=>1300923181| 5=> -128350019| 6=> -1517109239| 7=>1806199047| 8=>1395596959| 9=> -2516735160| 10=>1395596959| 11=> -2516735160| 12=>244670017| 13=>222487278| _=>0)| 2=>(match j with | 2=>1273564619| 3=> -1321464190| 4=> -1321464190| 5=>369015544| 6=> -447572341| 7=> -927190276| 8=>1024341904| 9=>1350747877| 10=>1024341904| 11=>1350747877| 12=> -266672886| 13=> -695195174| _=>0)| 3=>(match j with | 3=>2278232511| 4=>2278232511| 5=> -447698087| 6=> -1385266422| 7=>2357287655| 8=>622245295| 9=> -3638611345| 10=>622245295| 11=> -3638611345| 12=>348785891| 13=>411212460| _=>0)| 4=>(match j with | 4=>2278232511| 5=> -447698087| 6=> -1385266422| 7=>2357287655| 8=>622245295| 9=> -3638611345| 10=>622245295| 11=> -3638611345| 12=>348785891| 13=>411212460| _=>0)| 5=>(match j with | 5=>175303467| 6=> -367835888| 7=> -137414899| 8=>702621405| 9=>327278731| 10=>702621405| 11=>327278731| 12=> -60727243| 13=> -190185536| _=>0)| 6=>(match j with | 6=>6079967907| 7=> -3860547004| 8=> -6852696140| 9=>5387720561| 10=> -6852696140| 11=>5387720561| 12=> -179265238| 13=>940089594| _=>0)| 7=>(match j with | 7=>3657537195| 8=>3752253467| 9=> -5235451191| 10=>3752253467| 11=> -5235451191| 12=>383590379| 13=> -10425960| _=>0)| 8=>(match j with | 8=>8297776593| 9=> -4917776297| 10=>8297776593| 11=> -4917776297| 12=>98465279| 13=> -1225344512| _=>0)| 9=>(match j with | 9=>7736293420| 10=> -4917776297| 11=>7736293420| 12=> -536799033| 13=>65850086| _=>0)| 10=>(match j with | 10=>8297776593| 11=> -4917776297| 12=>98465279| 13=> -1225344512| _=>0)| 11=>(match j with | 11=>7736293420| 12=> -536799033| 13=>65850086| _=>0)| 12=>(match j with | 12=>68947535| 13=>117210236| _=>0)| 13=>(match j with | 13=>487384300| _=>0)| _=>0
private lemma k4_hQeq_r3_001_000 : ∀ i j : Fin 14, evalPairs (all_k_ws 39) i.val j.val = (symQ k4_Qu_r3_001_000) i.val j.val := symQ_eq_of_upper (all_k_ws 39) k4_Qu_r3_001_000 14 (by decide +kernel)
private def k4_Qu_r3_001_001 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>5073851427| 1=> -3273597049| 2=> -303815541| 3=>3511807879| 4=> -2637953229| 5=> -5784059694| 6=>1668267580| 7=> -490188368| 8=> -4615606009| 9=> -1866289677| 10=> -4629222669| 11=>510359450| _=>0)| 1=>(match j with | 1=>6628256702| 2=> -9301106355| 3=> -7547026889| 4=>2722492860| 5=>1031037774| 6=>7076585737| 7=>5837665269| 8=>3287983670| 9=>2183602878| 10=>5126486712| 11=>3974188511| _=>0)| 2=>(match j with | 2=>32831821877| 3=>13694354441| 4=> -6897126593| 5=>11122765630| 6=> -33047540348| 7=> -10360463546| 8=> -926614403| 9=> -1436707289| 10=> -12052247997| 11=> -14617328582| _=>0)| 3=>(match j with | 3=>9407258365| 4=> -3737806835| 5=>238105426| 6=> -11930378838| 7=> -7655942864| 8=> -3463656445| 9=> -2870867087| 10=> -6783611859| 11=> -6253040788| _=>0)| 4=>(match j with | 4=>4128838952| 5=>393507686| 6=>6829435577| 7=> -1094042185| 8=>3079026968| 9=> -12066262| 10=>7081913676| 11=>2131409171| _=>0)| 5=>(match j with | 5=>10240795208| 6=> -13046923156| 7=> -2027849488| 8=>4820296694| 9=>1829037218| 10=>750540090| 11=> -5280267916| _=>0)| 6=>(match j with | 6=>34806248059| 7=>8762189633| 8=> -383433093| 9=>817391069| 10=>11746840785| 11=>14906101659| _=>0)| 7=>(match j with | 7=>14467012461| 8=> -573714289| 9=>4717497263| 10=> -2043225357| 11=>7114736777| _=>0)| 8=>(match j with | 8=>4490926108| 9=>1125685916| 10=>5459452416| 11=> -367050803| _=>0)| 9=>(match j with | 9=>2482980818| 10=>5113470| 11=>1595456063| _=>0)| 10=>(match j with | 10=>12549864420| 11=>3550932927| _=>0)| 11=>(match j with | 11=>7321785907| _=>0)| _=>0
private lemma k4_hQeq_r3_001_001 : ∀ i j : Fin 12, evalPairs (all_k_ws 40) i.val j.val = (symQ k4_Qu_r3_001_001) i.val j.val := symQ_eq_of_upper (all_k_ws 40) k4_Qu_r3_001_001 12 (by decide +kernel)
private def k4_Qu_r3_001_011 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>209948471| 1=>516359753| 2=> -975976676| 3=>595799715| 4=>595799715| 5=> -658216828| 6=>771702488| 7=>822771035| 8=> -1134856600| 9=> -1134856600| 10=>39719981| _=>0)| 1=>(match j with | 1=>1269965879| 2=> -2400375068| 3=>1465345245| 4=>1465345245| 5=> -1618857604| 6=>1897970984| 7=>2023572005| 8=> -2791133800| 9=> -2791133800| 10=>97689683| _=>0)| 2=>(match j with | 2=>4536972656| 3=> -2769663540| 4=> -2769663540| 5=>3059818768| 6=> -3587373728| 7=> -3824773460| 8=>5275549600| 9=>5275549600| 10=> -184644236| _=>0)| 3=>(match j with | 3=>1690782975| 4=>1690782975| 5=> -1867912620| 6=>2189966520| 7=>2334890775| 8=> -3220539000| 9=> -3220539000| 10=>112718865| _=>0)| 4=>(match j with | 4=>1690782975| 5=> -1867912620| 6=>2189966520| 7=>2334890775| 8=> -3220539000| 9=> -3220539000| 10=>112718865| _=>0)| 5=>(match j with | 5=>2063598704| 6=> -2419391584| 7=> -2579498380| 8=>3557928800| 9=>3557928800| 10=> -124527508| _=>0)| 6=>(match j with | 6=>2836528064| 7=>3024239480| 8=> -4171364800| 9=> -4171364800| 10=>145997768| _=>0)| 7=>(match j with | 7=>3224372975| 8=> -4447411000| 9=> -4447411000| 10=>155659385| _=>0)| 8=>(match j with | 8=>6134360000| 9=>6134360000| 10=> -214702600| _=>0)| 9=>(match j with | 9=>6134360000| 10=> -214702600| _=>0)| 10=>(match j with | 10=>7514591| _=>0)| _=>0
private lemma k4_hQeq_r3_001_011 : ∀ i j : Fin 11, evalPairs (all_k_ws 41) i.val j.val = (symQ k4_Qu_r3_001_011) i.val j.val := symQ_eq_of_upper (all_k_ws 41) k4_Qu_r3_001_011 11 (by decide +kernel)
private def k4_Qu_r3_012_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>165575893| 1=>108544023| 2=> -280377237| 3=>22738100| 4=>42758653| 5=>275449503| 6=> -302421357| 7=> -11902660| 8=> -209174147| 9=>231361263| 10=>42411663| 11=> -82758760| _=>0)| 1=>(match j with | 1=>693026909| 2=>467082177| 3=> -1222021620| 4=>37193055| 5=>789991045| 6=>454275593| 7=> -1242146252| 8=> -109167905| 9=>764377877| 10=>654607157| 11=> -1283310272| _=>0)| 2=>(match j with | 2=>1156028409| 3=> -1333141980| 4=> -62815269| 5=>171421041| 6=>1195077993| 7=> -1271778348| 8=>383465691| 9=>249520209| 10=>584230929| 11=> -1146261828| _=>0)| 3=>(match j with | 3=>2463426400| 4=> -12352540| 5=> -1174334340| 6=> -1339440300| 7=>2453529040| 8=> -84333340| 9=> -1186930980| 10=> -1240916580| 11=>2433284440| _=>0)| 4=>(match j with | 4=>11177077| 5=>80111607| 6=> -68483757| 7=> -21260164| 8=> -53605643| 9=>68774631| 10=>20187591| 11=> -39480304| _=>0)| 5=>(match j with | 5=>1055450237| 6=>136360393| 7=> -1229429644| 8=> -320581513| 9=>985328941| 10=>684809101| 11=> -1342124584| _=>0)| 6=>(match j with | 6=>1237066793| 7=> -1273457900| 8=>411388243| 9=>220337993| 10=>580241993| 11=> -1138493900| _=>0)| 7=>(match j with | 7=>2450889744| 8=> -40455044| 9=> -1232788748| 10=> -1247184908| 11=>2445491184| _=>0)| 8=>(match j with | 8=>265509237| 9=> -264736409| 10=> -25400249| 11=>49296016| _=>0)| 9=>(match j with | 9=>926964509| 10=>676831229| 11=> -1326588728| _=>0)| 10=>(match j with | 10=>642640349| 11=> -1260006488| _=>0)| 11=>(match j with | 11=>2470459524| _=>0)| _=>0
private lemma k4_hQeq_r3_012_000 : ∀ i j : Fin 12, evalPairs (all_k_ws 42) i.val j.val = (symQ k4_Qu_r3_012_000) i.val j.val := symQ_eq_of_upper (all_k_ws 42) k4_Qu_r3_012_000 12 (by decide +kernel)
private def k4_Qu_r3_012_001 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>3239929928| 1=>3418316600| 2=>3418316600| 3=> -1401279984| 4=> -383305824| 5=> -1862933008| 6=> -3373315672| 7=> -1401279984| 8=> -383305824| 9=> -1862933008| 10=> -3373315672| _=>0)| 1=>(match j with | 1=>29537074725| 2=> -20463717275| 3=> -440534009| 4=>18274513075| 5=> -9706823130| 6=> -7548980946| 7=> -3335890201| 8=> -18716420365| 9=>5521747150| 10=> -859801874| _=>0)| 2=>(match j with | 2=>29537074725| 3=> -3335890201| 4=> -18716420365| 5=>5521747150| 6=> -859801874| 7=> -440534009| 8=>18274513075| 9=> -9706823130| 10=> -7548980946| _=>0)| 3=>(match j with | 3=>22276774381| 4=>6346734675| 5=>6722800398| 6=>14141304648| 7=> -20696774435| 8=> -6184614913| 9=> -5051269394| 10=> -10619887332| _=>0)| 4=>(match j with | 4=>16174213764| 5=> -1727462090| 6=>509567563| 7=> -6184614913| 8=> -16002242958| 9=>2177371742| 10=> -5785875| _=>0)| 5=>(match j with | 5=>12088042197| 6=>5716225042| 7=> -5051269394| 8=>2177371742| 9=> -9517255613| 10=> -1925462146| _=>0)| 6=>(match j with | 6=>12203882875| 7=> -10619887332| 8=> -5785875| 9=> -1925462146| 10=> -4105970951| _=>0)| 7=>(match j with | 7=>22276774381| 8=>6346734675| 9=>6722800398| 10=>14141304648| _=>0)| 8=>(match j with | 8=>16174213764| 9=> -1727462090| 10=>509567563| _=>0)| 9=>(match j with | 9=>12088042197| 10=>5716225042| _=>0)| 10=>(match j with | 10=>12203882875| _=>0)| _=>0
private lemma k4_hQeq_r3_012_001 : ∀ i j : Fin 11, evalPairs (all_k_ws 43) i.val j.val = (symQ k4_Qu_r3_012_001) i.val j.val := symQ_eq_of_upper (all_k_ws 43) k4_Qu_r3_012_001 11 (by decide +kernel)
private def k4_Qu_r3_012_011 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>584660968| 1=> -590319776| 2=>850817704| 3=>584660968| 4=> -590319776| 5=>850817704| 6=> -869121800| 7=> -484581344| 8=> -484581344| 9=>490383232| _=>0)| 1=>(match j with | 1=>2058516288| 2=> -1977433568| 3=> -590319776| 4=>2058516288| 5=> -1977433568| 6=>766936736| 7=>565319424| 8=>565319424| 9=> -2280915424| _=>0)| 2=>(match j with | 2=>2093379112| 3=>850817704| 4=> -1977433568| 5=>2093379112| 6=> -1180199240| 7=> -763333472| 8=> -763333472| 9=>2079236896| _=>0)| 3=>(match j with | 3=>584660968| 4=> -590319776| 5=>850817704| 6=> -869121800| 7=> -484581344| 8=> -484581344| 9=>490383232| _=>0)| 4=>(match j with | 4=>2058516288| 5=> -1977433568| 6=>766936736| 7=>565319424| 8=>565319424| 9=> -2280915424| _=>0)| 5=>(match j with | 5=>2093379112| 6=> -1180199240| 7=> -763333472| 8=> -763333472| 9=>2079236896| _=>0)| 6=>(match j with | 6=>1300347816| 7=>714598496| 8=>714598496| 9=> -593928000| _=>0)| 7=>(match j with | 7=>405587328| 8=>405587328| 9=> -499301056| _=>0)| 8=>(match j with | 8=>405587328| 9=> -499301056| _=>0)| 9=>(match j with | 9=>2591867568| _=>0)| _=>0
private lemma k4_hQeq_r3_012_011 : ∀ i j : Fin 10, evalPairs (all_k_ws 44) i.val j.val = (symQ k4_Qu_r3_012_011) i.val j.val := symQ_eq_of_upper (all_k_ws 44) k4_Qu_r3_012_011 10 (by decide +kernel)
private def k4_c_floor (r3 : Fin 3) (r4 : Fin 3) : ℤ :=
  match r3, r4 with | 0,0=>65241137| 0,1=>236130871| 1,1=>63104304| 1,2=>3841666| 2,2=>73775133| _,_=>0
private lemma hnn_k4_c_floor : ∀ (r3 : Fin 3) (r4 : Fin 3), 0 ≤ k4_c_floor r3 r4 := by decide +kernel
private def k4_c_q0ab01 (re : Fin 3) (rae : Bool) (rbe : Bool) : ℤ :=
  match re, rae, rbe with | 2,false,true=>1538113672| _,_,_=>0
private lemma hnn_k4_c_q0ab01 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool), 0 ≤ k4_c_q0ab01 re rae rbe := by decide +kernel
private def k4_c_q3aab01 (re : Fin 3) (rae : Bool) (rbe : Bool) : ℤ :=
  match re, rae, rbe with | 2,false,true=>114377272| 2,true,true=>583446776| _,_,_=>0
private lemma hnn_k4_c_q3aab01 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool), 0 ≤ k4_c_q3aab01 re rae rbe := by decide +kernel
private def k4_c_cb01 (r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool) : ℤ :=
  match r2, r3, rac, rad, rbc, rbd, rcd with | 0,1,false,true,true,false,false=>31798229| 0,2,false,false,false,true,false=>118767827| 2,2,false,true,true,true,false=>105774324| _,_,_,_,_,_,_=>0
private lemma hnn_k4_c_cb01 : ∀ (r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool), 0 ≤ k4_c_cb01 r2 r3 rac rad rbc rbd rcd := by decide +kernel
private def k4_c_q3aa_0 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 1,false,true,true=>6439115| _,_,_,_=>0
private lemma hnn_k4_c_q3aa_0 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k4_c_q3aa_0 r2 rab rac rbc := by decide +kernel
private def k4_c_q3ba_0 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 1,false,true,false=>3618865| _,_,_,_=>0
private lemma hnn_k4_c_q3ba_0 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k4_c_q3ba_0 r2 rab rac rbc := by decide +kernel
private def k4_c_q3aa_1 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 1,true,true,false=>48502045| _,_,_,_=>0
private lemma hnn_k4_c_q3aa_1 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k4_c_q3aa_1 r2 rab rac rbc := by decide +kernel
private def k4_c_q3ba_1 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 1,false,false,false=>574312| 1,false,true,false=>1470983| 1,true,true,false=>1645997| 2,false,false,true=>1770933| 2,false,true,true=>739950| 2,true,true,false=>1109694| _,_,_,_=>0
private lemma hnn_k4_c_q3ba_1 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k4_c_q3ba_1 r2 rab rac rbc := by decide +kernel
private def k4_c_b3ts_12 (re : Fin 3) (rae : Bool) (rbe : Bool) (rce : Bool) : ℤ :=
  match re, rae, rbe, rce with | 0,false,false,false=>1534223| 0,false,false,true=>58103377497| 0,false,true,true=>69001661320| _,_,_,_=>0
private lemma hnn_k4_c_b3ts_12 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool) (rce : Bool), 0 ≤ k4_c_b3ts_12 re rae rbe rce := by decide +kernel
private def k4_de00s (g : CG5) : ℤ := t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k4_Qu_r3_000_000) g + t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k4_Qu_r3_001_000) g + t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k4_Qu_r3_001_001) g + t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 (symQ k4_Qu_r3_001_011) g + t_q3a_a_tree 0 k4_c_q3aa_0 g + t_q3b_a_tree 0 k4_c_q3ba_0 g
private lemma k4_de00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k4_de00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k4_de00s, t_q3a_a_tree, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k4_de00s, t_q3a_a_tree, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k4_de00s_sym (x : CG5) : k4_de00s (swap34CG5 x) = k4_de00s x := by
  dsimp only [k4_de00s]
  have hs_0 : t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k4_Qu_r3_000_000) (swap34CG5 x) = t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k4_Qu_r3_000_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k4_Qu_r3_000_000 17 ⟨_, idx_r3_000_000_lt _ _ _ _⟩ ⟨_, idx_r3_000_000_lt _ _ _ _⟩
  have hs_1 : t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k4_Qu_r3_001_000) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k4_Qu_r3_001_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k4_Qu_r3_001_000 14 ⟨_, idx_r3_001_000_lt _ _ _ _⟩ ⟨_, idx_r3_001_000_lt _ _ _ _⟩
  have hs_2 : t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k4_Qu_r3_001_001) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k4_Qu_r3_001_001) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k4_Qu_r3_001_001 12 ⟨_, idx_r3_001_001_lt _ _ _ _⟩ ⟨_, idx_r3_001_001_lt _ _ _ _⟩
  have hs_3 : t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 (symQ k4_Qu_r3_001_011) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 (symQ k4_Qu_r3_001_011) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k4_Qu_r3_001_011 11 ⟨_, idx_r3_001_011_lt _ _ _ _⟩ ⟨_, idx_r3_001_011_lt _ _ _ _⟩
  have hs_4 : t_q3a_a_tree 0 k4_c_q3aa_0 (swap34CG5 x) = t_q3a_a_tree 0 k4_c_q3aa_0 x := by
    dsimp only [t_q3a_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  have hs_5 : t_q3b_a_tree 0 k4_c_q3ba_0 (swap34CG5 x) = t_q3b_a_tree 0 k4_c_q3ba_0 x := by
    dsimp only [t_q3b_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3b_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4, hs_5]
private def k4_de00a (_g : CG5) : ℤ := 0
private lemma k4_de00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k4_de00a x = 0 := rfl
private def k4_de01s (g : CG5) : ℤ := t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k4_Qu_r3_012_000) g + t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k4_Qu_r3_012_001) g + t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k4_Qu_r3_012_011) g + t_q3a_a_tree 1 k4_c_q3aa_1 g + t_q3b_a_tree 1 k4_c_q3ba_1 g + (229002260 : ℤ) * t_b3_q3a 0 1 2 g
private lemma k4_de01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k4_de01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k4_de01s, t_b3_q3a, t_q3a_a_tree, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hb, hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k4_de01s, t_b3_q3a, t_q3a_a_tree, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hb, hbn]
private lemma k4_de01s_sym (x : CG5) : k4_de01s (swap34CG5 x) = k4_de01s x := by
  dsimp only [k4_de01s]
  have hs_0 : t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k4_Qu_r3_012_000) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k4_Qu_r3_012_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k4_Qu_r3_012_000 12 ⟨_, idx_r3_012_000_lt _ _ _ _⟩ ⟨_, idx_r3_012_000_lt _ _ _ _⟩
  have hs_1 : t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k4_Qu_r3_012_001) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k4_Qu_r3_012_001) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k4_Qu_r3_012_001 11 ⟨_, idx_r3_012_001_lt _ _ _ _⟩ ⟨_, idx_r3_012_001_lt _ _ _ _⟩
  have hs_2 : t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k4_Qu_r3_012_011) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k4_Qu_r3_012_011) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k4_Qu_r3_012_011 10 ⟨_, idx_r3_012_011_lt _ _ _ _⟩ ⟨_, idx_r3_012_011_lt _ _ _ _⟩
  have hs_3 : t_q3a_a_tree 1 k4_c_q3aa_1 (swap34CG5 x) = t_q3a_a_tree 1 k4_c_q3aa_1 x := by
    dsimp only [t_q3a_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  have hs_4 : t_q3b_a_tree 1 k4_c_q3ba_1 (swap34CG5 x) = t_q3b_a_tree 1 k4_c_q3ba_1 x := by
    dsimp only [t_q3b_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3b_kern_comm _ _ _)
  have hs_5 : (229002260 : ℤ) * t_b3_q3a 0 1 2 (swap34CG5 x) = (229002260 : ℤ) * t_b3_q3a 0 1 2 x := by
    dsimp only [t_b3_q3a, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q3a_kern_comm _ _ _
  rw [hs_0, hs_1, hs_2, hs_3, hs_4, hs_5]
private def k4_de01a (g : CG5) : ℤ := t_b3_ts_tree 1 2 k4_c_b3ts_12 g
private lemma k4_de01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k4_de01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k4_de01a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k4_de01a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def k4_cd00s (g : CG5) : ℤ := t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k4_Qu_deg_r2_00_0) g
private lemma k4_cd00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k4_cd00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k4_cd00s, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k4_cd00s, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k4_cd00s_sym (x : CG5) : k4_cd00s (swap23CG5 x) = k4_cd00s x := by
  dsimp only [k4_cd00s]
  have hs_0 : t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k4_Qu_deg_r2_00_0) (swap23CG5 x) = t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 (symQ k4_Qu_deg_r2_00_0) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k4_Qu_deg_r2_00_0 9 ⟨_, idx_deg_r2_00_0_lt _ _ _⟩ ⟨_, idx_deg_r2_00_0_lt _ _ _⟩)
  rw [hs_0]
private def k4_cd00a (_g : CG5) : ℤ := 0
private lemma k4_cd00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k4_cd00a x = 0 := rfl
private def k4_cd01s (g : CG5) : ℤ := t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k4_Qu_cb_r2_01) g + t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k4_Qu_deg_r2_01_1) g + t_q0_ab_tree 1 k4_c_q0ab01 g + t_q3a_ab_tree 1 k4_c_q3aab01 g
private lemma k4_cd01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k4_cd01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k4_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k4_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k4_cd01s_sym (x : CG5) : k4_cd01s (swap23CG5 x) = k4_cd01s x := by
  dsimp only [k4_cd01s]
  have hs_0 : t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k4_Qu_cb_r2_01) (swap23CG5 x) = t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k4_Qu_cb_r2_01) x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k4_Qu_cb_r2_01 8 ⟨_, idx_cb_r2_01_lt _ _ _⟩ ⟨_, idx_cb_r2_01_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k4_Qu_deg_r2_01_1) (swap23CG5 x) = t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k4_Qu_deg_r2_01_1) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k4_Qu_deg_r2_01_1 7 ⟨_, idx_deg_r2_01_1_lt _ _ _⟩ ⟨_, idx_deg_r2_01_1_lt _ _ _⟩)
  have hs_2 : t_q0_ab_tree 1 k4_c_q0ab01 (swap23CG5 x) = t_q0_ab_tree 1 k4_c_q0ab01 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_3 : t_q3a_ab_tree 1 k4_c_q3aab01 (swap23CG5 x) = t_q3a_ab_tree 1 k4_c_q3aab01 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3]
private def k4_cd01a (g : CG5) : ℤ := t_cb_tree 1 k4_c_cb01 g
private lemma k4_cd01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k4_cd01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k4_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k4_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def cert_k4 (g : CG5) : ℤ := (7950 : ℤ) * t_e_ge 1253 10000 g + t_sos_r1_0_mat (symQ k4_Qu_r1_0) g + t_floor_tree k4_c_floor g + ((k4_de00s g + k4_de00a g) + (k4_de01s g + k4_de01a g)) + ((k4_cd00s g + k4_cd00a g) + (k4_cd01s g + k4_cd01a g))
private def symFast_k4 (g : CG5) : ℤ := (7950 : ℤ) * (72 * eCount g * 10000 - 1440 * 1253) + sum_r1_fast (symQ k4_Qu_r1_0) g + sum_floor_fast k4_c_floor g + sum_de_fast k4_de00s k4_de00a k4_de01s k4_de01a g + sum_cd_fast k4_cd00s k4_cd00a k4_cd01s k4_cd01a g
private lemma symEval720_cert_k4_eq (g : CG5) : symEval720 cert_k4 g = symFast_k4 g := by
  unfold cert_k4 symFast_k4
  rw [symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_const_mul]
  rw [symEval720_t_e_ge 1253 10000 g, symEval720_r1_mat (symQ k4_Qu_r1_0) (symQ_sym k4_Qu_r1_0 22) g, symEval720_floor_tree k4_c_floor g, symEval720_de_fast k4_de00s k4_de00a k4_de01s k4_de01a k4_de00s_zero k4_de00a_zero k4_de01s_zero k4_de01a_zero k4_de00s_sym k4_de01s_sym g, symEval720_cd_fast k4_cd00s k4_cd00a k4_cd01s k4_cd01a k4_cd00s_zero k4_cd00a_zero k4_cd01s_zero k4_cd01a_zero k4_cd00s_sym k4_cd01s_sym g]
private lemma cert_k4_neg_0 : ∀ i : Fin 10, symFast_k4 (canon71 (i.val)) < 0 := by decide +kernel
private lemma cert_k4_neg_1 : ∀ i : Fin 10, symFast_k4 (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_k4_neg_2 : ∀ i : Fin 10, symFast_k4 (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_k4_neg_3 : ∀ i : Fin 10, symFast_k4 (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_k4_neg_4 : ∀ i : Fin 10, symFast_k4 (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_k4_neg_5 : ∀ i : Fin 10, symFast_k4 (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_k4_neg_6 : ∀ i : Fin 11, symFast_k4 (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_k4_neg : ∀ k : Fin 71, symEval720 cert_k4 (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_k4 (canon71 n) < 0) cert_k4_neg_0 cert_k4_neg_1 cert_k4_neg_2 cert_k4_neg_3 cert_k4_neg_4 cert_k4_neg_5 cert_k4_neg_6
  intro k; rw [symEval720_cert_k4_eq]; exact h k
private lemma bichrom_noRain_e_lt_1253_10000 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hCaseB : ∀ u w : V, col u ≠ col w → ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ))
    (hnoRain : ∀ a b c : V, col a ≠ col b → col a ≠ col c → col b ≠ col c → ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c → 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V) :
    10000 * H.edgeSet.ncard < 1253 * Fintype.card V ^ 2 := by
  classical
  by_contra hge; push Not at hge
  have he_ge : (1253 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ (10000 : ℤ) * (H.edgeSet.ncard : ℤ) := by exact_mod_cast hge
  refine flag5_3col_refute H hTF hn col hcol cert_k4 cert_k4_neg (fun π => ?_)
  set col' : V → Fin 3 := π ∘ col
  have hcol' : ∀ u v : V, H.Adj u v → col' u ≠ col' v := fun u v h heq => hcol u v h (π.injective heq)
  have hpair' : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col' v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col' v = i} : Set V).ncard) *
          (H.induce ({v : V | col' v = i} ∪ {v : V | col' v = j})).edgeSet.ncard := by
    intro i j hij
    have hset : ∀ k : Fin 3, {v : V | col' v = k} = {v : V | col v = π.symm k} := fun k => by
      ext v; simp only [col', Function.comp_apply, Set.mem_ofPred_eq, ← Equiv.eq_symm_apply]
    rw [hset i, hset j]
    exact hpair (π.symm i) (π.symm j) (fun heq => hij (π.symm.injective heq))
  have hCaseB' : ∀ u w : V, col' u ≠ col' w → ¬ H.Adj u w →
      2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V :=
    fun u w hne hna => hCaseB u w (fun heq => hne (congrArg π heq)) hna
  have hb3_012' : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col' a = 0 → col' b = 1 → col' c = 2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V := by
    intro a b c hnab hnac hnbc ha hb hc
    have hcab : col a ≠ col b := fun h => by have : (0 : Fin 3) = 1 := ha.symm.trans (congrArg π h |>.trans hb); exact absurd this (by decide)
    have hcac : col a ≠ col c := fun h => by have : (0 : Fin 3) = 2 := ha.symm.trans (congrArg π h |>.trans hc); exact absurd this (by decide)
    have hcbc : col b ≠ col c := fun h => by have : (1 : Fin 3) = 2 := hb.symm.trans (congrArg π h |>.trans hc); exact absurd this (by decide)
    exact hnoRain a b c hcab hcac hcbc hnab hnac hnbc
  dsimp only [cert_k4]
  have h_e_ge : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sum_const_mul_nonneg (c := (7950 : ℤ)) (by norm_num) (sum_t_e_ge_nonneg H col' 1253 10000 he_ge)
  have h_r1 : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sos_r1_nn H col' (all_k_ws 37) k4_Qu_r1_0 k4_hQeq_r1_0 rfl
  have h_floor : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sum_t_floor_tree_nonneg H col' hcol' hpair' hα k4_c_floor hnn_k4_c_floor
  have h_de :=
    sum_add_nonneg
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sum_add_nonneg
                (sum_add_nonneg
                  (sos_r3_nn H col' 0 0 0 false false false 17 idx_r3_000_000 idx_r3_000_000_lt (all_k_ws 38) k4_Qu_r3_000_000 k4_hQeq_r3_000_000 rfl)
                  (sos_r3_nn H col' 0 0 1 false false false 14 idx_r3_001_000 idx_r3_001_000_lt (all_k_ws 39) k4_Qu_r3_001_000 k4_hQeq_r3_001_000 rfl))
                (sos_r3_nn H col' 0 0 1 false false true 12 idx_r3_001_001 idx_r3_001_001_lt (all_k_ws 40) k4_Qu_r3_001_001 k4_hQeq_r3_001_001 rfl))
              (sos_r3_nn H col' 0 0 1 false true true 11 idx_r3_001_011 idx_r3_001_011_lt (all_k_ws 41) k4_Qu_r3_001_011 k4_hQeq_r3_001_011 rfl))
            (sum_t_q3a_a_tree_nonneg H col' hdeg hQ3a 0 k4_c_q3aa_0 hnn_k4_c_q3aa_0))
          (sum_t_q3b_a_tree_nonneg H col' hdeg hQ3b 0 k4_c_q3ba_0 hnn_k4_c_q3ba_0))
        (sum_zero_nonneg (α := Fin 5 → V)))
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sum_add_nonneg
                (sum_add_nonneg
                  (sos_r3_nn H col' 0 1 2 false false false 12 idx_r3_012_000 idx_r3_012_000_lt (all_k_ws 42) k4_Qu_r3_012_000 k4_hQeq_r3_012_000 rfl)
                  (sos_r3_nn H col' 0 1 2 false false true 11 idx_r3_012_001 idx_r3_012_001_lt (all_k_ws 43) k4_Qu_r3_012_001 k4_hQeq_r3_012_001 rfl))
                (sos_r3_nn H col' 0 1 2 false true true 10 idx_r3_012_011 idx_r3_012_011_lt (all_k_ws 44) k4_Qu_r3_012_011 k4_hQeq_r3_012_011 rfl))
              (sum_t_q3a_a_tree_nonneg H col' hdeg hQ3a 1 k4_c_q3aa_1 hnn_k4_c_q3aa_1))
            (sum_t_q3b_a_tree_nonneg H col' hdeg hQ3b 1 k4_c_q3ba_1 hnn_k4_c_q3ba_1))
          (sum_const_mul_nonneg (c := (229002260 : ℤ)) (by norm_num) (sum_t_b3_q3a_nonneg H col' 0 1 2 hb3_012' hQ3a)))
        (sum_t_b3_ts_tree_nonneg H col' 1 2 hb3_012' k4_c_b3ts_12 hnn_k4_c_b3ts_12))
  have h_cd :=
    sum_add_nonneg
      (sum_add_nonneg
        (sos_deg_nn H col' hdeg 0 0 false 9 idx_deg_r2_00_0 idx_deg_r2_00_0_lt (all_k_ws 35) k4_Qu_deg_r2_00_0 k4_hQeq_deg_r2_00_0 rfl)
        (sum_zero_nonneg (α := Fin 5 → V)))
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sos_cb_nn H col' hCaseB' 0 1 (by decide) 8 idx_cb_r2_01 idx_cb_r2_01_lt (all_k_ws 34) k4_Qu_cb_r2_01 k4_hQeq_cb_r2_01 rfl)
              (sos_deg_nn H col' hdeg 0 1 true 7 idx_deg_r2_01_1 idx_deg_r2_01_1_lt (all_k_ws 36) k4_Qu_deg_r2_01_1 k4_hQeq_deg_r2_01_1 rfl))
            (sum_t_q0_ab_tree_nonneg H col' hCaseB' hQ0 1 (by decide) k4_c_q0ab01 hnn_k4_c_q0ab01))
          (sum_t_q3a_ab_tree_nonneg H col' hCaseB' hQ3a 1 (by decide) k4_c_q3aab01 hnn_k4_c_q3aab01))
        (sum_t_cb_tree_nonneg H col' hCaseB' 1 (by decide) k4_c_cb01 hnn_k4_c_cb01))
  exact sum_add_nonneg (sum_add_nonneg (sum_add_nonneg (sum_add_nonneg h_e_ge h_r1) h_floor) h_de) h_cd
end Cert_k4
section Cert_k5
private def k5_Qu_cb_r2_01 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>3063835| 1=> -923094| 2=> -2971185| 3=>756324| 4=>453985| 5=>10731497| 6=> -12213897| 7=>222360| _=>0)| 1=>(match j with | 1=>1472772| 2=>756324| 3=> -1172586| 4=> -817173| 5=> -4134960| 6=>6803280| 7=> -400248| _=>0)| 2=>(match j with | 2=>3063835| 3=> -923094| 4=>453985| 5=> -12213897| 6=>10731497| 7=>222360| _=>0)| 3=>(match j with | 3=>1472772| 4=> -817173| 5=>6803280| 6=> -4134960| 7=> -400248| _=>0)| 4=>(match j with | 4=>4449053| 5=> -7263760| 6=> -7263760| 7=>2179128| _=>0)| 5=>(match j with | 5=>60237799| 6=> -36519399| 7=> -3557760| _=>0)| 6=>(match j with | 6=>60237799| 7=> -3557760| _=>0)| 7=>(match j with | 7=>1067328| _=>0)| _=>0
private lemma k5_hQeq_cb_r2_01 : ∀ i j : Fin 8, evalPairs (all_k_ws 45) i.val j.val = (symQ k5_Qu_cb_r2_01) i.val j.val := symQ_eq_of_upper (all_k_ws 45) k5_Qu_cb_r2_01 8 (by decide +kernel)
private def k5_Qu_deg_r2_01_1 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>18752| 1=>142984| 2=> -16408| 3=> -187520| 4=>7032| 5=> -4688| 6=>42192| _=>0)| 1=>(match j with | 1=>1090253| 2=> -125111| 3=> -1429840| 4=>53619| 5=> -35746| 6=>321714| _=>0)| 2=>(match j with | 2=>14357| 3=>164080| 4=> -6153| 5=>4102| 6=> -36918| _=>0)| 3=>(match j with | 3=>1875200| 4=> -70320| 5=>46880| 6=> -421920| _=>0)| 4=>(match j with | 4=>2637| 5=> -1758| 6=>15822| _=>0)| 5=>(match j with | 5=>1172| 6=> -10548| _=>0)| 6=>(match j with | 6=>94932| _=>0)| _=>0
private lemma k5_hQeq_deg_r2_01_1 : ∀ i j : Fin 7, evalPairs (all_k_ws 46) i.val j.val = (symQ k5_Qu_deg_r2_01_1) i.val j.val := symQ_eq_of_upper (all_k_ws 46) k5_Qu_deg_r2_01_1 7 (by decide +kernel)
private def k5_Qu_r1_0 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>193598| 1=>102504| 2=> -14308| 3=> -268488| 4=> -88588| 5=>102504| 6=> -14308| 7=> -268488| 8=> -88588| 9=> -148592| 10=> -258140| 11=>26360| 12=>421694| 13=> -210636| 14=>282628| 15=> -339000| 16=>282628| 17=> -339000| 18=>578650| 19=> -148592| 20=> -258140| 21=>26360| _=>0)| 1=>(match j with | 1=>1868405| 2=> -891296| 3=> -763985| 4=> -284794| 5=>1068991| 6=> -1191136| 7=>632665| 8=> -251322| 9=> -1330194| 10=> -1019932| 11=> -179697| 12=>1229468| 13=>38712| 14=>296722| 15=>92897| 16=>313926| 17=>910731| 18=> -886448| 19=> -725886| 20=> -1855072| 21=> -59487| _=>0)| 2=>(match j with | 2=>1827144| 3=> -983544| 4=> -136858| 5=> -1191136| 6=>1533808| 7=> -406960| 8=> -310658| 9=>739352| 10=>643212| 11=>799964| 12=> -832724| 13=>443100| 14=>28210| 15=> -2507732| 16=> -6070| 17=> -2120972| 18=>3968150| 19=>1082256| 20=>467436| 21=>953060| _=>0)| 3=>(match j with | 3=>2335945| 4=>233134| 5=>632665| 6=> -406960| 7=> -520761| 8=>587014| 9=>566584| 10=> -290658| 11=> -607265| 12=> -704326| 13=>143196| 14=> -572698| 15=>2687247| 16=> -615418| 17=>1268737| 18=> -3217110| 19=> -470452| 20=>1453566| 21=> -791159| _=>0)| 4=>(match j with | 4=>1056319| 5=> -251322| 6=> -310658| 7=>587014| 8=>543463| 9=>150362| 10=>722212| 11=> -1321556| 12=> -906012| 13=> -368878| 14=> -492153| 15=>1590894| 16=> -512945| 17=>1609062| 18=> -2286175| 19=>197858| 20=>608612| 21=> -1266716| _=>0)| 5=>(match j with | 5=>1868405| 6=> -891296| 7=> -763985| 8=> -284794| 9=> -725886| 10=> -1855072| 11=> -59487| 12=>1229468| 13=>38712| 14=>313926| 15=>910731| 16=>296722| 17=>92897| 18=> -886448| 19=> -1330194| 20=> -1019932| 21=> -179697| _=>0)| 6=>(match j with | 6=>1827144| 7=> -983544| 8=> -136858| 9=>1082256| 10=>467436| 11=>953060| 12=> -832724| 13=>443100| 14=> -6070| 15=> -2120972| 16=>28210| 17=> -2507732| 18=>3968150| 19=>739352| 20=>643212| 21=>799964| _=>0)| 7=>(match j with | 7=>2335945| 8=>233134| 9=> -470452| 10=>1453566| 11=> -791159| 12=> -704326| 13=>143196| 14=> -615418| 15=>1268737| 16=> -572698| 17=>2687247| 18=> -3217110| 19=>566584| 20=> -290658| 21=> -607265| _=>0)| 8=>(match j with | 8=>1056319| 9=>197858| 10=>608612| 11=> -1266716| 12=> -906012| 13=> -368878| 14=> -512945| 15=>1609062| 16=> -492153| 17=>1590894| 18=> -2286175| 19=>150362| 20=>722212| 21=> -1321556| _=>0)| 9=>(match j with | 9=>1095003| 10=>737311| 11=>207636| 12=> -1190127| 13=>313900| 14=> -382412| 15=> -124632| 16=> -366020| 17=> -798700| 18=>934284| 19=>556571| 20=>1237615| 21=>39792| _=>0)| 10=>(match j with | 10=>2398251| 11=> -545212| 12=> -1608043| 13=> -192548| 14=> -693870| 15=>483326| 16=> -625050| 17=>1249626| 18=> -1335904| 19=>1237615| 20=>1157695| 21=> -548416| _=>0)| 11=>(match j with | 11=>2480875| 12=>1136646| 13=>533488| 14=>736862| 15=> -3058321| 16=>762122| 17=> -3233911| 18=>4454460| 19=>39792| 20=> -548416| 21=>2390029| _=>0)| 12=>(match j with | 12=>2918797| 13=> -946676| 14=>1337850| 15=> -1361538| 16=>1337850| 17=> -1361538| 18=>1369536| 19=> -1190127| 20=> -1608043| 21=>1136646| _=>0)| 13=>(match j with | 13=>1547708| 14=> -471194| 15=> -418360| 16=> -471194| 17=> -418360| 18=>1094198| 19=>313900| 20=> -192548| 21=>533488| _=>0)| 14=>(match j with | 14=>760527| 15=> -1316438| 16=>749483| 17=> -1313962| 18=>1787179| 19=> -366020| 20=> -625050| 21=>762122| _=>0)| 15=>(match j with | 15=>6373725| 16=> -1313962| 17=>5498831| 18=> -9225748| 19=> -798700| 20=>1249626| 21=> -3233911| _=>0)| 16=>(match j with | 16=>760527| 17=> -1316438| 18=>1787179| 19=> -382412| 20=> -693870| 21=>736862| _=>0)| 17=>(match j with | 17=>6373725| 18=> -9225748| 19=> -124632| 20=>483326| 21=> -3058321| _=>0)| 18=>(match j with | 18=>14881619| 19=>934284| 20=> -1335904| 21=>4454460| _=>0)| 19=>(match j with | 19=>1095003| 20=>737311| 21=>207636| _=>0)| 20=>(match j with | 20=>2398251| 21=> -545212| _=>0)| 21=>(match j with | 21=>2480875| _=>0)| _=>0
private lemma k5_hQeq_r1_0 : ∀ i j : Fin 22, evalPairs (all_k_ws 47) i.val j.val = (symQ k5_Qu_r1_0) i.val j.val := symQ_eq_of_upper (all_k_ws 47) k5_Qu_r1_0 22 (by decide +kernel)
private def k5_Qu_r3_000_000 (i j : Nat) : ℤ :=
  match i with | 1=>(match j with | 1=>8832000| 2=> -2539200| 3=> -2539200| 4=> -552000| 5=> -2539200| 6=> -552000| 7=> -552000| 8=>883200| 9=> -8832000| 10=>2539200| 11=>2539200| 12=>552000| 13=>2539200| 14=>552000| 15=>552000| 16=> -883200| _=>0)| 2=>(match j with | 2=>1319588| 3=> -112220| 4=>295564| 5=>982692| 6=> -304532| 7=>485068| 8=> -253920| 9=>2539200| 10=> -1319588| 11=>112220| 12=> -295564| 13=> -982692| 14=>304532| 15=> -485068| 16=>253920| _=>0)| 3=>(match j with | 3=>1933220| 4=> -36820| 5=>369060| 6=>820460| 7=> -307540| 8=> -253920| 9=>2539200| 10=>112220| 11=> -1933220| 12=>36820| 13=> -369060| 14=> -820460| 15=>307540| 16=>253920| _=>0)| 4=>(match j with | 4=>66272| 5=>217356| 6=> -73036| 7=>110264| 8=> -55200| 9=>552000| 10=> -295564| 11=>36820| 12=> -66272| 13=> -217356| 14=>73036| 15=> -110264| 16=>55200| _=>0)| 5=>(match j with | 5=>838308| 6=> -39828| 7=>298572| 8=> -253920| 9=>2539200| 10=> -982692| 11=> -369060| 12=> -217356| 13=> -838308| 14=>39828| 15=> -298572| 16=>253920| _=>0)| 6=>(match j with | 6=>398468| 7=> -221932| 8=> -55200| 9=>552000| 10=>304532| 11=> -820460| 12=>73036| 13=>39828| 14=> -398468| 15=>221932| 16=>55200| _=>0)| 7=>(match j with | 7=>215168| 8=> -55200| 9=>552000| 10=> -485068| 11=>307540| 12=> -110264| 13=> -298572| 14=>221932| 15=> -215168| 16=>55200| _=>0)| 8=>(match j with | 8=>88320| 9=> -883200| 10=>253920| 11=>253920| 12=>55200| 13=>253920| 14=>55200| 15=>55200| 16=> -88320| _=>0)| 9=>(match j with | 9=>8832000| 10=> -2539200| 11=> -2539200| 12=> -552000| 13=> -2539200| 14=> -552000| 15=> -552000| 16=>883200| _=>0)| 10=>(match j with | 10=>1319588| 11=> -112220| 12=>295564| 13=>982692| 14=> -304532| 15=>485068| 16=> -253920| _=>0)| 11=>(match j with | 11=>1933220| 12=> -36820| 13=>369060| 14=>820460| 15=> -307540| 16=> -253920| _=>0)| 12=>(match j with | 12=>66272| 13=>217356| 14=> -73036| 15=>110264| 16=> -55200| _=>0)| 13=>(match j with | 13=>838308| 14=> -39828| 15=>298572| 16=> -253920| _=>0)| 14=>(match j with | 14=>398468| 15=> -221932| 16=> -55200| _=>0)| 15=>(match j with | 15=>215168| 16=> -55200| _=>0)| 16=>(match j with | 16=>88320| _=>0)| _=>0
private lemma k5_hQeq_r3_000_000 : ∀ i j : Fin 17, evalPairs (all_k_ws 48) i.val j.val = (symQ k5_Qu_r3_000_000) i.val j.val := symQ_eq_of_upper (all_k_ws 48) k5_Qu_r3_000_000 17 (by decide +kernel)
private def k5_Qu_r3_001_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>1922640| 1=>2956998| 2=>2081884| 3=> -4581766| 4=> -4581766| 5=>1311866| 6=> -16217698| 7=>7679360| 8=>17888488| 9=> -3746526| 10=>17888488| 11=> -3746526| 12=> -5773542| 13=>2522914| _=>0)| 1=>(match j with | 1=>16233327| 2=>12652374| 3=> -25191378| 4=> -25191378| 5=>11714622| 6=> -49240518| 7=> -11722320| 8=>52889493| 9=>6076773| 10=>52889493| 11=>6076773| 12=> -26363568| 13=>9929814| _=>0)| 2=>(match j with | 2=>11499612| 3=> -16479812| 4=> -16479812| 5=>9575772| 6=> -46574444| 7=> -8469024| 8=>50442882| 9=> -2070542| 10=>50442882| 11=> -2070542| 12=> -18622608| 13=>7417356| _=>0)| 3=>(match j with | 3=>45307393| 4=>45307393| 5=> -17566927| 6=>57937339| 7=>22666928| 8=> -61258445| 9=> -24398518| 10=> -61258445| 11=> -24398518| 12=>44390631| 13=> -15813515| _=>0)| 4=>(match j with | 4=>45307393| 5=> -17566927| 6=>57937339| 7=>22666928| 8=> -61258445| 9=> -24398518| 10=> -61258445| 11=> -24398518| 12=>44390631| 13=> -15813515| _=>0)| 5=>(match j with | 5=>9003105| 6=> -33057589| 7=> -13849680| 8=>35324979| 9=>5785850| 10=>35324979| 11=>5785850| 12=> -18102633| 13=>6701157| _=>0)| 6=>(match j with | 6=>242030553| 7=> -28976432| 8=> -265300319| 9=>51324654| 10=> -265300319| 11=>51324654| 12=>74718781| 13=> -32650377| _=>0)| 7=>(match j with | 7=>81217856| 8=>35140320| 9=> -49449840| 10=>35140320| 11=> -49449840| 12=>14631088| 13=> -2396560| _=>0)| 8=>(match j with | 8=>291000084| 9=> -59105129| 10=>291000084| 11=> -59105129| 12=> -80041197| 13=>35248287| _=>0)| 9=>(match j with | 9=>55229495| 10=> -59105129| 11=>55229495| 12=> -14840032| 13=>2193218| _=>0)| 10=>(match j with | 10=>291000084| 11=> -59105129| 12=> -80041197| 13=>35248287| _=>0)| 11=>(match j with | 11=>55229495| 12=> -14840032| 13=>2193218| _=>0)| 12=>(match j with | 12=>45449981| 13=> -16856141| _=>0)| 13=>(match j with | 13=>6469241| _=>0)| _=>0
private lemma k5_hQeq_r3_001_000 : ∀ i j : Fin 14, evalPairs (all_k_ws 49) i.val j.val = (symQ k5_Qu_r3_001_000) i.val j.val := symQ_eq_of_upper (all_k_ws 49) k5_Qu_r3_001_000 14 (by decide +kernel)
private def k5_Qu_r3_001_001 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>28845652| 1=> -15428393| 2=> -401276| 3=> -2714822| 4=> -13192137| 5=> -6876766| 6=> -23387578| 7=>11328590| 8=> -3099165| 9=> -5787877| 10=> -10633934| 11=> -9588500| _=>0)| 1=>(match j with | 1=>20693933| 2=>15121310| 3=> -10117454| 4=>1785668| 5=>9051049| 6=> -18214092| 7=> -12515256| 8=>10557871| 9=> -5791068| 10=>3510447| 11=>769910| _=>0)| 2=>(match j with | 2=>194702869| 3=> -14514129| 4=> -68222356| 5=>13768328| 6=> -179085186| 7=> -51872518| 8=>10612288| 9=>17678798| 10=> -33340790| 11=> -111903908| _=>0)| 3=>(match j with | 3=>13411033| 4=>2767154| 5=> -4598994| 6=>34650174| 7=>10070106| 8=> -12299860| 9=>10279712| 10=> -521584| 11=>11958160| _=>0)| 4=>(match j with | 4=>37086351| 5=> -2112469| 6=>70257538| 7=> -3078698| 8=>4637262| 9=> -3499725| 10=>24933329| 11=>31824014| _=>0)| 5=>(match j with | 5=>7448798| 6=> -13694646| 7=>2388050| 8=>3266855| 9=>6129651| 10=> -7606848| 11=> -2953830| _=>0)| 6=>(match j with | 6=>216160452| 7=>42701068| 8=> -25433436| 9=>11162874| 10=>34275934| 11=>112124464| _=>0)| 7=>(match j with | 7=>88682946| 8=> -20302492| 9=>3792752| 10=> -32718804| 11=>50895716| _=>0)| 8=>(match j with | 8=>15401363| 9=> -12631818| 10=>10686575| 11=> -14796540| _=>0)| 9=>(match j with | 9=>44410125| 10=> -21135461| 11=> -8678290| _=>0)| 10=>(match j with | 10=>37310750| 11=>7780052| _=>0)| 11=>(match j with | 11=>89975058| _=>0)| _=>0
private lemma k5_hQeq_r3_001_001 : ∀ i j : Fin 12, evalPairs (all_k_ws 50) i.val j.val = (symQ k5_Qu_r3_001_001) i.val j.val := symQ_eq_of_upper (all_k_ws 50) k5_Qu_r3_001_001 12 (by decide +kernel)
private def k5_Qu_r3_001_011 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>624322| 1=>103045| 2=>631910| 3=>182954| 4=>182954| 5=> -413153| 6=> -246298| 7=> -952717| 8=> -194977| 9=> -194977| 10=> -270656| _=>0)| 1=>(match j with | 1=>1535245| 2=>2893520| 3=> -2355730| 4=> -2355730| 5=> -587840| 6=> -3124075| 7=> -1980760| 8=>3298160| 9=>3298160| 10=> -3214475| _=>0)| 2=>(match j with | 2=>7517820| 3=> -6952500| 4=> -6952500| 5=> -1255450| 6=> -7143210| 7=> -5187750| 8=>8530970| 9=>8530970| 10=> -7179870| _=>0)| 3=>(match j with | 3=>8128398| 4=>8128398| 5=>511214| 6=>6703734| 7=>3957996| 8=> -9389344| 9=> -9389344| 10=>6601998| _=>0)| 4=>(match j with | 4=>8128398| 5=>511214| 6=>6703734| 7=>3957996| 8=> -9389344| 9=> -9389344| 10=>6601998| _=>0)| 5=>(match j with | 5=>459127| 6=>1136087| 7=>1196153| 8=> -836167| 9=> -836167| 10=>1191589| _=>0)| 6=>(match j with | 6=>7220802| 7=>4691343| 8=> -8515837| 9=> -8515837| 10=>7303044| _=>0)| 7=>(match j with | 7=>4078917| 8=> -5002063| 9=> -5002063| 10=>4759221| _=>0)| 8=>(match j with | 8=>11249877| 9=>11249877| 10=> -8479439| _=>0)| 9=>(match j with | 9=>11249877| 10=> -8479439| _=>0)| 10=>(match j with | 10=>7403418| _=>0)| _=>0
private lemma k5_hQeq_r3_001_011 : ∀ i j : Fin 11, evalPairs (all_k_ws 51) i.val j.val = (symQ k5_Qu_r3_001_011) i.val j.val := symQ_eq_of_upper (all_k_ws 51) k5_Qu_r3_001_011 11 (by decide +kernel)
private def k5_Qu_r3_012_000 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>25155238| 1=>4929570| 2=>28070046| 3=> -3242890| 4=> -19981628| 5=>12659094| 6=> -34859094| 7=>826592| 8=> -4987460| 9=>31493184| 10=> -39165480| 11=> -562102| _=>0)| 1=>(match j with | 1=>35658815| 2=> -19997001| 3=> -8678670| 4=>22931254| 5=> -2877201| 6=> -35763719| 7=>1249714| 8=> -26297164| 9=>18825339| 10=>30423255| 11=> -17589604| _=>0)| 2=>(match j with | 2=>62605163| 3=> -10863168| 4=> -46246568| 5=>26755715| 6=> -2148133| 7=> -15194876| 8=>19740182| 9=>29694187| 10=> -70640443| 11=>1039484| _=>0)| 3=>(match j with | 3=>16087930| 4=>854546| 5=> -9426768| 6=> -5222046| 7=>15734776| 8=> -590056| 9=> -11117844| 10=> -4728624| 11=>15831694| _=>0)| 4=>(match j with | 4=>39548132| 5=> -15997208| 6=> -3626214| 7=>5948748| 8=> -19380354| 9=> -17741380| 10=>63807436| 11=> -9781694| _=>0)| 5=>(match j with | 5=>14289995| 6=> -5003545| 7=> -9958856| 8=>4901774| 9=>15429799| 10=> -22325275| 11=> -5632936| _=>0)| 6=>(match j with | 6=>101020324| 7=> -22546965| 8=>40048968| 9=> -46536170| 10=>14700731| 11=>2750451| _=>0)| 7=>(match j with | 7=>19036769| 8=> -9753740| 9=> -3721309| 10=>135172| 11=>12882855| _=>0)| 8=>(match j with | 8=>24553964| 9=> -12188144| 10=> -23078296| 11=>7365396| _=>0)| 9=>(match j with | 9=>46431266| 10=> -37574933| 11=> -10179407| _=>0)| 10=>(match j with | 10=>111686153| 11=> -20425108| _=>0)| 11=>(match j with | 11=>18939851| _=>0)| _=>0
private lemma k5_hQeq_r3_012_000 : ∀ i j : Fin 12, evalPairs (all_k_ws 52) i.val j.val = (symQ k5_Qu_r3_012_000) i.val j.val := symQ_eq_of_upper (all_k_ws 52) k5_Qu_r3_012_000 12 (by decide +kernel)
private def k5_Qu_r3_012_001 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>19042800| 1=>4139120| 2=>4139120| 3=> -1103740| 4=> -7313280| 5=>3220720| 6=> -9443300| 7=> -1103740| 8=> -7313280| 9=>3220720| 10=> -9443300| _=>0)| 1=>(match j with | 1=>120532296| 2=> -80347784| 3=>35256740| 4=>103429040| 5=> -48388800| 6=> -17837440| 7=> -49830620| 8=> -104514440| 9=>47107960| 10=> -13293480| _=>0)| 2=>(match j with | 2=>120532296| 3=> -49830620| 4=> -104514440| 5=>47107960| 6=> -13293480| 7=>35256740| 8=>103429040| 9=> -48388800| 10=> -17837440| _=>0)| 3=>(match j with | 3=>407027445| 4=> -14664196| 5=>8043888| 6=>68574865| 7=> -401675767| 8=>14404612| 9=> -7941352| 10=> -57073375| _=>0)| 4=>(match j with | 4=>133182693| 5=> -25661025| 6=> -7587018| 7=>14404612| 8=> -125099751| 9=>26572707| 10=>10007058| _=>0)| 5=>(match j with | 5=>88571937| 6=>7168698| 7=> -7941352| 8=>26572707| 9=> -81990915| 10=> -13520458| _=>0)| 6=>(match j with | 6=>49988349| 7=> -57073375| 8=>10007058| 9=> -13520458| 10=> -16796159| _=>0)| 7=>(match j with | 7=>407027445| 8=> -14664196| 9=>8043888| 10=>68574865| _=>0)| 8=>(match j with | 8=>133182693| 9=> -25661025| 10=> -7587018| _=>0)| 9=>(match j with | 9=>88571937| 10=>7168698| _=>0)| 10=>(match j with | 10=>49988349| _=>0)| _=>0
private lemma k5_hQeq_r3_012_001 : ∀ i j : Fin 11, evalPairs (all_k_ws 53) i.val j.val = (symQ k5_Qu_r3_012_001) i.val j.val := symQ_eq_of_upper (all_k_ws 53) k5_Qu_r3_012_001 11 (by decide +kernel)
private def k5_Qu_r3_012_011 (i j : Nat) : ℤ :=
  match i with | 0=>(match j with | 0=>46883147| 1=>10996121| 2=>6520914| 3=> -41499765| 4=> -8979239| 5=> -3662254| 6=> -519463| 7=> -31891120| 8=>12121360| 9=>583472| _=>0)| 1=>(match j with | 1=>30016619| 2=> -15433728| 3=> -8979239| 4=>4147203| 5=> -11102432| 6=> -3513293| 7=> -668400| 8=>10161520| 9=> -20381088| _=>0)| 2=>(match j with | 2=>17192649| 3=> -3662254| 4=> -11102432| 5=>13959241| 6=>1795150| 7=> -19221640| 8=> -14424840| 9=>15212960| _=>0)| 3=>(match j with | 3=>46883147| 4=>10996121| 5=>6520914| 6=> -519463| 7=>12121360| 8=> -31891120| 9=>583472| _=>0)| 4=>(match j with | 4=>30016619| 5=> -15433728| 6=> -3513293| 7=>10161520| 8=> -668400| 9=> -20381088| _=>0)| 5=>(match j with | 5=>17192649| 6=>1795150| 7=> -14424840| 8=> -19221640| 9=>15212960| _=>0)| 6=>(match j with | 6=>891779| 7=>1132880| 8=>1132880| 9=>4397344| _=>0)| 7=>(match j with | 7=>57734240| 8=>35780640| 9=> -9709440| _=>0)| 8=>(match j with | 8=>57734240| 9=> -9709440| _=>0)| 9=>(match j with | 9=>26847664| _=>0)| _=>0
private lemma k5_hQeq_r3_012_011 : ∀ i j : Fin 10, evalPairs (all_k_ws 54) i.val j.val = (symQ k5_Qu_r3_012_011) i.val j.val := symQ_eq_of_upper (all_k_ws 54) k5_Qu_r3_012_011 10 (by decide +kernel)
private def k5_c_floor (r3 : Fin 3) (r4 : Fin 3) : ℤ :=
  match r3, r4 with | 0,0=>227496| 0,1=>2163454| 1,1=>183061| 2,2=>311707| _,_=>0
private lemma hnn_k5_c_floor : ∀ (r3 : Fin 3) (r4 : Fin 3), 0 ≤ k5_c_floor r3 r4 := by decide +kernel
private def k5_c_q0ab01 (re : Fin 3) (rae : Bool) (rbe : Bool) : ℤ :=
  match re, rae, rbe with | 0,false,true=>3809792| 2,false,true=>228574| 2,true,true=>10241797| _,_,_=>0
private lemma hnn_k5_c_q0ab01 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool), 0 ≤ k5_c_q0ab01 re rae rbe := by decide +kernel
private def k5_c_q3aab01 (re : Fin 3) (rae : Bool) (rbe : Bool) : ℤ :=
  match re, rae, rbe with | 0,false,false=>304804| 0,false,true=>145177| 2,false,true=>2910964| _,_,_=>0
private lemma hnn_k5_c_q3aab01 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool), 0 ≤ k5_c_q3aab01 re rae rbe := by decide +kernel
private def k5_c_cb01 (r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool) : ℤ :=
  match r2, r3, rac, rad, rbc, rbd, rcd with | 0,2,false,false,false,true,false=>3130008| 0,2,false,true,true,false,false=>9742722| 2,2,false,true,true,false,false=>3698825| _,_,_,_,_,_,_=>0
private lemma hnn_k5_c_cb01 : ∀ (r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool), 0 ≤ k5_c_cb01 r2 r3 rac rad rbc rbd rcd := by decide +kernel
private def k5_c_q3ba_0 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 0,false,false,false=>799| 1,false,false,false=>10264| _,_,_,_=>0
private lemma hnn_k5_c_q3ba_0 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k5_c_q3ba_0 r2 rab rac rbc := by decide +kernel
private def k5_c_md_0 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 0,false,false,false=>16| 1,false,false,true=>45| _,_,_,_=>0
private lemma hnn_k5_c_md_0 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k5_c_md_0 r2 rab rac rbc := by decide +kernel
private def k5_c_q3aa_1 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 2,true,true,false=>6526| _,_,_,_=>0
private lemma hnn_k5_c_q3aa_1 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k5_c_q3aa_1 r2 rab rac rbc := by decide +kernel
private def k5_c_q3ba_1 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 1,false,false,false=>44712| _,_,_,_=>0
private lemma hnn_k5_c_q3ba_1 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k5_c_q3ba_1 r2 rab rac rbc := by decide +kernel
private def k5_c_md_1 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 2,false,false,false=>226513| _,_,_,_=>0
private lemma hnn_k5_c_md_1 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k5_c_md_1 r2 rab rac rbc := by decide +kernel
private def k5_c_b3ts_12 (re : Fin 3) (rae : Bool) (rbe : Bool) (rce : Bool) : ℤ :=
  match re, rae, rbe, rce with | 0,false,false,false=>487756019| 0,false,false,true=>222043720| 0,false,true,true=>340083717| _,_,_,_=>0
private lemma hnn_k5_c_b3ts_12 : ∀ (re : Fin 3) (rae : Bool) (rbe : Bool) (rce : Bool), 0 ≤ k5_c_b3ts_12 re rae rbe rce := by decide +kernel
private def k5_de00s (g : CG5) : ℤ := t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k5_Qu_r3_000_000) g + t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k5_Qu_r3_001_000) g + t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k5_Qu_r3_001_001) g + t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 (symQ k5_Qu_r3_001_011) g + t_q3b_a_tree 0 k5_c_q3ba_0 g
private lemma k5_de00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k5_de00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k5_de00s, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k5_de00s, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k5_de00s_sym (x : CG5) : k5_de00s (swap34CG5 x) = k5_de00s x := by
  dsimp only [k5_de00s]
  have hs_0 : t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k5_Qu_r3_000_000) (swap34CG5 x) = t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 (symQ k5_Qu_r3_000_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k5_Qu_r3_000_000 17 ⟨_, idx_r3_000_000_lt _ _ _ _⟩ ⟨_, idx_r3_000_000_lt _ _ _ _⟩
  have hs_1 : t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k5_Qu_r3_001_000) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 (symQ k5_Qu_r3_001_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k5_Qu_r3_001_000 14 ⟨_, idx_r3_001_000_lt _ _ _ _⟩ ⟨_, idx_r3_001_000_lt _ _ _ _⟩
  have hs_2 : t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k5_Qu_r3_001_001) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 (symQ k5_Qu_r3_001_001) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k5_Qu_r3_001_001 12 ⟨_, idx_r3_001_001_lt _ _ _ _⟩ ⟨_, idx_r3_001_001_lt _ _ _ _⟩
  have hs_3 : t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 (symQ k5_Qu_r3_001_011) (swap34CG5 x) = t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 (symQ k5_Qu_r3_001_011) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k5_Qu_r3_001_011 11 ⟨_, idx_r3_001_011_lt _ _ _ _⟩ ⟨_, idx_r3_001_011_lt _ _ _ _⟩
  have hs_4 : t_q3b_a_tree 0 k5_c_q3ba_0 (swap34CG5 x) = t_q3b_a_tree 0 k5_c_q3ba_0 x := by
    dsimp only [t_q3b_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3b_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private def k5_de00a (_g : CG5) : ℤ := 0
private lemma k5_de00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k5_de00a x = 0 := rfl
private def k5_de01s (g : CG5) : ℤ := t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k5_Qu_r3_012_000) g + t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k5_Qu_r3_012_001) g + t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k5_Qu_r3_012_011) g + t_q3a_a_tree 1 k5_c_q3aa_1 g + t_q3b_a_tree 1 k5_c_q3ba_1 g + (5247401 : ℤ) * t_b3_q3a 0 1 2 g
private lemma k5_de01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k5_de01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k5_de01s, t_b3_q3a, t_q3a_a_tree, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hb, hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k5_de01s, t_b3_q3a, t_q3a_a_tree, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]; simp [hb, hbn]
private lemma k5_de01s_sym (x : CG5) : k5_de01s (swap34CG5 x) = k5_de01s x := by
  dsimp only [k5_de01s]
  have hs_0 : t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k5_Qu_r3_012_000) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 (symQ k5_Qu_r3_012_000) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k5_Qu_r3_012_000 12 ⟨_, idx_r3_012_000_lt _ _ _ _⟩ ⟨_, idx_r3_012_000_lt _ _ _ _⟩
  have hs_1 : t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k5_Qu_r3_012_001) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 (symQ k5_Qu_r3_012_001) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k5_Qu_r3_012_001 11 ⟨_, idx_r3_012_001_lt _ _ _ _⟩ ⟨_, idx_r3_012_001_lt _ _ _ _⟩
  have hs_2 : t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k5_Qu_r3_012_011) (swap34CG5 x) = t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 (symQ k5_Qu_r3_012_011) x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs <;> first | rfl | exact symQ_sym k5_Qu_r3_012_011 10 ⟨_, idx_r3_012_011_lt _ _ _ _⟩ ⟨_, idx_r3_012_011_lt _ _ _ _⟩
  have hs_3 : t_q3a_a_tree 1 k5_c_q3aa_1 (swap34CG5 x) = t_q3a_a_tree 1 k5_c_q3aa_1 x := by
    dsimp only [t_q3a_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  have hs_4 : t_q3b_a_tree 1 k5_c_q3ba_1 (swap34CG5 x) = t_q3b_a_tree 1 k5_c_q3ba_1 x := by
    dsimp only [t_q3b_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3b_kern_comm _ _ _)
  have hs_5 : (5247401 : ℤ) * t_b3_q3a 0 1 2 (swap34CG5 x) = (5247401 : ℤ) * t_b3_q3a 0 1 2 x := by
    dsimp only [t_b3_q3a, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q3a_kern_comm _ _ _
  rw [hs_0, hs_1, hs_2, hs_3, hs_4, hs_5]
private def k5_de01a (g : CG5) : ℤ := t_b3_ts_tree 1 2 k5_c_b3ts_12 g
private lemma k5_de01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k5_de01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k5_de01a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k5_de01a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def k5_cd00s (_g : CG5) : ℤ := 0
private lemma k5_cd00s_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k5_cd00s x = 0 := rfl
private lemma k5_cd00s_sym (x : CG5) : k5_cd00s (swap23CG5 x) = k5_cd00s x := rfl
private def k5_cd00a (g : CG5) : ℤ := t_mindeg_tree 0 231 1000 k5_c_md_0 g
private lemma k5_cd00a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k5_cd00a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k5_cd00a, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k5_cd00a, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def k5_cd01s (g : CG5) : ℤ := t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k5_Qu_cb_r2_01) g + t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k5_Qu_deg_r2_01_1) g + t_q0_ab_tree 1 k5_c_q0ab01 g + t_q3a_ab_tree 1 k5_c_q3aab01 g
private lemma k5_cd01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k5_cd01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k5_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k5_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]; simp [hbn]
private lemma k5_cd01s_sym (x : CG5) : k5_cd01s (swap23CG5 x) = k5_cd01s x := by
  dsimp only [k5_cd01s]
  have hs_0 : t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k5_Qu_cb_r2_01) (swap23CG5 x) = t_sos_cb_r2_mat 0 1 idx_cb_r2_01 (symQ k5_Qu_cb_r2_01) x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k5_Qu_cb_r2_01 8 ⟨_, idx_cb_r2_01_lt _ _ _⟩ ⟨_, idx_cb_r2_01_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k5_Qu_deg_r2_01_1) (swap23CG5 x) = t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 (symQ k5_Qu_deg_r2_01_1) x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact symQ_sym k5_Qu_deg_r2_01_1 7 ⟨_, idx_deg_r2_01_1_lt _ _ _⟩ ⟨_, idx_deg_r2_01_1_lt _ _ _⟩)
  have hs_2 : t_q0_ab_tree 1 k5_c_q0ab01 (swap23CG5 x) = t_q0_ab_tree 1 k5_c_q0ab01 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_3 : t_q3a_ab_tree 1 k5_c_q3aab01 (swap23CG5 x) = t_q3a_ab_tree 1 k5_c_q3aab01 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3]
private def k5_cd01a (g : CG5) : ℤ := t_cb_tree 1 k5_c_cb01 g + t_mindeg_tree 1 231 1000 k5_c_md_1 g
private lemma k5_cd01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k5_cd01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k5_cd01a, t_cb_tree, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k5_cd01a, t_cb_tree, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def cert_k5 (g : CG5) : ℤ := t_sos_r1_0_mat (symQ k5_Qu_r1_0) g + t_floor_tree k5_c_floor g + ((k5_de00s g + k5_de00a g) + (k5_de01s g + k5_de01a g)) + ((k5_cd00s g + k5_cd00a g) + (k5_cd01s g + k5_cd01a g))
private def symFast_k5 (g : CG5) : ℤ := sum_r1_fast (symQ k5_Qu_r1_0) g + sum_floor_fast k5_c_floor g + sum_de_fast k5_de00s k5_de00a k5_de01s k5_de01a g + sum_cd_fast k5_cd00s k5_cd00a k5_cd01s k5_cd01a g
private lemma symEval720_cert_k5_eq (g : CG5) : symEval720 cert_k5 g = symFast_k5 g := by
  unfold cert_k5 symFast_k5
  rw [symEval720_add, symEval720_add, symEval720_add]
  rw [symEval720_r1_mat (symQ k5_Qu_r1_0) (symQ_sym k5_Qu_r1_0 22) g, symEval720_floor_tree k5_c_floor g, symEval720_de_fast k5_de00s k5_de00a k5_de01s k5_de01a k5_de00s_zero k5_de00a_zero k5_de01s_zero k5_de01a_zero k5_de00s_sym k5_de01s_sym g, symEval720_cd_fast k5_cd00s k5_cd00a k5_cd01s k5_cd01a k5_cd00s_zero k5_cd00a_zero k5_cd01s_zero k5_cd01a_zero k5_cd00s_sym k5_cd01s_sym g]
private lemma cert_k5_neg_0 : ∀ i : Fin 10, symFast_k5 (canon71 (i.val)) < 0 := by decide +kernel
private lemma cert_k5_neg_1 : ∀ i : Fin 10, symFast_k5 (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_k5_neg_2 : ∀ i : Fin 10, symFast_k5 (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_k5_neg_3 : ∀ i : Fin 10, symFast_k5 (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_k5_neg_4 : ∀ i : Fin 10, symFast_k5 (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_k5_neg_5 : ∀ i : Fin 10, symFast_k5 (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_k5_neg_6 : ∀ i : Fin 11, symFast_k5 (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_k5_neg : ∀ k : Fin 71, symEval720 cert_k5 (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_k5 (canon71 n) < 0) cert_k5_neg_0 cert_k5_neg_1 cert_k5_neg_2 cert_k5_neg_3 cert_k5_neg_4 cert_k5_neg_5 cert_k5_neg_6
  intro k; rw [symEval720_cert_k5_eq]; exact h k
private lemma bichrom_noRain_mindeg_lt_231_1000 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hCaseB : ∀ u w : V, col u ≠ col w → ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ))
    (h3e : 3 * Fintype.card V ^ 2 < 25 * H.edgeSet.ncard)
    (hnoRain : ∀ a b c : V, col a ≠ col b → col a ≠ col c → col b ≠ col c → ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c → 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V) :
    ∃ v : V, 1000 * (H.neighborSet v).ncard < 231 * Fintype.card V := by
  classical
  by_contra hmdN; push Not at hmdN
  have hmd : ∀ v : V, (231 : ℤ) * (Fintype.card V : ℤ) ≤ (1000 : ℤ) * ((H.neighborSet v).ncard : ℤ) := fun v => by exact_mod_cast hmdN v
  have he_ge : (3 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ (25 : ℤ) * (H.edgeSet.ncard : ℤ) := by exact_mod_cast le_of_lt h3e
  refine flag5_3col_refute H hTF hn col hcol cert_k5 cert_k5_neg (fun π => ?_)
  set col' : V → Fin 3 := π ∘ col
  have hcol' : ∀ u v : V, H.Adj u v → col' u ≠ col' v := fun u v h heq => hcol u v h (π.injective heq)
  have hpair' : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col' v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col' v = i} : Set V).ncard) *
          (H.induce ({v : V | col' v = i} ∪ {v : V | col' v = j})).edgeSet.ncard := by
    intro i j hij
    have hset : ∀ k : Fin 3, {v : V | col' v = k} = {v : V | col v = π.symm k} := fun k => by
      ext v; simp only [col', Function.comp_apply, Set.mem_ofPred_eq, ← Equiv.eq_symm_apply]
    rw [hset i, hset j]
    exact hpair (π.symm i) (π.symm j) (fun heq => hij (π.symm.injective heq))
  have hCaseB' : ∀ u w : V, col' u ≠ col' w → ¬ H.Adj u w →
      2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V :=
    fun u w hne hna => hCaseB u w (fun heq => hne (congrArg π heq)) hna
  have hb3_012' : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col' a = 0 → col' b = 1 → col' c = 2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V := by
    intro a b c hnab hnac hnbc ha hb hc
    have hcab : col a ≠ col b := fun h => by have : (0 : Fin 3) = 1 := ha.symm.trans (congrArg π h |>.trans hb); exact absurd this (by decide)
    have hcac : col a ≠ col c := fun h => by have : (0 : Fin 3) = 2 := ha.symm.trans (congrArg π h |>.trans hc); exact absurd this (by decide)
    have hcbc : col b ≠ col c := fun h => by have : (1 : Fin 3) = 2 := hb.symm.trans (congrArg π h |>.trans hc); exact absurd this (by decide)
    exact hnoRain a b c hcab hcac hcbc hnab hnac hnbc
  dsimp only [cert_k5]
  have h_r1 : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sos_r1_nn H col' (all_k_ws 47) k5_Qu_r1_0 k5_hQeq_r1_0 rfl
  have h_floor : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sum_t_floor_tree_nonneg H col' hcol' hpair' hα k5_c_floor hnn_k5_c_floor
  have h_de :=
    sum_add_nonneg
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sum_add_nonneg
                (sos_r3_nn H col' 0 0 0 false false false 17 idx_r3_000_000 idx_r3_000_000_lt (all_k_ws 48) k5_Qu_r3_000_000 k5_hQeq_r3_000_000 rfl)
                (sos_r3_nn H col' 0 0 1 false false false 14 idx_r3_001_000 idx_r3_001_000_lt (all_k_ws 49) k5_Qu_r3_001_000 k5_hQeq_r3_001_000 rfl))
              (sos_r3_nn H col' 0 0 1 false false true 12 idx_r3_001_001 idx_r3_001_001_lt (all_k_ws 50) k5_Qu_r3_001_001 k5_hQeq_r3_001_001 rfl))
            (sos_r3_nn H col' 0 0 1 false true true 11 idx_r3_001_011 idx_r3_001_011_lt (all_k_ws 51) k5_Qu_r3_001_011 k5_hQeq_r3_001_011 rfl))
          (sum_t_q3b_a_tree_nonneg H col' hdeg hQ3b 0 k5_c_q3ba_0 hnn_k5_c_q3ba_0))
        (sum_zero_nonneg (α := Fin 5 → V)))
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sum_add_nonneg
                (sum_add_nonneg
                  (sos_r3_nn H col' 0 1 2 false false false 12 idx_r3_012_000 idx_r3_012_000_lt (all_k_ws 52) k5_Qu_r3_012_000 k5_hQeq_r3_012_000 rfl)
                  (sos_r3_nn H col' 0 1 2 false false true 11 idx_r3_012_001 idx_r3_012_001_lt (all_k_ws 53) k5_Qu_r3_012_001 k5_hQeq_r3_012_001 rfl))
                (sos_r3_nn H col' 0 1 2 false true true 10 idx_r3_012_011 idx_r3_012_011_lt (all_k_ws 54) k5_Qu_r3_012_011 k5_hQeq_r3_012_011 rfl))
              (sum_t_q3a_a_tree_nonneg H col' hdeg hQ3a 1 k5_c_q3aa_1 hnn_k5_c_q3aa_1))
            (sum_t_q3b_a_tree_nonneg H col' hdeg hQ3b 1 k5_c_q3ba_1 hnn_k5_c_q3ba_1))
          (sum_const_mul_nonneg (c := (5247401 : ℤ)) (by norm_num) (sum_t_b3_q3a_nonneg H col' 0 1 2 hb3_012' hQ3a)))
        (sum_t_b3_ts_tree_nonneg H col' 1 2 hb3_012' k5_c_b3ts_12 hnn_k5_c_b3ts_12))
  have h_cd :=
    sum_add_nonneg
      (sum_add_nonneg
        (sum_zero_nonneg (α := Fin 5 → V))
        (sum_t_mindeg_tree_nonneg H col' 0 231 1000 hmd k5_c_md_0 hnn_k5_c_md_0))
      (sum_add_nonneg
        (sum_add_nonneg
          (sum_add_nonneg
            (sum_add_nonneg
              (sos_cb_nn H col' hCaseB' 0 1 (by decide) 8 idx_cb_r2_01 idx_cb_r2_01_lt (all_k_ws 45) k5_Qu_cb_r2_01 k5_hQeq_cb_r2_01 rfl)
              (sos_deg_nn H col' hdeg 0 1 true 7 idx_deg_r2_01_1 idx_deg_r2_01_1_lt (all_k_ws 46) k5_Qu_deg_r2_01_1 k5_hQeq_deg_r2_01_1 rfl))
            (sum_t_q0_ab_tree_nonneg H col' hCaseB' hQ0 1 (by decide) k5_c_q0ab01 hnn_k5_c_q0ab01))
          (sum_t_q3a_ab_tree_nonneg H col' hCaseB' hQ3a 1 (by decide) k5_c_q3aab01 hnn_k5_c_q3aab01))
        (sum_add_nonneg
          (sum_t_cb_tree_nonneg H col' hCaseB' 1 (by decide) k5_c_cb01 hnn_k5_c_cb01)
          (sum_t_mindeg_tree_nonneg H col' 1 231 1000 hmd k5_c_md_1 hnn_k5_c_md_1)))
  exact sum_add_nonneg (sum_add_nonneg (sum_add_nonneg h_r1 h_floor) h_de) h_cd
end Cert_k5
section Cert_k6
private def k6_c_md_0 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 0,false,false,false=>10| 1,false,false,false=>40| 1,false,false,true=>40| 1,false,true,false=>40| 1,false,true,true=>40| _,_,_,_=>0
private lemma hnn_k6_c_md_0 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k6_c_md_0 r2 rab rac rbc := by decide +kernel
private def k6_c_md_1 (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool) : ℤ :=
  match r2, rab, rac, rbc with | 1,false,false,false=>20| 1,false,true,false=>40| 1,true,true,false=>20| 2,false,false,false=>20| 2,false,false,true=>20| 2,false,true,false=>40| 2,false,true,true=>40| 2,true,true,false=>20| _,_,_,_=>0
private lemma hnn_k6_c_md_1 : ∀ (r2 : Fin 3) (rab : Bool) (rac : Bool) (rbc : Bool), 0 ≤ k6_c_md_1 r2 rab rac rbc := by decide +kernel
private def k6_de00s (_g : CG5) : ℤ := 0
private lemma k6_de00s_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k6_de00s x = 0 := rfl
private lemma k6_de00s_sym (x : CG5) : k6_de00s (swap34CG5 x) = k6_de00s x := rfl
private def k6_de00a (_g : CG5) : ℤ := 0
private lemma k6_de00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k6_de00a x = 0 := rfl
private def k6_de01s (_g : CG5) : ℤ := 0
private lemma k6_de01s_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k6_de01s x = 0 := rfl
private lemma k6_de01s_sym (x : CG5) : k6_de01s (swap34CG5 x) = k6_de01s x := rfl
private def k6_de01a (_g : CG5) : ℤ := 0
private lemma k6_de01a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k6_de01a x = 0 := rfl
private def k6_cd00s (_g : CG5) : ℤ := 0
private lemma k6_cd00s_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k6_cd00s x = 0 := rfl
private lemma k6_cd00s_sym (x : CG5) : k6_cd00s (swap23CG5 x) = k6_cd00s x := rfl
private def k6_cd00a (g : CG5) : ℤ := t_mindeg_tree 0 28 100 k6_c_md_0 g
private lemma k6_cd00a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : k6_cd00a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k6_cd00a, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [k6_cd00a, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def k6_cd01s (_g : CG5) : ℤ := 0
private lemma k6_cd01s_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k6_cd01s x = 0 := rfl
private lemma k6_cd01s_sym (x : CG5) : k6_cd01s (swap23CG5 x) = k6_cd01s x := rfl
private def k6_cd01a (g : CG5) : ℤ := t_mindeg_tree 1 28 100 k6_c_md_1 g
private lemma k6_cd01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : k6_cd01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [k6_cd01a, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [k6_cd01a, t_mindeg_tree, Fin.val_zero, Fin.val_one]; simp [hbn]
private def cert_k6 (g : CG5) : ℤ := (42 : ℤ) * t_e_le 1 8 g + ((k6_cd00s g + k6_cd00a g) + (k6_cd01s g + k6_cd01a g))
private def symFast_k6 (g : CG5) : ℤ := (42 : ℤ) * (1440 * 1 - 72 * eCount g * 8) + sum_cd_fast k6_cd00s k6_cd00a k6_cd01s k6_cd01a g
private lemma symEval720_cert_k6_eq (g : CG5) : symEval720 cert_k6 g = symFast_k6 g := by
  unfold cert_k6 symFast_k6
  rw [symEval720_add, symEval720_const_mul]
  rw [symEval720_t_e_le 1 8 g, symEval720_cd_fast k6_cd00s k6_cd00a k6_cd01s k6_cd01a k6_cd00s_zero k6_cd00a_zero k6_cd01s_zero k6_cd01a_zero k6_cd00s_sym k6_cd01s_sym g]
private lemma cert_k6_neg_0 : ∀ i : Fin 10, symFast_k6 (canon71 (i.val)) < 0 := by decide +kernel
private lemma cert_k6_neg_1 : ∀ i : Fin 10, symFast_k6 (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_k6_neg_2 : ∀ i : Fin 10, symFast_k6 (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_k6_neg_3 : ∀ i : Fin 10, symFast_k6 (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_k6_neg_4 : ∀ i : Fin 10, symFast_k6 (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_k6_neg_5 : ∀ i : Fin 10, symFast_k6 (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_k6_neg_6 : ∀ i : Fin 11, symFast_k6 (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_k6_neg : ∀ k : Fin 71, symEval720 cert_k6 (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_k6 (canon71 n) < 0) cert_k6_neg_0 cert_k6_neg_1 cert_k6_neg_2 cert_k6_neg_3 cert_k6_neg_4 cert_k6_neg_5 cert_k6_neg_6
  intro k; rw [symEval720_cert_k6_eq]; exact h k
private lemma bichrom_e8_mindeg_lt_28_100 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hCaseB : ∀ u w : V, col u ≠ col w → ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ))
    (h3e : 3 * Fintype.card V ^ 2 < 25 * H.edgeSet.ncard)
    (h8e : 8 * H.edgeSet.ncard ≤ Fintype.card V ^ 2) :
    ∃ v : V, 25 * (H.neighborSet v).ncard < 7 * Fintype.card V := by
  classical
  by_contra hmdN; push Not at hmdN
  have hmd : ∀ v : V, (28 : ℤ) * (Fintype.card V : ℤ) ≤ (100 : ℤ) * ((H.neighborSet v).ncard : ℤ) := fun v => by have := hmdN v; exact_mod_cast (by omega : 28 * Fintype.card V ≤ 100 * (H.neighborSet v).ncard)
  have he_ge : (3 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ (25 : ℤ) * (H.edgeSet.ncard : ℤ) := by exact_mod_cast le_of_lt h3e
  have he_le : (8 : ℤ) * (H.edgeSet.ncard : ℤ) ≤ (1 : ℤ) * (Fintype.card V : ℤ) ^ 2 := by exact_mod_cast (by omega : 8 * H.edgeSet.ncard ≤ 1 * Fintype.card V ^ 2)
  refine flag5_3col_refute H hTF hn col hcol cert_k6 cert_k6_neg (fun π => ?_)
  set col' : V → Fin 3 := π ∘ col
  have hcol' : ∀ u v : V, H.Adj u v → col' u ≠ col' v := fun u v h heq => hcol u v h (π.injective heq)
  dsimp only [cert_k6]
  have h_e_le : (0 : ℤ) ≤ ∑ v : Fin 5 → V, _ := sum_const_mul_nonneg (c := (42 : ℤ)) (by norm_num) (sum_t_e_le_nonneg H col' 1 8 he_le)
  have h_cd :=
    sum_add_nonneg
      (sum_add_nonneg
        (sum_zero_nonneg (α := Fin 5 → V))
        (sum_t_mindeg_tree_nonneg H col' 0 28 100 hmd k6_c_md_0 hnn_k6_c_md_0))
      (sum_add_nonneg
        (sum_zero_nonneg (α := Fin 5 → V))
        (sum_t_mindeg_tree_nonneg H col' 1 28 100 hmd k6_c_md_1 hnn_k6_c_md_1))
  exact sum_add_nonneg h_e_le h_cd
end Cert_k6

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1.H3 := by
  intro hH1 hH2 hH3 V _ H col n P hTF hcol hCov hn12 h3e _h5e hα hcol2 hp21 hp10 hp25 hv2 hpair hprod hcubic hC6 hCaseB hMonoCov hInter
  classical
  by_cases hConc : ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧ 50 * (H.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2
  · exact hConc
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'; push Not at hConc; exact hConc V' hV'
  have hn_pos : 0 < Fintype.card V := by omega
  have hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V := by
    intro v
    apply hα (H.neighborSet v)
    intro x hx y hy hxy hadj
    have hvx : v ≠ x := H.ne_of_adj hx
    have hvy : v ≠ y := H.ne_of_adj hy
    have hclique : H.IsNClique 3 ({v, x, y} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        all_goals first | exact absurd rfl hab | exact hx | exact hy | exact hx.symm | exact hadj | exact hy.symm | exact hadj.symm
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
        simp [hvx, hvy]
    exact hTF {v, x, y} hclique
  have hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ) :=
    fun W hW => (three_color_subset_floors H col hcol hn_pos hH hα W hW).1
  have hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ) :=
    fun W hW => (three_color_subset_floors H col hcol hn_pos hH hα W hW).2.1
  have hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ) :=
    fun W hW => (three_color_subset_floors H col hcol hn_pos hH hα W hW).2.2
  have hp0_indep : H.IsIndepSet (P 0) := by
    intro u hu v hv _ huv
    change col u = 0 at hu
    change col v = 0 at hv
    exact hcol u v huv (hu.trans hv.symm)
  have hp0_lt : 5 * (P 0).ncard < 2 * n := hα (P 0) hp0_indep
  have hsum : ({v : V | col v = 0} : Set V).ncard + ({v : V | col v = 1} : Set V).ncard +
      ({v : V | col v = 2} : Set V).ncard = Fintype.card V := by
    have hfin : ∀ i : Fin 3, ({v : V | col v = i} : Set V).ncard =
        (Finset.univ.filter (fun v : V => col v = i)).card := fun i => by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    rw [hfin 0, hfin 1, hfin 2]
    have h01 : Disjoint (Finset.univ.filter fun v : V => col v = 0) (Finset.univ.filter fun v : V => col v = 1) := by
      rw [Finset.disjoint_filter]; intro v _ h0 h1; exact absurd (h0.symm.trans h1) (by decide)
    have h02 : Disjoint (Finset.univ.filter fun v : V => col v = 0) (Finset.univ.filter fun v : V => col v = 2) := by
      rw [Finset.disjoint_filter]; intro v _ h0 h2; exact absurd (h0.symm.trans h2) (by decide)
    have h12 : Disjoint (Finset.univ.filter fun v : V => col v = 1) (Finset.univ.filter fun v : V => col v = 2) := by
      rw [Finset.disjoint_filter]; intro v _ h1 h2; exact absurd (h1.symm.trans h2) (by decide)
    have hunion : (Finset.univ.filter (fun v : V => col v = 0)) ∪
        ((Finset.univ.filter (fun v : V => col v = 1)) ∪ (Finset.univ.filter (fun v : V => col v = 2))) = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) (col v)
    rw [add_assoc, ← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨h01, h02⟩), hunion, Finset.card_univ]
  have hpBounds (he : 10000 * H.edgeSet.ncard < 1253 * n ^ 2) :
      200 * (P 0).ncard < 71 * n ∧ 29 * n < 100 * (P 2).ncard := by
    obtain ⟨hp0, hp2⟩ := p0_p2_of_pet_hyp (num := 1253) (den := 10000)
      (a := 71) (b := 200) hn_pos (by decide) (by decide) (by decide)
      hp21 hp10 hsum hp0_lt hcubic he (by decide) (by decide)
    change 58 * n < 200 * (P 2).ncard at hp2
    exact ⟨hp0, by omega⟩
  have h21 : ∃ a b c : V, a ≠ b ∧ col a = col b ∧ col c ≠ col a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧
      Fintype.card V ≤ 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard :=
    bichrom_exists_21_cov H hTF col hcol hn_pos hα hdeg hpair hCaseB hQ0 hQ3a hQ3b h3e
  by_cases hRain : ∃ a b c : V, col a ≠ col b ∧ col a ≠ col c ∧ col b ≠ col c ∧
      ¬ H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧
      Fintype.card V ≤ 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard
  · by_cases h8e : 8 * H.edgeSet.ncard ≤ Fintype.card V ^ 2
    · have he1253 : 10000 * H.edgeSet.ncard < 1253 * Fintype.card V ^ 2 := by
        have : 0 < Fintype.card V ^ 2 := sq_pos_of_pos hn_pos
        nlinarith
      obtain ⟨hp0_200, hp2_100⟩ := hpBounds he1253
      have hmd28 : ∃ v : V, 25 * (H.neighborSet v).ncard < 7 * Fintype.card V :=
        bichrom_e8_mindeg_lt_28_100 H hTF col hcol hn_pos hα hdeg hpair hCaseB hQ0 hQ3a hQ3b h3e h8e
      exact hH2 V H col hTF hcol hCov hn12 h3e h8e hα hcol2 hp21 hp10 hp0_200 hp2_100 hv2 hpair hprod hcubic hC6 hCaseB hMonoCov hInter h21 hmd28 hRain
    · push Not at h8e
      have he81 : 500 * H.edgeSet.ncard < 81 * Fintype.card V ^ 2 :=
        bichrom_e_lt_81_500 H hTF col hcol hn_pos hα hdeg hpair hCaseB hQ0 hQ3a hQ3b
      have hmd61 : ∃ v : V, 200 * (H.neighborSet v).ncard < 61 * Fintype.card V :=
        bichrom_mindeg_lt_61_200 H hTF col hcol hn_pos hα hdeg hpair hCaseB hQ0 hQ3a hQ3b h3e
      exact hH3 V H col hTF hcol hCov hn12 h8e he81 hα hcol2 hp21 hp10 hp25 hv2 hpair hprod hcubic hC6 hCaseB hMonoCov hInter h21 hmd61 hRain
  · push Not at hRain
    have he1253 : 10000 * H.edgeSet.ncard < 1253 * Fintype.card V ^ 2 :=
      bichrom_noRain_e_lt_1253_10000 H hTF col hcol hn_pos hα hdeg hpair hCaseB hQ0 hQ3a hQ3b hRain
    obtain ⟨hp0_200, hp2_100⟩ := hpBounds he1253
    have hmd231 : ∃ v : V, 1000 * (H.neighborSet v).ncard < 231 * Fintype.card V :=
      bichrom_noRain_mindeg_lt_231_1000 H hTF col hcol hn_pos hα hdeg hpair hCaseB hQ0 hQ3a hQ3b h3e hRain
    exact hH1 V H col hTF hcol hCov hn12 h3e he1253 hα hcol2 hp21 hp10 hp0_200 hp2_100 hv2 hpair hprod hcubic hC6 hCaseB hMonoCov hInter h21 hmd231 hRain

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1
