import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H1

/-!
# Erdős 128, Case B Maximal 3-Partite Core (`H3.R1.H2.R1.H1`):
# Subset Floors, Girth-4, `e < 4/25 n^2`, `δ < 301/1000 n`, and `2+1` Triple Split
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v | col v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    let N := H.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := H.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (H.induce W).edgeSet.ncard
    H.CliqueFree 3 → (∀ u v, H.Adj u v → col u ≠ col v) →
    (∀ u v, col u ≠ col v → ¬ H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n → 3 * n ^ 2 < 25 * e → 25 * e < 4 * n ^ 2 →
    (∀ I, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5 * p 2 →
    (∀ v, col v = 2 → (∃ u, col u = 0 ∧ H.Adj u v) ∧ (∃ u, col u = 1 ∧ H.Adj u v)) →
    (∀ i j, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * eW (P i ∪ P j)) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) →
    n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * e →
    (∃ w : Fin 6 → V, (∀ i, (col (w i)).val = i.val % 3) ∧ (∀ i, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧
      (∀ u, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧ (∑ i : Fin 6, d (w i) ≤ 2 * n)) →
    (∀ u w, ¬ H.Adj u w → 2 * (N u ∪ N w).ncard < n) →
    (∃ v, 1000 * d v < 301 * n) →
    (∃ u w, H.Adj u w ∧ n ≤ 2 * (d u + d w)) →
    (∀ W : Set V, n ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (n : ℤ) + (n : ℤ) ^ 2 < 50 * (eW W : ℤ) ∧
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (n : ℤ) + 9 * (n : ℤ) ^ 2 < 200 * (eW W : ℤ) ∧
      22 * (W.ncard : ℤ) * (n : ℤ) - 11 * (n : ℤ) ^ 2 < 100 * (eW W : ℤ)) →
    (15 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a) →
    (∀ a b c, a ≠ b → col a = col b → col c ≠ col a → ¬ H.Adj a c → ¬ H.Adj b c → 2 * (N a ∪ N b ∪ N c).ncard < n) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v | col v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    let N := H.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := H.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (H.induce W).edgeSet.ncard
    H.CliqueFree 3 → (∀ u v, H.Adj u v → col u ≠ col v) →
    (∀ u v, col u ≠ col v → ¬ H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n → 3 * n ^ 2 < 25 * e → 25 * e < 4 * n ^ 2 →
    (∀ I, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5 * p 2 →
    (∀ v, col v = 2 → (∃ u, col u = 0 ∧ H.Adj u v) ∧ (∃ u, col u = 1 ∧ H.Adj u v)) →
    (∀ i j, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * eW (P i ∪ P j)) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) →
    n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * e →
    (∃ w : Fin 6 → V, (∀ i, (col (w i)).val = i.val % 3) ∧ (∀ i, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧
      (∀ u, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧ (∑ i : Fin 6, d (w i) ≤ 2 * n)) →
    (∀ u w, ¬ H.Adj u w → 2 * (N u ∪ N w).ncard < n) →
    (∃ v, 1000 * d v < 301 * n) →
    (∃ u w, H.Adj u w ∧ n ≤ 2 * (d u + d w)) →
    (∀ W : Set V, n ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (n : ℤ) + (n : ℤ) ^ 2 < 50 * (eW W : ℤ) ∧
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (n : ℤ) + 9 * (n : ℤ) ^ 2 < 200 * (eW W : ℤ) ∧
      22 * (W.ncard : ℤ) * (n : ℤ) - 11 * (n : ℤ) ^ 2 < 100 * (eW W : ℤ)) →
    (15 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a) →
    (∃ a b c, a ≠ b ∧ col a = col b ∧ col c ≠ col a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

namespace FlagEngine

/- ## Section 2: Exact 3-colorable half-plus subset floors (`Q0`, `Q3a`, `Q3b`) and girth-4 (`∃ C_4`) -/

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

/-- Fractional cut for independent `I` and disjoint `S` with `2*|S| < n ≤ 2*(|I| + |S|)`. -/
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
/-- Core normalized algebraic engine for all three 3-colorable half-plus subset floors (`Q0`, `Q3a`, `Q3b`). -/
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

/-- Every triangle-free graph on `n ≥ 15` vertices with `3 * n^2 < 25 * e` contains a 4-cycle `C_4`. -/
lemma exists_C4_of_ge_15 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (hn15 : 15 ≤ Fintype.card V)
    (h3e : 3 * Fintype.card V ^ 2 < 25 * H.edgeSet.ncard) :
    ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a := by
  classical
  by_contra hno
  push Not at hno
  set n := Fintype.card V
  let deg : V → ℕ := fun v => #(Finset.univ.filter (fun u => H.Adj v u))
  have hdeg_sum : ∑ v : V, deg v = 2 * H.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard H]
    exact Finset.sum_congr rfl (fun v _ => (ncard_neighborSet_eq_card_filter H v).symm)
  have hcn_le : ∀ u v : V,
      #(Finset.univ.filter (fun w : V => u ≠ v ∧ H.Adj w u ∧ H.Adj w v)) ≤
        if u ≠ v ∧ ¬ H.Adj u v then 1 else 0 := by
    intro u v
    by_cases h1 : u ≠ v ∧ ¬ H.Adj u v
    · rw [if_pos h1]
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      by_contra hxy
      exact hno u x v y h1.1 hxy hx'.2.1.symm hx'.2.2 hy'.2.2.symm hy'.2.1
    · rw [if_neg h1, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hw
      apply h1
      refine ⟨hw.1, fun huv => ?_⟩
      exact not_adj_of_cliqueFree_three hTF huv hw.2.2.symm hw.2.1.symm
  have hcherries_lhs :
      ∑ w : V, deg w * (deg w - 1) =
        ∑ p : V × V, #(Finset.univ.filter (fun w : V => p.1 ≠ p.2 ∧ H.Adj w p.1 ∧ H.Adj w p.2)) := by
    have hrow : ∀ w : V, deg w * (deg w - 1) =
        #(Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ H.Adj w p.1 ∧ H.Adj w p.2)) := by
      intro w
      let Nw := Finset.univ.filter (fun u : V => H.Adj w u)
      have hsub : Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ H.Adj w p.1 ∧ H.Adj w p.2) =
          Nw.offDiag := by
        ext ⟨u, v⟩
        simp only [Nw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
        tauto
      rw [hsub, Finset.offDiag_card]
      have hd : deg w = #Nw := rfl
      rw [hd, Nat.mul_sub_left_distrib, mul_one]
    simp_rw [hrow, Finset.card_filter]
    rw [Finset.sum_comm]
  have hcherries_rhs :
      ∑ p : V × V, (if p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2 then 1 else 0) + 2 * H.edgeSet.ncard =
        n * (n - 1) := by
    have h_ne : #(Finset.univ.filter (fun p : V × V => p.1 ≠ p.2)) = n * (n - 1) := by
      have h1 : Finset.univ.filter (fun p : V × V => p.1 ≠ p.2) = (Finset.univ : Finset V).offDiag := by
        ext ⟨u, v⟩; simp [Finset.mem_offDiag]
      rw [h1, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one]
    have h2e_prod : (∑ p : V × V, if H.Adj p.1 p.2 then (1 : ℕ) else 0) = 2 * H.edgeSet.ncard := by
      rw [Fintype.sum_prod_type, ← hdeg_sum]
      refine Finset.sum_congr rfl (fun v _ => (Finset.card_filter _ _).symm)
    have h_adj_ne : ∀ p : V × V, H.Adj p.1 p.2 → p.1 ≠ p.2 := fun p hp heq =>
      H.loopless.irrefl p.1 (heq ▸ hp)
    rw [← h2e_prod, ← h_ne]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h1 : p.1 ≠ p.2 <;> by_cases h2 : H.Adj p.1 p.2
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (h_adj_ne p h2) h1
    · simp [h1, h2]
  have hsum_sq_le : ∑ w : V, deg w ^ 2 ≤ n * (n - 1) := by
    have h1 : ∑ w : V, deg w * (deg w - 1) ≤
        ∑ p : V × V, (if p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2 then 1 else 0) := by
      rw [hcherries_lhs]
      exact Finset.sum_le_sum (fun p _ => hcn_le p.1 p.2)
    have h2 : ∑ w : V, deg w ^ 2 = (∑ w : V, deg w * (deg w - 1)) + ∑ w : V, deg w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      cases deg w with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega
  by_cases hn15_eq : n = 15
  · have hconv : ∀ w : V, 7 * deg w ≤ deg w ^ 2 + 12 := by
      intro w
      rcases le_or_gt (deg w) 3 with hle | hgt
      · interval_cases deg w <;> omega
      · nlinarith
    have hsum_conv : 7 * (∑ w : V, deg w) ≤ (∑ w : V, deg w ^ 2) + 12 * n := by
      rw [Finset.mul_sum]
      calc ∑ w : V, 7 * deg w ≤ ∑ w : V, (deg w ^ 2 + 12) := Finset.sum_le_sum (fun w _ => hconv w)
        _ = (∑ w : V, deg w ^ 2) + 12 * n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
    rw [hn15_eq] at h3e hsum_sq_le hsum_conv
    norm_num at h3e hsum_sq_le hsum_conv
    omega
  · have hcs : (∑ w : V, deg w) ^ 2 ≤ n * ∑ w : V, deg w ^ 2 := by
      have hnn : (0 : ℤ) ≤ ∑ u : V, ∑ v : V, ((deg u : ℤ) - (deg v : ℤ)) ^ 2 :=
        Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => sq_nonneg _))
      have hexp : (∑ u : V, ∑ v : V, ((deg u : ℤ) - (deg v : ℤ)) ^ 2) =
          2 * ((n : ℤ) * (∑ u : V, (deg u : ℤ) ^ 2) - (∑ u : V, (deg u : ℤ)) ^ 2) := by
        have h1 : ∀ u v : V, ((deg u : ℤ) - (deg v : ℤ)) ^ 2 =
            (deg u : ℤ) ^ 2 + (deg v : ℤ) ^ 2 - 2 * ((deg u : ℤ) * (deg v : ℤ)) := fun u v => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, sq]
        have hcard : (Fintype.card V : ℤ) = (n : ℤ) := rfl
        simp_rw [hcard, ← Finset.mul_sum]
        ring
      have hZ : (∑ w : V, (deg w : ℤ)) ^ 2 ≤ (n : ℤ) * ∑ w : V, (deg w : ℤ) ^ 2 := by linarith
      exact_mod_cast hZ
    have hsq : (2 * H.edgeSet.ncard) ^ 2 ≤ n ^ 2 * (n - 1) := by
      calc (2 * H.edgeSet.ncard) ^ 2 = (∑ w : V, deg w) ^ 2 := by rw [hdeg_sum]
        _ ≤ n * ∑ w : V, deg w ^ 2 := hcs
        _ ≤ n * (n * (n - 1)) := Nat.mul_le_mul_left n hsum_sq_le
        _ = n ^ 2 * (n - 1) := by ring
    by_cases hn16_eq : n = 16
    · rw [hn16_eq] at h3e hsq
      have he31 : 31 ≤ H.edgeSet.ncard := by omega
      nlinarith
    · have hn17 : 17 ≤ n := by omega
      have hmul : 36 * n ^ 4 < 625 * (2 * H.edgeSet.ncard) ^ 2 := by nlinarith
      have hmul2 : 625 * (2 * H.edgeSet.ncard) ^ 2 ≤ 625 * n ^ 2 * (n - 1) := by nlinarith
      have hlt : 36 * n ^ 4 < 625 * n ^ 2 * (n - 1) := lt_of_lt_of_le hmul hmul2
      have hlt2 : 36 * n ^ 2 < 625 * (n - 1) := by
        have hpos : 0 < n ^ 2 := by positivity
        have h1 : (36 * n ^ 2) * n ^ 2 < (625 * (n - 1)) * n ^ 2 := by linarith
        exact Nat.lt_of_mul_lt_mul_right h1
      have hltZ : (36 : ℤ) * (n : ℤ) ^ 2 < 625 * ((n : ℤ) - 1) := by
        have h1n : 1 ≤ n := by omega
        zify [h1n] at hlt2; linarith
      have hn17Z : (17 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn17
      nlinarith

/-- Petersen-hyperbola color-class tightening: from `n^3 (n - p0) < 50 p0 (n - 2 p0) e`
    and `den * e < num * n^2`, if `50 * num * a * (b - 2a) ≤ den * b * (b - a)` with `2a ≤ b`,
    then `b * p0 < a * n` and `(b - 2a) * n < b * p2`. -/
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



/- ## Section 3: 71-Orbit `S_3`-Symmetric 3-Colored 5-Vertex Flag Algebra Engine -/

/-- A map `Fin 3 → Fin 3` packed as 3 fields for fast kernel reduction. -/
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

/-- A map `Fin 5 → Fin 5` packed as 5 fields for fast kernel reduction. -/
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

/-- A 3-colored 5-vertex labeled graph packed as 5 colors and 10 edge bits. -/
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
  -- Helper: if col1 (v1 i) = col1 (v1 j), then decide (H.Adj (v1 i) (v1 j)) = false
  have hno_edge : ∀ i j : Fin 5, col1 (v1 i) = col1 (v1 j) →
      decide (H.Adj (v1 i) (v1 j)) = false := by
    intro i j hc
    exact decide_eq_false (fun hadj => hcol1 _ _ hadj hc)
  -- Dispatch on pid = r1.2.2 : Fin 5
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

/-- Master 71-orbit `S_3`-symmetric 5-vertex flag algebra refutation lemma. -/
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


/- ### Linear and PSD term definitions and finite-`n` nonnegativity lemmas -/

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

-- The 11 linear term functions:
private def t_e_ge (num den : ℤ) (g : CG5) : ℤ :=
  if g.ab then den - 2 * num else -2 * num

private def t_cb (r0 r1 r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool) (g : CG5) : ℤ :=
  if !g.ab && g.c0 == r0 && g.c1 == r1 && g.c2 == r2 && g.c3 == r3 &&
     g.ac == rac && g.ad == rad && g.bc == rbc && g.bd == rbd && g.cd == rcd then
    1 - 2 * (if g.ae || g.be then 1 else 0)
  else 0

private def t_mindeg (r1 r2 : Fin 3) (rab rac rbc : Bool) (num den : ℤ) (g : CG5) : ℤ :=
  if g.c0 == 0 && g.c1 == r1 && g.c2 == r2 && g.ab == rab && g.ac == rac && g.bc == rbc then
    if g.ae then den - num else -num
  else 0

private def t_floor (r3 r4 : Fin 3) (rde : Bool) (g : CG5) : ℤ :=
  if g.c3 == r3 && g.c4 == r4 && g.de == rde then
    25 * (if g.c0 == 0 then -1 else 1) * (if g.c1 == 0 && g.c2 == 1 && g.bc then 1 else 0) -
    (if g.c0 == 1 then 1 else 0)
  else 0

private def t_q0_ab (r0 r1 re : Fin 3) (rae rbe : Bool) (g : CG5) : ℤ :=
  if !g.ab && g.c0 == r0 && g.c1 == r1 && g.c4 == re && g.ae == rae && g.be == rbe then
    q0_kern (!g.ac && !g.bc) (!g.ad && !g.bd) g.cd
  else 0

private def t_q3a_ab (r0 r1 re : Fin 3) (rae rbe : Bool) (g : CG5) : ℤ :=
  if !g.ab && g.c0 == r0 && g.c1 == r1 && g.c4 == re && g.ae == rae && g.be == rbe then
    q3a_kern (!g.ac && !g.bc) (!g.ad && !g.bd) g.cd
  else 0

private def t_q3a_a (r1 r2 : Fin 3) (rab rac rbc : Bool) (g : CG5) : ℤ :=
  if g.c0 == 0 && g.c1 == r1 && g.c2 == r2 && g.ab == rab && g.ac == rac && g.bc == rbc then
    q3a_kern (!g.ad) (!g.ae) g.de
  else 0

private def t_q3b_a (r1 r2 : Fin 3) (rab rac rbc : Bool) (g : CG5) : ℤ :=
  if g.c0 == 0 && g.c1 == r1 && g.c2 == r2 && g.ab == rab && g.ac == rac && g.bc == rbc then
    q3b_kern (!g.ad) (!g.ae) g.de
  else 0

private def t_b3_q0 (r0 r1 r2 : Fin 3) (g : CG5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && g.c0 == r0 && g.c1 == r1 && g.c2 == r2 then
    q0_kern (!g.ad && !g.bd && !g.cd) (!g.ae && !g.be && !g.ce) g.de
  else 0

private def t_b3_q3a (r0 r1 r2 : Fin 3) (g : CG5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && g.c0 == r0 && g.c1 == r1 && g.c2 == r2 then
    q3a_kern (!g.ad && !g.bd && !g.cd) (!g.ae && !g.be && !g.ce) g.de
  else 0

private def t_b3_ts (r0 r1 r2 re : Fin 3) (rae rbe rce : Bool) (g : CG5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && g.c0 == r0 && g.c1 == r1 && g.c2 == r2 &&
     g.c4 == re && g.ae == rae && g.be == rbe && g.ce == rce then
    1 - 2 * (if g.ad || g.bd || g.cd then 1 else 0)
  else 0

-- Nonnegativity lemmas for all 11 linear term kinds (valid for ANY proper 3-coloring `col`):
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

lemma sum_t_cb_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (r0 r1 r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_cb r0 r1 r2 r3 rac rad rbc rbd rcd (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
    Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun d _ => ?_))))
  simp only [t_cb]
  by_cases hcond : (!decide (H.Adj a b) && (col a == r0) && (col b == r1) && (col c == r2) &&
      (col d == r3) && (decide (H.Adj a c) == rac) && (decide (H.Adj a d) == rad) &&
      (decide (H.Adj b c) == rbc) && (decide (H.Adj b d) == rbd) && (decide (H.Adj c d) == rcd)) = true
  · simp only [hcond, ↓reduceIte]
    rw [sum_sub_union2 H a b]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1.1.1.1.1.1.1.1
    have := hCaseB a b hna; omega
  · simp [hcond]

lemma sum_t_mindeg_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (num den : ℤ)
    (hmd : ∀ a : V, num * (Fintype.card V : ℤ) ≤ den * ((H.neighborSet a).ncard : ℤ))
    (r1 r2 : Fin 3) (rab rac rbc : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_mindeg r1 r2 rab rac rbc num den (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
    Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun _d _ => ?_))))
  simp only [t_mindeg]
  by_cases hcond : ((col a == 0) && (col b == r1) && (col c == r2) &&
      (decide (H.Adj a b) == rab) && (decide (H.Adj a c) == rac) && (decide (H.Adj b c) == rbc)) = true
  · simp only [hcond, ↓reduceIte]
    rw [sum_deg_lin H a num den]
    linarith [hmd a]
  · simp [hcond]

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

lemma sum_t_q0_ab_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (r0 r1 re : Fin 3) (rae rbe : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_q0_ab r0 r1 re rae rbe (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
  have hswap : (∑ c : V, ∑ d : V, ∑ e : V,
      t_q0_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
        decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
        decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
        decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩) =
      ∑ e : V, ∑ c : V, ∑ d : V,
        t_q0_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := by
    calc (∑ c : V, ∑ d : V, ∑ e : V,
        t_q0_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩)
        = ∑ c : V, ∑ e : V, ∑ d : V,
          t_q0_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
            decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
            decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
            decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ e : V, ∑ c : V, ∑ d : V,
          t_q0_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
            decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
            decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
            decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg (fun e _ => ?_)
  simp only [t_q0_ab]
  by_cases hcond : (!decide (H.Adj a b) && (col a == r0) && (col b == r1) && (col e == re) &&
      (decide (H.Adj a e) == rae) && (decide (H.Adj b e) == rbe)) = true
  · simp only [hcond, ↓reduceIte]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1.1.1.1
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hCaseB a b hna; omega
    have hker := (sum_pair_q_kernels H P).1
    have hmatch : (∑ c : V, ∑ d : V, q0_kern (!decide (H.Adj a c) && !decide (H.Adj b c))
        (!decide (H.Adj a d) && !decide (H.Adj b d)) (decide (H.Adj c d))) =
        ∑ c : V, ∑ d : V, q0_kern (decide (P c)) (decide (P d)) (decide (H.Adj c d)) := by
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
      have hc : (!decide (H.Adj a c) && !decide (H.Adj b c)) = decide (P c) := by
        by_cases h1 : H.Adj a c <;> by_cases h2 : H.Adj b c <;> simp [P, h1, h2]
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> simp [P, h1, h2]
      rw [hc, hd]
    rw [hmatch, hker]
    linarith [hQ0 {x : V | P x} hW_ge]
  · simp [hcond]

lemma sum_t_q3a_ab_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (r0 r1 re : Fin 3) (rae rbe : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_q3a_ab r0 r1 re rae rbe (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
  have hswap : (∑ c : V, ∑ d : V, ∑ e : V,
      t_q3a_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
        decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
        decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
        decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩) =
      ∑ e : V, ∑ c : V, ∑ d : V,
        t_q3a_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := by
    calc (∑ c : V, ∑ d : V, ∑ e : V,
        t_q3a_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩)
        = ∑ c : V, ∑ e : V, ∑ d : V,
          t_q3a_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
            decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
            decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
            decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ e : V, ∑ c : V, ∑ d : V,
          t_q3a_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
            decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
            decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
            decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg (fun e _ => ?_)
  simp only [t_q3a_ab]
  by_cases hcond : (!decide (H.Adj a b) && (col a == r0) && (col b == r1) && (col e == re) &&
      (decide (H.Adj a e) == rae) && (decide (H.Adj b e) == rbe)) = true
  · simp only [hcond, ↓reduceIte]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1.1.1.1
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hCaseB a b hna; omega
    have hker := (sum_pair_q_kernels H P).2.1
    have hmatch : (∑ c : V, ∑ d : V, q3a_kern (!decide (H.Adj a c) && !decide (H.Adj b c))
        (!decide (H.Adj a d) && !decide (H.Adj b d)) (decide (H.Adj c d))) =
        ∑ c : V, ∑ d : V, q3a_kern (decide (P c)) (decide (P d)) (decide (H.Adj c d)) := by
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
      have hc : (!decide (H.Adj a c) && !decide (H.Adj b c)) = decide (P c) := by
        by_cases h1 : H.Adj a c <;> by_cases h2 : H.Adj b c <;> simp [P, h1, h2]
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> simp [P, h1, h2]
      rw [hc, hd]
    rw [hmatch, hker]
    linarith [hQ3a {x : V | P x} hW_ge]
  · simp [hcond]

lemma sum_t_q3a_a_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 r2 : Fin 3) (rab rac rbc : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_q3a_a r1 r2 rab rac rbc (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  simp only [t_q3a_a]
  by_cases hcond : ((col a == 0) && (col b == r1) && (col c == r2) &&
      (decide (H.Adj a b) == rab) && (decide (H.Adj a c) == rac) && (decide (H.Adj b c) == rbc)) = true
  · simp only [hcond, ↓reduceIte]
    let P : V → Prop := fun x => ¬ H.Adj a x
    have hW_eq : {x : V | P x} = Set.univ \ H.neighborSet a := by
      ext x; simp [P, SimpleGraph.mem_neighborSet]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hdeg a; omega
    have hker := (sum_pair_q_kernels H P).2.1
    have hmatch : (∑ d : V, ∑ e : V, q3a_kern (!decide (H.Adj a d)) (!decide (H.Adj a e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q3a_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      have hd : (!decide (H.Adj a d)) = decide (P d) := by by_cases h1 : H.Adj a d <;> simp [P, h1]
      have he : (!decide (H.Adj a e)) = decide (P e) := by by_cases h1 : H.Adj a e <;> simp [P, h1]
      rw [hd, he]
    rw [hmatch, hker]
    linarith [hQ3a {x : V | P x} hW_ge]
  · simp [hcond]

lemma sum_t_q3b_a_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 r2 : Fin 3) (rab rac rbc : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_q3b_a r1 r2 rab rac rbc (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  simp only [t_q3b_a]
  by_cases hcond : ((col a == 0) && (col b == r1) && (col c == r2) &&
      (decide (H.Adj a b) == rab) && (decide (H.Adj a c) == rac) && (decide (H.Adj b c) == rbc)) = true
  · simp only [hcond, ↓reduceIte]
    let P : V → Prop := fun x => ¬ H.Adj a x
    have hW_eq : {x : V | P x} = Set.univ \ H.neighborSet a := by
      ext x; simp [P, SimpleGraph.mem_neighborSet]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hdeg a; omega
    have hker := (sum_pair_q_kernels H P).2.2
    have hmatch : (∑ d : V, ∑ e : V, q3b_kern (!decide (H.Adj a d)) (!decide (H.Adj a e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q3b_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      have hd : (!decide (H.Adj a d)) = decide (P d) := by by_cases h1 : H.Adj a d <;> simp [P, h1]
      have he : (!decide (H.Adj a e)) = decide (P e) := by by_cases h1 : H.Adj a e <;> simp [P, h1]
      rw [hd, he]
    rw [hmatch, hker]
    linarith [hQ3b {x : V | P x} hW_ge]
  · simp [hcond]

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

lemma sum_t_b3_ts_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r0 r1 r2 re : Fin 3) (rae rbe rce : Bool)
    (hb3 : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col a = r0 → col b = r1 → col c = r2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V) :
    0 ≤ ∑ v : Fin 5 → V, t_b3_ts r0 r1 r2 re rae rbe rce (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg (fun e _ => ?_)
  simp only [t_b3_ts]
  by_cases hcond : (!decide (H.Adj a b) && !decide (H.Adj a c) && !decide (H.Adj b c) &&
      (col a == r0) && (col b == r1) && (col c == r2) && (col e == re) &&
      (decide (H.Adj a e) == rae) && (decide (H.Adj b e) == rbe) && (decide (H.Adj c e) == rce)) = true
  · simp only [hcond, ↓reduceIte]
    rw [sum_sub_union3 H a b c]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, ha⟩, hb⟩, hc⟩, _⟩, _⟩, _⟩, _⟩
    have := hb3 a b c hab hac hbc ha hb hc; omega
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



-- The 5 grouped PSD block families (each computes flag indices ONCE per block for fast kernel evaluation):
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
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (r0 r1 : Fin 3) (idx : Fin 3 → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (hws : ∀ p ∈ ws, 0 ≤ p.1) :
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
    have hg : 0 ≤ ∑ e : V, g e := by
      dsimp only [g]; rw [sum_sub_union2 H a b]; have := hCaseB a b hna; omega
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


/- ## Section 4: Six Exact 71-Orbit 3-Colored Flag Algebra Certificates -/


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


/- ### Universal Coset-Reduced & Matrix-Evaluated `symEval720` Engine -/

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

-- 1. Closed form for `t_e_ge`:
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

-- 2. Strict forcing & analytic color-perm collapse:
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

-- 3. Precomputed matrix SOS wrappers (direct match tables, 1 step per lookup!):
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

-- 4. Fast coset evaluators for u2_one (15 reps), r1_0 (15 reps), de (60 reps), cd (60 reps):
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

-- 5. Tree-packed linear term wrappers (replace 26 separate linear terms by 1 O(1) lookup!):
private def t_cb_tree (r1 : Fin 3) (coeff : Fin 3 → Fin 3 → Bool → Bool → Bool → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if !g.ab && Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    (if g.ae || g.be then -1 else 1) * coeff g.c2 g.c3 g.ac g.ad g.bc g.bd g.cd
  else 0

lemma sum_t_cb_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (r1 : Fin 3) (coeff : Fin 3 → Fin 3 → Bool → Bool → Bool → Bool → Bool → ℤ)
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
    have := hCaseB a b hna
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
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → ℤ) (hnn : ∀ re rae rbe, 0 ≤ coeff re rae rbe) :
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
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hCaseB a b hna; omega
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
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → ℤ) (hnn : ∀ re rae rbe, 0 ≤ coeff re rae rbe) :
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
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hCaseB a b hna; omega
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

-- Kernel symmetry helpers for q0_kern, q3a_kern, q3b_kern, and Fin 71 chunk combiner:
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



end FlagEngine

section CertsStage1
open FlagEngine

/- ### Certificate `max_e` (71 terms, max_val = -8045868 < 0) -/
private def w_max_e_54 (i : Nat) : ℤ :=
  match i with
  | 1 => 80
  | 2 => 5
  | 3 => 5
  | 4 => 39
  | 5 => -80
  | 6 => -5
  | 7 => -5
  | 8 => -39
  | _ => 0
private def w_max_e_55 (i : Nat) : ℤ :=
  match i with
  | 1 => 6
  | 2 => -40
  | 3 => -40
  | 4 => -1
  | 5 => -6
  | 6 => 40
  | 7 => 40
  | 8 => 1
  | _ => 0
private def w_max_e_56 (i : Nat) : ℤ :=
  match i with
  | 2 => 1
  | 3 => -1
  | 6 => 1
  | 7 => -1
  | _ => 0
private def Q_max_e_cb_r2_00 (i j : Nat) : ℤ :=
  match i with
  | 0 => 0
  | 1 => match j with | 1 => 3975800 | 2 => -1096000 | 3 => -1096000 | 4 => 1807500 | 5 => -3975800 | 6 => 1096000 | 7 => 1096000 | 8 => -1807500 | _ => 0
  | 2 => match j with | 1 => -1096000 | 2 => 768785307 | 3 => -750995807 | 4 => 337050 | 5 => 1096000 | 6 => 750995807 | 7 => -768785307 | 8 => -337050 | _ => 0
  | 3 => match j with | 1 => -1096000 | 2 => -750995807 | 3 => 768785307 | 4 => 337050 | 5 => 1096000 | 6 => -768785307 | 7 => 750995807 | 8 => -337050 | _ => 0
  | 4 => match j with | 1 => 1807500 | 2 => 337050 | 3 => 337050 | 4 => 902940 | 5 => -1807500 | 6 => -337050 | 7 => -337050 | 8 => -902940 | _ => 0
  | 5 => match j with | 1 => -3975800 | 2 => 1096000 | 3 => 1096000 | 4 => -1807500 | 5 => 3975800 | 6 => -1096000 | 7 => -1096000 | 8 => 1807500 | _ => 0
  | 6 => match j with | 1 => 1096000 | 2 => 750995807 | 3 => -768785307 | 4 => -337050 | 5 => -1096000 | 6 => 768785307 | 7 => -750995807 | 8 => 337050 | _ => 0
  | 7 => match j with | 1 => 1096000 | 2 => -768785307 | 3 => 750995807 | 4 => -337050 | 5 => -1096000 | 6 => -750995807 | 7 => 768785307 | 8 => 337050 | _ => 0
  | 8 => match j with | 1 => -1807500 | 2 => -337050 | 3 => -337050 | 4 => -902940 | 5 => 1807500 | 6 => 337050 | 7 => 337050 | 8 => 902940 | _ => 0
  | _ => 0
private lemma hQeq_max_e_cb_r2_00 : ∀ i j : Fin 9, evalPairs [(590, w_max_e_54), (5550, w_max_e_55), (759890557, w_max_e_56)] i.val j.val = Q_max_e_cb_r2_00 i.val j.val := by decide +kernel
private lemma hQsym_max_e_cb_r2_00 : ∀ i j : Fin 9, Q_max_e_cb_r2_00 i.val j.val = Q_max_e_cb_r2_00 j.val i.val := by decide +kernel
private def w_max_e_57 (i : Nat) : ℤ :=
  match i with
  | 0 => 10
  | 1 => 1
  | 2 => 10
  | 3 => 1
  | 4 => -80
  | 5 => 6
  | 6 => 6
  | 7 => 45
  | _ => 0
private def w_max_e_58 (i : Nat) : ℤ :=
  match i with
  | 0 => 2
  | 1 => 80
  | 2 => 2
  | 3 => 80
  | 4 => -3
  | 5 => -47
  | 6 => -47
  | 7 => 4
  | _ => 0
private def w_max_e_59 (i : Nat) : ℤ :=
  match i with
  | 0 => 3
  | 1 => -80
  | 2 => -3
  | 3 => 80
  | 5 => 33
  | 6 => -33
  | _ => 0
private def w_max_e_60 (i : Nat) : ℤ :=
  match i with
  | 0 => 2
  | 1 => 33
  | 2 => -2
  | 3 => -33
  | 5 => 80
  | 6 => -80
  | _ => 0
private def Q_max_e_cb_r2_01 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 2737252 | 1 => 24660482 | 2 => -2235828 | 3 => -9774562 | 4 => -797268 | 5 => 79135380 | 6 => -87795484 | 7 => 663424 | _ => 0
  | 1 => match j with | 0 => 24660482 | 1 => 1216492641 | 2 => -9774562 | 3 => -621572945 | 4 => -11206560 | 5 => 940511968 | 6 => -1290018752 | 7 => 14902120 | _ => 0
  | 2 => match j with | 0 => -2235828 | 1 => -9774562 | 2 => 2737252 | 3 => 24660482 | 4 => -797268 | 5 => -87795484 | 6 => 79135380 | 7 => 663424 | _ => 0
  | 3 => match j with | 0 => -9774562 | 1 => -621572945 | 2 => 24660482 | 3 => 1216492641 | 4 => -11206560 | 5 => -1290018752 | 6 => 940511968 | 7 => 14902120 | _ => 0
  | 4 => match j with | 0 => -797268 | 1 => -11206560 | 2 => -797268 | 3 => -11206560 | 4 => 4565502 | 5 => 6242358 | 6 => 6242358 | 7 => -2890536 | _ => 0
  | 5 => match j with | 0 => 79135380 | 1 => 940511968 | 2 => -87795484 | 3 => -1290018752 | 4 => 6242358 | 5 => 3265352662 | 6 => -3059966202 | 7 => -8562904 | _ => 0
  | 6 => match j with | 0 => -87795484 | 1 => -1290018752 | 2 => 79135380 | 3 => 940511968 | 4 => 6242358 | 5 => -3059966202 | 6 => 3265352662 | 7 => -8562904 | _ => 0
  | 7 => match j with | 0 => 663424 | 1 => 14902120 | 2 => 663424 | 3 => 14902120 | 4 => -2890536 | 5 => -8562904 | 6 => -8562904 | 7 => 2055848 | _ => 0
  | _ => 0
private lemma hQeq_max_e_cb_r2_01 : ∀ i j : Fin 8, evalPairs [(648, w_max_e_57), (46478, w_max_e_58), (61288, w_max_e_59), (483737, w_max_e_60)] i.val j.val = Q_max_e_cb_r2_01 i.val j.val := by decide +kernel
private lemma hQsym_max_e_cb_r2_01 : ∀ i j : Fin 8, Q_max_e_cb_r2_01 i.val j.val = Q_max_e_cb_r2_01 j.val i.val := by decide +kernel
private def w_max_e_61 (i : Nat) : ℤ :=
  match i with
  | 0 => 10
  | 1 => -62
  | 2 => -37
  | 3 => 42
  | 4 => 80
  | 5 => -62
  | 6 => -37
  | 7 => 42
  | 8 => 80
  | _ => 0
private def w_max_e_62 (i : Nat) : ℤ :=
  match i with
  | 1 => 32
  | 2 => -27
  | 3 => -80
  | 4 => 40
  | 5 => -32
  | 6 => 27
  | 7 => 80
  | 8 => -40
  | _ => 0
private def Q_max_e_deg_r2_00_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 99000 | 1 => -613800 | 2 => -366300 | 3 => 415800 | 4 => 792000 | 5 => -613800 | 6 => -366300 | 7 => 415800 | 8 => 792000 | _ => 0
  | 1 => match j with | 0 => -613800 | 1 => 61379960 | 2 => -46307340 | 3 => -146513960 | 4 => 67057600 | 5 => -53768840 | 6 => 50849460 | 7 => 141358040 | 8 => -76878400 | _ => 0
  | 2 => match j with | 0 => -366300 | 1 => -46307340 | 2 => 42343335 | 3 => 119907540 | 4 => -63653400 | 5 => 50849460 | 6 => -39632715 | 7 => -122984460 | 8 => 57792600 | _ => 0
  | 3 => match j with | 0 => 415800 | 1 => -146513960 | 2 => 119907540 | 3 => 361586360 | 4 => -176593600 | 5 => 141358040 | 6 => -122984460 | 7 => -358093640 | 8 => 183246400 | _ => 0
  | 4 => match j with | 0 => 792000 | 1 => 67057600 | 2 => -63653400 | 3 => -176593600 | 4 => 96296000 | 5 => -76878400 | 6 => 57792600 | 7 => 183246400 | 8 => -83624000 | _ => 0
  | 5 => match j with | 0 => -613800 | 1 => -53768840 | 2 => 50849460 | 3 => 141358040 | 4 => -76878400 | 5 => 61379960 | 6 => -46307340 | 7 => -146513960 | 8 => 67057600 | _ => 0
  | 6 => match j with | 0 => -366300 | 1 => 50849460 | 2 => -39632715 | 3 => -122984460 | 4 => 57792600 | 5 => -46307340 | 6 => 42343335 | 7 => 119907540 | 8 => -63653400 | _ => 0
  | 7 => match j with | 0 => 415800 | 1 => 141358040 | 2 => -122984460 | 3 => -358093640 | 4 => 183246400 | 5 => -146513960 | 6 => 119907540 | 7 => 361586360 | 8 => -176593600 | _ => 0
  | 8 => match j with | 0 => 792000 | 1 => -76878400 | 2 => 57792600 | 3 => 183246400 | 4 => -83624000 | 5 => 67057600 | 6 => -63653400 | 7 => -176593600 | 8 => 96296000 | _ => 0
  | _ => 0
private lemma hQeq_max_e_deg_r2_00_0 : ∀ i j : Fin 9, evalPairs [(990, w_max_e_61), (56225, w_max_e_62)] i.val j.val = Q_max_e_deg_r2_00_0 i.val j.val := by decide +kernel
private lemma hQsym_max_e_deg_r2_00_0 : ∀ i j : Fin 9, Q_max_e_deg_r2_00_0 i.val j.val = Q_max_e_deg_r2_00_0 j.val i.val := by decide +kernel
private def w_max_e_63 (i : Nat) : ℤ :=
  match i with
  | 0 => 60
  | 1 => 22
  | 2 => -25
  | 3 => -15
  | 4 => -65
  | 5 => -80
  | 6 => 7
  | 7 => 62
  | _ => 0
private def w_max_e_64 (i : Nat) : ℤ :=
  match i with
  | 0 => 13
  | 1 => -80
  | 2 => 36
  | 3 => -59
  | 4 => 71
  | 5 => -43
  | 6 => 37
  | 7 => 32
  | _ => 0
private def w_max_e_65 (i : Nat) : ℤ :=
  match i with
  | 0 => 26
  | 1 => 47
  | 2 => -50
  | 3 => -80
  | 4 => 13
  | 5 => 63
  | 6 => 52
  | 7 => 8
  | _ => 0
private def w_max_e_66 (i : Nat) : ℤ :=
  match i with
  | 0 => 25
  | 1 => -25
  | 2 => 18
  | 3 => 19
  | 4 => -43
  | 5 => -2
  | 6 => 80
  | 7 => -60
  | _ => 0
private def Q_max_e_deg_r2_01_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 59947816 | 1 => -52056298 | 2 => 36258620 | 3 => 37867940 | 4 => -98355802 | 5 => -7480582 | 6 => 178538772 | 7 => -127685392 | _ => 0
  | 1 => match j with | 0 => -52056298 | 1 => 59522093 | 2 => -43883750 | 3 => -46727640 | 4 => 93158711 | 5 => 7045381 | 6 => -173014452 | 7 => 133763800 | _ => 0
  | 2 => match j with | 0 => 36258620 | 1 => -43883750 | 2 => 32854268 | 3 => 35758264 | 4 => -66926538 | 5 => -5545462 | 6 => 123227760 | 7 => -97207680 | _ => 0
  | 3 => match j with | 0 => 37867940 | 1 => -46727640 | 2 => 35758264 | 3 => 41366332 | 4 => -72908924 | 5 => -8636596 | 6 => 127703780 | 7 => -102569520 | _ => 0
  | 4 => match j with | 0 => -98355802 | 1 => 93158711 | 2 => -66926538 | 3 => -72908924 | 4 => 168414857 | 5 => 13977011 | 6 => -302165024 | 7 => 223270584 | _ => 0
  | 5 => match j with | 0 => -7480582 | 1 => 7045381 | 2 => -5545462 | 3 => -8636596 | 4 => 13977011 | 5 => 13106737 | 6 => -10403864 | 7 => 5635864 | _ => 0
  | 6 => match j with | 0 => 178538772 | 1 => -173014452 | 2 => 123227760 | 3 => 127703780 | 4 => -302165024 | 5 => -10403864 | 6 => 567640388 | 7 => -421529680 | _ => 0
  | 7 => match j with | 0 => -127685392 | 1 => 133763800 | 2 => -97207680 | 3 => -102569520 | 4 => 223270584 | 5 => 5635864 | 6 => -421529680 | 7 => 321503968 | _ => 0
  | _ => 0
private lemma hQeq_max_e_deg_r2_01_0 : ∀ i j : Fin 8, evalPairs [(1096, w_max_e_63), (140, w_max_e_64), (1381, w_max_e_65), (88072, w_max_e_66)] i.val j.val = Q_max_e_deg_r2_01_0 i.val j.val := by decide +kernel
private lemma hQsym_max_e_deg_r2_01_0 : ∀ i j : Fin 8, Q_max_e_deg_r2_01_0 i.val j.val = Q_max_e_deg_r2_01_0 j.val i.val := by decide +kernel
private def w_max_e_67 (i : Nat) : ℤ :=
  match i with
  | 0 => 59
  | 1 => 59
  | 2 => -1
  | 3 => -38
  | 4 => -27
  | 5 => -8
  | 6 => -80
  | _ => 0
private def w_max_e_68 (i : Nat) : ℤ :=
  match i with
  | 0 => 15
  | 1 => -38
  | 2 => 46
  | 3 => -36
  | 4 => 80
  | 5 => -4
  | 6 => -27
  | _ => 0
private def w_max_e_69 (i : Nat) : ℤ :=
  match i with
  | 0 => 10
  | 1 => -28
  | 2 => 37
  | 3 => 80
  | 4 => -17
  | 5 => -67
  | 6 => -39
  | _ => 0
private def Q_max_e_deg_r2_01_1 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 39952344 | 1 => -102090741 | 2 => 129206949 | 3 => 59324442 | 4 => 104123253 | 5 => -105610218 | 6 => -102562485 | _ => 0
  | 1 => match j with | 0 => -102090741 | 1 => 272726477 | 2 => -341956843 | 3 => -183786858 | 4 => -258481205 | 5 => 293533444 | 6 => 271041114 | _ => 0
  | 2 => match j with | 0 => 129206949 | 1 => -341956843 | 2 => 430909022 | 3 => 258523422 | 4 => 304623790 | 5 => -386215631 | 6 => -347401761 | _ => 0
  | 3 => match j with | 0 => 59324442 | 1 => -183786858 | 2 => 258523422 | 3 => 1086145716 | 4 => -511862046 | 5 => -776451984 | 6 => -355297260 | _ => 0
  | 4 => match j with | 0 => 104123253 | 1 => -258481205 | 2 => 304623790 | 3 => -511862046 | 4 => 734313074 | 5 => 133800587 | 6 => -134841609 | _ => 0
  | 5 => match j with | 0 => -105610218 | 1 => 293533444 | 2 => -386215631 | 3 => -776451984 | 4 => 133800587 | 5 => 665115449 | 6 => 397968441 | _ => 0
  | 6 => match j with | 0 => -102562485 | 1 => 271041114 | 2 => -347401761 | 3 => -355297260 | 4 => -134841609 | 5 => 397968441 | 6 => 305119932 | _ => 0
  | _ => 0
private lemma hQeq_max_e_deg_r2_01_1 : ∀ i j : Fin 7, evalPairs [(249, w_max_e_67), (108035, w_max_e_68), (147777, w_max_e_69)] i.val j.val = Q_max_e_deg_r2_01_1 i.val j.val := by decide +kernel
private lemma hQsym_max_e_deg_r2_01_1 : ∀ i j : Fin 7, Q_max_e_deg_r2_01_1 i.val j.val = Q_max_e_deg_r2_01_1 j.val i.val := by decide +kernel
private def w_max_e_23 (i : Nat) : ℤ :=
  match i with
  | 1 => 27
  | 2 => 45
  | 3 => -25
  | 4 => 80
  | 5 => -27
  | 6 => -45
  | 7 => 25
  | 8 => -80
  | 9 => 41
  | 10 => 22
  | 11 => 19
  | 14 => 14
  | 15 => 30
  | 16 => -14
  | 17 => -30
  | 19 => -41
  | 20 => -22
  | 21 => -19
  | _ => 0
private def w_max_e_24 (i : Nat) : ℤ :=
  match i with
  | 1 => 67
  | 2 => 13
  | 3 => 80
  | 4 => -5
  | 5 => -67
  | 6 => -13
  | 7 => -80
  | 8 => 5
  | 9 => -11
  | 10 => 18
  | 11 => 3
  | 15 => 2
  | 17 => -2
  | 19 => 11
  | 20 => -18
  | 21 => -3
  | _ => 0
private def w_max_e_25 (i : Nat) : ℤ :=
  match i with
  | 0 => 80
  | 1 => 15
  | 2 => -39
  | 3 => -4
  | 4 => -52
  | 5 => 15
  | 6 => -39
  | 7 => -4
  | 8 => -52
  | 9 => 3
  | 10 => -1
  | 11 => -5
  | 12 => -69
  | 13 => 3
  | 14 => -22
  | 15 => 13
  | 16 => -22
  | 17 => 13
  | 18 => 38
  | 19 => 3
  | 20 => -1
  | 21 => -5
  | _ => 0
private def w_max_e_26 (i : Nat) : ℤ :=
  match i with
  | 1 => 27
  | 2 => -41
  | 3 => -6
  | 4 => -14
  | 5 => -27
  | 6 => 41
  | 7 => 6
  | 8 => 14
  | 9 => 80
  | 11 => 20
  | 14 => -32
  | 15 => -37
  | 16 => 32
  | 17 => 37
  | 19 => -80
  | 21 => -20
  | _ => 0
private def w_max_e_27 (i : Nat) : ℤ :=
  match i with
  | 0 => 13
  | 1 => 55
  | 2 => -8
  | 3 => -55
  | 4 => -37
  | 5 => 55
  | 6 => -8
  | 7 => -55
  | 8 => -37
  | 9 => -60
  | 10 => -16
  | 11 => 51
  | 12 => 80
  | 13 => 24
  | 14 => 15
  | 15 => 7
  | 16 => 15
  | 17 => 7
  | 18 => -23
  | 19 => -60
  | 20 => -16
  | 21 => 51
  | _ => 0
private def w_max_e_28 (i : Nat) : ℤ :=
  match i with
  | 1 => 69
  | 2 => 26
  | 3 => -53
  | 4 => -6
  | 5 => -69
  | 6 => -26
  | 7 => 53
  | 8 => 6
  | 9 => -49
  | 10 => -80
  | 11 => 43
  | 14 => -51
  | 15 => -7
  | 16 => 51
  | 17 => 7
  | 19 => 49
  | 20 => 80
  | 21 => -43
  | _ => 0
private def w_max_e_29 (i : Nat) : ℤ :=
  match i with
  | 0 => 9
  | 1 => -65
  | 2 => 7
  | 3 => -65
  | 4 => -13
  | 5 => -65
  | 6 => 7
  | 7 => -65
  | 8 => -13
  | 9 => 12
  | 10 => 80
  | 11 => 33
  | 12 => -24
  | 14 => 66
  | 15 => 21
  | 16 => 66
  | 17 => 21
  | 18 => 27
  | 19 => 12
  | 20 => 80
  | 21 => 33
  | _ => 0
private def w_max_e_30 (i : Nat) : ℤ :=
  match i with
  | 1 => 5
  | 2 => -2
  | 3 => 22
  | 4 => 48
  | 5 => -5
  | 6 => 2
  | 7 => -22
  | 8 => -48
  | 9 => 15
  | 10 => -71
  | 11 => -80
  | 14 => 12
  | 15 => -37
  | 16 => -12
  | 17 => 37
  | 19 => -15
  | 20 => 71
  | 21 => 80
  | _ => 0
private def w_max_e_31 (i : Nat) : ℤ :=
  match i with
  | 0 => 23
  | 1 => 15
  | 2 => -12
  | 3 => -23
  | 4 => 23
  | 5 => 15
  | 6 => -12
  | 7 => -23
  | 8 => 23
  | 9 => -23
  | 10 => -4
  | 11 => -79
  | 12 => -23
  | 13 => 12
  | 14 => 40
  | 15 => 54
  | 16 => 40
  | 17 => 54
  | 18 => -80
  | 19 => -23
  | 20 => -4
  | 21 => -79
  | _ => 0
private def Q_max_e_r1_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 84831123 | 1 => 42183805 | 2 => -41177273 | 3 => -105025055 | 4 => 68426233 | 5 => 42183805 | 6 => -41177273 | 7 => -105025055 | 8 => 68426233 | 9 => -84501420 | 10 => 5815024 | 11 => -253641929 | 12 => -74548600 | 13 => 44788464 | 14 => 156844160 | 15 => 191912147 | 16 => 156844160 | 17 => 191912147 | 18 => -269093763 | 19 => -84501420 | 20 => 5815024 | 21 => -253641929 | _ => 0
  | 1 => match j with | 0 => 42183805 | 1 => 286878607 | 2 => -13834908 | 3 => -15105743 | 4 => 56244118 | 5 => 108883743 | 6 => -78112202 | 7 => 99251693 | 8 => 49867192 | 9 => -171093852 | 10 => -291470089 | 11 => -173509688 | 12 => 47559500 | 13 => 42268740 | 14 => -92213424 | 15 => 66668034 | 16 => 28210224 | 17 => 100236656 | 18 => -246776405 | 19 => -56507748 | 20 => -64276431 | 21 => -244291342 | _ => 0
  | 2 => match j with | 0 => -41177273 | 1 => -13834908 | 2 => 36660000 | 3 => 6402541 | 4 => -46676554 | 5 => -78112202 | 6 => 11475226 | 7 => 58371989 | 8 => -33018972 | 9 => 24959625 | 10 => -4890040 | 11 => 170487204 | 12 => 29141540 | 13 => -23708244 | 14 => -83139770 | 15 => -92486161 | 16 => -33888730 | 17 => -92966673 | 18 => 150384973 | 19 => 73495095 | 20 => 56361552 | 21 => 116267154 | _ => 0
  | 3 => match j with | 0 => -105025055 | 1 => -15105743 | 2 => 6402541 | 3 => 318735947 | 4 => 23248443 | 5 => 99251693 | 6 => 58371989 | 7 => 167388123 | 8 => -81308693 | 9 => 154023090 | 10 => -127516274 | 11 => 53188425 | 12 => 74797960 | 13 => -56544960 | 14 => -217402824 | 15 => -260489025 | 16 => -337417616 | 17 => -201461805 | 18 => 235044535 | 19 => 33178470 | 20 => -141723726 | 21 => 290934305 | _ => 0
  | 4 => match j with | 0 => 68426233 | 1 => 56244118 | 2 => -46676554 | 3 => 23248443 | 4 => 204176490 | 5 => 49867192 | 6 => -33018972 | 7 => -81308693 | 8 => -2934484 | 9 => -20045355 | 10 => -181409382 | 11 => -480837484 | 12 => -102961880 | 13 => 30619104 | 14 => 135698704 | 15 => 95209547 | 16 => 73330176 | 17 => 251330407 | 18 => -275037593 | 19 => -94938045 | 20 => 104485670 | 21 => -130178634 | _ => 0
  | 5 => match j with | 0 => 42183805 | 1 => 108883743 | 2 => -78112202 | 3 => 99251693 | 4 => 49867192 | 5 => 286878607 | 6 => -13834908 | 7 => -15105743 | 8 => 56244118 | 9 => -56507748 | 10 => -64276431 | 11 => -244291342 | 12 => 47559500 | 13 => 42268740 | 14 => 28210224 | 15 => 100236656 | 16 => -92213424 | 17 => 66668034 | 18 => -246776405 | 19 => -171093852 | 20 => -291470089 | 21 => -173509688 | _ => 0
  | 6 => match j with | 0 => -41177273 | 1 => -78112202 | 2 => 11475226 | 3 => 58371989 | 4 => -33018972 | 5 => -13834908 | 6 => 36660000 | 7 => 6402541 | 8 => -46676554 | 9 => 73495095 | 10 => 56361552 | 11 => 116267154 | 12 => 29141540 | 13 => -23708244 | 14 => -33888730 | 15 => -92966673 | 16 => -83139770 | 17 => -92486161 | 18 => 150384973 | 19 => 24959625 | 20 => -4890040 | 21 => 170487204 | _ => 0
  | 7 => match j with | 0 => -105025055 | 1 => 99251693 | 2 => 58371989 | 3 => 167388123 | 4 => -81308693 | 5 => -15105743 | 6 => 6402541 | 7 => 318735947 | 8 => 23248443 | 9 => 33178470 | 10 => -141723726 | 11 => 290934305 | 12 => 74797960 | 13 => -56544960 | 14 => -337417616 | 15 => -201461805 | 16 => -217402824 | 17 => -260489025 | 18 => 235044535 | 19 => 154023090 | 20 => -127516274 | 21 => 53188425 | _ => 0
  | 8 => match j with | 0 => 68426233 | 1 => 49867192 | 2 => -33018972 | 3 => -81308693 | 4 => -2934484 | 5 => 56244118 | 6 => -46676554 | 7 => 23248443 | 8 => 204176490 | 9 => -94938045 | 10 => 104485670 | 11 => -130178634 | 12 => -102961880 | 13 => 30619104 | 14 => 73330176 | 15 => 251330407 | 16 => 135698704 | 17 => 95209547 | 18 => -275037593 | 19 => -20045355 | 20 => -181409382 | 21 => -480837484 | _ => 0
  | 9 => match j with | 0 => -84501420 | 1 => -171093852 | 2 => 24959625 | 3 => 154023090 | 4 => -20045355 | 5 => -56507748 | 6 => 73495095 | 7 => 33178470 | 8 => -94938045 | 9 => 178790244 | 10 => 76805893 | 11 => 155704901 | 12 => 13610340 | 13 => -57946140 | 14 => -70792104 | 15 => -200718445 | 16 => -175813896 | 17 => -163352435 | 18 => 299881620 | 19 => 71828676 | 20 => 31647587 | 21 => 337447819 | _ => 0
  | 10 => match j with | 0 => 5815024 | 1 => -291470089 | 2 => -4890040 | 3 => -127516274 | 4 => -181409382 | 5 => -64276431 | 6 => 56361552 | 7 => -141723726 | 8 => 104485670 | 9 => 76805893 | 10 => 539356685 | 11 => 309241070 | 12 => -59866220 | 13 => -11644428 | 14 => 169444948 | 15 => 144698415 | 16 => 99456732 | 17 => -109115703 | 18 => 117810616 | 19 => 31647587 | 20 => -138128901 | 21 => -73260774 | _ => 0
  | 11 => match j with | 0 => -253641929 | 1 => -173509688 | 2 => 170487204 | 3 => 53188425 | 4 => -480837484 | 5 => -244291342 | 6 => 116267154 | 7 => 290934305 | 8 => -130178634 | 9 => 155704901 | 10 => 309241070 | 11 => 1310106346 | 12 => 294125100 | 13 => -126718572 | 14 => -476661016 | 15 => -483204111 | 16 => -312883344 | 17 => -735741851 | 18 => 953796649 | 19 => 337447819 | 20 => -73260774 | 21 => 674645988 | _ => 0
  | 12 => match j with | 0 => -74548600 | 1 => 47559500 | 2 => 29141540 | 3 => 74797960 | 4 => -102961880 | 5 => 47559500 | 6 => 29141540 | 7 => 74797960 | 8 => -102961880 | 9 => 13610340 | 10 => -59866220 | 11 => 294125100 | 12 => 172544740 | 13 => -18616380 | 14 => -170754840 | 15 => -193853020 | 16 => -170754840 | 17 => -193853020 | 18 => 231774560 | 19 => 13610340 | 20 => -59866220 | 21 => 294125100 | _ => 0
  | 13 => match j with | 0 => 44788464 | 1 => 42268740 | 2 => -23708244 | 3 => -56544960 | 4 => 30619104 | 5 => 42268740 | 6 => -23708244 | 7 => -56544960 | 8 => 30619104 | 9 => -57946140 | 10 => -11644428 | 11 => -126718572 | 12 => -18616380 | 13 => 28181412 | 14 => 75626760 | 15 => 98401836 | 16 => 75626760 | 17 => 98401836 | 18 => -149288904 | 19 => -57946140 | 20 => -11644428 | 21 => -126718572 | _ => 0
  | 14 => match j with | 0 => 156844160 | 1 => -92213424 | 2 => -83139770 | 3 => -217402824 | 4 => 135698704 | 5 => 28210224 | 6 => -33888730 | 7 => -337417616 | 8 => 73330176 | 9 => -70792104 | 10 => 169444948 | 11 => -476661016 | 12 => -170754840 | 13 => 75626760 | 14 => 426659698 | 15 => 351575268 | 16 => 320786442 | 17 => 378113492 | 18 => -426061540 | 19 => -175813896 | 20 => 99456732 | 21 => -312883344 | _ => 0
  | 15 => match j with | 0 => 191912147 | 1 => 66668034 | 2 => -92486161 | 3 => -260489025 | 4 => 95209547 | 5 => 100236656 | 6 => -92966673 | 7 => -201461805 | 8 => 251330407 | 9 => -200718445 | 10 => 144698415 | 11 => -483204111 | 12 => -193853020 | 13 => 98401836 | 14 => 351575268 | 15 => 509883652 | 16 => 378113492 | 17 => 386059994 | 18 => -627278467 | 19 => -163352435 | 20 => -109115703 | 21 => -735741851 | _ => 0
  | 16 => match j with | 0 => 156844160 | 1 => 28210224 | 2 => -33888730 | 3 => -337417616 | 4 => 73330176 | 5 => -92213424 | 6 => -83139770 | 7 => -217402824 | 8 => 135698704 | 9 => -175813896 | 10 => 99456732 | 11 => -312883344 | 12 => -170754840 | 13 => 75626760 | 14 => 320786442 | 15 => 378113492 | 16 => 426659698 | 17 => 351575268 | 18 => -426061540 | 19 => -70792104 | 20 => 169444948 | 21 => -476661016 | _ => 0
  | 17 => match j with | 0 => 191912147 | 1 => 100236656 | 2 => -92966673 | 3 => -201461805 | 4 => 251330407 | 5 => 66668034 | 6 => -92486161 | 7 => -260489025 | 8 => 95209547 | 9 => -163352435 | 10 => -109115703 | 11 => -735741851 | 12 => -193853020 | 13 => 98401836 | 14 => 378113492 | 15 => 386059994 | 16 => 351575268 | 17 => 509883652 | 18 => -627278467 | 19 => -200718445 | 20 => 144698415 | 21 => -483204111 | _ => 0
  | 18 => match j with | 0 => -269093763 | 1 => -246776405 | 2 => 150384973 | 3 => 235044535 | 4 => -275037593 | 5 => -246776405 | 6 => 150384973 | 7 => 235044535 | 8 => -275037593 | 9 => 299881620 | 10 => 117810616 | 11 => 953796649 | 12 => 231774560 | 13 => -149288904 | 14 => -426061540 | 15 => -627278467 | 16 => -426061540 | 17 => -627278467 | 18 => 981134523 | 19 => 299881620 | 20 => 117810616 | 21 => 953796649 | _ => 0
  | 19 => match j with | 0 => -84501420 | 1 => -56507748 | 2 => 73495095 | 3 => 33178470 | 4 => -94938045 | 5 => -171093852 | 6 => 24959625 | 7 => 154023090 | 8 => -20045355 | 9 => 71828676 | 10 => 31647587 | 11 => 337447819 | 12 => 13610340 | 13 => -57946140 | 14 => -175813896 | 15 => -163352435 | 16 => -70792104 | 17 => -200718445 | 18 => 299881620 | 19 => 178790244 | 20 => 76805893 | 21 => 155704901 | _ => 0
  | 20 => match j with | 0 => 5815024 | 1 => -64276431 | 2 => 56361552 | 3 => -141723726 | 4 => 104485670 | 5 => -291470089 | 6 => -4890040 | 7 => -127516274 | 8 => -181409382 | 9 => 31647587 | 10 => -138128901 | 11 => -73260774 | 12 => -59866220 | 13 => -11644428 | 14 => 99456732 | 15 => -109115703 | 16 => 169444948 | 17 => 144698415 | 18 => 117810616 | 19 => 76805893 | 20 => 539356685 | 21 => 309241070 | _ => 0
  | 21 => match j with | 0 => -253641929 | 1 => -244291342 | 2 => 116267154 | 3 => 290934305 | 4 => -130178634 | 5 => -173509688 | 6 => 170487204 | 7 => 53188425 | 8 => -480837484 | 9 => 337447819 | 10 => -73260774 | 11 => 674645988 | 12 => 294125100 | 13 => -126718572 | 14 => -312883344 | 15 => -735741851 | 16 => -476661016 | 17 => -483204111 | 18 => 953796649 | 19 => 155704901 | 20 => 309241070 | 21 => 1310106346 | _ => 0
  | _ => 0
private lemma hQeq_max_e_r1_0 : ∀ i j : Fin 22, evalPairs [(64, w_max_e_23), (615, w_max_e_24), (260, w_max_e_25), (64, w_max_e_26), (11722, w_max_e_27), (17860, w_max_e_28), (30505, w_max_e_29), (44477, w_max_e_30), (148800, w_max_e_31)] i.val j.val = Q_max_e_r1_0 i.val j.val := by decide +kernel
private lemma hQsym_max_e_r1_0 : ∀ i j : Fin 22, Q_max_e_r1_0 i.val j.val = Q_max_e_r1_0 j.val i.val := by decide +kernel
private def w_max_e_32 (i : Nat) : ℤ :=
  match i with
  | 2 => 6
  | 3 => 73
  | 4 => -80
  | 5 => -79
  | 6 => 74
  | 7 => 6
  | 10 => -6
  | 11 => -73
  | 12 => 80
  | 13 => 79
  | 14 => -74
  | 15 => -6
  | _ => 0
private def Q_max_e_r3_000_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => match j with | 2 => 43452 | 3 => 528666 | 4 => -579360 | 5 => -572118 | 6 => 535908 | 7 => 43452 | 10 => -43452 | 11 => -528666 | 12 => 579360 | 13 => 572118 | 14 => -535908 | 15 => -43452 | _ => 0
  | 3 => match j with | 2 => 528666 | 3 => 6432103 | 4 => -7048880 | 5 => -6960769 | 6 => 6520214 | 7 => 528666 | 10 => -528666 | 11 => -6432103 | 12 => 7048880 | 13 => 6960769 | 14 => -6520214 | 15 => -528666 | _ => 0
  | 4 => match j with | 2 => -579360 | 3 => -7048880 | 4 => 7724800 | 5 => 7628240 | 6 => -7145440 | 7 => -579360 | 10 => 579360 | 11 => 7048880 | 12 => -7724800 | 13 => -7628240 | 14 => 7145440 | 15 => 579360 | _ => 0
  | 5 => match j with | 2 => -572118 | 3 => -6960769 | 4 => 7628240 | 5 => 7532887 | 6 => -7056122 | 7 => -572118 | 10 => 572118 | 11 => 6960769 | 12 => -7628240 | 13 => -7532887 | 14 => 7056122 | 15 => 572118 | _ => 0
  | 6 => match j with | 2 => 535908 | 3 => 6520214 | 4 => -7145440 | 5 => -7056122 | 6 => 6609532 | 7 => 535908 | 10 => -535908 | 11 => -6520214 | 12 => 7145440 | 13 => 7056122 | 14 => -6609532 | 15 => -535908 | _ => 0
  | 7 => match j with | 2 => 43452 | 3 => 528666 | 4 => -579360 | 5 => -572118 | 6 => 535908 | 7 => 43452 | 10 => -43452 | 11 => -528666 | 12 => 579360 | 13 => 572118 | 14 => -535908 | 15 => -43452 | _ => 0
  | 8 => 0
  | 9 => 0
  | 10 => match j with | 2 => -43452 | 3 => -528666 | 4 => 579360 | 5 => 572118 | 6 => -535908 | 7 => -43452 | 10 => 43452 | 11 => 528666 | 12 => -579360 | 13 => -572118 | 14 => 535908 | 15 => 43452 | _ => 0
  | 11 => match j with | 2 => -528666 | 3 => -6432103 | 4 => 7048880 | 5 => 6960769 | 6 => -6520214 | 7 => -528666 | 10 => 528666 | 11 => 6432103 | 12 => -7048880 | 13 => -6960769 | 14 => 6520214 | 15 => 528666 | _ => 0
  | 12 => match j with | 2 => 579360 | 3 => 7048880 | 4 => -7724800 | 5 => -7628240 | 6 => 7145440 | 7 => 579360 | 10 => -579360 | 11 => -7048880 | 12 => 7724800 | 13 => 7628240 | 14 => -7145440 | 15 => -579360 | _ => 0
  | 13 => match j with | 2 => 572118 | 3 => 6960769 | 4 => -7628240 | 5 => -7532887 | 6 => 7056122 | 7 => 572118 | 10 => -572118 | 11 => -6960769 | 12 => 7628240 | 13 => 7532887 | 14 => -7056122 | 15 => -572118 | _ => 0
  | 14 => match j with | 2 => -535908 | 3 => -6520214 | 4 => 7145440 | 5 => 7056122 | 6 => -6609532 | 7 => -535908 | 10 => 535908 | 11 => 6520214 | 12 => -7145440 | 13 => -7056122 | 14 => 6609532 | 15 => 535908 | _ => 0
  | 15 => match j with | 2 => -43452 | 3 => -528666 | 4 => 579360 | 5 => 572118 | 6 => -535908 | 7 => -43452 | 10 => 43452 | 11 => 528666 | 12 => -579360 | 13 => -572118 | 14 => 535908 | 15 => 43452 | _ => 0
  | 16 => 0
  | _ => 0
private lemma hQeq_max_e_r3_000_000 : ∀ i j : Fin 17, evalPairs [(1207, w_max_e_32)] i.val j.val = Q_max_e_r3_000_000 i.val j.val := by decide +kernel
private lemma hQsym_max_e_r3_000_000 : ∀ i j : Fin 17, Q_max_e_r3_000_000 i.val j.val = Q_max_e_r3_000_000 j.val i.val := by decide +kernel
private def w_max_e_33 (i : Nat) : ℤ :=
  match i with
  | 0 => 14
  | 1 => -13
  | 2 => 6
  | 3 => -21
  | 4 => -21
  | 5 => -44
  | 6 => 15
  | 7 => 72
  | 8 => 80
  | 9 => -23
  | 10 => 80
  | 11 => -23
  | 12 => 25
  | 13 => -44
  | _ => 0
private def w_max_e_34 (i : Nat) : ℤ :=
  match i with
  | 0 => 22
  | 1 => -80
  | 2 => 67
  | 3 => 27
  | 4 => 27
  | 5 => -12
  | 6 => 51
  | 7 => -61
  | 8 => -4
  | 9 => -42
  | 10 => -4
  | 11 => -42
  | 12 => -27
  | 13 => -45
  | _ => 0
private def w_max_e_35 (i : Nat) : ℤ :=
  match i with
  | 1 => 47
  | 2 => -21
  | 3 => 57
  | 4 => 57
  | 5 => -10
  | 6 => -50
  | 7 => 36
  | 8 => -20
  | 9 => -80
  | 10 => -20
  | 11 => -80
  | 12 => 9
  | 13 => -1
  | _ => 0
private def w_max_e_36 (i : Nat) : ℤ :=
  match i with
  | 3 => 21
  | 4 => -21
  | 8 => -36
  | 9 => 80
  | 10 => 36
  | 11 => -80
  | _ => 0
private def Q_max_e_r3_001_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 2643276 | 1 => -8315346 | 2 => 6796940 | 3 => 1938126 | 4 => 1938126 | 5 => -2685496 | 6 => 5530614 | 7 => -3538880 | 8 => 2342624 | 9 => -4918774 | 10 => 2342624 | 11 => -4918774 | 12 => -1801318 | 13 => -5932168 | _ => 0
  | 1 => match j with | 0 => -8315346 | 1 => 1027322738 | 2 => -470204527 | 3 => 1201698420 | 4 => 1201698420 | 5 => -206711414 | 6 => -1080731795 | 7 => 784183660 | 8 => -425913540 | 9 => -1683459063 | 10 => -425913540 | 11 => -1683459063 | 12 => 200027282 | 13 => -3743597 | _ => 0
  | 2 => match j with | 0 => 6796940 | 1 => -470204527 | 2 => 219459035 | 3 => -533165013 | 4 => -533165013 | 5 => 90662550 | 6 => 490015644 | 7 => -358872452 | 8 => 189780124 | 9 => 746302578 | 10 => 189780124 | 11 => 746302578 | 12 => -93136089 | 13 => -4637733 | _ => 0
  | 3 => match j with | 0 => 1938126 | 1 => 1201698420 | 2 => -533165013 | 3 => 1791904077 | 4 => 1153340487 | 5 => -256785426 | 6 => -1282580751 | 7 => 916278588 | 8 => -1067115096 | 9 => -848330319 | 10 => 27565344 | 11 => -3280953519 | 12 => 227291784 | 13 => -28935531 | _ => 0
  | 4 => match j with | 0 => 1938126 | 1 => 1201698420 | 2 => -533165013 | 3 => 1153340487 | 4 => 1791904077 | 5 => -256785426 | 6 => -1282580751 | 7 => 916278588 | 8 => 27565344 | 9 => -3280953519 | 10 => -1067115096 | 11 => -848330319 | 12 => 227291784 | 13 => -28935531 | _ => 0
  | 5 => match j with | 0 => -2685496 | 1 => -206711414 | 2 => 90662550 | 3 => -256785426 | 4 => -256785426 | 5 => 50565516 | 6 => 221610256 | 7 => -167156760 | 8 => 81999096 | 9 => 366261404 | 10 => 81999096 | 11 => 366261404 | 12 => -41911082 | 13 => 11663718 | _ => 0
  | 6 => match j with | 0 => 5530614 | 1 => -1080731795 | 2 => 490015644 | 3 => -1282580751 | 4 => -1282580751 | 5 => 221610256 | 6 => 1141978847 | 7 => -824728152 | 8 => 453938312 | 9 => 1797254141 | 10 => 453938312 | 11 => 1797254141 | 12 => -208605369 | 13 => 10720330 | _ => 0
  | 7 => match j with | 0 => -3538880 | 1 => 784183660 | 2 => -358872452 | 3 => 916278588 | 4 => 916278588 | 5 => -167156760 | 6 => -824728152 | 7 => 614991848 | 8 => -310218832 | 9 => -1294115064 | 10 => -310218832 | 11 => -1294115064 | 12 => 158184540 | 13 => -11732868 | _ => 0
  | 8 => match j with | 0 => 2342624 | 1 => -425913540 | 2 => 189780124 | 3 => -1067115096 | 4 => 27565344 | 5 => 81999096 | 6 => 453938312 | 7 => -310218832 | 8 => 1134771872 | 9 => -1365779024 | 10 => -741823168 | 11 => 2804432176 | 12 => -75976444 | 13 => 1243980 | _ => 0
  | 9 => match j with | 0 => -4918774 | 1 => -1683459063 | 2 => 746302578 | 3 => -848330319 | 4 => -3280953519 | 5 => 366261404 | 6 => 1797254141 | 7 => -1294115064 | 8 => -1365779024 | 9 => 7535030555 | 10 => 2804432176 | 11 => -1732105445 | 12 => -321715157 | 13 => 47077916 | _ => 0
  | 10 => match j with | 0 => 2342624 | 1 => -425913540 | 2 => 189780124 | 3 => 27565344 | 4 => -1067115096 | 5 => 81999096 | 6 => 453938312 | 7 => -310218832 | 8 => -741823168 | 9 => 2804432176 | 10 => 1134771872 | 11 => -1365779024 | 12 => -75976444 | 13 => 1243980 | _ => 0
  | 11 => match j with | 0 => -4918774 | 1 => -1683459063 | 2 => 746302578 | 3 => -3280953519 | 4 => -848330319 | 5 => 366261404 | 6 => 1797254141 | 7 => -1294115064 | 8 => 2804432176 | 9 => -1732105445 | 10 => -1365779024 | 11 => 7535030555 | 12 => -321715157 | 13 => 47077916 | _ => 0
  | 12 => match j with | 0 => -1801318 | 1 => 200027282 | 2 => -93136089 | 3 => 227291784 | 4 => 227291784 | 5 => -41911082 | 6 => -208605369 | 7 => 158184540 | 8 => -75976444 | 9 => -321715157 | 10 => -75976444 | 11 => -321715157 | 12 => 41392402 | 13 => -1321091 | _ => 0
  | 13 => match j with | 0 => -5932168 | 1 => -3743597 | 2 => -4637733 | 3 => -28935531 | 4 => -28935531 | 5 => 11663718 | 6 => 10720330 | 7 => -11732868 | 8 => 1243980 | 9 => 47077916 | 10 => 1243980 | 11 => 47077916 | 12 => -1321091 | 13 => 14237367 | _ => 0
  | _ => 0
private lemma hQeq_max_e_r3_001_000 : ∀ i j : Fin 14, evalPairs [(2443, w_max_e_33), (4472, w_max_e_34), (451919, w_max_e_35), (723995, w_max_e_36)] i.val j.val = Q_max_e_r3_001_000 i.val j.val := by decide +kernel
private lemma hQsym_max_e_r3_001_000 : ∀ i j : Fin 14, Q_max_e_r3_001_000 i.val j.val = Q_max_e_r3_001_000 j.val i.val := by decide +kernel
private def w_max_e_37 (i : Nat) : ℤ :=
  match i with
  | 0 => 35
  | 1 => 23
  | 2 => -22
  | 3 => 15
  | 4 => -10
  | 5 => -36
  | 6 => -80
  | 7 => -20
  | 8 => -24
  | 9 => -19
  | 10 => -20
  | 11 => 7
  | _ => 0
private def w_max_e_38 (i : Nat) : ℤ :=
  match i with
  | 0 => 23
  | 1 => -4
  | 2 => 25
  | 3 => 6
  | 4 => -56
  | 5 => -9
  | 6 => -5
  | 7 => -1
  | 8 => 24
  | 9 => 80
  | 10 => -34
  | 11 => -20
  | _ => 0
private def w_max_e_39 (i : Nat) : ℤ :=
  match i with
  | 0 => 9
  | 1 => 65
  | 2 => 26
  | 3 => -67
  | 4 => -41
  | 5 => -14
  | 6 => 15
  | 7 => 80
  | 8 => -49
  | 9 => -28
  | 10 => -9
  | 11 => -30
  | _ => 0
private def w_max_e_40 (i : Nat) : ℤ :=
  match i with
  | 0 => 31
  | 1 => -22
  | 2 => 29
  | 3 => 20
  | 4 => -40
  | 5 => -33
  | 6 => 40
  | 7 => -35
  | 8 => 38
  | 9 => -80
  | 10 => -16
  | 11 => -43
  | _ => 0
private def Q_max_e_r3_001_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 2575223434 | 1 => -1394078947 | 2 => 2515392539 | 3 => 1221158855 | 4 => -3509114614 | 5 => -2761814553 | 6 => 3328465300 | 7 => -2356711691 | 8 => 2794340594 | 9 => -6619248659 | 10 => -1363937800 | 11 => -3671988592 | _ => 0
  | 1 => match j with | 0 => -1394078947 | 1 => 4081618571 | 2 => -543037264 | 3 => -4053160513 | 4 => 527632938 | 5 => 1291508150 | 6 => -1650478660 | 7 => 5478582978 | 8 => -4309869160 | 9 => 3381749481 | 10 => 532345240 | 11 => 1174375561 | _ => 0
  | 2 => match j with | 0 => 2515392539 | 1 => -543037264 | 2 => 2659580279 | 3 => 357400166 | 4 => -3766329612 | 5 => -2747692447 | 6 => 3290369840 | 7 => -1266987645 | 8 => 2041647026 | 9 => -6515292570 | 10 => -1383124784 | 11 => -3787914251 | _ => 0
  | 3 => match j with | 0 => 1221158855 | 1 => -4053160513 | 2 => 357400166 | 3 => 4038277535 | 4 => -265873158 | 5 => -1101001672 | 6 => 1420392380 | 7 => -5402494872 | 8 => 4177108124 | 9 => -2923680303 | 10 => -438062552 | 11 => -910200425 | _ => 0
  | 4 => match j with | 0 => -3509114614 | 1 => 527632938 | 2 => -3766329612 | 3 => -265873158 | 4 => 5355928304 | 5 => 3841543336 | 6 => -4587120220 | 7 => 1474182592 | 8 => -2656776060 | 9 => 9053454106 | 10 => 1951226236 | 11 => 5334684190 | _ => 0
  | 5 => match j with | 0 => -2761814553 | 1 => 1291508150 | 2 => -2747692447 | 3 => -1101001672 | 4 => 3841543336 | 5 => 2978855107 | 6 => -3588732000 | 7 => 2272836473 | 8 => -2823977818 | 9 => 7149816692 | 10 => 1469492376 | 11 => 3992000637 | _ => 0
  | 6 => match j with | 0 => 3328465300 | 1 => -1650478660 | 2 => 3290369840 | 3 => 1420392380 | 4 => -4587120220 | 5 => -3588732000 | 6 => 4334277700 | 7 => -2859052040 | 8 => 3481638260 | 9 => -8650683200 | 10 => -1759535740 | 11 => -4794227200 | _ => 0
  | 7 => match j with | 0 => -2356711691 | 1 => 5478582978 | 2 => -1266987645 | 3 => -5402494872 | 4 => 1474182592 | 5 => 2272836473 | 6 => -2859052040 | 7 => 7467905867 | 8 => -6089517558 | 9 => 5824515620 | 10 => 984542528 | 11 => 2334483455 | _ => 0
  | 8 => match j with | 0 => 2794340594 | 1 => -4309869160 | 2 => 2041647026 | 3 => 4177108124 | 4 => -2656776060 | 5 => -2823977818 | 6 => 3481638260 | 7 => -6089517558 | 8 => 5384696912 | 9 => -6998903064 | 10 => -1309022972 | 11 => -3299444582 | _ => 0
  | 9 => match j with | 0 => -6619248659 | 1 => 3381749481 | 2 => -6515292570 | 3 => -2923680303 | 4 => 9053454106 | 5 => 7149816692 | 6 => -8650683200 | 7 => 5824515620 | 8 => -6998903064 | 9 => 17360103875 | 10 => 3467588804 | 11 => 9524339129 | _ => 0
  | 10 => match j with | 0 => -1363937800 | 1 => 532345240 | 2 => -1383124784 | 3 => -438062552 | 4 => 1951226236 | 5 => 1469492376 | 6 => -1759535740 | 7 => 984542528 | 8 => -1309022972 | 9 => 3467588804 | 10 => 742886548 | 11 => 1989815812 | _ => 0
  | 11 => match j with | 0 => -3671988592 | 1 => 1174375561 | 2 => -3787914251 | 3 => -910200425 | 4 => 5334684190 | 5 => 3992000637 | 6 => -4794227200 | 7 => 2334483455 | 8 => -3299444582 | 9 => 9524339129 | 10 => 1989815812 | 11 => 5439713974 | _ => 0
  | _ => 0
private lemma hQeq_max_e_r3_001_001 : ∀ i j : Fin 12, evalPairs [(267, w_max_e_37), (16992, w_max_e_38), (666532, w_max_e_39), (2613859, w_max_e_40)] i.val j.val = Q_max_e_r3_001_001 i.val j.val := by decide +kernel
private lemma hQsym_max_e_r3_001_001 : ∀ i j : Fin 12, Q_max_e_r3_001_001 i.val j.val = Q_max_e_r3_001_001 j.val i.val := by decide +kernel
private def w_max_e_41 (i : Nat) : ℤ :=
  match i with
  | 0 => 59
  | 1 => 80
  | 2 => -59
  | 3 => -62
  | 4 => -62
  | 5 => -79
  | 6 => -7
  | 7 => 42
  | 8 => -29
  | 9 => -29
  | 10 => -39
  | _ => 0
private def Q_max_e_r3_001_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 10094900 | 1 => 13688000 | 2 => -10094900 | 3 => -10608200 | 4 => -10608200 | 5 => -13516900 | 6 => -1197700 | 7 => 7186200 | 8 => -4961900 | 9 => -4961900 | 10 => -6672900 | _ => 0
  | 1 => match j with | 0 => 13688000 | 1 => 18560000 | 2 => -13688000 | 3 => -14384000 | 4 => -14384000 | 5 => -18328000 | 6 => -1624000 | 7 => 9744000 | 8 => -6728000 | 9 => -6728000 | 10 => -9048000 | _ => 0
  | 2 => match j with | 0 => -10094900 | 1 => -13688000 | 2 => 10094900 | 3 => 10608200 | 4 => 10608200 | 5 => 13516900 | 6 => 1197700 | 7 => -7186200 | 8 => 4961900 | 9 => 4961900 | 10 => 6672900 | _ => 0
  | 3 => match j with | 0 => -10608200 | 1 => -14384000 | 2 => 10608200 | 3 => 11147600 | 4 => 11147600 | 5 => 14204200 | 6 => 1258600 | 7 => -7551600 | 8 => 5214200 | 9 => 5214200 | 10 => 7012200 | _ => 0
  | 4 => match j with | 0 => -10608200 | 1 => -14384000 | 2 => 10608200 | 3 => 11147600 | 4 => 11147600 | 5 => 14204200 | 6 => 1258600 | 7 => -7551600 | 8 => 5214200 | 9 => 5214200 | 10 => 7012200 | _ => 0
  | 5 => match j with | 0 => -13516900 | 1 => -18328000 | 2 => 13516900 | 3 => 14204200 | 4 => 14204200 | 5 => 18098900 | 6 => 1603700 | 7 => -9622200 | 8 => 6643900 | 9 => 6643900 | 10 => 8934900 | _ => 0
  | 6 => match j with | 0 => -1197700 | 1 => -1624000 | 2 => 1197700 | 3 => 1258600 | 4 => 1258600 | 5 => 1603700 | 6 => 142100 | 7 => -852600 | 8 => 588700 | 9 => 588700 | 10 => 791700 | _ => 0
  | 7 => match j with | 0 => 7186200 | 1 => 9744000 | 2 => -7186200 | 3 => -7551600 | 4 => -7551600 | 5 => -9622200 | 6 => -852600 | 7 => 5115600 | 8 => -3532200 | 9 => -3532200 | 10 => -4750200 | _ => 0
  | 8 => match j with | 0 => -4961900 | 1 => -6728000 | 2 => 4961900 | 3 => 5214200 | 4 => 5214200 | 5 => 6643900 | 6 => 588700 | 7 => -3532200 | 8 => 2438900 | 9 => 2438900 | 10 => 3279900 | _ => 0
  | 9 => match j with | 0 => -4961900 | 1 => -6728000 | 2 => 4961900 | 3 => 5214200 | 4 => 5214200 | 5 => 6643900 | 6 => 588700 | 7 => -3532200 | 8 => 2438900 | 9 => 2438900 | 10 => 3279900 | _ => 0
  | 10 => match j with | 0 => -6672900 | 1 => -9048000 | 2 => 6672900 | 3 => 7012200 | 4 => 7012200 | 5 => 8934900 | 6 => 791700 | 7 => -4750200 | 8 => 3279900 | 9 => 3279900 | 10 => 4410900 | _ => 0
  | _ => 0
private lemma hQeq_max_e_r3_001_011 : ∀ i j : Fin 11, evalPairs [(2900, w_max_e_41)] i.val j.val = Q_max_e_r3_001_011 i.val j.val := by decide +kernel
private lemma hQsym_max_e_r3_001_011 : ∀ i j : Fin 11, Q_max_e_r3_001_011 i.val j.val = Q_max_e_r3_001_011 j.val i.val := by decide +kernel
private def w_max_e_42 (i : Nat) : ℤ :=
  match i with
  | 0 => 12
  | 1 => -8
  | 2 => -38
  | 3 => 67
  | 4 => -15
  | 5 => 19
  | 6 => 36
  | 7 => -80
  | 8 => 2
  | 9 => -28
  | 10 => 19
  | 11 => 13
  | _ => 0
private def w_max_e_43 (i : Nat) : ℤ :=
  match i with
  | 0 => 3
  | 1 => -77
  | 2 => -41
  | 3 => -28
  | 4 => -3
  | 5 => 80
  | 6 => 58
  | 7 => 33
  | 8 => 1
  | 9 => 19
  | 10 => -39
  | 11 => -5
  | _ => 0
private def w_max_e_44 (i : Nat) : ℤ :=
  match i with
  | 0 => 7
  | 1 => 80
  | 2 => -75
  | 3 => 5
  | 4 => 52
  | 5 => 64
  | 6 => -29
  | 7 => 37
  | 8 => -60
  | 9 => -51
  | 10 => 12
  | 11 => -42
  | _ => 0
private def w_max_e_45 (i : Nat) : ℤ :=
  match i with
  | 0 => 8
  | 1 => -20
  | 2 => -20
  | 3 => 15
  | 4 => 8
  | 5 => -20
  | 6 => -20
  | 7 => 15
  | 8 => 8
  | 9 => -20
  | 10 => -20
  | 11 => 15
  | _ => 0
private def Q_max_e_r3_012_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 180251826 | 1 => -348275904 | 2 => -510660522 | 3 => 336424974 | 4 => 221860104 | 5 => -359437968 | 6 => -451676646 | 7 => 346495422 | 8 => 110417496 | 9 => -484292730 | 10 => -413127912 | 11 => 280263564 | _ => 0
  | 1 => match j with | 0 => -348275904 | 1 => 2014343856 | 2 => 207089808 | 3 => -747111476 | 4 => 179438784 | 5 => 1801246480 | 6 => 719920336 | 7 => -368547604 | 8 => -1127101408 | 9 => 476349008 | 10 => 1213921232 | 11 => -1292300820 | _ => 0
  | 2 => match j with | 0 => -510660522 | 1 => 207089808 | 2 => 1911023874 | 3 => -888005498 | 4 => -988099728 | 5 => 355666120 | 6 => 1364309758 | 7 => -1169790802 | 8 => 225843416 | 9 => 1639213634 | 10 => 933006656 | 11 => -350163600 | _ => 0
  | 3 => match j with | 0 => 336424974 | 1 => -747111476 | 2 => -888005498 | 3 => 665451501 | 4 => 346027116 | 5 => -743996640 | 6 => -795672886 | 7 => 557511449 | 8 => 279078888 | 9 => -865175538 | 10 => -775229992 | 11 => 583006975 | _ => 0
  | 4 => match j with | 0 => 221860104 | 1 => 179438784 | 2 => -988099728 | 3 => 346027116 | 4 => 567749076 | 5 => 52146492 | 6 => -654931608 | 7 => 616486800 | 8 => -283291128 | 9 => -808752456 | 10 => -340723236 | 11 => 670044 | _ => 0
  | 5 => match j with | 0 => -359437968 | 1 => 1801246480 | 2 => 355666120 | 3 => -743996640 | 4 => 52146492 | 5 => 1683776964 | 6 => 818140256 | 7 => -472473268 | 8 => -986357160 | 9 => 591226464 | 10 => 1180485572 | 11 => -1191489992 | _ => 0
  | 6 => match j with | 0 => -451676646 | 1 => 719920336 | 2 => 1364309758 | 3 => -795672886 | 4 => -654931608 | 5 => 818140256 | 6 => 1216111570 | 7 => -992417766 | 8 => -173768168 | 9 => 1274581294 | 10 => 1023942120 | 11 => -619869248 | _ => 0
  | 7 => match j with | 0 => 346495422 | 1 => -368547604 | 2 => -1169790802 | 3 => 557511449 | 4 => 616486800 | 5 => -472473268 | 6 => -992417766 | 7 => 886485977 | 8 => -4079888 | 9 => -1046994530 | 10 => -760310332 | 11 => 361972499 | _ => 0
  | 8 => match j with | 0 => 110417496 | 1 => -1127101408 | 2 => 225843416 | 3 => 279078888 | 4 => -283291128 | 5 => -986357160 | 6 => -173768168 | 7 => -4079888 | 8 => 695281008 | 9 => 16624296 | 10 => -532464776 | 11 => 688184960 | _ => 0
  | 9 => match j with | 0 => -484292730 | 1 => 476349008 | 2 => 1639213634 | 3 => -865175538 | 4 => -808752456 | 5 => 591226464 | 6 => 1274581294 | 7 => -1046994530 | 8 => 16624296 | 9 => 1459682898 | 10 => 972749848 | 11 => -495789832 | _ => 0
  | 10 => match j with | 0 => -413127912 | 1 => 1213921232 | 2 => 933006656 | 3 => -775229992 | 4 => -340723236 | 5 => 1180485572 | 6 => 1023942120 | 7 => -760310332 | 8 => -532464776 | 9 => 972749848 | 10 => 1098867620 | 11 => -872419576 | _ => 0
  | 11 => match j with | 0 => 280263564 | 1 => -1292300820 | 2 => -350163600 | 3 => 583006975 | 4 => 670044 | 5 => -1191489992 | 6 => -619869248 | 7 => 361972499 | 8 => 688184960 | 9 => -495789832 | 10 => -872419576 | 11 => 860990451 | _ => 0
  | _ => 0
private lemma hQeq_max_e_r3_012_000 : ∀ i j : Fin 12, evalPairs [(12980, w_max_e_42), (1984, w_max_e_43), (145554, w_max_e_44), (2675511, w_max_e_45)] i.val j.val = Q_max_e_r3_012_000 i.val j.val := by decide +kernel
private lemma hQsym_max_e_r3_012_000 : ∀ i j : Fin 12, Q_max_e_r3_012_000 i.val j.val = Q_max_e_r3_012_000 j.val i.val := by decide +kernel
private def w_max_e_46 (i : Nat) : ℤ :=
  match i with
  | 1 => 17
  | 2 => -17
  | 3 => 69
  | 4 => 18
  | 5 => 6
  | 6 => 80
  | 7 => -69
  | 8 => -18
  | 9 => -6
  | 10 => -80
  | _ => 0
private def w_max_e_47 (i : Nat) : ℤ :=
  match i with
  | 0 => 73
  | 1 => 17
  | 2 => 17
  | 3 => 56
  | 4 => 1
  | 5 => -80
  | 6 => -75
  | 7 => 56
  | 8 => 1
  | 9 => -80
  | 10 => -75
  | _ => 0
private def w_max_e_48 (i : Nat) : ℤ :=
  match i with
  | 1 => 21
  | 2 => -21
  | 3 => -1
  | 4 => -5
  | 5 => -80
  | 6 => 3
  | 7 => 1
  | 8 => 5
  | 9 => 80
  | 10 => -3
  | _ => 0
private def w_max_e_49 (i : Nat) : ℤ :=
  match i with
  | 0 => 80
  | 1 => 57
  | 2 => 57
  | 3 => -62
  | 4 => 12
  | 5 => 70
  | 6 => -69
  | 7 => -62
  | 8 => 12
  | 9 => 70
  | 10 => -69
  | _ => 0
private def w_max_e_50 (i : Nat) : ℤ :=
  match i with
  | 1 => 78
  | 2 => -78
  | 3 => -19
  | 4 => 80
  | 5 => 15
  | 6 => -19
  | 7 => 19
  | 8 => -80
  | 9 => -15
  | 10 => 19
  | _ => 0
private def Q_max_e_r3_012_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 307563694 | 1 => 174446446 | 2 => 174446446 | 3 => -94662352 | 4 => 33433598 | 5 => 85464960 | 6 => -280639290 | 7 => -94662352 | 8 => 33433598 | 9 => 85464960 | 10 => -280639290 | _ => 0
  | 1 => match j with | 0 => 174446446 | 1 => 4073636495 | 2 => -3845866081 | 3 => -1048668256 | 4 => 4076243785 | 5 => 845452240 | 6 => -1097258238 | 7 => 845204804 | 8 => -4029825365 | 9 => -625708100 | 10 => 789181536 | _ => 0
  | 2 => match j with | 0 => 174446446 | 1 => -3845866081 | 2 => 4073636495 | 3 => 845204804 | 4 => -4029825365 | 5 => -625708100 | 6 => 789181536 | 7 => -1048668256 | 8 => 4076243785 | 9 => 845452240 | 10 => -1097258238 | _ => 0
  | 3 => match j with | 0 => -94662352 | 1 => -1048668256 | 2 => 845204804 | 3 => 480439090 | 4 => -994249847 | 5 => -402081540 | 6 => 376601259 | 7 => -113241962 | 8 => 946364743 | 9 => -45346980 | 10 => -236883327 | _ => 0
  | 4 => match j with | 0 => 33433598 | 1 => 4076243785 | 2 => -4029825365 | 3 => -994249847 | 4 => 4163926829 | 5 => 813127700 | 6 => -997056051 | 7 => 946364743 | 8 => -4154244721 | 9 => -759650500 | 10 => 938962119 | _ => 0
  | 5 => match j with | 0 => 85464960 | 1 => 845452240 | 2 => -625708100 | 3 => -402081540 | 4 => 813127700 | 5 => 518746150 | 6 => -239184180 | 7 => -45346980 | 8 => -759650500 | 9 => 33345250 | 10 => 125435160 | _ => 0
  | 6 => match j with | 0 => -280639290 | 1 => -1097258238 | 2 => 789181536 | 3 => 376601259 | 4 => -997056051 | 5 => -239184180 | 6 => 576310584 | 7 => -236883327 | 8 => 938962119 | 9 => 125435160 | 10 => -60634650 | _ => 0
  | 7 => match j with | 0 => -94662352 | 1 => 845204804 | 2 => -1048668256 | 3 => -113241962 | 4 => 946364743 | 5 => -45346980 | 6 => -236883327 | 7 => 480439090 | 8 => -994249847 | 9 => -402081540 | 10 => 376601259 | _ => 0
  | 8 => match j with | 0 => 33433598 | 1 => -4029825365 | 2 => 4076243785 | 3 => 946364743 | 4 => -4154244721 | 5 => -759650500 | 6 => 938962119 | 7 => -994249847 | 8 => 4163926829 | 9 => 813127700 | 10 => -997056051 | _ => 0
  | 9 => match j with | 0 => 85464960 | 1 => -625708100 | 2 => 845452240 | 3 => -45346980 | 4 => -759650500 | 5 => 33345250 | 6 => 125435160 | 7 => -402081540 | 8 => 813127700 | 9 => 518746150 | 10 => -239184180 | _ => 0
  | 10 => match j with | 0 => -280639290 | 1 => 789181536 | 2 => -1097258238 | 3 => -236883327 | 4 => 938962119 | 5 => 125435160 | 6 => -60634650 | 7 => 376601259 | 8 => -997056051 | 9 => -239184180 | 10 => 576310584 | _ => 0
  | _ => 0
private lemma hQeq_max_e_r3_012_001 : ∀ i j : Fin 11, evalPairs [(13125, w_max_e_46), (17486, w_max_e_47), (15027, w_max_e_48), (33497, w_max_e_49), (649134, w_max_e_50)] i.val j.val = Q_max_e_r3_012_001 i.val j.val := by decide +kernel
private lemma hQsym_max_e_r3_012_001 : ∀ i j : Fin 11, Q_max_e_r3_012_001 i.val j.val = Q_max_e_r3_012_001 j.val i.val := by decide +kernel
private def w_max_e_51 (i : Nat) : ℤ :=
  match i with
  | 0 => 40
  | 1 => 10
  | 2 => -18
  | 3 => -40
  | 4 => -10
  | 5 => 18
  | 7 => -13
  | 8 => 13
  | _ => 0
private def w_max_e_52 (i : Nat) : ℤ :=
  match i with
  | 1 => 23
  | 2 => -65
  | 4 => 23
  | 5 => -65
  | 6 => 80
  | 7 => 48
  | 8 => 48
  | 9 => -34
  | _ => 0
private def w_max_e_53 (i : Nat) : ℤ :=
  match i with
  | 0 => 35
  | 1 => 39
  | 2 => 80
  | 3 => -35
  | 4 => -39
  | 5 => -80
  | 7 => 25
  | 8 => -25
  | _ => 0
private def Q_max_e_r3_012_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 84954325 | 1 => 33415265 | 2 => 313280 | 3 => -84954325 | 4 => -33415265 | 5 => -313280 | 7 => -12967945 | 8 => 12967945 | _ => 0
  | 1 => match j with | 0 => 33415265 | 1 => 22903416 | 2 => 25137515 | 3 => -33415265 | 4 => -20940826 | 5 => -30683965 | 6 => 3413200 | 7 => 7503565 | 8 => -3407725 | 9 => -1450610 | _ => 0
  | 2 => match j with | 0 => 313280 | 1 => 25137515 | 2 => 95794059 | 3 => -313280 | 4 => -30683965 | 5 => -80119309 | 6 => -9646000 | 7 => 27578494 | 8 => -39153694 | 9 => 4099550 | _ => 0
  | 3 => match j with | 0 => -84954325 | 1 => -33415265 | 2 => -313280 | 3 => 84954325 | 4 => 33415265 | 5 => 313280 | 7 => 12967945 | 8 => -12967945 | _ => 0
  | 4 => match j with | 0 => -33415265 | 1 => -20940826 | 2 => -30683965 | 3 => 33415265 | 4 => 22903416 | 5 => 25137515 | 6 => 3413200 | 7 => -3407725 | 8 => 7503565 | 9 => -1450610 | _ => 0
  | 5 => match j with | 0 => -313280 | 1 => -30683965 | 2 => -80119309 | 3 => 313280 | 4 => 25137515 | 5 => 95794059 | 6 => -9646000 | 7 => -39153694 | 8 => 27578494 | 9 => 4099550 | _ => 0
  | 6 => match j with | 1 => 3413200 | 2 => -9646000 | 4 => 3413200 | 5 => -9646000 | 6 => 11872000 | 7 => 7123200 | 8 => 7123200 | 9 => -5045600 | _ => 0
  | 7 => match j with | 0 => -12967945 | 1 => 7503565 | 2 => 27578494 | 3 => 12967945 | 4 => -3407725 | 5 => -39153694 | 6 => 7123200 | 7 => 18947224 | 8 => -10399384 | 9 => -3027360 | _ => 0
  | 8 => match j with | 0 => 12967945 | 1 => -3407725 | 2 => -39153694 | 3 => -12967945 | 4 => 7503565 | 5 => 27578494 | 6 => 7123200 | 7 => -10399384 | 8 => 18947224 | 9 => -3027360 | _ => 0
  | 9 => match j with | 1 => -1450610 | 2 => 4099550 | 4 => -1450610 | 5 => 4099550 | 6 => -5045600 | 7 => -3027360 | 8 => -3027360 | 9 => 2144380 | _ => 0
  | _ => 0
private lemma hQeq_max_e_r3_012_011 : ∀ i j : Fin 10, evalPairs [(44291, w_max_e_51), (1855, w_max_e_52), (11501, w_max_e_53)] i.val j.val = Q_max_e_r3_012_011 i.val j.val := by decide +kernel
private lemma hQsym_max_e_r3_012_011 : ∀ i j : Fin 10, Q_max_e_r3_012_011 i.val j.val = Q_max_e_r3_012_011 j.val i.val := by decide +kernel
private def w_max_e_70 (i : Nat) : ℤ :=
  match i with
  | 0 => 30
  | 1 => 5
  | 2 => 32
  | 3 => -8
  | 4 => -51
  | 5 => -80
  | 6 => 3
  | 7 => 20
  | 8 => 50
  | _ => 0
private def Q_max_e_u2_one (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 220500 | 1 => 36750 | 2 => 235200 | 3 => -58800 | 4 => -374850 | 5 => -588000 | 6 => 22050 | 7 => 147000 | 8 => 367500 | _ => 0
  | 1 => match j with | 0 => 36750 | 1 => 6125 | 2 => 39200 | 3 => -9800 | 4 => -62475 | 5 => -98000 | 6 => 3675 | 7 => 24500 | 8 => 61250 | _ => 0
  | 2 => match j with | 0 => 235200 | 1 => 39200 | 2 => 250880 | 3 => -62720 | 4 => -399840 | 5 => -627200 | 6 => 23520 | 7 => 156800 | 8 => 392000 | _ => 0
  | 3 => match j with | 0 => -58800 | 1 => -9800 | 2 => -62720 | 3 => 15680 | 4 => 99960 | 5 => 156800 | 6 => -5880 | 7 => -39200 | 8 => -98000 | _ => 0
  | 4 => match j with | 0 => -374850 | 1 => -62475 | 2 => -399840 | 3 => 99960 | 4 => 637245 | 5 => 999600 | 6 => -37485 | 7 => -249900 | 8 => -624750 | _ => 0
  | 5 => match j with | 0 => -588000 | 1 => -98000 | 2 => -627200 | 3 => 156800 | 4 => 999600 | 5 => 1568000 | 6 => -58800 | 7 => -392000 | 8 => -980000 | _ => 0
  | 6 => match j with | 0 => 22050 | 1 => 3675 | 2 => 23520 | 3 => -5880 | 4 => -37485 | 5 => -58800 | 6 => 2205 | 7 => 14700 | 8 => 36750 | _ => 0
  | 7 => match j with | 0 => 147000 | 1 => 24500 | 2 => 156800 | 3 => -39200 | 4 => -249900 | 5 => -392000 | 6 => 14700 | 7 => 98000 | 8 => 245000 | _ => 0
  | 8 => match j with | 0 => 367500 | 1 => 61250 | 2 => 392000 | 3 => -98000 | 4 => -624750 | 5 => -980000 | 6 => 36750 | 7 => 245000 | 8 => 612500 | _ => 0
  | _ => 0
private lemma hQeq_max_e_u2_one : ∀ i j : Fin 9, evalPairs [(245, w_max_e_70)] i.val j.val = Q_max_e_u2_one i.val j.val := by decide +kernel
private lemma hQsym_max_e_u2_one : ∀ i j : Fin 9, Q_max_e_u2_one i.val j.val = Q_max_e_u2_one j.val i.val := by decide +kernel
private def coeff_max_e_cb00 (c2 c3 : Fin 3) (ac ad bc bd cd : Bool) : ℤ :=
  (match c2.val with | 0 => 0 | 1 => (match c3.val with | 0 => 0 | 1 => 0 | _ => (if ac then 0 else (if ad then (if bc then (if bd then 0 else (if cd then 0 else 77898228)) else 0) else (if bc then 0 else (if bd then (if cd then 856845777 else 0) else 0))))) | _ => 0)
private lemma hnn_max_e_cb00 : ∀ c2 c3 : Fin 3, ∀ ac ad bc bd cd : Bool, 0 ≤ coeff_max_e_cb00 c2 c3 ac ad bc bd cd := by decide +kernel
private def coeff_max_e_cb01 (c2 c3 : Fin 3) (ac ad bc bd cd : Bool) : ℤ :=
  (match c2.val with | 0 => (match c3.val with | 0 => (if ac then 0 else (if ad then 0 else (if bc then (if bd then (if cd then 0 else 1952849264) else 0) else 0))) | 1 => (if ac then 0 else (if ad then (if bc then (if bd then 0 else (if cd then 4509535482 else 0)) else 0) else (if bc then (if bd then 0 else (if cd then 0 else 4809141124)) else 0))) | _ => (if ac then 0 else (if ad then (if bc then (if bd then (if cd then 0 else 4639387636) else (if cd then 10000000000 else 0)) else (if bd then (if cd then 12891225 else 1395931351) else 0)) else (if bc then (if bd then (if cd then 0 else 944073417) else (if cd then 1753979438 else 7814028281)) else (if bd then (if cd then 8163666440 else 0) else (if cd then 133014267 else 0)))))) | 1 => 0 | _ => (match c3.val with | 0 => 0 | 1 => 0 | _ => (if ac then (if ad then (if bc then (if bd then (if cd then 0 else 37489626) else 0) else 0) else 0) else (if ad then 0 else (if bc then 0 else (if bd then (if cd then 0 else 2232558627) else 0))))))
private lemma hnn_max_e_cb01 : ∀ c2 c3 : Fin 3, ∀ ac ad bc bd cd : Bool, 0 ≤ coeff_max_e_cb01 c2 c3 ac ad bc bd cd := by decide +kernel
private def coeff_max_e_q0ab00 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => (if rae then (if rbe then 25924547 else 0) else (if rbe then 255298082 else 0)) | _ => 0)
private lemma hnn_max_e_q0ab00 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_max_e_q0ab00 re rae rbe := by decide +kernel
private def coeff_max_e_q0ab01 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => 0 | _ => (if rae then (if rbe then 713896478 else 0) else (if rbe then 326643288 else 0)))
private lemma hnn_max_e_q0ab01 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_max_e_q0ab01 re rae rbe := by decide +kernel
private def coeff_max_e_q3aab00 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => (if rae then (if rbe then 24653499 else 0) else 0) | _ => 0)
private lemma hnn_max_e_q3aab00 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_max_e_q3aab00 re rae rbe := by decide +kernel
private def coeff_max_e_q3aab01 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => (if rae then 0 else (if rbe then 0 else 600007)) | 1 => 0 | _ => 0)
private lemma hnn_max_e_q3aab01 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_max_e_q3aab01 re rae rbe := by decide +kernel
private def c_max_e_de00s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_max_e_r3_000_000 g +
  t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_max_e_r3_001_000 g +
  t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_max_e_r3_001_001 g +
  t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_max_e_r3_001_011 g
private def c_max_e_de00a (_g : CG5) : ℤ := 0
private def c_max_e_de01s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_max_e_r3_012_000 g +
  t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_max_e_r3_012_001 g +
  t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_max_e_r3_012_011 g
private def c_max_e_de01a (_g : CG5) : ℤ := 0
private def c_max_e_cd00s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_max_e_cb_r2_00 g +
  t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_max_e_deg_r2_00_0 g +
  t_q0_ab_tree 0 coeff_max_e_q0ab00 g +
  t_q3a_ab_tree 0 coeff_max_e_q3aab00 g
private def c_max_e_cd00a (g : CG5) : ℤ :=
  t_cb_tree 0 coeff_max_e_cb00 g
private def c_max_e_cd01s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_max_e_cb_r2_01 g +
  t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_max_e_deg_r2_01_0 g +
  t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_max_e_deg_r2_01_1 g +
  t_q0_ab_tree 1 coeff_max_e_q0ab01 g +
  t_q3a_ab_tree 1 coeff_max_e_q3aab01 g
private def c_max_e_cd01a (g : CG5) : ℤ :=
  t_cb_tree 1 coeff_max_e_cb01 g
private lemma c_max_e_de00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_max_e_de00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_max_e_de00s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_max_e_de00s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_max_e_de00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_max_e_de00a x = 0 := by
  rfl
private lemma c_max_e_de01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_max_e_de01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_max_e_de01s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_max_e_de01s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_max_e_de01a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_max_e_de01a x = 0 := by
  rfl
private lemma c_max_e_cd00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_max_e_cd00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_max_e_cd00s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_max_e_cd00s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_max_e_cd00a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_max_e_cd00a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_max_e_cd00a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_max_e_cd00a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_max_e_cd01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_max_e_cd01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_max_e_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_max_e_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_max_e_cd01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_max_e_cd01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_max_e_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_max_e_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_max_e_de00s_sym (x : CG5) : c_max_e_de00s (swap34CG5 x) = c_max_e_de00s x := by
  dsimp only [c_max_e_de00s]
  have hs_0 : t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_max_e_r3_000_000 (swap34CG5 x) = t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_max_e_r3_000_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_max_e_r3_000_000 ⟨_, idx_r3_000_000_lt _ _ _ _⟩ ⟨_, idx_r3_000_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_max_e_r3_001_000 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_max_e_r3_001_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_max_e_r3_001_000 ⟨_, idx_r3_001_000_lt _ _ _ _⟩ ⟨_, idx_r3_001_000_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_max_e_r3_001_001 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_max_e_r3_001_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_max_e_r3_001_001 ⟨_, idx_r3_001_001_lt _ _ _ _⟩ ⟨_, idx_r3_001_001_lt _ _ _ _⟩
    · rfl
  have hs_3 : t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_max_e_r3_001_011 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_max_e_r3_001_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_max_e_r3_001_011 ⟨_, idx_r3_001_011_lt _ _ _ _⟩ ⟨_, idx_r3_001_011_lt _ _ _ _⟩
    · rfl
  rw [hs_0, hs_1, hs_2, hs_3]
private lemma c_max_e_de01s_sym (x : CG5) : c_max_e_de01s (swap34CG5 x) = c_max_e_de01s x := by
  dsimp only [c_max_e_de01s]
  have hs_0 : t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_max_e_r3_012_000 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_max_e_r3_012_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_max_e_r3_012_000 ⟨_, idx_r3_012_000_lt _ _ _ _⟩ ⟨_, idx_r3_012_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_max_e_r3_012_001 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_max_e_r3_012_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_max_e_r3_012_001 ⟨_, idx_r3_012_001_lt _ _ _ _⟩ ⟨_, idx_r3_012_001_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_max_e_r3_012_011 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_max_e_r3_012_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_max_e_r3_012_011 ⟨_, idx_r3_012_011_lt _ _ _ _⟩ ⟨_, idx_r3_012_011_lt _ _ _ _⟩
    · rfl
  rw [hs_0, hs_1, hs_2]
private lemma c_max_e_cd00s_sym (x : CG5) : c_max_e_cd00s (swap23CG5 x) = c_max_e_cd00s x := by
  dsimp only [c_max_e_cd00s]
  have hs_0 : t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_max_e_cb_r2_00 (swap23CG5 x) = t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_max_e_cb_r2_00 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_max_e_cb_r2_00 ⟨_, idx_cb_r2_00_lt _ _ _⟩ ⟨_, idx_cb_r2_00_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_max_e_deg_r2_00_0 (swap23CG5 x) = t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_max_e_deg_r2_00_0 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_max_e_deg_r2_00_0 ⟨_, idx_deg_r2_00_0_lt _ _ _⟩ ⟨_, idx_deg_r2_00_0_lt _ _ _⟩)
  have hs_2 : t_q0_ab_tree 0 coeff_max_e_q0ab00 (swap23CG5 x) = t_q0_ab_tree 0 coeff_max_e_q0ab00 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_3 : t_q3a_ab_tree 0 coeff_max_e_q3aab00 (swap23CG5 x) = t_q3a_ab_tree 0 coeff_max_e_q3aab00 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3]
private lemma c_max_e_cd01s_sym (x : CG5) : c_max_e_cd01s (swap23CG5 x) = c_max_e_cd01s x := by
  dsimp only [c_max_e_cd01s]
  have hs_0 : t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_max_e_cb_r2_01 (swap23CG5 x) = t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_max_e_cb_r2_01 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_max_e_cb_r2_01 ⟨_, idx_cb_r2_01_lt _ _ _⟩ ⟨_, idx_cb_r2_01_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_max_e_deg_r2_01_0 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_max_e_deg_r2_01_0 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_max_e_deg_r2_01_0 ⟨_, idx_deg_r2_01_0_lt _ _ _⟩ ⟨_, idx_deg_r2_01_0_lt _ _ _⟩)
  have hs_2 : t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_max_e_deg_r2_01_1 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_max_e_deg_r2_01_1 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_max_e_deg_r2_01_1 ⟨_, idx_deg_r2_01_1_lt _ _ _⟩ ⟨_, idx_deg_r2_01_1_lt _ _ _⟩)
  have hs_3 : t_q0_ab_tree 1 coeff_max_e_q0ab01 (swap23CG5 x) = t_q0_ab_tree 1 coeff_max_e_q0ab01 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_4 : t_q3a_ab_tree 1 coeff_max_e_q3aab01 (swap23CG5 x) = t_q3a_ab_tree 1 coeff_max_e_q3aab01 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private def cert_max_e (g : CG5) : ℤ :=
  (3644454 : ℤ) * t_e_ge 4 25 g + t_sos_u2_one_mat Q_max_e_u2_one g + t_sos_r1_0_mat Q_max_e_r1_0 g + (0 : ℤ) + ((c_max_e_de00s g + c_max_e_de00a g) + (c_max_e_de01s g + c_max_e_de01a g)) + ((c_max_e_cd00s g + c_max_e_cd00a g) + (c_max_e_cd01s g + c_max_e_cd01a g))
private def symFast_max_e (g : CG5) : ℤ :=
  (3644454 : ℤ) * (72 * eCount g * 25 - 1440 * 4) + sum_u2_fast Q_max_e_u2_one g + sum_r1_fast Q_max_e_r1_0 g + (0 : ℤ) + sum_de_fast c_max_e_de00s c_max_e_de00a c_max_e_de01s c_max_e_de01a g + sum_cd_fast c_max_e_cd00s c_max_e_cd00a c_max_e_cd01s c_max_e_cd01a g
private lemma symEval720_cert_max_e_eq (g : CG5) : symEval720 cert_max_e g = symFast_max_e g := by
  unfold cert_max_e symFast_max_e
  rw [symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_const_mul, symEval720_zero]
  rw [symEval720_t_e_ge 4 25 g, symEval720_u2_mat Q_max_e_u2_one hQsym_max_e_u2_one g, symEval720_r1_mat Q_max_e_r1_0 hQsym_max_e_r1_0 g, symEval720_de_fast c_max_e_de00s c_max_e_de00a c_max_e_de01s c_max_e_de01a c_max_e_de00s_zero c_max_e_de00a_zero c_max_e_de01s_zero c_max_e_de01a_zero c_max_e_de00s_sym c_max_e_de01s_sym g, symEval720_cd_fast c_max_e_cd00s c_max_e_cd00a c_max_e_cd01s c_max_e_cd01a c_max_e_cd00s_zero c_max_e_cd00a_zero c_max_e_cd01s_zero c_max_e_cd01a_zero c_max_e_cd00s_sym c_max_e_cd01s_sym g]
private lemma cert_max_e_neg_0 : ∀ i : Fin 10, symFast_max_e (canon71 i.val) < 0 := by decide +kernel
private lemma cert_max_e_neg_1 : ∀ i : Fin 10, symFast_max_e (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_max_e_neg_2 : ∀ i : Fin 10, symFast_max_e (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_max_e_neg_3 : ∀ i : Fin 10, symFast_max_e (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_max_e_neg_4 : ∀ i : Fin 10, symFast_max_e (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_max_e_neg_5 : ∀ i : Fin 10, symFast_max_e (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_max_e_neg_6 : ∀ i : Fin 11, symFast_max_e (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_max_e_neg : ∀ k : Fin 71, symEval720 cert_max_e (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_max_e (canon71 n) < 0) cert_max_e_neg_0 cert_max_e_neg_1 cert_max_e_neg_2 cert_max_e_neg_3 cert_max_e_neg_4 cert_max_e_neg_5 cert_max_e_neg_6
  intro k; rw [symEval720_cert_max_e_eq]; exact h k

private lemma caseB_3col_edge_lt_4_25 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ)) :
    25 * H.edgeSet.ncard < 4 * Fintype.card V ^ 2 := by
  classical
  by_contra hge; push Not at hge
  have he_ge : (4 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ (25 : ℤ) * (H.edgeSet.ncard : ℤ) := by exact_mod_cast hge
  refine flag5_3col_refute H hTF hn col hcol cert_max_e cert_max_e_neg (fun π => ?_)
  set col' : V → Fin 3 := π ∘ col
  dsimp only [cert_max_e]
  have h_e : 0 ≤ ∑ v : Fin 5 → V, (3644454 : ℤ) * t_e_ge 4 25 (maskCG5 H col' v) := by
    exact sum_const_mul_nonneg (c := (3644454 : ℤ)) (by norm_num) (sum_t_e_ge_nonneg H col' 4 25 he_ge)
  have h_u2 : 0 ≤ ∑ v : Fin 5 → V, t_sos_u2_one_mat Q_max_e_u2_one (maskCG5 H col' v) := by
    have h := sum_t_sos_u2_one_list_nonneg H col' [(245, w_max_e_70)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num)
    simpa only [t_sos_u2_one_mat_eq [(245, w_max_e_70)] Q_max_e_u2_one hQeq_max_e_u2_one] using h
  have h_r1 : 0 ≤ ∑ v : Fin 5 → V, t_sos_r1_0_mat Q_max_e_r1_0 (maskCG5 H col' v) := by
    have h := sum_t_sos_r1_0_list_nonneg H col' [(64, w_max_e_23), (615, w_max_e_24), (260, w_max_e_25), (64, w_max_e_26), (11722, w_max_e_27), (17860, w_max_e_28), (30505, w_max_e_29), (44477, w_max_e_30), (148800, w_max_e_31)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    simpa only [t_sos_r1_0_mat_eq [(64, w_max_e_23), (615, w_max_e_24), (260, w_max_e_25), (64, w_max_e_26), (11722, w_max_e_27), (17860, w_max_e_28), (30505, w_max_e_29), (44477, w_max_e_30), (148800, w_max_e_31)] Q_max_e_r1_0 hQeq_max_e_r1_0] using h
  have h_fl : 0 ≤ ∑ v : Fin 5 → V, (0 : ℤ) := by
    exact sum_zero_nonneg
  have h_de00s : 0 ≤ ∑ v : Fin 5 → V, c_max_e_de00s (maskCG5 H col' v) := by
    dsimp only [c_max_e_de00s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 0 false false false idx_r3_000_000 [(1207, w_max_e_32)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num); simpa only [t_sos_r3_mat_eq 0 0 0 false false false 17 idx_r3_000_000 idx_r3_000_000_lt [(1207, w_max_e_32)] Q_max_e_r3_000_000 hQeq_max_e_r3_000_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false false idx_r3_001_000 [(2443, w_max_e_33), (4472, w_max_e_34), (451919, w_max_e_35), (723995, w_max_e_36)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false false 14 idx_r3_001_000 idx_r3_001_000_lt [(2443, w_max_e_33), (4472, w_max_e_34), (451919, w_max_e_35), (723995, w_max_e_36)] Q_max_e_r3_001_000 hQeq_max_e_r3_001_000] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false true idx_r3_001_001 [(267, w_max_e_37), (16992, w_max_e_38), (666532, w_max_e_39), (2613859, w_max_e_40)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false true 12 idx_r3_001_001 idx_r3_001_001_lt [(267, w_max_e_37), (16992, w_max_e_38), (666532, w_max_e_39), (2613859, w_max_e_40)] Q_max_e_r3_001_001 hQeq_max_e_r3_001_001] using h)
    have hs_3 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false true true idx_r3_001_011 [(2900, w_max_e_41)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false true true 11 idx_r3_001_011 idx_r3_001_011_lt [(2900, w_max_e_41)] Q_max_e_r3_001_011 hQeq_max_e_r3_001_011] using h)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3
  have h_de00a : 0 ≤ ∑ v : Fin 5 → V, c_max_e_de00a (maskCG5 H col' v) := by
    exact sum_zero_nonneg
  have h_de01s : 0 ≤ ∑ v : Fin 5 → V, c_max_e_de01s (maskCG5 H col' v) := by
    dsimp only [c_max_e_de01s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false false idx_r3_012_000 [(12980, w_max_e_42), (1984, w_max_e_43), (145554, w_max_e_44), (2675511, w_max_e_45)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false false 12 idx_r3_012_000 idx_r3_012_000_lt [(12980, w_max_e_42), (1984, w_max_e_43), (145554, w_max_e_44), (2675511, w_max_e_45)] Q_max_e_r3_012_000 hQeq_max_e_r3_012_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false true idx_r3_012_001 [(13125, w_max_e_46), (17486, w_max_e_47), (15027, w_max_e_48), (33497, w_max_e_49), (649134, w_max_e_50)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false true 11 idx_r3_012_001 idx_r3_012_001_lt [(13125, w_max_e_46), (17486, w_max_e_47), (15027, w_max_e_48), (33497, w_max_e_49), (649134, w_max_e_50)] Q_max_e_r3_012_001 hQeq_max_e_r3_012_001] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false true true idx_r3_012_011 [(44291, w_max_e_51), (1855, w_max_e_52), (11501, w_max_e_53)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false true true 10 idx_r3_012_011 idx_r3_012_011_lt [(44291, w_max_e_51), (1855, w_max_e_52), (11501, w_max_e_53)] Q_max_e_r3_012_011 hQeq_max_e_r3_012_011] using h)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (hs_0) hs_1) hs_2
  have h_de01a : 0 ≤ ∑ v : Fin 5 → V, c_max_e_de01a (maskCG5 H col' v) := by
    exact sum_zero_nonneg
  have h_cd00s : 0 ≤ ∑ v : Fin 5 → V, c_max_e_cd00s (maskCG5 H col' v) := by
    dsimp only [c_max_e_cd00s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 0 idx_cb_r2_00 [(590, w_max_e_54), (5550, w_max_e_55), (759890557, w_max_e_56)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_cb_r2_mat_eq 0 0 9 idx_cb_r2_00 idx_cb_r2_00_lt [(590, w_max_e_54), (5550, w_max_e_55), (759890557, w_max_e_56)] Q_max_e_cb_r2_00 hQeq_max_e_cb_r2_00] using h)
    have hs_1 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 0 false idx_deg_r2_00_0 [(990, w_max_e_61), (56225, w_max_e_62)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 0 false 9 idx_deg_r2_00_0 idx_deg_r2_00_0_lt [(990, w_max_e_61), (56225, w_max_e_62)] Q_max_e_deg_r2_00_0 hQeq_max_e_deg_r2_00_0] using h)
    have hs_2 := sum_t_q0_ab_tree_nonneg H col' hCaseB hQ0 0 coeff_max_e_q0ab00 hnn_max_e_q0ab00
    have hs_3 := sum_t_q3a_ab_tree_nonneg H col' hCaseB hQ3a 0 coeff_max_e_q3aab00 hnn_max_e_q3aab00
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3
  have h_cd00a : 0 ≤ ∑ v : Fin 5 → V, c_max_e_cd00a (maskCG5 H col' v) := by
    dsimp only [c_max_e_cd00a]
    have hs_0 := sum_t_cb_tree_nonneg H col' hCaseB 0 coeff_max_e_cb00 hnn_max_e_cb00
    exact hs_0
  have h_cd01s : 0 ≤ ∑ v : Fin 5 → V, c_max_e_cd01s (maskCG5 H col' v) := by
    dsimp only [c_max_e_cd01s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 1 idx_cb_r2_01 [(648, w_max_e_57), (46478, w_max_e_58), (61288, w_max_e_59), (483737, w_max_e_60)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_cb_r2_mat_eq 0 1 8 idx_cb_r2_01 idx_cb_r2_01_lt [(648, w_max_e_57), (46478, w_max_e_58), (61288, w_max_e_59), (483737, w_max_e_60)] Q_max_e_cb_r2_01 hQeq_max_e_cb_r2_01] using h)
    have hs_1 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 false idx_deg_r2_01_0 [(1096, w_max_e_63), (140, w_max_e_64), (1381, w_max_e_65), (88072, w_max_e_66)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 false 8 idx_deg_r2_01_0 idx_deg_r2_01_0_lt [(1096, w_max_e_63), (140, w_max_e_64), (1381, w_max_e_65), (88072, w_max_e_66)] Q_max_e_deg_r2_01_0 hQeq_max_e_deg_r2_01_0] using h)
    have hs_2 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 true idx_deg_r2_01_1 [(249, w_max_e_67), (108035, w_max_e_68), (147777, w_max_e_69)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 true 7 idx_deg_r2_01_1 idx_deg_r2_01_1_lt [(249, w_max_e_67), (108035, w_max_e_68), (147777, w_max_e_69)] Q_max_e_deg_r2_01_1 hQeq_max_e_deg_r2_01_1] using h)
    have hs_3 := sum_t_q0_ab_tree_nonneg H col' hCaseB hQ0 1 coeff_max_e_q0ab01 hnn_max_e_q0ab01
    have hs_4 := sum_t_q3a_ab_tree_nonneg H col' hCaseB hQ3a 1 coeff_max_e_q3aab01 hnn_max_e_q3aab01
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3) hs_4
  have h_cd01a : 0 ≤ ∑ v : Fin 5 → V, c_max_e_cd01a (maskCG5 H col' v) := by
    dsimp only [c_max_e_cd01a]
    have hs_0 := sum_t_cb_tree_nonneg H col' hCaseB 1 coeff_max_e_cb01 hnn_max_e_cb01
    exact hs_0
  simp only [Finset.sum_add_distrib]
  linarith

/- ### Certificate `min_deg` (69 terms, max_val = -62064 < 0) -/
private def w_min_deg_57 (i : Nat) : ℤ :=
  match i with
  | 0 => 6
  | 1 => -4
  | 4 => -3
  | 5 => -4
  | 8 => -3
  | _ => 0
private def w_min_deg_58 (i : Nat) : ℤ :=
  match i with
  | 2 => 12
  | 3 => 12
  | 4 => -1
  | 6 => -12
  | 7 => -12
  | 8 => 1
  | _ => 0
private def w_min_deg_59 (i : Nat) : ℤ :=
  match i with
  | 2 => 1
  | 3 => -1
  | 6 => -1
  | 7 => 1
  | _ => 0
private def w_min_deg_60 (i : Nat) : ℤ :=
  match i with
  | 2 => 1
  | 3 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
private def Q_min_deg_cb_r2_00 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 17784 | 1 => -11856 | 4 => -8892 | 5 => -11856 | 8 => -8892 | _ => 0
  | 1 => match j with | 0 => -11856 | 1 => 7904 | 4 => 5928 | 5 => 7904 | 8 => 5928 | _ => 0
  | 2 => match j with | 2 => 8342792 | 3 => 6023330 | 4 => -502920 | 6 => -6046750 | 7 => -3727288 | 8 => 502920 | _ => 0
  | 3 => match j with | 2 => 6023330 | 3 => 8342792 | 4 => -502920 | 6 => -3727288 | 7 => -6046750 | 8 => 502920 | _ => 0
  | 4 => match j with | 0 => -8892 | 1 => 5928 | 2 => -502920 | 3 => -502920 | 4 => 46356 | 5 => 5928 | 6 => 502920 | 7 => 502920 | 8 => -37464 | _ => 0
  | 5 => match j with | 0 => -11856 | 1 => 7904 | 4 => 5928 | 5 => 7904 | 8 => 5928 | _ => 0
  | 6 => match j with | 2 => -6046750 | 3 => -3727288 | 4 => 502920 | 6 => 8342792 | 7 => 6023330 | 8 => -502920 | _ => 0
  | 7 => match j with | 2 => -3727288 | 3 => -6046750 | 4 => 502920 | 6 => 6023330 | 7 => 8342792 | 8 => -502920 | _ => 0
  | 8 => match j with | 0 => -8892 | 1 => 5928 | 2 => 502920 | 3 => 502920 | 4 => -37464 | 5 => 5928 | 6 => -502920 | 7 => -502920 | 8 => 46356 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_cb_r2_00 : ∀ i j : Fin 9, evalPairs [(494, w_min_deg_57), (41910, w_min_deg_58), (1159731, w_min_deg_59), (1148021, w_min_deg_60)] i.val j.val = Q_min_deg_cb_r2_00 i.val j.val := by decide +kernel
private lemma hQsym_min_deg_cb_r2_00 : ∀ i j : Fin 9, Q_min_deg_cb_r2_00 i.val j.val = Q_min_deg_cb_r2_00 j.val i.val := by decide +kernel
private def w_min_deg_61 (i : Nat) : ℤ :=
  match i with
  | 0 => 1
  | 2 => 1
  | 7 => -12
  | _ => 0
private def w_min_deg_62 (i : Nat) : ℤ :=
  match i with
  | 0 => 3
  | 1 => 5
  | 2 => -3
  | 3 => -5
  | 5 => -12
  | 6 => 12
  | _ => 0
private def w_min_deg_63 (i : Nat) : ℤ :=
  match i with
  | 1 => 3
  | 3 => 3
  | 4 => 7
  | 5 => -12
  | 6 => -12
  | _ => 0
private def w_min_deg_64 (i : Nat) : ℤ :=
  match i with
  | 1 => 3
  | 3 => 3
  | 4 => 12
  | 5 => 4
  | 6 => 4
  | _ => 0
private def w_min_deg_65 (i : Nat) : ℤ :=
  match i with
  | 0 => 1
  | 1 => -12
  | 2 => -1
  | 3 => 12
  | 5 => -4
  | 6 => 4
  | _ => 0
private def Q_min_deg_cb_r2_01 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 137103 | 1 => -1499637 | 2 => -122533 | 3 => 1499637 | 5 => -519272 | 6 => 519272 | 7 => -87420 | _ => 0
  | 1 => match j with | 0 => -1499637 | 1 => 18698192 | 2 => 1499637 | 3 => -17487026 | 4 => 1866687 | 5 => 5027928 | 6 => -6969168 | _ => 0
  | 2 => match j with | 0 => -122533 | 1 => 1499637 | 2 => 137103 | 3 => -1499637 | 5 => 519272 | 6 => -519272 | 7 => -87420 | _ => 0
  | 3 => match j with | 0 => 1499637 | 1 => -17487026 | 2 => -1499637 | 3 => 18698192 | 4 => 1866687 | 5 => -6969168 | 6 => 5027928 | _ => 0
  | 4 => match j with | 1 => 1866687 | 3 => 1866687 | 4 => 6170243 | 5 => -1659900 | 6 => -1659900 | _ => 0
  | 5 => match j with | 0 => -519272 | 1 => 5027928 | 2 => 519272 | 3 => -6969168 | 4 => -1659900 | 5 => 7895184 | 6 => 3741008 | _ => 0
  | 6 => match j with | 0 => 519272 | 1 => -6969168 | 2 => -519272 | 3 => 5027928 | 4 => -1659900 | 5 => 3741008 | 6 => 7895184 | _ => 0
  | 7 => match j with | 0 => -87420 | 2 => -87420 | 7 => 1049040 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_cb_r2_01 : ∀ i j : Fin 8, evalPairs [(7285, w_min_deg_61), (473, w_min_deg_62), (37043, w_min_deg_63), (30244, w_min_deg_64), (125561, w_min_deg_65)] i.val j.val = Q_min_deg_cb_r2_01 i.val j.val := by decide +kernel
private lemma hQsym_min_deg_cb_r2_01 : ∀ i j : Fin 8, Q_min_deg_cb_r2_01 i.val j.val = Q_min_deg_cb_r2_01 j.val i.val := by decide +kernel
private def w_min_deg_66 (i : Nat) : ℤ :=
  match i with
  | 0 => 1
  | 1 => 12
  | 2 => -2
  | 3 => -6
  | 4 => -2
  | 5 => 12
  | 6 => -3
  | 7 => -10
  | _ => 0
private def Q_min_deg_deg_r2_01_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 4336 | 1 => 52032 | 2 => -8672 | 3 => -26016 | 4 => -8672 | 5 => 52032 | 6 => -13008 | 7 => -43360 | _ => 0
  | 1 => match j with | 0 => 52032 | 1 => 624384 | 2 => -104064 | 3 => -312192 | 4 => -104064 | 5 => 624384 | 6 => -156096 | 7 => -520320 | _ => 0
  | 2 => match j with | 0 => -8672 | 1 => -104064 | 2 => 17344 | 3 => 52032 | 4 => 17344 | 5 => -104064 | 6 => 26016 | 7 => 86720 | _ => 0
  | 3 => match j with | 0 => -26016 | 1 => -312192 | 2 => 52032 | 3 => 156096 | 4 => 52032 | 5 => -312192 | 6 => 78048 | 7 => 260160 | _ => 0
  | 4 => match j with | 0 => -8672 | 1 => -104064 | 2 => 17344 | 3 => 52032 | 4 => 17344 | 5 => -104064 | 6 => 26016 | 7 => 86720 | _ => 0
  | 5 => match j with | 0 => 52032 | 1 => 624384 | 2 => -104064 | 3 => -312192 | 4 => -104064 | 5 => 624384 | 6 => -156096 | 7 => -520320 | _ => 0
  | 6 => match j with | 0 => -13008 | 1 => -156096 | 2 => 26016 | 3 => 78048 | 4 => 26016 | 5 => -156096 | 6 => 39024 | 7 => 130080 | _ => 0
  | 7 => match j with | 0 => -43360 | 1 => -520320 | 2 => 86720 | 3 => 260160 | 4 => 86720 | 5 => -520320 | 6 => 130080 | 7 => 433600 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_deg_r2_01_0 : ∀ i j : Fin 8, evalPairs [(4336, w_min_deg_66)] i.val j.val = Q_min_deg_deg_r2_01_0 i.val j.val := by decide +kernel
private lemma hQsym_min_deg_deg_r2_01_0 : ∀ i j : Fin 8, Q_min_deg_deg_r2_01_0 i.val j.val = Q_min_deg_deg_r2_01_0 j.val i.val := by decide +kernel
private def w_min_deg_67 (i : Nat) : ℤ :=
  match i with
  | 0 => 8
  | 1 => -3
  | 2 => 6
  | 3 => -10
  | 4 => 12
  | 5 => -2
  | 6 => -4
  | _ => 0
private def Q_min_deg_deg_r2_01_1 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 1843776 | 1 => -691416 | 2 => 1382832 | 3 => -2304720 | 4 => 2765664 | 5 => -460944 | 6 => -921888 | _ => 0
  | 1 => match j with | 0 => -691416 | 1 => 259281 | 2 => -518562 | 3 => 864270 | 4 => -1037124 | 5 => 172854 | 6 => 345708 | _ => 0
  | 2 => match j with | 0 => 1382832 | 1 => -518562 | 2 => 1037124 | 3 => -1728540 | 4 => 2074248 | 5 => -345708 | 6 => -691416 | _ => 0
  | 3 => match j with | 0 => -2304720 | 1 => 864270 | 2 => -1728540 | 3 => 2880900 | 4 => -3457080 | 5 => 576180 | 6 => 1152360 | _ => 0
  | 4 => match j with | 0 => 2765664 | 1 => -1037124 | 2 => 2074248 | 3 => -3457080 | 4 => 4148496 | 5 => -691416 | 6 => -1382832 | _ => 0
  | 5 => match j with | 0 => -460944 | 1 => 172854 | 2 => -345708 | 3 => 576180 | 4 => -691416 | 5 => 115236 | 6 => 230472 | _ => 0
  | 6 => match j with | 0 => -921888 | 1 => 345708 | 2 => -691416 | 3 => 1152360 | 4 => -1382832 | 5 => 230472 | 6 => 460944 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_deg_r2_01_1 : ∀ i j : Fin 7, evalPairs [(28809, w_min_deg_67)] i.val j.val = Q_min_deg_deg_r2_01_1 i.val j.val := by decide +kernel
private lemma hQsym_min_deg_deg_r2_01_1 : ∀ i j : Fin 7, Q_min_deg_deg_r2_01_1 i.val j.val = Q_min_deg_deg_r2_01_1 j.val i.val := by decide +kernel
private def w_min_deg_34 (i : Nat) : ℤ :=
  match i with
  | 1 => 1
  | 2 => -3
  | 3 => 7
  | 4 => 1
  | 5 => 1
  | 6 => -3
  | 7 => 7
  | 8 => 1
  | 9 => -2
  | 10 => -3
  | 11 => -4
  | 12 => -6
  | 13 => 12
  | 14 => 4
  | 15 => -5
  | 16 => 4
  | 17 => -5
  | 18 => 8
  | 19 => -2
  | 20 => -3
  | 21 => -4
  | _ => 0
private def w_min_deg_35 (i : Nat) : ℤ :=
  match i with
  | 1 => 12
  | 3 => -4
  | 4 => -7
  | 5 => -12
  | 7 => 4
  | 8 => 7
  | 9 => -5
  | 10 => -3
  | 11 => 8
  | 14 => -7
  | 15 => -5
  | 16 => 7
  | 17 => 5
  | 19 => 5
  | 20 => 3
  | 21 => -8
  | _ => 0
private def w_min_deg_36 (i : Nat) : ℤ :=
  match i with
  | 1 => 7
  | 2 => -9
  | 3 => -2
  | 4 => 8
  | 5 => -7
  | 6 => 9
  | 7 => 2
  | 8 => -8
  | 9 => 7
  | 10 => -5
  | 11 => -5
  | 14 => 5
  | 15 => -12
  | 16 => -5
  | 17 => 12
  | 19 => -7
  | 20 => 5
  | 21 => 5
  | _ => 0
private def w_min_deg_37 (i : Nat) : ℤ :=
  match i with
  | 1 => 2
  | 2 => 12
  | 3 => 5
  | 4 => 5
  | 5 => -2
  | 6 => -12
  | 7 => -5
  | 8 => -5
  | 9 => -4
  | 10 => -9
  | 11 => -12
  | 14 => -9
  | 15 => -2
  | 16 => 9
  | 17 => 2
  | 19 => 4
  | 20 => 9
  | 21 => 12
  | _ => 0
private def w_min_deg_38 (i : Nat) : ℤ :=
  match i with
  | 0 => 2
  | 1 => 2
  | 2 => -2
  | 3 => -10
  | 4 => 9
  | 5 => 2
  | 6 => -2
  | 7 => -10
  | 8 => 9
  | 10 => 10
  | 11 => -7
  | 12 => -9
  | 13 => 1
  | 14 => 11
  | 15 => -6
  | 16 => 11
  | 17 => -6
  | 18 => -12
  | 20 => 10
  | 21 => -7
  | _ => 0
private def w_min_deg_39 (i : Nat) : ℤ :=
  match i with
  | 0 => 2
  | 1 => -1
  | 3 => -4
  | 4 => 8
  | 5 => -1
  | 7 => -4
  | 8 => 8
  | 10 => -11
  | 11 => -12
  | 12 => 9
  | 13 => 10
  | 14 => -2
  | 15 => 12
  | 16 => -2
  | 17 => 12
  | 18 => -6
  | 20 => -11
  | 21 => -12
  | _ => 0
private def Q_min_deg_r1_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 88212 | 1 => 9234 | 2 => -35560 | 3 => -283104 | 4 => 370628 | 5 => 9234 | 6 => -35560 | 7 => -283104 | 8 => 370628 | 10 => -111786 | 11 => -440372 | 12 => 76914 | 13 => 281040 | 14 => 142928 | 15 => 209232 | 16 => 142928 | 17 => 209232 | 18 => -371316 | 20 => -111786 | 21 => -440372 | _ => 0
  | 1 => match j with | 0 => 9234 | 1 => 58589 | 2 => -28954 | 3 => -120808 | 4 => 56076 | 5 => 39741 | 6 => -44818 | 7 => -123300 | 8 => 54240 | 9 => -5848 | 10 => 311945 | 11 => 26444 | 12 => -281139 | 13 => -108546 | 14 => 213448 | 15 => -272938 | 16 => 233900 | 17 => -260754 | 18 => -130846 | 19 => 4080 | 20 => 330589 | 21 => 37012 | _ => 0
  | 2 => match j with | 0 => -35560 | 1 => -28954 | 2 => 96310 | 3 => 191858 | 4 => -139806 | 5 => -44818 | 6 => -17234 | 7 => 145178 | 8 => -182886 | 9 => -16992 | 10 => -214286 | 11 => 75512 | 12 => 167976 | 13 => -33692 | 14 => -243148 | 15 => 106278 | 16 => -158620 | 17 => 120342 | 18 => 202752 | 19 => 22296 | 20 => -133358 | 21 => 184016 | _ => 0
  | 3 => match j with | 0 => -283104 | 1 => -120808 | 2 => 191858 | 3 => 1131689 | 4 => -1207623 | 5 => -123300 | 6 => 145178 | 7 => 1110843 | 8 => -1228821 | 9 => -13168 | 10 => -335569 | 11 => 1217432 | 12 => 307668 | 13 => -578292 | 14 => -876311 | 15 => -116284 | 16 => -844129 | 17 => -111504 | 18 => 1407464 | 19 => 792 | 20 => -302651 | 21 => 1266064 | _ => 0
  | 4 => match j with | 0 => 370628 | 1 => 56076 | 2 => -139806 | 3 => -1207623 | 4 => 1576171 | 5 => 54240 | 6 => -182886 | 7 => -1228821 | 8 => 1549757 | 9 => -5744 | 10 => -376597 | 11 => -1851954 | 12 => 224994 | 13 => 1138354 | 14 => 657187 | 15 => 777308 | 16 => 685353 | 17 => 785448 | 18 => -1588408 | 19 => 3976 | 20 => -342543 | 21 => -1799018 | _ => 0
  | 5 => match j with | 0 => 9234 | 1 => 39741 | 2 => -44818 | 3 => -123300 | 4 => 54240 | 5 => 58589 | 6 => -28954 | 7 => -120808 | 8 => 56076 | 9 => 4080 | 10 => 330589 | 11 => 37012 | 12 => -281139 | 13 => -108546 | 14 => 233900 | 15 => -260754 | 16 => 213448 | 17 => -272938 | 18 => -130846 | 19 => -5848 | 20 => 311945 | 21 => 26444 | _ => 0
  | 6 => match j with | 0 => -35560 | 1 => -44818 | 2 => -17234 | 3 => 145178 | 4 => -182886 | 5 => -28954 | 6 => 96310 | 7 => 191858 | 8 => -139806 | 9 => 22296 | 10 => -133358 | 11 => 184016 | 12 => 167976 | 13 => -33692 | 14 => -158620 | 15 => 120342 | 16 => -243148 | 17 => 106278 | 18 => 202752 | 19 => -16992 | 20 => -214286 | 21 => 75512 | _ => 0
  | 7 => match j with | 0 => -283104 | 1 => -123300 | 2 => 145178 | 3 => 1110843 | 4 => -1228821 | 5 => -120808 | 6 => 191858 | 7 => 1131689 | 8 => -1207623 | 9 => 792 | 10 => -302651 | 11 => 1266064 | 12 => 307668 | 13 => -578292 | 14 => -844129 | 15 => -111504 | 16 => -876311 | 17 => -116284 | 18 => 1407464 | 19 => -13168 | 20 => -335569 | 21 => 1217432 | _ => 0
  | 8 => match j with | 0 => 370628 | 1 => 54240 | 2 => -182886 | 3 => -1228821 | 4 => 1549757 | 5 => 56076 | 6 => -139806 | 7 => -1207623 | 8 => 1576171 | 9 => 3976 | 10 => -342543 | 11 => -1799018 | 12 => 224994 | 13 => 1138354 | 14 => 685353 | 15 => 785448 | 16 => 657187 | 17 => 777308 | 18 => -1588408 | 19 => -5744 | 20 => -376597 | 21 => -1851954 | _ => 0
  | 9 => match j with | 1 => -5848 | 2 => -16992 | 3 => -13168 | 4 => -5744 | 5 => 4080 | 6 => 22296 | 7 => 792 | 8 => 3976 | 9 => 10076 | 10 => 16460 | 11 => 19300 | 12 => 5304 | 13 => -10608 | 14 => 12632 | 15 => 7004 | 16 => -19704 | 17 => 1836 | 18 => -7072 | 19 => -6540 | 20 => -11156 | 21 => -12228 | _ => 0
  | 10 => match j with | 0 => -111786 | 1 => 311945 | 2 => -214286 | 3 => -335569 | 4 => -376597 | 5 => 330589 | 6 => -133358 | 7 => -302651 | 8 => -342543 | 9 => 16460 | 10 => 2517656 | 11 => 1161232 | 12 => -2095281 | 13 => -1374942 | 14 => 1293713 | 15 => -2255472 | 16 => 1230651 | 17 => -2273100 | 18 => -208650 | 19 => -11156 | 20 => 2453746 | 21 => 1079808 | _ => 0
  | 11 => match j with | 0 => -440372 | 1 => 26444 | 2 => 75512 | 3 => 1217432 | 4 => -1851954 | 5 => 37012 | 6 => 184016 | 7 => 1266064 | 8 => -1799018 | 9 => 19300 | 10 => 1161232 | 11 => 2396878 | 12 => -850926 | 13 => -1663006 | 14 => -337514 | 15 => -1504780 | 16 => -413866 | 17 => -1521724 | 18 => 1680352 | 19 => -12228 | 20 => 1079808 | 21 => 2279430 | _ => 0
  | 12 => match j with | 0 => 76914 | 1 => -281139 | 2 => 167976 | 3 => 307668 | 4 => 224994 | 5 => -281139 | 6 => 167976 | 7 => 307668 | 8 => 224994 | 9 => 5304 | 10 => -2095281 | 11 => -850926 | 12 => 1802205 | 13 => 1072836 | 14 => -1127652 | 15 => 1914924 | 16 => -1127652 | 17 => 1914924 | 18 => 228102 | 19 => 5304 | 20 => -2095281 | 21 => -850926 | _ => 0
  | 13 => match j with | 0 => 281040 | 1 => -108546 | 2 => -33692 | 3 => -578292 | 4 => 1138354 | 5 => -108546 | 6 => -33692 | 7 => -578292 | 8 => 1138354 | 9 => -10608 | 10 => -1374942 | 11 => -1663006 | 12 => 1072836 | 13 => 1388838 | 14 => -144254 | 15 => 1499700 | 16 => -144254 | 17 => 1499700 | 18 => -854028 | 19 => -10608 | 20 => -1374942 | 21 => -1663006 | _ => 0
  | 14 => match j with | 0 => 142928 | 1 => 213448 | 2 => -243148 | 3 => -876311 | 4 => 657187 | 5 => 233900 | 6 => -158620 | 7 => -844129 | 8 => 685353 | 9 => 12632 | 10 => 1293713 | 11 => -337514 | 12 => -1127652 | 13 => -144254 | 14 => 1169289 | 15 => -904118 | 16 => 1101539 | 17 => -918866 | 18 => -1001380 | 19 => -19704 | 20 => 1230651 | 21 => -413866 | _ => 0
  | 15 => match j with | 0 => 209232 | 1 => -272938 | 2 => 106278 | 3 => -116284 | 4 => 777308 | 5 => -260754 | 6 => 120342 | 7 => -111504 | 8 => 785448 | 9 => 7004 | 10 => -2255472 | 11 => -1504780 | 12 => 1914924 | 13 => 1499700 | 14 => -904118 | 15 => 2232174 | 16 => -918866 | 17 => 2220950 | 18 => -325336 | 19 => 1836 | 20 => -2273100 | 21 => -1521724 | _ => 0
  | 16 => match j with | 0 => 142928 | 1 => 233900 | 2 => -158620 | 3 => -844129 | 4 => 685353 | 5 => 213448 | 6 => -243148 | 7 => -876311 | 8 => 657187 | 9 => -19704 | 10 => 1230651 | 11 => -413866 | 12 => -1127652 | 13 => -144254 | 14 => 1101539 | 15 => -918866 | 16 => 1169289 | 17 => -904118 | 18 => -1001380 | 19 => 12632 | 20 => 1293713 | 21 => -337514 | _ => 0
  | 17 => match j with | 0 => 209232 | 1 => -260754 | 2 => 120342 | 3 => -111504 | 4 => 785448 | 5 => -272938 | 6 => 106278 | 7 => -116284 | 8 => 777308 | 9 => 1836 | 10 => -2273100 | 11 => -1521724 | 12 => 1914924 | 13 => 1499700 | 14 => -918866 | 15 => 2220950 | 16 => -904118 | 17 => 2232174 | 18 => -325336 | 19 => 7004 | 20 => -2255472 | 21 => -1504780 | _ => 0
  | 18 => match j with | 0 => -371316 | 1 => -130846 | 2 => 202752 | 3 => 1407464 | 4 => -1588408 | 5 => -130846 | 6 => 202752 | 7 => 1407464 | 8 => -1588408 | 9 => -7072 | 10 => -208650 | 11 => 1680352 | 12 => 228102 | 13 => -854028 | 14 => -1001380 | 15 => -325336 | 16 => -1001380 | 17 => -325336 | 18 => 1782316 | 19 => -7072 | 20 => -208650 | 21 => 1680352 | _ => 0
  | 19 => match j with | 1 => 4080 | 2 => 22296 | 3 => 792 | 4 => 3976 | 5 => -5848 | 6 => -16992 | 7 => -13168 | 8 => -5744 | 9 => -6540 | 10 => -11156 | 11 => -12228 | 12 => 5304 | 13 => -10608 | 14 => -19704 | 15 => 1836 | 16 => 12632 | 17 => 7004 | 18 => -7072 | 19 => 10076 | 20 => 16460 | 21 => 19300 | _ => 0
  | 20 => match j with | 0 => -111786 | 1 => 330589 | 2 => -133358 | 3 => -302651 | 4 => -342543 | 5 => 311945 | 6 => -214286 | 7 => -335569 | 8 => -376597 | 9 => -11156 | 10 => 2453746 | 11 => 1079808 | 12 => -2095281 | 13 => -1374942 | 14 => 1230651 | 15 => -2273100 | 16 => 1293713 | 17 => -2255472 | 18 => -208650 | 19 => 16460 | 20 => 2517656 | 21 => 1161232 | _ => 0
  | 21 => match j with | 0 => -440372 | 1 => 37012 | 2 => 184016 | 3 => 1266064 | 4 => -1799018 | 5 => 26444 | 6 => 75512 | 7 => 1217432 | 8 => -1851954 | 9 => -12228 | 10 => 1079808 | 11 => 2279430 | 12 => -850926 | 13 => -1663006 | 14 => -413866 | 15 => -1521724 | 16 => -337514 | 17 => -1504780 | 18 => 1680352 | 19 => 19300 | 20 => 1161232 | 21 => 2396878 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_r1_0 : ∀ i j : Fin 22, evalPairs [(442, w_min_deg_34), (48, w_min_deg_35), (20, w_min_deg_36), (383, w_min_deg_37), (8890, w_min_deg_38), (13163, w_min_deg_39)] i.val j.val = Q_min_deg_r1_0 i.val j.val := by decide +kernel
private lemma hQsym_min_deg_r1_0 : ∀ i j : Fin 22, Q_min_deg_r1_0 i.val j.val = Q_min_deg_r1_0 j.val i.val := by decide +kernel
private def w_min_deg_40 (i : Nat) : ℤ :=
  match i with
  | 0 => 2
  | 1 => 2
  | 3 => -9
  | 4 => -9
  | 5 => 3
  | 6 => -2
  | 7 => 3
  | 8 => 11
  | 9 => 6
  | 10 => 11
  | 11 => 6
  | 12 => 5
  | 13 => -12
  | _ => 0
private def w_min_deg_41 (i : Nat) : ℤ :=
  match i with
  | 3 => 5
  | 4 => -5
  | 8 => 2
  | 9 => 12
  | 10 => -2
  | 11 => -12
  | _ => 0
private def Q_min_deg_r3_001_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 8472 | 1 => 8472 | 3 => -38124 | 4 => -38124 | 5 => 12708 | 6 => -8472 | 7 => 12708 | 8 => 46596 | 9 => 25416 | 10 => 46596 | 11 => 25416 | 12 => 21180 | 13 => -50832 | _ => 0
  | 1 => match j with | 0 => 8472 | 1 => 8472 | 3 => -38124 | 4 => -38124 | 5 => 12708 | 6 => -8472 | 7 => 12708 | 8 => 46596 | 9 => 25416 | 10 => 46596 | 11 => 25416 | 12 => 21180 | 13 => -50832 | _ => 0
  | 2 => 0
  | 3 => match j with | 0 => -38124 | 1 => -38124 | 3 => 8981383 | 4 => -8638267 | 5 => -57186 | 6 => 38124 | 7 => -57186 | 8 => 3314248 | 9 => 21029208 | 10 => -3733612 | 11 => -21257952 | 12 => -95310 | 13 => 228744 | _ => 0
  | 4 => match j with | 0 => -38124 | 1 => -38124 | 3 => -8638267 | 4 => 8981383 | 5 => -57186 | 6 => 38124 | 7 => -57186 | 8 => -3733612 | 9 => -21257952 | 10 => 3314248 | 11 => 21029208 | 12 => -95310 | 13 => 228744 | _ => 0
  | 5 => match j with | 0 => 12708 | 1 => 12708 | 3 => -57186 | 4 => -57186 | 5 => 19062 | 6 => -12708 | 7 => 19062 | 8 => 69894 | 9 => 38124 | 10 => 69894 | 11 => 38124 | 12 => 31770 | 13 => -76248 | _ => 0
  | 6 => match j with | 0 => -8472 | 1 => -8472 | 3 => 38124 | 4 => 38124 | 5 => -12708 | 6 => 8472 | 7 => -12708 | 8 => -46596 | 9 => -25416 | 10 => -46596 | 11 => -25416 | 12 => -21180 | 13 => 50832 | _ => 0
  | 7 => match j with | 0 => 12708 | 1 => 12708 | 3 => -57186 | 4 => -57186 | 5 => 19062 | 6 => -12708 | 7 => 19062 | 8 => 69894 | 9 => 38124 | 10 => 69894 | 11 => 38124 | 12 => 31770 | 13 => -76248 | _ => 0
  | 8 => match j with | 0 => 46596 | 1 => 46596 | 3 => 3314248 | 4 => -3733612 | 5 => 69894 | 6 => -46596 | 7 => 69894 | 8 => 1665850 | 9 => 8597220 | 10 => -1153294 | 11 => -8317644 | 12 => 116490 | 13 => -279576 | _ => 0
  | 9 => match j with | 0 => 25416 | 1 => 25416 | 3 => 21029208 | 4 => -21257952 | 5 => 38124 | 6 => -25416 | 7 => 38124 | 8 => 8597220 | 9 => 50820840 | 10 => -8317644 | 11 => -50668344 | 12 => 63540 | 13 => -152496 | _ => 0
  | 10 => match j with | 0 => 46596 | 1 => 46596 | 3 => -3733612 | 4 => 3314248 | 5 => 69894 | 6 => -46596 | 7 => 69894 | 8 => -1153294 | 9 => -8317644 | 10 => 1665850 | 11 => 8597220 | 12 => 116490 | 13 => -279576 | _ => 0
  | 11 => match j with | 0 => 25416 | 1 => 25416 | 3 => -21257952 | 4 => 21029208 | 5 => 38124 | 6 => -25416 | 7 => 38124 | 8 => -8317644 | 9 => -50668344 | 10 => 8597220 | 11 => 50820840 | 12 => 63540 | 13 => -152496 | _ => 0
  | 12 => match j with | 0 => 21180 | 1 => 21180 | 3 => -95310 | 4 => -95310 | 5 => 31770 | 6 => -21180 | 7 => 31770 | 8 => 116490 | 9 => 63540 | 10 => 116490 | 11 => 63540 | 12 => 52950 | 13 => -127080 | _ => 0
  | 13 => match j with | 0 => -50832 | 1 => -50832 | 3 => 228744 | 4 => 228744 | 5 => -76248 | 6 => 50832 | 7 => -76248 | 8 => -279576 | 9 => -152496 | 10 => -279576 | 11 => -152496 | 12 => -127080 | 13 => 304992 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_r3_001_000 : ∀ i j : Fin 14, evalPairs [(2118, w_min_deg_40), (352393, w_min_deg_41)] i.val j.val = Q_min_deg_r3_001_000 i.val j.val := by decide +kernel
private lemma hQsym_min_deg_r3_001_000 : ∀ i j : Fin 14, Q_min_deg_r3_001_000 i.val j.val = Q_min_deg_r3_001_000 j.val i.val := by decide +kernel
private def w_min_deg_42 (i : Nat) : ℤ :=
  match i with
  | 0 => 4
  | 1 => 11
  | 2 => 8
  | 3 => -12
  | 4 => -11
  | 5 => 6
  | 6 => -5
  | 7 => 7
  | 8 => -3
  | 10 => -7
  | 11 => -5
  | _ => 0
private def w_min_deg_43 (i : Nat) : ℤ :=
  match i with
  | 0 => 12
  | 1 => -8
  | 2 => 6
  | 4 => -3
  | 5 => -7
  | 6 => 11
  | 7 => -4
  | 8 => 1
  | 10 => -9
  | 11 => -4
  | _ => 0
private def w_min_deg_44 (i : Nat) : ℤ :=
  match i with
  | 0 => 4
  | 1 => -2
  | 2 => -4
  | 3 => -9
  | 4 => 7
  | 5 => 4
  | 6 => 3
  | 7 => 2
  | 8 => -5
  | 9 => 12
  | 10 => -1
  | 11 => 7
  | _ => 0
private def w_min_deg_45 (i : Nat) : ℤ :=
  match i with
  | 0 => 1
  | 1 => -7
  | 2 => 3
  | 3 => 1
  | 4 => -5
  | 5 => 12
  | 6 => -8
  | 7 => -10
  | 8 => 12
  | 9 => 7
  | 10 => -2
  | 11 => 1
  | _ => 0
private def Q_min_deg_r3_001_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 20291550 | 1 => -15448562 | 2 => 8782802 | 3 => -3041230 | 4 => -3751230 | 5 => -5086156 | 6 => 15239728 | 7 => -8855468 | 8 => 3825920 | 9 => 6914306 | 10 => -14912972 | 11 => -3193830 | _ => 0
  | 1 => match j with | 0 => -15448562 | 1 => 25634452 | 2 => -12642174 | 3 => -813860 | 4 => 13849342 | 5 => -22691012 | 6 => 7574128 | 7 => 28053690 | 8 => -29255292 | 9 => -19245926 | 10 => 14226688 | 11 => 333006 | _ => 0
  | 2 => match j with | 0 => 8782802 | 1 => -12642174 | 2 => 9260866 | 3 => 4356390 | 4 => -10171192 | 5 => 5642686 | 6 => -1017410 | 7 => -14202948 | 8 => 15117322 | 9 => 2801862 | 10 => -8652110 | 11 => -4669186 | _ => 0
  | 3 => match j with | 0 => -3041230 | 1 => -813860 | 2 => 4356390 | 3 => 7988753 | 4 => -7555147 | 5 => 763692 | 6 => -5268649 | 7 => -5194538 | 8 => 8387223 | 9 => -7662802 | 10 => 189479 | 11 => -5509543 | _ => 0
  | 4 => match j with | 0 => -3751230 | 1 => 13849342 | 2 => -10171192 | 3 => -7555147 | 4 => 14467668 | 5 => -15547987 | 6 => 11644228 | 7 => 20156320 | 8 => -24458362 | 9 => -4295998 | 10 => 6312676 | 11 => 4408287 | _ => 0
  | 5 => match j with | 0 => -5086156 | 1 => -22691012 | 2 => 5642686 | 3 => 763692 | 4 => -15547987 | 5 => 57757353 | 6 => -42067445 | 7 => -37286104 | 8 => 47194441 | 9 => 33633768 | 10 => -655073 | 11 => 10351116 | _ => 0
  | 6 => match j with | 0 => 15239728 | 1 => 7574128 | 2 => -1017410 | 3 => -5268649 | 4 => 11644228 | 5 => -42067445 | 6 => 38557886 | 7 => 22668568 | 8 => -33297916 | 9 => -16068388 | 10 => -7388958 | 11 => -6435955 | _ => 0
  | 7 => match j with | 0 => -8855468 | 1 => 28053690 | 2 => -14202948 | 3 => -5194538 | 4 => 20156320 | 5 => -37286104 | 6 => 22668568 | 7 => 37148206 | 8 => -43098036 | 9 => -22047788 | 10 => 11338780 | 11 => -130528 | _ => 0
  | 8 => match j with | 0 => 3825920 | 1 => -29255292 | 2 => 15117322 | 3 => 8387223 | 4 => -24458362 | 5 => 47194441 | 6 => -33297916 | 7 => -43098036 | 8 => 52437558 | 9 => 23541924 | 10 => -9002888 | 11 => 388897 | _ => 0
  | 9 => match j with | 0 => 6914306 | 1 => -19245926 | 2 => 2801862 | 3 => -7662802 | 4 => -4295998 | 5 => 33633768 | 6 => -16068388 | 7 => -22047788 | 8 => 23541924 | 9 => 30459086 | 10 => -5979400 | 11 => 10278254 | _ => 0
  | 10 => match j with | 0 => -14912972 | 1 => 14226688 | 2 => -8652110 | 3 => 189479 | 4 => 6312676 | 5 => -655073 | 6 => -7388958 | 7 => 11338780 | 8 => -9002888 | 9 => -5979400 | 10 => 11879526 | 11 => 3279937 | _ => 0
  | 11 => match j with | 0 => -3193830 | 1 => 333006 | 2 => -4669186 | 3 => -5509543 | 4 => 4408287 | 5 => 10351116 | 6 => -6435955 | 7 => -130528 | 8 => 388897 | 9 => 10278254 | 10 => 3279937 | 11 => 6987403 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_r3_001_001 : ∀ i j : Fin 12, evalPairs [(506, w_min_deg_42), (128065, w_min_deg_43), (93443, w_min_deg_44), (347006, w_min_deg_45)] i.val j.val = Q_min_deg_r3_001_001 i.val j.val := by decide +kernel
private lemma hQsym_min_deg_r3_001_001 : ∀ i j : Fin 12, Q_min_deg_r3_001_001 i.val j.val = Q_min_deg_r3_001_001 j.val i.val := by decide +kernel
private def w_min_deg_46 (i : Nat) : ℤ :=
  match i with
  | 0 => 10
  | 1 => 7
  | 2 => -12
  | 3 => -3
  | 4 => -3
  | 5 => -7
  | 6 => -1
  | 7 => -7
  | 8 => -3
  | 9 => -3
  | 10 => 9
  | _ => 0
private def w_min_deg_47 (i : Nat) : ℤ :=
  match i with
  | 0 => 4
  | 1 => -4
  | 2 => 3
  | 3 => 2
  | 4 => 2
  | 5 => -6
  | 6 => 12
  | 7 => -1
  | 8 => 1
  | 9 => 1
  | _ => 0
private def w_min_deg_48 (i : Nat) : ℤ :=
  match i with
  | 3 => 5
  | 4 => -5
  | 8 => 6
  | 9 => -6
  | _ => 0
private def Q_min_deg_r3_001_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 331520 | 1 => 156040 | 2 => -310620 | 3 => -63680 | 4 => -63680 | 5 => -267840 | 6 => 105480 | 7 => -211940 | 8 => -74860 | 9 => -74860 | 10 => 258120 | _ => 0
  | 1 => match j with | 0 => 156040 | 1 => 185252 | 2 => -274452 | 3 => -82588 | 4 => -82588 | 5 => -73452 | 6 => -154236 | 7 => -129352 | 8 => -71408 | 9 => -71408 | 10 => 180684 | _ => 0
  | 2 => match j with | 0 => -310620 | 1 => -274452 | 2 => 438147 | 3 => 120018 | 4 => 120018 | 5 => 190602 | 6 => 135036 | 7 => 232527 | 8 => 111633 | 9 => 111633 | 10 => -309744 | _ => 0
  | 3 => match j with | 0 => -63680 | 1 => -82588 | 2 => 120018 | 3 => 961692 | 4 => -887708 | 5 => 26688 | 6 => 75684 | 7 => 54638 | 8 => 1141042 | 9 => -1078238 | 10 => -77436 | _ => 0
  | 4 => match j with | 0 => -63680 | 1 => -82588 | 2 => 120018 | 3 => -887708 | 4 => 961692 | 5 => 26688 | 6 => 75684 | 7 => 54638 | 8 => -1078238 | 9 => 1141042 | 10 => -77436 | _ => 0
  | 5 => match j with | 0 => -267840 | 1 => -73452 | 2 => 190602 | 3 => 26688 | 4 => 26688 | 5 => 241152 | 6 => -181164 | 7 => 157302 | 8 => 43458 | 9 => 43458 | 10 => -180684 | _ => 0
  | 6 => match j with | 0 => 105480 | 1 => -154236 | 2 => 135036 | 3 => 75684 | 4 => 75684 | 5 => -181164 | 6 => 405348 | 7 => -13464 | 8 => 42144 | 9 => 42144 | 10 => -25812 | _ => 0
  | 7 => match j with | 0 => -211940 | 1 => -129352 | 2 => 232527 | 3 => 54638 | 4 => 54638 | 5 => 157302 | 6 => -13464 | 7 => 143327 | 8 => 57433 | 9 => 57433 | 10 => -180684 | _ => 0
  | 8 => match j with | 0 => -74860 | 1 => -71408 | 2 => 111633 | 3 => 1141042 | 4 => -1078238 | 5 => 43458 | 6 => 42144 | 7 => 57433 | 8 => 1360175 | 9 => -1302961 | 10 => -77436 | _ => 0
  | 9 => match j with | 0 => -74860 | 1 => -71408 | 2 => 111633 | 3 => -1078238 | 4 => 1141042 | 5 => 43458 | 6 => 42144 | 7 => 57433 | 8 => -1302961 | 9 => 1360175 | 10 => -77436 | _ => 0
  | 10 => match j with | 0 => 258120 | 1 => 180684 | 2 => -309744 | 3 => -77436 | 4 => -77436 | 5 => -180684 | 6 => -25812 | 7 => -180684 | 8 => -77436 | 9 => -77436 | 10 => 232308 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_r3_001_011 : ∀ i j : Fin 11, evalPairs [(2868, w_min_deg_46), (2795, w_min_deg_47), (36988, w_min_deg_48)] i.val j.val = Q_min_deg_r3_001_011 i.val j.val := by decide +kernel
private lemma hQsym_min_deg_r3_001_011 : ∀ i j : Fin 11, Q_min_deg_r3_001_011 i.val j.val = Q_min_deg_r3_001_011 j.val i.val := by decide +kernel
private def w_min_deg_49 (i : Nat) : ℤ :=
  match i with
  | 0 => 6
  | 1 => 5
  | 2 => 1
  | 3 => -7
  | 4 => -11
  | 5 => -5
  | 6 => -4
  | 7 => 12
  | 8 => 5
  | 10 => 4
  | 11 => -5
  | _ => 0
private def w_min_deg_50 (i : Nat) : ℤ :=
  match i with
  | 1 => 1
  | 2 => 1
  | 3 => -1
  | 5 => 1
  | 6 => 1
  | 7 => -1
  | 9 => 1
  | 10 => 1
  | 11 => -1
  | _ => 0
private def Q_min_deg_r3_012_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 68652 | 1 => 57210 | 2 => 11442 | 3 => -80094 | 4 => -125862 | 5 => -57210 | 6 => -45768 | 7 => 137304 | 8 => 57210 | 10 => 45768 | 11 => -57210 | _ => 0
  | 1 => match j with | 0 => 57210 | 1 => 4782966 | 2 => 4744826 | 3 => -4802036 | 4 => -104885 | 5 => 4687616 | 6 => 4697151 | 7 => -4620871 | 8 => 47675 | 9 => 4735291 | 10 => 4773431 | 11 => -4782966 | _ => 0
  | 2 => match j with | 0 => 11442 | 1 => 4744826 | 2 => 4737198 | 3 => -4748640 | 4 => -20977 | 5 => 4725756 | 6 => 4727663 | 7 => -4712407 | 8 => 9535 | 9 => 4735291 | 10 => 4742919 | 11 => -4744826 | _ => 0
  | 3 => match j with | 0 => -80094 | 1 => -4802036 | 2 => -4748640 | 3 => 4828734 | 4 => 146839 | 5 => -4668546 | 6 => -4681895 | 7 => 4575103 | 8 => -66745 | 9 => -4735291 | 10 => -4788687 | 11 => 4802036 | _ => 0
  | 4 => match j with | 0 => -125862 | 1 => -104885 | 2 => -20977 | 3 => 146839 | 4 => 230747 | 5 => 104885 | 6 => 83908 | 7 => -251724 | 8 => -104885 | 10 => -83908 | 11 => 104885 | _ => 0
  | 5 => match j with | 0 => -57210 | 1 => 4687616 | 2 => 4725756 | 3 => -4668546 | 4 => 104885 | 5 => 4782966 | 6 => 4773431 | 7 => -4849711 | 8 => -47675 | 9 => 4735291 | 10 => 4697151 | 11 => -4687616 | _ => 0
  | 6 => match j with | 0 => -45768 | 1 => 4697151 | 2 => 4727663 | 3 => -4681895 | 4 => 83908 | 5 => 4773431 | 6 => 4765803 | 7 => -4826827 | 8 => -38140 | 9 => 4735291 | 10 => 4704779 | 11 => -4697151 | _ => 0
  | 7 => match j with | 0 => 137304 | 1 => -4620871 | 2 => -4712407 | 3 => 4575103 | 4 => -251724 | 5 => -4849711 | 6 => -4826827 | 7 => 5009899 | 8 => 114420 | 9 => -4735291 | 10 => -4643755 | 11 => 4620871 | _ => 0
  | 8 => match j with | 0 => 57210 | 1 => 47675 | 2 => 9535 | 3 => -66745 | 4 => -104885 | 5 => -47675 | 6 => -38140 | 7 => 114420 | 8 => 47675 | 10 => 38140 | 11 => -47675 | _ => 0
  | 9 => match j with | 1 => 4735291 | 2 => 4735291 | 3 => -4735291 | 5 => 4735291 | 6 => 4735291 | 7 => -4735291 | 9 => 4735291 | 10 => 4735291 | 11 => -4735291 | _ => 0
  | 10 => match j with | 0 => 45768 | 1 => 4773431 | 2 => 4742919 | 3 => -4788687 | 4 => -83908 | 5 => 4697151 | 6 => 4704779 | 7 => -4643755 | 8 => 38140 | 9 => 4735291 | 10 => 4765803 | 11 => -4773431 | _ => 0
  | 11 => match j with | 0 => -57210 | 1 => -4782966 | 2 => -4744826 | 3 => 4802036 | 4 => 104885 | 5 => -4687616 | 6 => -4697151 | 7 => 4620871 | 8 => -47675 | 9 => -4735291 | 10 => -4773431 | 11 => 4782966 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_r3_012_000 : ∀ i j : Fin 12, evalPairs [(1907, w_min_deg_49), (4735291, w_min_deg_50)] i.val j.val = Q_min_deg_r3_012_000 i.val j.val := by decide +kernel
private lemma hQsym_min_deg_r3_012_000 : ∀ i j : Fin 12, Q_min_deg_r3_012_000 i.val j.val = Q_min_deg_r3_012_000 j.val i.val := by decide +kernel
private def w_min_deg_51 (i : Nat) : ℤ :=
  match i with
  | 0 => 12
  | 1 => -2
  | 2 => -2
  | 3 => 6
  | 4 => -9
  | 5 => -10
  | 6 => 2
  | 7 => 6
  | 8 => -9
  | 9 => -10
  | 10 => 2
  | _ => 0
private def w_min_deg_52 (i : Nat) : ℤ :=
  match i with
  | 0 => 7
  | 1 => 5
  | 2 => 5
  | 3 => 2
  | 4 => 3
  | 6 => -12
  | 7 => 2
  | 8 => 3
  | 10 => -12
  | _ => 0
private def w_min_deg_53 (i : Nat) : ℤ :=
  match i with
  | 0 => 12
  | 1 => 7
  | 2 => 7
  | 3 => -11
  | 4 => -11
  | 5 => 10
  | 6 => 2
  | 7 => -11
  | 8 => -11
  | 9 => 10
  | 10 => 2
  | _ => 0
private def w_min_deg_54 (i : Nat) : ℤ :=
  match i with
  | 3 => 11
  | 4 => 2
  | 5 => -9
  | 6 => 12
  | 7 => -11
  | 8 => -2
  | 9 => 9
  | 10 => -12
  | _ => 0
private def Q_min_deg_r3_012_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 3839137 | 1 => 1749947 | 2 => 1749947 | 3 => -1629466 | 4 => -2495571 | 5 => 1362960 | 6 => -612228 | 7 => -1629466 | 8 => -2495571 | 9 => 1362960 | 10 => -612228 | _ => 0
  | 1 => match j with | 0 => 1749947 | 1 => 1179187 | 2 => 1179187 | 3 => -1213976 | 4 => -985851 | 5 => 1275660 | 6 => -602688 | 7 => -1213976 | 8 => -985851 | 9 => 1275660 | 10 => -602688 | _ => 0
  | 2 => match j with | 0 => 1749947 | 1 => 1179187 | 2 => 1179187 | 3 => -1213976 | 4 => -985851 | 5 => 1275660 | 6 => -602688 | 7 => -1213976 | 8 => -985851 | 9 => 1275660 | 10 => -602688 | _ => 0
  | 3 => match j with | 0 => -1629466 | 1 => -1213976 | 2 => -1213976 | 3 => 7755598 | 4 => 2811528 | 5 => -6647820 | 6 => 5358204 | 7 => -3221522 | 8 => 815688 | 9 => 2333460 | 10 => -6616836 | _ => 0
  | 4 => match j with | 0 => -2495571 | 1 => -985851 | 2 => -985851 | 3 => 2811528 | 4 => 2756703 | 5 => -2172660 | 6 => 136104 | 7 => 815688 | 8 => 2393823 | 9 => -539700 | 10 => -2041176 | _ => 0
  | 5 => match j with | 0 => 1362960 | 1 => 1275660 | 2 => 1275660 | 3 => -6647820 | 4 => -2172660 | 5 => 5877960 | 6 => -4671720 | 7 => 2333460 | 8 => -539700 | 9 => -1470360 | 10 => 5126040 | _ => 0
  | 6 => match j with | 0 => -612228 | 1 => -602688 | 2 => -602688 | 3 => 5358204 | 4 => 136104 | 5 => -4671720 | 6 => 8576232 | 7 => -6616836 | 8 => -2041176 | 9 => 5126040 | 10 => -4487448 | _ => 0
  | 7 => match j with | 0 => -1629466 | 1 => -1213976 | 2 => -1213976 | 3 => -3221522 | 4 => 815688 | 5 => 2333460 | 6 => -6616836 | 7 => 7755598 | 8 => 2811528 | 9 => -6647820 | 10 => 5358204 | _ => 0
  | 8 => match j with | 0 => -2495571 | 1 => -985851 | 2 => -985851 | 3 => 815688 | 4 => 2393823 | 5 => -539700 | 6 => -2041176 | 7 => 2811528 | 8 => 2756703 | 9 => -2172660 | 10 => 136104 | _ => 0
  | 9 => match j with | 0 => 1362960 | 1 => 1275660 | 2 => 1275660 | 3 => 2333460 | 4 => -539700 | 5 => -1470360 | 6 => 5126040 | 7 => -6647820 | 8 => -2172660 | 9 => 5877960 | 10 => -4671720 | _ => 0
  | 10 => match j with | 0 => -612228 | 1 => -602688 | 2 => -602688 | 3 => -6616836 | 4 => -2041176 | 5 => 5126040 | 6 => -4487448 | 7 => 5358204 | 8 => 136104 | 9 => -4671720 | 10 => 8576232 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_r3_012_001 : ∀ i j : Fin 11, evalPairs [(5340, w_min_deg_51), (13585, w_min_deg_52), (16698, w_min_deg_53), (45360, w_min_deg_54)] i.val j.val = Q_min_deg_r3_012_001 i.val j.val := by decide +kernel
private lemma hQsym_min_deg_r3_012_001 : ∀ i j : Fin 11, Q_min_deg_r3_012_001 i.val j.val = Q_min_deg_r3_012_001 j.val i.val := by decide +kernel
private def w_min_deg_55 (i : Nat) : ℤ :=
  match i with
  | 0 => 6
  | 1 => -12
  | 2 => 4
  | 3 => -6
  | 4 => 12
  | 5 => -4
  | 7 => -5
  | 8 => 5
  | _ => 0
private def w_min_deg_56 (i : Nat) : ℤ :=
  match i with
  | 0 => 12
  | 1 => -4
  | 3 => 12
  | 4 => -4
  | 6 => 7
  | 7 => -5
  | 8 => -5
  | 9 => -1
  | _ => 0
private def Q_min_deg_r3_012_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 5612076 | 1 => -1901592 | 2 => 12360 | 3 => 5574996 | 4 => -1827432 | 5 => -12360 | 6 => 3262896 | 7 => -2346090 | 8 => -2315190 | 9 => -466128 | _ => 0
  | 1 => match j with | 0 => -1901592 | 1 => 695664 | 2 => -24720 | 3 => -1827432 | 4 => 547344 | 5 => 24720 | 6 => -1087632 | 7 => 807780 | 8 => 745980 | 9 => 155376 | _ => 0
  | 2 => match j with | 0 => 12360 | 1 => -24720 | 2 => 8240 | 3 => -12360 | 4 => 24720 | 5 => -8240 | 7 => -10300 | 8 => 10300 | _ => 0
  | 3 => match j with | 0 => 5574996 | 1 => -1827432 | 2 => -12360 | 3 => 5612076 | 4 => -1901592 | 5 => 12360 | 6 => 3262896 | 7 => -2315190 | 8 => -2346090 | 9 => -466128 | _ => 0
  | 4 => match j with | 0 => -1827432 | 1 => 547344 | 2 => 24720 | 3 => -1901592 | 4 => 695664 | 5 => -24720 | 6 => -1087632 | 7 => 745980 | 8 => 807780 | 9 => 155376 | _ => 0
  | 5 => match j with | 0 => -12360 | 1 => 24720 | 2 => -8240 | 3 => 12360 | 4 => -24720 | 5 => 8240 | 7 => 10300 | 8 => -10300 | _ => 0
  | 6 => match j with | 0 => 3262896 | 1 => -1087632 | 3 => 3262896 | 4 => -1087632 | 6 => 1903356 | 7 => -1359540 | 8 => -1359540 | 9 => -271908 | _ => 0
  | 7 => match j with | 0 => -2346090 | 1 => 807780 | 2 => -10300 | 3 => -2315190 | 4 => 745980 | 5 => 10300 | 6 => -1359540 | 7 => 983975 | 8 => 958225 | 9 => 194220 | _ => 0
  | 8 => match j with | 0 => -2315190 | 1 => 745980 | 2 => 10300 | 3 => -2346090 | 4 => 807780 | 5 => -10300 | 6 => -1359540 | 7 => 958225 | 8 => 983975 | 9 => 194220 | _ => 0
  | 9 => match j with | 0 => -466128 | 1 => 155376 | 3 => -466128 | 4 => 155376 | 6 => -271908 | 7 => 194220 | 8 => 194220 | 9 => 38844 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_r3_012_011 : ∀ i j : Fin 10, evalPairs [(515, w_min_deg_55), (38844, w_min_deg_56)] i.val j.val = Q_min_deg_r3_012_011 i.val j.val := by decide +kernel
private lemma hQsym_min_deg_r3_012_011 : ∀ i j : Fin 10, Q_min_deg_r3_012_011 i.val j.val = Q_min_deg_r3_012_011 j.val i.val := by decide +kernel
private def w_min_deg_68 (i : Nat) : ℤ :=
  match i with
  | 0 => 5
  | 1 => 5
  | 2 => -12
  | 3 => 5
  | 4 => -12
  | 5 => 5
  | 6 => 5
  | 7 => -12
  | 8 => 5
  | _ => 0
private def Q_min_deg_u2_one (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 750 | 1 => 750 | 2 => -1800 | 3 => 750 | 4 => -1800 | 5 => 750 | 6 => 750 | 7 => -1800 | 8 => 750 | _ => 0
  | 1 => match j with | 0 => 750 | 1 => 750 | 2 => -1800 | 3 => 750 | 4 => -1800 | 5 => 750 | 6 => 750 | 7 => -1800 | 8 => 750 | _ => 0
  | 2 => match j with | 0 => -1800 | 1 => -1800 | 2 => 4320 | 3 => -1800 | 4 => 4320 | 5 => -1800 | 6 => -1800 | 7 => 4320 | 8 => -1800 | _ => 0
  | 3 => match j with | 0 => 750 | 1 => 750 | 2 => -1800 | 3 => 750 | 4 => -1800 | 5 => 750 | 6 => 750 | 7 => -1800 | 8 => 750 | _ => 0
  | 4 => match j with | 0 => -1800 | 1 => -1800 | 2 => 4320 | 3 => -1800 | 4 => 4320 | 5 => -1800 | 6 => -1800 | 7 => 4320 | 8 => -1800 | _ => 0
  | 5 => match j with | 0 => 750 | 1 => 750 | 2 => -1800 | 3 => 750 | 4 => -1800 | 5 => 750 | 6 => 750 | 7 => -1800 | 8 => 750 | _ => 0
  | 6 => match j with | 0 => 750 | 1 => 750 | 2 => -1800 | 3 => 750 | 4 => -1800 | 5 => 750 | 6 => 750 | 7 => -1800 | 8 => 750 | _ => 0
  | 7 => match j with | 0 => -1800 | 1 => -1800 | 2 => 4320 | 3 => -1800 | 4 => 4320 | 5 => -1800 | 6 => -1800 | 7 => 4320 | 8 => -1800 | _ => 0
  | 8 => match j with | 0 => 750 | 1 => 750 | 2 => -1800 | 3 => 750 | 4 => -1800 | 5 => 750 | 6 => 750 | 7 => -1800 | 8 => 750 | _ => 0
  | _ => 0
private lemma hQeq_min_deg_u2_one : ∀ i j : Fin 9, evalPairs [(30, w_min_deg_68)] i.val j.val = Q_min_deg_u2_one i.val j.val := by decide +kernel
private lemma hQsym_min_deg_u2_one : ∀ i j : Fin 9, Q_min_deg_u2_one i.val j.val = Q_min_deg_u2_one j.val i.val := by decide +kernel
private def coeff_min_deg_cb00 (c2 c3 : Fin 3) (ac ad bc bd cd : Bool) : ℤ :=
  (match c2.val with | 0 => (match c3.val with | 0 => 0 | 1 => (if ac then 0 else (if ad then 0 else (if bc then 0 else (if bd then (if cd then 2039193 else 1593954) else 0)))) | _ => 0) | 1 => (match c3.val with | 0 => 0 | 1 => 0 | _ => (if ac then 0 else (if ad then (if bc then (if bd then (if cd then 0 else 65462577) else (if cd then 32300893 else 33857321)) else 0) else (if bc then (if bd then (if cd then 0 else 80721314) else 0) else (if bd then (if cd then 18275994 else 0) else 0))))) | _ => 0)
private lemma hnn_min_deg_cb00 : ∀ c2 c3 : Fin 3, ∀ ac ad bc bd cd : Bool, 0 ≤ coeff_min_deg_cb00 c2 c3 ac ad bc bd cd := by decide +kernel
private def coeff_min_deg_cb01 (c2 c3 : Fin 3) (ac ad bc bd cd : Bool) : ℤ :=
  (match c2.val with | 0 => (match c3.val with | 0 => (if ac then 0 else (if ad then 0 else (if bc then (if bd then (if cd then 0 else 5099239) else 0) else 0))) | 1 => (if ac then 0 else (if ad then (if bc then (if bd then 0 else (if cd then 44444087 else 3479153)) else 0) else (if bc then (if bd then 0 else (if cd then 10197624 else 0)) else (if bd then 0 else (if cd then 1595029 else 0))))) | _ => (if ac then 0 else (if ad then (if bc then (if bd then (if cd then 0 else 32902414) else (if cd then 50194291 else 0)) else (if bd then 0 else (if cd then 27850981 else 3229207))) else (if bc then (if bd then 0 else (if cd then 48301581 else 95729182)) else (if bd then (if cd then 23469797 else 0) else (if cd then 95312092 else 84020823)))))) | 1 => 0 | _ => (match c3.val with | 0 => 0 | 1 => 0 | _ => (if ac then 0 else (if ad then (if bc then (if bd then (if cd then 0 else 47068020) else 0) else (if bd then (if cd then 0 else 45661352) else 0)) else (if bc then (if bd then (if cd then 0 else 18738953) else 0) else (if bd then (if cd then 0 else 100000000) else (if cd then 0 else 25708273)))))))
private lemma hnn_min_deg_cb01 : ∀ c2 c3 : Fin 3, ∀ ac ad bc bd cd : Bool, 0 ≤ coeff_min_deg_cb01 c2 c3 ac ad bc bd cd := by decide +kernel
private def coeff_min_deg_q0ab00 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => (if rae then 0 else (if rbe then 256483 else 0)) | _ => 0)
private lemma hnn_min_deg_q0ab00 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_min_deg_q0ab00 re rae rbe := by decide +kernel
private def coeff_min_deg_q0ab01 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => 0 | _ => (if rae then 0 else (if rbe then 0 else 125296)))
private lemma hnn_min_deg_q0ab01 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_min_deg_q0ab01 re rae rbe := by decide +kernel
private def coeff_min_deg_q3aab01 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => 0 | _ => (if rae then (if rbe then 26877 else 0) else 0))
private lemma hnn_min_deg_q3aab01 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_min_deg_q3aab01 re rae rbe := by decide +kernel
private def coeff_min_deg_mindeg00 (r2 : Fin 3) (rab rac rbc : Bool) : ℤ :=
  (match r2.val with | 0 => (if rab then 0 else (if rac then 0 else (if rbc then 0 else 361))) | 1 => (if rab then 0 else (if rac then 0 else (if rbc then 51490 else 0))) | _ => 0)
private lemma hnn_min_deg_mindeg00 : ∀ r2 : Fin 3, ∀ rab rac rbc : Bool, 0 ≤ coeff_min_deg_mindeg00 r2 rab rac rbc := by decide +kernel
private def coeff_min_deg_mindeg01 (r2 : Fin 3) (rab rac rbc : Bool) : ℤ :=
  (match r2.val with | 0 => 0 | 1 => (if rab then 0 else (if rac then (if rbc then 0 else 5467) else 0)) | _ => (if rab then 0 else (if rac then 0 else (if rbc then 37856 else 127584))))
private lemma hnn_min_deg_mindeg01 : ∀ r2 : Fin 3, ∀ rab rac rbc : Bool, 0 ≤ coeff_min_deg_mindeg01 r2 rab rac rbc := by decide +kernel
private def c_min_deg_de00s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_min_deg_r3_001_000 g +
  t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_min_deg_r3_001_001 g +
  t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_min_deg_r3_001_011 g
private def c_min_deg_de00a (g : CG5) : ℤ :=
  t_mindeg_tree 0 301 1000 coeff_min_deg_mindeg00 g
private def c_min_deg_de01s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_min_deg_r3_012_000 g +
  t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_min_deg_r3_012_001 g +
  t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_min_deg_r3_012_011 g
private def c_min_deg_de01a (g : CG5) : ℤ :=
  t_mindeg_tree 1 301 1000 coeff_min_deg_mindeg01 g
private def c_min_deg_cd00s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_min_deg_cb_r2_00 g +
  t_q0_ab_tree 0 coeff_min_deg_q0ab00 g
private def c_min_deg_cd00a (g : CG5) : ℤ :=
  t_cb_tree 0 coeff_min_deg_cb00 g
private def c_min_deg_cd01s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_min_deg_cb_r2_01 g +
  t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_min_deg_deg_r2_01_0 g +
  t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_min_deg_deg_r2_01_1 g +
  t_q0_ab_tree 1 coeff_min_deg_q0ab01 g +
  t_q3a_ab_tree 1 coeff_min_deg_q3aab01 g
private def c_min_deg_cd01a (g : CG5) : ℤ :=
  t_cb_tree 1 coeff_min_deg_cb01 g
private lemma c_min_deg_de00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_min_deg_de00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_min_deg_de00s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_min_deg_de00s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_min_deg_de00a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_min_deg_de00a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_min_deg_de00a, t_mindeg_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_min_deg_de00a, t_mindeg_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_min_deg_de01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_min_deg_de01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_min_deg_de01s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_min_deg_de01s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_min_deg_de01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_min_deg_de01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_min_deg_de01a, t_mindeg_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_min_deg_de01a, t_mindeg_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_min_deg_cd00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_min_deg_cd00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_min_deg_cd00s, t_q0_ab_tree, t_sos_cb_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_min_deg_cd00s, t_q0_ab_tree, t_sos_cb_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_min_deg_cd00a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_min_deg_cd00a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_min_deg_cd00a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_min_deg_cd00a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_min_deg_cd01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_min_deg_cd01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_min_deg_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_min_deg_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_min_deg_cd01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_min_deg_cd01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_min_deg_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_min_deg_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_min_deg_de00s_sym (x : CG5) : c_min_deg_de00s (swap34CG5 x) = c_min_deg_de00s x := by
  dsimp only [c_min_deg_de00s]
  have hs_0 : t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_min_deg_r3_001_000 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_min_deg_r3_001_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_min_deg_r3_001_000 ⟨_, idx_r3_001_000_lt _ _ _ _⟩ ⟨_, idx_r3_001_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_min_deg_r3_001_001 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_min_deg_r3_001_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_min_deg_r3_001_001 ⟨_, idx_r3_001_001_lt _ _ _ _⟩ ⟨_, idx_r3_001_001_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_min_deg_r3_001_011 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_min_deg_r3_001_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_min_deg_r3_001_011 ⟨_, idx_r3_001_011_lt _ _ _ _⟩ ⟨_, idx_r3_001_011_lt _ _ _ _⟩
    · rfl
  rw [hs_0, hs_1, hs_2]
private lemma c_min_deg_de01s_sym (x : CG5) : c_min_deg_de01s (swap34CG5 x) = c_min_deg_de01s x := by
  dsimp only [c_min_deg_de01s]
  have hs_0 : t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_min_deg_r3_012_000 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_min_deg_r3_012_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_min_deg_r3_012_000 ⟨_, idx_r3_012_000_lt _ _ _ _⟩ ⟨_, idx_r3_012_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_min_deg_r3_012_001 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_min_deg_r3_012_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_min_deg_r3_012_001 ⟨_, idx_r3_012_001_lt _ _ _ _⟩ ⟨_, idx_r3_012_001_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_min_deg_r3_012_011 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_min_deg_r3_012_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_min_deg_r3_012_011 ⟨_, idx_r3_012_011_lt _ _ _ _⟩ ⟨_, idx_r3_012_011_lt _ _ _ _⟩
    · rfl
  rw [hs_0, hs_1, hs_2]
private lemma c_min_deg_cd00s_sym (x : CG5) : c_min_deg_cd00s (swap23CG5 x) = c_min_deg_cd00s x := by
  dsimp only [c_min_deg_cd00s]
  have hs_0 : t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_min_deg_cb_r2_00 (swap23CG5 x) = t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_min_deg_cb_r2_00 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_min_deg_cb_r2_00 ⟨_, idx_cb_r2_00_lt _ _ _⟩ ⟨_, idx_cb_r2_00_lt _ _ _⟩)
  have hs_1 : t_q0_ab_tree 0 coeff_min_deg_q0ab00 (swap23CG5 x) = t_q0_ab_tree 0 coeff_min_deg_q0ab00 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  rw [hs_0, hs_1]
private lemma c_min_deg_cd01s_sym (x : CG5) : c_min_deg_cd01s (swap23CG5 x) = c_min_deg_cd01s x := by
  dsimp only [c_min_deg_cd01s]
  have hs_0 : t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_min_deg_cb_r2_01 (swap23CG5 x) = t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_min_deg_cb_r2_01 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_min_deg_cb_r2_01 ⟨_, idx_cb_r2_01_lt _ _ _⟩ ⟨_, idx_cb_r2_01_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_min_deg_deg_r2_01_0 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_min_deg_deg_r2_01_0 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_min_deg_deg_r2_01_0 ⟨_, idx_deg_r2_01_0_lt _ _ _⟩ ⟨_, idx_deg_r2_01_0_lt _ _ _⟩)
  have hs_2 : t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_min_deg_deg_r2_01_1 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_min_deg_deg_r2_01_1 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_min_deg_deg_r2_01_1 ⟨_, idx_deg_r2_01_1_lt _ _ _⟩ ⟨_, idx_deg_r2_01_1_lt _ _ _⟩)
  have hs_3 : t_q0_ab_tree 1 coeff_min_deg_q0ab01 (swap23CG5 x) = t_q0_ab_tree 1 coeff_min_deg_q0ab01 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_4 : t_q3a_ab_tree 1 coeff_min_deg_q3aab01 (swap23CG5 x) = t_q3a_ab_tree 1 coeff_min_deg_q3aab01 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private def cert_min_deg (g : CG5) : ℤ :=
  (0 : ℤ) + t_sos_u2_one_mat Q_min_deg_u2_one g + t_sos_r1_0_mat Q_min_deg_r1_0 g + (0 : ℤ) + ((c_min_deg_de00s g + c_min_deg_de00a g) + (c_min_deg_de01s g + c_min_deg_de01a g)) + ((c_min_deg_cd00s g + c_min_deg_cd00a g) + (c_min_deg_cd01s g + c_min_deg_cd01a g))
private def symFast_min_deg (g : CG5) : ℤ :=
  (0 : ℤ) + sum_u2_fast Q_min_deg_u2_one g + sum_r1_fast Q_min_deg_r1_0 g + (0 : ℤ) + sum_de_fast c_min_deg_de00s c_min_deg_de00a c_min_deg_de01s c_min_deg_de01a g + sum_cd_fast c_min_deg_cd00s c_min_deg_cd00a c_min_deg_cd01s c_min_deg_cd01a g
private lemma symEval720_cert_min_deg_eq (g : CG5) : symEval720 cert_min_deg g = symFast_min_deg g := by
  unfold cert_min_deg symFast_min_deg
  rw [symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_zero]
  rw [symEval720_u2_mat Q_min_deg_u2_one hQsym_min_deg_u2_one g, symEval720_r1_mat Q_min_deg_r1_0 hQsym_min_deg_r1_0 g, symEval720_de_fast c_min_deg_de00s c_min_deg_de00a c_min_deg_de01s c_min_deg_de01a c_min_deg_de00s_zero c_min_deg_de00a_zero c_min_deg_de01s_zero c_min_deg_de01a_zero c_min_deg_de00s_sym c_min_deg_de01s_sym g, symEval720_cd_fast c_min_deg_cd00s c_min_deg_cd00a c_min_deg_cd01s c_min_deg_cd01a c_min_deg_cd00s_zero c_min_deg_cd00a_zero c_min_deg_cd01s_zero c_min_deg_cd01a_zero c_min_deg_cd00s_sym c_min_deg_cd01s_sym g]
private lemma cert_min_deg_neg_0 : ∀ i : Fin 10, symFast_min_deg (canon71 i.val) < 0 := by decide +kernel
private lemma cert_min_deg_neg_1 : ∀ i : Fin 10, symFast_min_deg (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_min_deg_neg_2 : ∀ i : Fin 10, symFast_min_deg (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_min_deg_neg_3 : ∀ i : Fin 10, symFast_min_deg (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_min_deg_neg_4 : ∀ i : Fin 10, symFast_min_deg (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_min_deg_neg_5 : ∀ i : Fin 10, symFast_min_deg (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_min_deg_neg_6 : ∀ i : Fin 11, symFast_min_deg (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_min_deg_neg : ∀ k : Fin 71, symEval720 cert_min_deg (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_min_deg (canon71 n) < 0) cert_min_deg_neg_0 cert_min_deg_neg_1 cert_min_deg_neg_2 cert_min_deg_neg_3 cert_min_deg_neg_4 cert_min_deg_neg_5 cert_min_deg_neg_6
  intro k; rw [symEval720_cert_min_deg_eq]; exact h k

private lemma caseB_3col_min_deg_lt_301_1000 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ)) :
    ∃ v : V, 1000 * (H.neighborSet v).ncard < 301 * Fintype.card V := by
  classical
  by_contra hno; push Not at hno
  have hmd : ∀ a : V, (301 : ℤ) * (Fintype.card V : ℤ) ≤ (1000 : ℤ) * ((H.neighborSet a).ncard : ℤ) := fun a => by
    exact_mod_cast hno a
  refine flag5_3col_refute H hTF hn col hcol cert_min_deg cert_min_deg_neg (fun π => ?_)
  set col' : V → Fin 3 := π ∘ col
  dsimp only [cert_min_deg]
  have h_e : 0 ≤ ∑ v : Fin 5 → V, (0 : ℤ) := by
    exact sum_zero_nonneg
  have h_u2 : 0 ≤ ∑ v : Fin 5 → V, t_sos_u2_one_mat Q_min_deg_u2_one (maskCG5 H col' v) := by
    have h := sum_t_sos_u2_one_list_nonneg H col' [(30, w_min_deg_68)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num)
    simpa only [t_sos_u2_one_mat_eq [(30, w_min_deg_68)] Q_min_deg_u2_one hQeq_min_deg_u2_one] using h
  have h_r1 : 0 ≤ ∑ v : Fin 5 → V, t_sos_r1_0_mat Q_min_deg_r1_0 (maskCG5 H col' v) := by
    have h := sum_t_sos_r1_0_list_nonneg H col' [(442, w_min_deg_34), (48, w_min_deg_35), (20, w_min_deg_36), (383, w_min_deg_37), (8890, w_min_deg_38), (13163, w_min_deg_39)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    simpa only [t_sos_r1_0_mat_eq [(442, w_min_deg_34), (48, w_min_deg_35), (20, w_min_deg_36), (383, w_min_deg_37), (8890, w_min_deg_38), (13163, w_min_deg_39)] Q_min_deg_r1_0 hQeq_min_deg_r1_0] using h
  have h_fl : 0 ≤ ∑ v : Fin 5 → V, (0 : ℤ) := by
    exact sum_zero_nonneg
  have h_de00s : 0 ≤ ∑ v : Fin 5 → V, c_min_deg_de00s (maskCG5 H col' v) := by
    dsimp only [c_min_deg_de00s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false false idx_r3_001_000 [(2118, w_min_deg_40), (352393, w_min_deg_41)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false false 14 idx_r3_001_000 idx_r3_001_000_lt [(2118, w_min_deg_40), (352393, w_min_deg_41)] Q_min_deg_r3_001_000 hQeq_min_deg_r3_001_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false true idx_r3_001_001 [(506, w_min_deg_42), (128065, w_min_deg_43), (93443, w_min_deg_44), (347006, w_min_deg_45)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false true 12 idx_r3_001_001 idx_r3_001_001_lt [(506, w_min_deg_42), (128065, w_min_deg_43), (93443, w_min_deg_44), (347006, w_min_deg_45)] Q_min_deg_r3_001_001 hQeq_min_deg_r3_001_001] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false true true idx_r3_001_011 [(2868, w_min_deg_46), (2795, w_min_deg_47), (36988, w_min_deg_48)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false true true 11 idx_r3_001_011 idx_r3_001_011_lt [(2868, w_min_deg_46), (2795, w_min_deg_47), (36988, w_min_deg_48)] Q_min_deg_r3_001_011 hQeq_min_deg_r3_001_011] using h)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (hs_0) hs_1) hs_2
  have h_de00a : 0 ≤ ∑ v : Fin 5 → V, c_min_deg_de00a (maskCG5 H col' v) := by
    dsimp only [c_min_deg_de00a]
    have hs_0 := sum_t_mindeg_tree_nonneg H col' 0 301 1000 hmd coeff_min_deg_mindeg00 hnn_min_deg_mindeg00
    exact hs_0
  have h_de01s : 0 ≤ ∑ v : Fin 5 → V, c_min_deg_de01s (maskCG5 H col' v) := by
    dsimp only [c_min_deg_de01s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false false idx_r3_012_000 [(1907, w_min_deg_49), (4735291, w_min_deg_50)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false false 12 idx_r3_012_000 idx_r3_012_000_lt [(1907, w_min_deg_49), (4735291, w_min_deg_50)] Q_min_deg_r3_012_000 hQeq_min_deg_r3_012_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false true idx_r3_012_001 [(5340, w_min_deg_51), (13585, w_min_deg_52), (16698, w_min_deg_53), (45360, w_min_deg_54)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false true 11 idx_r3_012_001 idx_r3_012_001_lt [(5340, w_min_deg_51), (13585, w_min_deg_52), (16698, w_min_deg_53), (45360, w_min_deg_54)] Q_min_deg_r3_012_001 hQeq_min_deg_r3_012_001] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false true true idx_r3_012_011 [(515, w_min_deg_55), (38844, w_min_deg_56)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false true true 10 idx_r3_012_011 idx_r3_012_011_lt [(515, w_min_deg_55), (38844, w_min_deg_56)] Q_min_deg_r3_012_011 hQeq_min_deg_r3_012_011] using h)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (hs_0) hs_1) hs_2
  have h_de01a : 0 ≤ ∑ v : Fin 5 → V, c_min_deg_de01a (maskCG5 H col' v) := by
    dsimp only [c_min_deg_de01a]
    have hs_0 := sum_t_mindeg_tree_nonneg H col' 1 301 1000 hmd coeff_min_deg_mindeg01 hnn_min_deg_mindeg01
    exact hs_0
  have h_cd00s : 0 ≤ ∑ v : Fin 5 → V, c_min_deg_cd00s (maskCG5 H col' v) := by
    dsimp only [c_min_deg_cd00s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 0 idx_cb_r2_00 [(494, w_min_deg_57), (41910, w_min_deg_58), (1159731, w_min_deg_59), (1148021, w_min_deg_60)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_cb_r2_mat_eq 0 0 9 idx_cb_r2_00 idx_cb_r2_00_lt [(494, w_min_deg_57), (41910, w_min_deg_58), (1159731, w_min_deg_59), (1148021, w_min_deg_60)] Q_min_deg_cb_r2_00 hQeq_min_deg_cb_r2_00] using h)
    have hs_1 := sum_t_q0_ab_tree_nonneg H col' hCaseB hQ0 0 coeff_min_deg_q0ab00 hnn_min_deg_q0ab00
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (hs_0) hs_1
  have h_cd00a : 0 ≤ ∑ v : Fin 5 → V, c_min_deg_cd00a (maskCG5 H col' v) := by
    dsimp only [c_min_deg_cd00a]
    have hs_0 := sum_t_cb_tree_nonneg H col' hCaseB 0 coeff_min_deg_cb00 hnn_min_deg_cb00
    exact hs_0
  have h_cd01s : 0 ≤ ∑ v : Fin 5 → V, c_min_deg_cd01s (maskCG5 H col' v) := by
    dsimp only [c_min_deg_cd01s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 1 idx_cb_r2_01 [(7285, w_min_deg_61), (473, w_min_deg_62), (37043, w_min_deg_63), (30244, w_min_deg_64), (125561, w_min_deg_65)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_cb_r2_mat_eq 0 1 8 idx_cb_r2_01 idx_cb_r2_01_lt [(7285, w_min_deg_61), (473, w_min_deg_62), (37043, w_min_deg_63), (30244, w_min_deg_64), (125561, w_min_deg_65)] Q_min_deg_cb_r2_01 hQeq_min_deg_cb_r2_01] using h)
    have hs_1 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 false idx_deg_r2_01_0 [(4336, w_min_deg_66)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 false 8 idx_deg_r2_01_0 idx_deg_r2_01_0_lt [(4336, w_min_deg_66)] Q_min_deg_deg_r2_01_0 hQeq_min_deg_deg_r2_01_0] using h)
    have hs_2 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 true idx_deg_r2_01_1 [(28809, w_min_deg_67)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 true 7 idx_deg_r2_01_1 idx_deg_r2_01_1_lt [(28809, w_min_deg_67)] Q_min_deg_deg_r2_01_1 hQeq_min_deg_deg_r2_01_1] using h)
    have hs_3 := sum_t_q0_ab_tree_nonneg H col' hCaseB hQ0 1 coeff_min_deg_q0ab01 hnn_min_deg_q0ab01
    have hs_4 := sum_t_q3a_ab_tree_nonneg H col' hCaseB hQ3a 1 coeff_min_deg_q3aab01 hnn_min_deg_q3aab01
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3) hs_4
  have h_cd01a : 0 ≤ ∑ v : Fin 5 → V, c_min_deg_cd01a (maskCG5 H col' v) := by
    dsimp only [c_min_deg_cd01a]
    have hs_0 := sum_t_cb_tree_nonneg H col' hCaseB 1 coeff_min_deg_cb01 hnn_min_deg_cb01
    exact hs_0
  simp only [Finset.sum_add_distrib]
  linarith


end CertsStage1

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 V _ H col
  dsimp only
  intro hTF hcol hmax hn12 h3e _ hα hbip h21 h10 hP2_lo hnbr2 hpair hC5 hPet hC6 hCaseB _ _ hheavy _
  classical
  by_contra hno
  push Not at hno
  have hHH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => hno V' hV'
  have hn_pos : 0 < Fintype.card V := by omega
  have hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V :=
    fun v => deg_lt_two_fifths_of_alpha H hTF hα v
  have hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ) := fun W hW =>
    (FlagEngine.three_color_subset_floors H col hcol hn_pos hHH hα W hW).1
  have hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ) := fun W hW =>
    (FlagEngine.three_color_subset_floors H col hcol hn_pos hHH hα W hW).2.1
  have hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ) := fun W hW =>
    (FlagEngine.three_color_subset_floors H col hcol hn_pos hHH hα W hW).2.2
  have hQ : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ) ∧
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ) ∧
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ) :=
    fun W hW => FlagEngine.three_color_subset_floors H col hcol hn_pos hHH hα W hW
  have hC4 : 15 ≤ Fintype.card V →
      ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a :=
    fun hn15 => FlagEngine.exists_C4_of_ge_15 H hTF hn15 h3e
  have h4_25 : 25 * H.edgeSet.ncard < 4 * Fintype.card V ^ 2 :=
    caseB_3col_edge_lt_4_25 H hTF col hcol hn_pos hdeg hCaseB hQ0 hQ3a
  have h301 : ∃ v : V, 1000 * (H.neighborSet v).ncard < 301 * Fintype.card V :=
    caseB_3col_min_deg_lt_301_1000 H hTF col hcol hn_pos hdeg hCaseB hQ0 hQ3a
  by_cases h21_cov : ∃ a b c : V, a ≠ b ∧ col a = col b ∧ col c ≠ col a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧
      Fintype.card V ≤ 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard
  · obtain ⟨V', hV1, hV2⟩ := h2 V H col hTF hcol hmax hn12 h3e h4_25 hα hbip h21 h10 hP2_lo
      hnbr2 hpair hC5 hPet hC6 hCaseB h301 hheavy hQ hC4 h21_cov
    exact absurd hV2 (not_le.mpr (hHH V' hV1))
  · push Not at h21_cov
    obtain ⟨V', hV1, hV2⟩ := h1 V H col hTF hcol hmax hn12 h3e h4_25 hα hbip h21 h10 hP2_lo
      hnbr2 hpair hC5 hPet hC6 hCaseB h301 hheavy hQ hC4 h21_cov
    exact absurd hV2 (not_le.mpr (hHH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1
