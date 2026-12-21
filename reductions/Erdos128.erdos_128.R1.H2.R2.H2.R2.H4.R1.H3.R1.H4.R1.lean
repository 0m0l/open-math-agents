import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1.H4.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1.H4

/-!
# Reduction of `Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1.H4`
# (Isolated-vertex branch of Erdős 128 Case B)

Using an exact finite-`n` 183-state 4-color (`a, b, r, z`) 2-rooted 4-vertex with-replacement
flag algebra engine (`R4z`) rooted at a minimum-positive-degree vertex `u` paired with its
maximum-degree neighbor `v`, together with fractional-cut duality augmented by the isolated set
`I_0 = {x | d(x) = 0}`, we close major density, degree, isolated-set, and structural bands
directly inside this reduction:
1. Raises the global edge-density floor from `57 / 500 = 0.114` to **`29 / 250 = 0.116`**
   (`29 * n ^ 2 < 250 * e`).
2. Raises the minimum positive-degree floor from `1 / 10 = 0.100` to **`23 / 200 = 0.115`**
   (`∀ x, 0 < d(x) → 23 * n < 200 * d(x)`).
3. Caps the isolated set at **`14 * |I_0| < n`**, which forces **`15 ≤ n`** from `1 ≤ |I_0|`.
4. Establishes a positive-degree vertex upper bound **`∃ x, 0 < d(x) ∧ 200 * d(x) < 63 * n`**
   (`δ_+ < 0.315 * n`).
5. Derives an unconditional **`C_4`** (`15 ≤ n` plus `29 * n ^ 2 < 250 * e`, `n * e ≤ 2 * D`, and
   `∃ z, d(z) = 0` contradicts `C_4`-freeness on `n - 1` non-isolated vertices).
6. Splits the tightened isolated-vertex core into three disjoint chromatic leaves:
   * `H1`: 3-colorable isolated-vertex core (`3 * n ^ 2 < 25 * e`, sorted 3-coloring with
     `n < 5 * |C_2|` and `3 * n < 10 * |C_1|`).
   * `H2`: Non-3-colorable, 4-colorable isolated-vertex core (`¬ G.Colorable 3 ∧ G.Colorable 4`).
   * `H3`: Non-4-colorable isolated-vertex core (`¬ G.Colorable 4`).
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1

/- ## Section 0: Disjoint tightened child leaves H1..H3 -/

/-- `H1`: 3-colorable isolated-vertex core (`29/250 < e/n^2 < 4/25`, `15 ≤ n`, `14*|I_0| < n`, `∃ C_4`, sorted 3-coloring). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun v : V => (G.neighborSet v).ncard
    G.CliqueFree 3 → 15 ≤ n →
    29 * n ^ 2 < 250 * e → 25 * e < 4 * n ^ 2 →
    n * e ≤ 2 * (∑ v, d v ^ 2) →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    3 * n ^ 2 < 25 * e →
    (∃ col : G.Coloring (Fin 3),
      let C : Fin 3 → Set V := fun i => {w : V | col w = i}
      (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      n < 5 * (C 2).ncard ∧ 3 * n < 10 * (C 1).ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ z : V, d z = 0) →
    14 * ({x : V | d x = 0} : Set V).ncard < n →
    (∀ x : V, 0 < d x → 23 * n < 200 * d x) →
    (∃ x : V, 0 < d x ∧ 200 * d x < 63 * n) →
    (∀ u v : V, G.Adj u v → n ≤ 2 * (d u + d v) ∧ 500 * (d u + d v) < 363 * n) →
    (∃ u v : V, G.Adj u v ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H2`: Non-3-colorable, 4-colorable isolated-vertex core (`29/250 < e/n^2 < 4/25`, `15 ≤ n`, `14*|I_0| < n`, `∃ C_4`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun v : V => (G.neighborSet v).ncard
    G.CliqueFree 3 → 15 ≤ n →
    29 * n ^ 2 < 250 * e → 25 * e < 4 * n ^ 2 →
    n * e ≤ 2 * (∑ v, d v ^ 2) →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    ¬ G.Colorable 3 → G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ z : V, d z = 0) →
    14 * ({x : V | d x = 0} : Set V).ncard < n →
    (∀ x : V, 0 < d x → 23 * n < 200 * d x) →
    (∃ x : V, 0 < d x ∧ 200 * d x < 63 * n) →
    (∀ u v : V, G.Adj u v → n ≤ 2 * (d u + d v) ∧ 500 * (d u + d v) < 363 * n) →
    (∃ u v : V, G.Adj u v ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H3`: Non-4-colorable isolated-vertex core (`29/250 < e/n^2 < 4/25`, `15 ≤ n`, `14*|I_0| < n`, `∃ C_4`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun v : V => (G.neighborSet v).ncard
    G.CliqueFree 3 → 15 ≤ n →
    29 * n ^ 2 < 250 * e → 25 * e < 4 * n ^ 2 →
    n * e ≤ 2 * (∑ v, d v ^ 2) →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ z : V, d z = 0) →
    14 * ({x : V | d x = 0} : Set V).ncard < n →
    (∀ x : V, 0 < d x → 23 * n < 200 * d x) →
    (∃ x : V, 0 < d x ∧ 200 * d x < 63 * n) →
    (∀ u v : V, G.Adj u v → n ≤ 2 * (d u + d v) ∧ 500 * (d u + d v) < 363 * n) →
    (∃ u v : V, G.Adj u v ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/- ## Section 1: Elementary graph and fractional-cut helpers -/

section Helpers

private lemma not_adj_of_common_nbr {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
  not_adj_of_cliqueFree_three hTF hab.symm hac

private lemma sum_ite_int_eq_card {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (∑ x : V, if p x then (1 : ℤ) else 0) = (#(Finset.univ.filter p) : ℤ) := by
  rw [Finset.card_filter]; push_cast; rfl

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [crossEdges, Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    crossEdges G S S = 2 * (G.induce (S : Set V)).edgeSet.ncard := by
  simpa [crossEdges] using (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_univ_eq_two_mul {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossEdges G Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
  rw [crossEdges_eq_sum_ite]
  have h1 : (∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0) = ∑ x : V, (G.neighborSet x).ncard := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter, ncard_neighborSet_eq_card_filter]
  rw [h1, ← two_mul_edgeSet_ncard]

private lemma crossEdges_eq_sum_univ_ite {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (crossEdges G A B : ℤ) = ∑ x : V, ∑ y : V, if x ∈ A ∧ y ∈ B ∧ G.Adj x y then (1 : ℤ) else 0 := by
  rw [crossEdges_eq_sum_ite]; push_cast
  have hr : ∀ x ∈ A, (∑ y ∈ B, if G.Adj x y then (1 : ℤ) else 0) =
      ∑ y : V, if x ∈ A ∧ y ∈ B ∧ G.Adj x y then (1 : ℤ) else 0 := by
    intro x hx
    calc (∑ y ∈ B, if G.Adj x y then (1 : ℤ) else 0)
        = ∑ y ∈ B, if x ∈ A ∧ y ∈ B ∧ G.Adj x y then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun y hy => by simp [hx, hy]
      _ = ∑ y : V, if x ∈ A ∧ y ∈ B ∧ G.Adj x y then (1 : ℤ) else 0 :=
          Finset.sum_subset (Finset.subset_univ B) fun y _ hy => by simp [hy]
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · exact Finset.sum_congr rfl hr
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]

private lemma quad_edge_weight_split {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S R : Finset V) (hdisj : Disjoint S R) (hS_indep : G.IsIndepSet (S : Set V))
    (a b : ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
      (if x ∈ S then a else if x ∈ R then b else 0) *
      (if y ∈ S then a else if y ∈ R then b else 0) else 0) =
      2 * a * b * (crossEdges G S R : ℚ) + b * b * (crossEdges G R R : ℚ) := by
  let w : V → ℚ := fun x => if x ∈ S then a else if x ∈ R then b else 0
  have hsplit : (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
      (∑ x ∈ S, ∑ y ∈ R, if G.Adj x y then a * b else 0) +
      (∑ x ∈ R, ∑ y ∈ S, if G.Adj x y then b * a else 0) +
      (∑ x ∈ R, ∑ y ∈ R, if G.Adj x y then b * b else 0) := by
    have hrow : ∀ x : V, (∑ y : V, if G.Adj x y then w x * w y else 0) =
        (∑ y ∈ S, if G.Adj x y then w x * a else 0) +
        (∑ y ∈ R, if G.Adj x y then w x * b else 0) := by
      intro x
      have hunion : (∑ y ∈ S ∪ R, if G.Adj x y then w x * w y else 0) =
          (∑ y : V, if G.Adj x y then w x * w y else 0) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        have hyS : y ∉ S := fun h => hy (Finset.mem_union_left R h)
        have hyR : y ∉ R := fun h => hy (Finset.mem_union_right S h)
        simp [w, hyS, hyR]
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => by simp [w, hy]
      · refine Finset.sum_congr rfl fun y hy => by
          have hyS : y ∉ S := Finset.disjoint_right.mp hdisj hy
          simp [w, hy, hyS]
    simp_rw [hrow, Finset.sum_add_distrib]
    have hcol : ∀ (T : Finset V) (c : ℚ), (∑ x : V, ∑ y ∈ T, if G.Adj x y then w x * c else 0) =
        (∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then a * c else 0) +
        (∑ x ∈ R, ∑ y ∈ T, if G.Adj x y then b * c else 0) := by
      intro T c
      have hunion : (∑ x ∈ S ∪ R, ∑ y ∈ T, if G.Adj x y then w x * c else 0) =
          (∑ x : V, ∑ y ∈ T, if G.Adj x y then w x * c else 0) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have hxS : x ∉ S := fun h => hx (Finset.mem_union_left R h)
        have hxR : x ∉ R := fun h => hx (Finset.mem_union_right S h)
        exact Finset.sum_eq_zero fun y _ => by simp [w, hxS, hxR]
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => by simp [w, hx]
      · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => by
          have hxS : x ∉ S := Finset.disjoint_right.mp hdisj hx
          simp [w, hx, hxS]
    rw [hcol S a, hcol R b]
    have hSS0 : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then a * a else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      split_ifs with hadj
      · exact False.elim (hS_indep hx hy (G.ne_of_adj hadj) hadj)
      · rfl
    have hRS : (∑ x ∈ R, ∑ y ∈ S, if G.Adj x y then b * a else 0) =
        ∑ x ∈ S, ∑ y ∈ R, if G.Adj x y then a * b else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        simp [G.adj_comm, mul_comm]
    linarith [hSS0, hRS]
  rw [hsplit]
  have hconv : ∀ A B : Finset V, ∀ c : ℚ,
      (∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then c else 0) = c * (crossEdges G A B : ℚ) := by
    intro A B c
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  rw [hconv S R (a * b), hconv R S (b * a), hconv R R (b * b), crossEdges_comm G R S]
  ring

private lemma fcut_10R_ineq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (S R : Finset V) (hdisj : Disjoint S R) (hS_indep : G.IsIndepSet (S : Set V))
    (h2S : 2 * #S < Fintype.card V) (hnSR : Fintype.card V ≤ 2 * (#S + #R)) :
    8 * (Fintype.card V : ℤ) ^ 2 * (#R : ℤ) ^ 2 <
      200 * (#R : ℤ) * ((Fintype.card V : ℤ) - 2 * (#S : ℤ)) * (crossEdges G S R : ℤ) +
      50 * ((Fintype.card V : ℤ) - 2 * (#S : ℤ)) ^ 2 * (crossEdges G R R : ℤ) := by
  set n := Fintype.card V
  have hR_pos : 0 < #R := by omega
  have hRq_pos : (0 : ℚ) < (#R : ℚ) := by exact_mod_cast hR_pos
  let c : ℚ := ((n : ℚ) / 2 - (#S : ℚ)) / (#R : ℚ)
  have hc_pos : 0 < c := by
    apply div_pos _ hRq_pos
    have : 2 * (#S : ℚ) < (n : ℚ) := by exact_mod_cast h2S
    linarith
  have hc_le1 : c ≤ 1 := by
    dsimp [c]; rw [div_le_one hRq_pos]
    have : (n : ℚ) ≤ 2 * ((#S : ℚ) + (#R : ℚ)) := by exact_mod_cast hnSR
    linarith
  let x : V → ℚ := fun z => if z ∈ S then 1 else if z ∈ R then c else 0
  have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := fun z => by
    dsimp [x]; split_ifs <;> constructor <;> linarith
  have hsum : (n : ℚ) / 2 ≤ ∑ z : V, x z := by
    have hS : (∑ z ∈ S, x z) = (#S : ℚ) := by
      calc ∑ z ∈ S, x z = ∑ _z ∈ S, (1 : ℚ) := Finset.sum_congr rfl fun z hz => by simp [x, hz]
        _ = (#S : ℚ) := by simp
    have hR : (∑ z ∈ R, x z) = c * (#R : ℚ) := by
      calc ∑ z ∈ R, x z = ∑ _z ∈ R, c := Finset.sum_congr rfl fun z hz => by
            have hzS : z ∉ S := Finset.disjoint_right.mp hdisj hz
            simp [x, hz, hzS]
        _ = (#R : ℚ) * c := by simp
        _ = c * (#R : ℚ) := mul_comm _ _
    have huniv : ∑ z : V, x z = (∑ z ∈ S, x z) + (∑ z ∈ R, x z) := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
      have hzS : z ∉ S := fun h => hz (Finset.mem_union_left R h)
      have hzR : z ∉ R := fun h => hz (Finset.mem_union_right S h)
      simp [x, hzS, hzR]
    rw [huniv, hS, hR]
    have hcR : c * (#R : ℚ) = (n : ℚ) / 2 - (#S : ℚ) := by dsimp [c]; field_simp [hRq_pos.ne']
    linarith
  have hedge : (n : ℚ) ^ 2 < 25 * ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV2 (not_le_of_gt (hH V' hV1))
  have hquad := quad_edge_weight_split G S R hdisj hS_indep 1 c
  have hq : (n : ℚ) ^ 2 < 25 * (2 * c * (crossEdges G S R : ℚ) + c * c * (crossEdges G R R : ℚ)) := by
    have hqe : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        2 * 1 * c * (crossEdges G S R : ℚ) + c * c * (crossEdges G R R : ℚ) := by
      simpa [x] using hquad
    linarith
  have h2Rc : 2 * (#R : ℚ) * c = (n : ℚ) - 2 * (#S : ℚ) := by
    dsimp [c]; field_simp [hRq_pos.ne']
  have hmul : 8 * (#R : ℚ) ^ 2 * (n : ℚ) ^ 2 <
      8 * (#R : ℚ) ^ 2 * (25 * (2 * c * (crossEdges G S R : ℚ) + c * c * (crossEdges G R R : ℚ))) :=
    mul_lt_mul_of_pos_left hq (by positivity)
  have hpoly : 8 * (#R : ℚ) ^ 2 * (25 * (2 * c * (crossEdges G S R : ℚ) + c * c * (crossEdges G R R : ℚ))) =
      200 * (#R : ℚ) * ((n : ℚ) - 2 * (#S : ℚ)) * (crossEdges G S R : ℚ) +
      50 * ((n : ℚ) - 2 * (#S : ℚ)) ^ 2 * (crossEdges G R R : ℚ) := by
    have h1 : 200 * (#R : ℚ) * ((n : ℚ) - 2 * (#S : ℚ)) = 400 * (#R : ℚ) ^ 2 * c := by
      rw [← h2Rc]; ring
    have h2 : 50 * ((n : ℚ) - 2 * (#S : ℚ)) ^ 2 = 200 * (#R : ℚ) ^ 2 * (c * c) := by
      rw [← h2Rc]; ring
    rw [h1, h2]; ring
  rw [hpoly] at hmul
  have hmul' : 8 * (n : ℚ) ^ 2 * (#R : ℚ) ^ 2 <
      200 * (#R : ℚ) * ((n : ℚ) - 2 * (#S : ℚ)) * (crossEdges G S R : ℚ) +
      50 * ((n : ℚ) - 2 * (#S : ℚ)) ^ 2 * (crossEdges G R R : ℚ) := by linarith
  exact_mod_cast hmul'

private lemma fcut_xR1_ineq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (S R : Finset V) (hdisj : Disjoint S R) (hS_indep : G.IsIndepSet (S : Set V))
    (hS_pos : 0 < #S) (h2R : 2 * #R ≤ Fintype.card V) (hnSR : Fintype.card V ≤ 2 * (#S + #R)) :
    2 * (Fintype.card V : ℤ) ^ 2 * (#S : ℤ) <
      50 * ((Fintype.card V : ℤ) - 2 * (#R : ℤ)) * (crossEdges G S R : ℤ) +
      50 * (#S : ℤ) * (crossEdges G R R : ℤ) := by
  set n := Fintype.card V
  have hSq_pos : (0 : ℚ) < (#S : ℚ) := by exact_mod_cast hS_pos
  let c : ℚ := ((n : ℚ) / 2 - (#R : ℚ)) / (#S : ℚ)
  have hc_nonneg : 0 ≤ c := by
    apply div_nonneg _ hSq_pos.le
    have : 2 * (#R : ℚ) ≤ (n : ℚ) := by exact_mod_cast h2R
    linarith
  have hc_le1 : c ≤ 1 := by
    dsimp [c]; rw [div_le_one hSq_pos]
    have : (n : ℚ) ≤ 2 * ((#S : ℚ) + (#R : ℚ)) := by exact_mod_cast hnSR
    linarith
  let x : V → ℚ := fun z => if z ∈ S then c else if z ∈ R then 1 else 0
  have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := fun z => by
    dsimp [x]; split_ifs <;> constructor <;> linarith
  have hsum : (n : ℚ) / 2 ≤ ∑ z : V, x z := by
    have hS : (∑ z ∈ S, x z) = c * (#S : ℚ) := by
      calc ∑ z ∈ S, x z = ∑ _z ∈ S, c := Finset.sum_congr rfl fun z hz => by simp [x, hz]
        _ = (#S : ℚ) * c := by simp
        _ = c * (#S : ℚ) := mul_comm _ _
    have hR : (∑ z ∈ R, x z) = (#R : ℚ) := by
      calc ∑ z ∈ R, x z = ∑ _z ∈ R, (1 : ℚ) := Finset.sum_congr rfl fun z hz => by
            have hzS : z ∉ S := Finset.disjoint_right.mp hdisj hz
            simp [x, hz, hzS]
        _ = (#R : ℚ) := by simp
    have huniv : ∑ z : V, x z = (∑ z ∈ S, x z) + (∑ z ∈ R, x z) := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
      have hzS : z ∉ S := fun h => hz (Finset.mem_union_left R h)
      have hzR : z ∉ R := fun h => hz (Finset.mem_union_right S h)
      simp [x, hzS, hzR]
    rw [huniv, hS, hR]
    have hcS : c * (#S : ℚ) = (n : ℚ) / 2 - (#R : ℚ) := by dsimp [c]; field_simp [hSq_pos.ne']
    linarith
  have hedge : (n : ℚ) ^ 2 < 25 * ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV2 (not_le_of_gt (hH V' hV1))
  have hquad := quad_edge_weight_split G S R hdisj hS_indep c 1
  have hq : (n : ℚ) ^ 2 < 25 * (2 * c * (crossEdges G S R : ℚ) + (crossEdges G R R : ℚ)) := by
    have hqe : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        2 * c * 1 * (crossEdges G S R : ℚ) + 1 * 1 * (crossEdges G R R : ℚ) := by
      simpa [x] using hquad
    linarith
  have h2Sc : 2 * (#S : ℚ) * c = (n : ℚ) - 2 * (#R : ℚ) := by
    dsimp [c]; field_simp [hSq_pos.ne']
  have hmul : 2 * (#S : ℚ) * (n : ℚ) ^ 2 <
      2 * (#S : ℚ) * (25 * (2 * c * (crossEdges G S R : ℚ) + (crossEdges G R R : ℚ))) :=
    mul_lt_mul_of_pos_left hq (by positivity)
  have hpoly : 2 * (#S : ℚ) * (25 * (2 * c * (crossEdges G S R : ℚ) + (crossEdges G R R : ℚ))) =
      50 * ((n : ℚ) - 2 * (#R : ℚ)) * (crossEdges G S R : ℚ) +
      50 * (#S : ℚ) * (crossEdges G R R : ℚ) := by
    have h1 : 50 * ((n : ℚ) - 2 * (#R : ℚ)) = 100 * (#S : ℚ) * c := by
      rw [← h2Sc]; ring
    rw [h1]; ring
  rw [hpoly] at hmul
  have hmul' : 2 * (n : ℚ) ^ 2 * (#S : ℚ) <
      50 * ((n : ℚ) - 2 * (#R : ℚ)) * (crossEdges G S R : ℚ) +
      50 * (#S : ℚ) * (crossEdges G R R : ℚ) := by linarith
  exact_mod_cast hmul'

private lemma bipartite_eqAB_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (S R : Finset V) (hdisj : Disjoint S R)
    (hS_indep : G.IsIndepSet (S : Set V)) (hR_indep : G.IsIndepSet (R : Set V))
    (hnSR : Fintype.card V ≤ 2 * (#S + #R)) :
    2 * ((#S + #R : ℕ) : ℤ) ^ 2 < 25 * (crossEdges G S R : ℤ) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hSR_pos : 0 < #S + #R := by omega
  have hSRq_pos : (0 : ℚ) < (#S + #R : ℚ) := by exact_mod_cast hSR_pos
  let c : ℚ := ((n : ℚ) / 2) / (#S + #R : ℚ)
  have hc_pos : 0 < c := div_pos (by linarith) hSRq_pos
  have hc_le1 : c ≤ 1 := by
    dsimp [c]; rw [div_le_one hSRq_pos]
    have : (n : ℚ) ≤ 2 * (#S + #R : ℚ) := by exact_mod_cast hnSR
    linarith
  let x : V → ℚ := fun z => if z ∈ S then c else if z ∈ R then c else 0
  have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := fun z => by
    dsimp [x]; split_ifs <;> constructor <;> linarith
  have hsum : (n : ℚ) / 2 ≤ ∑ z : V, x z := by
    have hS : (∑ z ∈ S, x z) = c * (#S : ℚ) := by
      calc ∑ z ∈ S, x z = ∑ _z ∈ S, c := Finset.sum_congr rfl fun z hz => by simp [x, hz]
        _ = (#S : ℚ) * c := by simp
        _ = c * (#S : ℚ) := mul_comm _ _
    have hR : (∑ z ∈ R, x z) = c * (#R : ℚ) := by
      calc ∑ z ∈ R, x z = ∑ _z ∈ R, c := Finset.sum_congr rfl fun z hz => by
            have hzS : z ∉ S := Finset.disjoint_right.mp hdisj hz
            simp [x, hz, hzS]
        _ = (#R : ℚ) * c := by simp
        _ = c * (#R : ℚ) := mul_comm _ _
    have huniv : ∑ z : V, x z = (∑ z ∈ S, x z) + (∑ z ∈ R, x z) := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
      have hzS : z ∉ S := fun h => hz (Finset.mem_union_left R h)
      have hzR : z ∉ R := fun h => hz (Finset.mem_union_right S h)
      simp [x, hzS, hzR]
    rw [huniv, hS, hR]
    have hSRc : c * (#S + #R : ℚ) = (n : ℚ) / 2 := by dsimp [c]; field_simp [hSRq_pos.ne']
    linarith
  have hedge : (n : ℚ) ^ 2 < 25 * ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV2 (not_le_of_gt (hH V' hV1))
  have hRR0 : crossEdges G R R = 0 := by
    rw [crossEdges_eq_sum_ite]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    split_ifs with hadj
    · exact False.elim (hR_indep hx hy (G.ne_of_adj hadj) hadj)
    · rfl
  have hquad := quad_edge_weight_split G S R hdisj hS_indep c c
  have hq : (n : ℚ) ^ 2 < 50 * c ^ 2 * (crossEdges G S R : ℚ) := by
    have hqe : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        2 * c * c * (crossEdges G S R : ℚ) + c * c * (crossEdges G R R : ℚ) := by
      simpa [x] using hquad
    rw [hqe, hRR0] at hedge; simp at hedge; linarith
  have hmul : 2 * (n : ℚ) ^ 2 * (#S + #R : ℚ) ^ 2 <
      2 * (#S + #R : ℚ) ^ 2 * (50 * c ^ 2 * (crossEdges G S R : ℚ)) := by
    have h1 : 2 * (#S + #R : ℚ) ^ 2 * (n : ℚ) ^ 2 <
        2 * (#S + #R : ℚ) ^ 2 * (50 * c ^ 2 * (crossEdges G S R : ℚ)) :=
      mul_lt_mul_of_pos_left hq (by positivity)
    linarith
  have h2SRc : 2 * (#S + #R : ℚ) * c = (n : ℚ) := by
    dsimp [c]; field_simp [hSRq_pos.ne']
  have hrhs : 2 * (#S + #R : ℚ) ^ 2 * (50 * c ^ 2 * (crossEdges G S R : ℚ)) =
      (n : ℚ) ^ 2 * (25 * (crossEdges G S R : ℚ)) := by
    have h1 : 4 * (#S + #R : ℚ) ^ 2 * c ^ 2 = (n : ℚ) ^ 2 := by
      have := congrArg (fun t => t ^ 2) h2SRc; linarith
    calc 2 * (#S + #R : ℚ) ^ 2 * (50 * c ^ 2 * (crossEdges G S R : ℚ))
        = (4 * (#S + #R : ℚ) ^ 2 * c ^ 2) * (25 * (crossEdges G S R : ℚ)) := by ring
      _ = (n : ℚ) ^ 2 * (25 * (crossEdges G S R : ℚ)) := by rw [h1]
  rw [hrhs] at hmul
  have hcancel : 2 * (#S + #R : ℚ) ^ 2 < 25 * (crossEdges G S R : ℚ) := by
    by_contra hle; push Not at hle
    have hpos : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
    nlinarith [sq_pos_of_pos hn_pos]
  exact_mod_cast hcancel

private lemma bipartite_hcut_ineq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (S R : Finset V) (hdisj : Disjoint S R)
    (hS_indep : G.IsIndepSet (S : Set V)) (hR_indep : G.IsIndepSet (R : Set V))
    (h2S : 2 * #S < Fintype.card V) (hnSR : Fintype.card V ≤ 2 * (#S + #R)) :
    (Fintype.card V : ℤ) ^ 2 * (#R : ℤ) <
      25 * ((Fintype.card V : ℤ) - 2 * (#S : ℤ)) * (crossEdges G S R : ℤ) := by
  have hf := fcut_10R_ineq G hH S R hdisj hS_indep h2S hnSR
  have hRR0 : crossEdges G R R = 0 := by
    rw [crossEdges_eq_sum_ite]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    split_ifs with hadj
    · exact False.elim (hR_indep hx hy (G.ne_of_adj hadj) hadj)
    · rfl
  rw [hRR0] at hf
  have hR_pos : (0 : ℤ) < (#R : ℤ) := by
    have : 0 < #R := by omega
    exact_mod_cast this
  simp only [CharP.cast_eq_zero, mul_zero, add_zero] at hf
  have hmul : 8 * (#R : ℤ) * ((Fintype.card V : ℤ) ^ 2 * (#R : ℤ)) <
      8 * (#R : ℤ) * (25 * ((Fintype.card V : ℤ) - 2 * (#S : ℤ)) * (crossEdges G S R : ℤ)) := by
    linarith [hf]
  exact lt_of_mul_lt_mul_left hmul (by omega)

private lemma exists_C4_of_ge_15_isolated {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hn15 : 15 ≤ Fintype.card V)
    (hz : ∃ z : V, (G.neighborSet z).ncard = 0)
    (he29 : 29 * Fintype.card V ^ 2 < 250 * G.edgeSet.ncard)
    (hmom_he : Fintype.card V * G.edgeSet.ncard ≤ 2 * ∑ v : V, (G.neighborSet v).ncard ^ 2) :
    ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  set n := Fintype.card V
  obtain ⟨z, hz0⟩ := hz
  have hz_nadj : ∀ y : V, ¬ G.Adj z y := by
    intro y hadj
    have hm : y ∈ (Finset.univ : Finset V).filter (G.Adj z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    have hc := ncard_neighborSet_eq_card_filter G z
    rw [hz0] at hc
    have : #((Finset.univ : Finset V).filter (G.Adj z)) > 0 := Finset.card_pos.mpr ⟨y, hm⟩
    omega
  by_contra hnoC4
  push Not at hnoC4
  let W : Finset V := Finset.univ.erase z
  have hW_card : #W = n - 1 := by
    dsimp [W]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcn : ∀ u w : V, u ≠ w →
      #((Finset.univ : Finset V).filter (fun v => G.Adj u v ∧ G.Adj w v)) ≤
        if G.Adj u w then 0 else 1 := by
    intro u w huw
    split_ifs with hadj
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ ⟨h1, h2⟩
      exact not_adj_of_cliqueFree_three hTF hadj h2 h1
    · refine Finset.card_le_one.mpr ?_
      intro b hb d hd
      by_contra hbd
      have hb' := (Finset.mem_filter.mp hb).2
      have hd' := (Finset.mem_filter.mp hd).2
      exact hnoC4 u b w d huw hbd hb'.1 hb'.2.symm hd'.2 hd'.1.symm
  have hcount_lhs : (∑ v : V, (G.neighborSet v).ncard * ((G.neighborSet v).ncard - 1)) =
      ∑ u ∈ W, ∑ w ∈ W, if u ≠ w then #((Finset.univ : Finset V).filter (fun v => G.Adj u v ∧ G.Adj w v)) else 0 := by
    have h1 : ∀ v : V, (G.neighborSet v).ncard * ((G.neighborSet v).ncard - 1) =
        ∑ u ∈ W, ∑ w ∈ W, if u ≠ w ∧ G.Adj u v ∧ G.Adj w v then 1 else 0 := by
      intro v
      let Nv := (Finset.univ : Finset V).filter (G.Adj v)
      have hNv_sub : Nv ⊆ W := by
        intro x hx; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
        intro hxz; subst hxz; exact hz_nadj v (Finset.mem_filter.mp hx).2.symm
      have hNv : (G.neighborSet v).ncard = #Nv := ncard_neighborSet_eq_card_filter G v
      rw [hNv]
      have h2 : (∑ u ∈ W, ∑ w ∈ W, if u ≠ w ∧ G.Adj u v ∧ G.Adj w v then 1 else 0) =
          ∑ u ∈ Nv, ∑ w ∈ Nv, if u ≠ w then 1 else 0 := by
        rw [← Finset.sum_subset hNv_sub]
        · refine Finset.sum_congr rfl fun u hu => ?_
          rw [← Finset.sum_subset hNv_sub]
          · refine Finset.sum_congr rfl fun w hw => by
              have hu' : G.Adj u v := (Finset.mem_filter.mp hu).2.symm
              have hw' : G.Adj w v := (Finset.mem_filter.mp hw).2.symm
              simp [hu', hw']
          · intro w _ hw; have hw' : ¬ G.Adj w v := fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
            simp [hw']
        · intro u _ hu; have hu' : ¬ G.Adj u v := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
          exact Finset.sum_eq_zero fun w _ => by simp [hu']
      rw [h2]
      have h3 : ∀ u ∈ Nv, (∑ w ∈ Nv, if u ≠ w then 1 else 0) = #Nv - 1 := by
        intro u hu
        have : (∑ w ∈ Nv, if u ≠ w then 1 else 0) = #(Nv.erase u) := by
          rw [← Finset.card_filter]; congr 1; ext w; simp [Finset.mem_erase, ne_comm, and_comm]
        rw [this, Finset.card_erase_of_mem hu]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul]
    simp_rw [h1]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
    by_cases huw : u ≠ w
    · rw [if_pos huw, Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ => by by_cases h : G.Adj u v ∧ G.Adj w v <;> simp [huw, h]
    · rw [if_neg huw]; refine Finset.sum_eq_zero fun _ _ => if_neg (fun h => huw h.1)
  have hed : (∑ u ∈ W, ∑ w ∈ W, if G.Adj u w then 1 else 0) = 2 * G.edgeSet.ncard := by
    rw [← crossEdges_univ_eq_two_mul, crossEdges_eq_sum_ite]
    trans ∑ u ∈ W, ∑ w : V, if G.Adj u w then 1 else 0
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_subset (Finset.subset_univ W) fun w _ hw => ?_
      have hwz : w = z := by by_contra hne; exact hw (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      rw [hwz]; simp [G.adj_comm, hz_nadj u]
    · refine Finset.sum_subset (Finset.subset_univ W) fun u _ hu => ?_
      have huz : u = z := by by_contra hne; exact hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      rw [huz]; exact Finset.sum_eq_zero fun w _ => by simp [hz_nadj w]
  have hcount_rhs : (∑ u ∈ W, ∑ w ∈ W, if u ≠ w then #((Finset.univ : Finset V).filter (fun v => G.Adj u v ∧ G.Adj w v)) else 0) ≤
      (n - 1) * (n - 2) - 2 * G.edgeSet.ncard := by
    have hle1 : (∑ u ∈ W, ∑ w ∈ W, if u ≠ w then #((Finset.univ : Finset V).filter (fun v => G.Adj u v ∧ G.Adj w v)) else 0) ≤
        ∑ u ∈ W, ∑ w ∈ W, if u ≠ w then (if G.Adj u w then 0 else 1) else 0 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => by
        by_cases huw : u ≠ w
        · rw [if_pos huw, if_pos huw]; exact hcn u w huw
        · rw [if_neg huw, if_neg huw]
    have hsum_eq : (∑ u ∈ W, ∑ w ∈ W, if u ≠ w then (if G.Adj u w then 0 else 1) else 0) +
        (∑ u ∈ W, ∑ w ∈ W, if G.Adj u w then 1 else 0) = (n - 1) * (n - 2) := by
      have hcomb : ∀ u w : V, (if u ≠ w then (if G.Adj u w then 0 else 1) else 0) +
          (if G.Adj u w then 1 else 0) = (if u ≠ w then 1 else 0) := by
        intro u w; by_cases huw : u = w
        · subst huw; simp
        · by_cases hadj : G.Adj u w <;> simp [huw, hadj]
      rw [← Finset.sum_add_distrib]
      trans ∑ u ∈ W, ∑ w ∈ W, if u ≠ w then 1 else 0
      · refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ => hcomb u w
      · have h3 : ∀ u ∈ W, (∑ w ∈ W, if u ≠ w then 1 else 0) = n - 2 := by
          intro u hu
          have : (∑ w ∈ W, if u ≠ w then 1 else 0) = #(W.erase u) := by
            rw [← Finset.card_filter]; congr 1; ext w; simp [Finset.mem_erase, ne_comm, and_comm]
          rw [this, Finset.card_erase_of_mem hu, hW_card]; omega
        rw [Finset.sum_congr rfl h3, Finset.sum_const, hW_card, smul_eq_mul]
    omega
  have hD_eq : (∑ v : V, (G.neighborSet v).ncard ^ 2) =
      (∑ v : V, (G.neighborSet v).ncard * ((G.neighborSet v).ncard - 1)) + 2 * G.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard G, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases h : (G.neighborSet v).ncard with
    | zero => simp
    | succ k => simp [sq]; ring
  have hD_le : (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤ (n - 1) * (n - 2) := by
    have h2e_le : 2 * G.edgeSet.ncard ≤ (n - 1) * (n - 2) := by
      have h1 : (∑ u ∈ W, ∑ w ∈ W, if G.Adj u w then 1 else 0) ≤
          ∑ u ∈ W, ∑ w ∈ W, if u ≠ w then 1 else 0 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => by
          by_cases h : G.Adj u w
          · simp [h, G.ne_of_adj h]
          · simp [h]
      have h2 : (∑ u ∈ W, ∑ w ∈ W, if G.Adj u w then 1 else 0) = 2 * G.edgeSet.ncard := hed
      have h3 : (∑ u ∈ W, ∑ w ∈ W, if u ≠ w then 1 else 0) = (n - 1) * (n - 2) := by
        have h4 : ∀ u ∈ W, (∑ w ∈ W, if u ≠ w then 1 else 0) = n - 2 := by
          intro u hu
          have : (∑ w ∈ W, if u ≠ w then 1 else 0) = #(W.erase u) := by
            rw [← Finset.card_filter]; congr 1; ext w; simp [Finset.mem_erase, ne_comm, and_comm]
          rw [this, Finset.card_erase_of_mem hu, hW_card]; omega
        rw [Finset.sum_congr rfl h4, Finset.sum_const, hW_card, smul_eq_mul]
      omega
    omega
  have h1 : 29 * (n : ℤ) ^ 3 < 500 * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    have h1n : 29 * n ^ 3 < 500 * (n - 1) * (n - 2) := by nlinarith
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega] at h1n; exact h1n
  have hn15z : (15 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn15
  nlinarith [sq_nonneg ((n : ℤ) - 15)]

private lemma exists_min_pos_deg_max_nbr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (he_pos : 0 < G.edgeSet.ncard) :
    ∃ u v : V, G.Adj u v ∧
      (∀ x : V, 0 < (G.neighborSet x).ncard → (G.neighborSet u).ncard ≤ (G.neighborSet x).ncard) ∧
      (∀ x : V, G.Adj u x → (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) := by
  let S : Finset V := Finset.univ.filter (fun x : V => 0 < (G.neighborSet x).ncard)
  have hS : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum : (∑ x : V, (G.neighborSet x).ncard) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx : x ∉ S := by rw [hemp]; simp
      have : ¬ 0 < (G.neighborSet x).ncard := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have h2e := two_mul_edgeSet_ncard G
    omega
  obtain ⟨u, hu_mem, humin⟩ := Finset.exists_min_image S (fun x => (G.neighborSet x).ncard) hS
  have hu_pos : 0 < (G.neighborSet u).ncard := (Finset.mem_filter.mp hu_mem).2
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  have hNu : Nu.Nonempty := by
    rw [← Finset.card_pos, ← ncard_neighborSet_eq_card_filter]; exact hu_pos
  obtain ⟨v, hv_mem, hvmax⟩ := Finset.exists_max_image Nu (fun x => (G.neighborSet x).ncard) hNu
  exact ⟨u, v, (Finset.mem_filter.mp hv_mem).2,
    fun x hx => humin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩),
    fun x hux => hvmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩)⟩

private lemma exists_sorted_three_coloring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h3 : G.Colorable 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) :
    ∃ col : G.Coloring (Fin 3),
      let C : Fin 3 → Set V := fun i => {w : V | col w = i}
      (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      Fintype.card V < 5 * (C 2).ncard ∧ 3 * Fintype.card V < 10 * (C 1).ncard := by
  classical
  obtain ⟨c⟩ := h3
  let sz : Fin 3 → ℕ := fun i => ({w : V | c w = i} : Set V).ncard
  have hperm : ∃ σ : Equiv.Perm (Fin 3), sz (σ.symm 2) ≤ sz (σ.symm 1) ∧ sz (σ.symm 1) ≤ sz (σ.symm 0) := by
    have htot : ∀ a b c0 : ℕ, ∃ σ : Equiv.Perm (Fin 3),
        (fun i : Fin 3 => match i with | 0 => a | 1 => b | 2 => c0) (σ.symm 2) ≤
        (fun i : Fin 3 => match i with | 0 => a | 1 => b | 2 => c0) (σ.symm 1) ∧
        (fun i : Fin 3 => match i with | 0 => a | 1 => b | 2 => c0) (σ.symm 1) ≤
        (fun i : Fin 3 => match i with | 0 => a | 1 => b | 2 => c0) (σ.symm 0) := by
      intro a b c0
      by_cases hab : b ≤ a
      · by_cases hbc : c0 ≤ b
        · exact ⟨Equiv.refl _, by simpa using hbc, by simpa using hab⟩
        · by_cases hac : c0 ≤ a
          · exact ⟨Equiv.swap 1 2, by simp; omega, by simp [Equiv.swap_apply_def]; omega⟩
          · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by simp [Equiv.swap_apply_def]; omega, by simp [Equiv.swap_apply_def]; omega⟩
      · by_cases hac : c0 ≤ a
        · exact ⟨Equiv.swap 0 1, by simp [Equiv.swap_apply_def]; omega, by simp; omega⟩
        · by_cases hbc : c0 ≤ b
          · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), by simp [Equiv.swap_apply_def]; omega, by simp [Equiv.swap_apply_def]; omega⟩
          · exact ⟨Equiv.swap 0 2, by simp [Equiv.swap_apply_def]; omega, by simp [Equiv.swap_apply_def]; omega⟩
    obtain ⟨σ, h1, h2⟩ := htot (sz 0) (sz 1) (sz 2)
    have hfun : (fun i : Fin 3 => match i with | 0 => sz 0 | 1 => sz 1 | 2 => sz 2) = sz := by
      funext i; fin_cases i <;> rfl
    rw [hfun] at h1 h2
    exact ⟨σ, h1, h2⟩
  obtain ⟨σ, h21, h10⟩ := hperm
  let col : G.Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk (fun v => σ (c v)) (fun hadj heq => c.valid hadj (σ.injective heq))
  have hCeq : ∀ i : Fin 3, ({w : V | col w = i} : Set V) = {w : V | c w = σ.symm i} := by
    intro i; ext w; change σ (c w) = i ↔ c w = σ.symm i
    exact (Equiv.eq_symm_apply σ).symm
  have hsum : ({w : V | col w = 0} : Set V).ncard + ({w : V | col w = 1} : Set V).ncard +
      ({w : V | col w = 2} : Set V).ncard = Fintype.card V := by
    let F0 := (Finset.univ : Finset V).filter (fun w => col w = 0)
    let F1 := (Finset.univ : Finset V).filter (fun w => col w = 1)
    let F2 := (Finset.univ : Finset V).filter (fun w => col w = 2)
    have hnc : ∀ i : Fin 3, ({w : V | col w = i} : Set V).ncard = #((Finset.univ : Finset V).filter (fun w => col w = i)) := by
      intro i
      rw [← Set.ncard_coe_finset ((Finset.univ : Finset V).filter (fun w => col w = i))]
      congr 1; ext w; simp
    rw [hnc 0, hnc 1, hnc 2]
    have hd01 : Disjoint F0 F1 := Finset.disjoint_left.mpr fun w h0 h1 => by
      have a0 := (Finset.mem_filter.mp h0).2; have a1 := (Finset.mem_filter.mp h1).2
      rw [a0] at a1; cases a1
    have hd012 : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_left.mpr fun w h01 h2 => by
      have a2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have a0 := (Finset.mem_filter.mp h0).2; rw [a0] at a2; cases a2
      · have a1 := (Finset.mem_filter.mp h1).2; rw [a1] at a2; cases a2
    have hunion : F0 ∪ F1 ∪ F2 = Finset.univ := by
      ext w; simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hcw := (col w).isLt
      rcases (by omega : (col w).val = 0 ∨ (col w).val = 1 ∨ (col w).val = 2) with h | h | h
      · exact Or.inl (Or.inl (Fin.ext h))
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr (Fin.ext h)
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hunion, Finset.card_univ]
  have hcol_indep : ∀ i : Fin 3, G.IsIndepSet {w : V | col w = i} := by
    intro i x hx y hy _ hadj
    exact col.valid hadj (hx.trans hy.symm)
  have hb0 : 5 * ({w : V | col w = 0} : Set V).ncard < 2 * Fintype.card V := hα _ (hcol_indep 0)
  have hb1 : 5 * ({w : V | col w = 1} : Set V).ncard < 2 * Fintype.card V := hα _ (hcol_indep 1)
  have h21' : ({w : V | col w = 2} : Set V).ncard ≤ ({w : V | col w = 1} : Set V).ncard := by
    rw [hCeq 2, hCeq 1]; exact h21
  have h10' : ({w : V | col w = 1} : Set V).ncard ≤ ({w : V | col w = 0} : Set V).ncard := by
    rw [hCeq 1, hCeq 0]; exact h10
  have hb2 : Fintype.card V < 5 * ({w : V | col w = 2} : Set V).ncard := by omega
  have hb1' : 3 * Fintype.card V < 10 * ({w : V | col w = 1} : Set V).ncard := by omega
  exact ⟨col, h21', h10', hb2, hb1'⟩

end Helpers

/- ## Section 2: Exact finite-n 183-state 4-color flag algebra engine R4z -/

section R4zEngine

private inductive C4 : Type
  | a | b | r | z
  deriving DecidableEq, Repr

private def C4.beq : C4 → C4 → Bool
  | .a, .a => true | .b, .b => true | .r, .r => true | .z, .z => true | _, _ => false

private lemma C4.beq_eq (x y : C4) : x.beq y = true ↔ x = y := by
  cases x <;> cases y <;> simp [C4.beq]

private lemma C4.beq_eq_false (x y : C4) : x.beq y = false ↔ x ≠ y := by
  cases x <;> cases y <;> decide

private def C4.toNat : C4 → Nat
  | .a => 0 | .b => 1 | .r => 2 | .z => 3

private inductive I4 : Type
  | i0 | i1 | i2 | i3
  deriving DecidableEq

private structure Perm4 where
  p0 : I4
  p1 : I4
  p2 : I4
  p3 : I4
  deriving DecidableEq

private structure R4z where
  c0 : C4
  c1 : C4
  c2 : C4
  c3 : C4
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e12 : Bool
  e13 : Bool
  e23 : Bool
  deriving DecidableEq

private abbrev bt : Bool := true
private abbrev bf : Bool := false

private def isTF4z (g : R4z) : Bool :=
  !((g.e01 && (g.c0.beq .z || g.c1.beq .z || (g.c0.beq g.c1 && (g.c0.beq .a || g.c0.beq .b)))) ||
    (g.e02 && (g.c0.beq .z || g.c2.beq .z || (g.c0.beq g.c2 && (g.c0.beq .a || g.c0.beq .b)))) ||
    (g.e03 && (g.c0.beq .z || g.c3.beq .z || (g.c0.beq g.c3 && (g.c0.beq .a || g.c0.beq .b)))) ||
    (g.e12 && (g.c1.beq .z || g.c2.beq .z || (g.c1.beq g.c2 && (g.c1.beq .a || g.c1.beq .b)))) ||
    (g.e13 && (g.c1.beq .z || g.c3.beq .z || (g.c1.beq g.c3 && (g.c1.beq .a || g.c1.beq .b)))) ||
    (g.e23 && (g.c2.beq .z || g.c3.beq .z || (g.c2.beq g.c3 && (g.c2.beq .a || g.c2.beq .b)))) ||
    (g.e01 && g.e02 && g.e12) ||
    (g.e01 && g.e03 && g.e13) ||
    (g.e02 && g.e03 && g.e23) ||
    (g.e12 && g.e13 && g.e23))

private def R4z.col (g : R4z) : I4 → C4
  | .i0 => g.c0 | .i1 => g.c1 | .i2 => g.c2 | .i3 => g.c3

private def R4z.adj (g : R4z) : I4 → I4 → Bool
  | .i0, .i1 => g.e01 | .i1, .i0 => g.e01
  | .i0, .i2 => g.e02 | .i2, .i0 => g.e02
  | .i0, .i3 => g.e03 | .i3, .i0 => g.e03
  | .i1, .i2 => g.e12 | .i2, .i1 => g.e12
  | .i1, .i3 => g.e13 | .i3, .i1 => g.e13
  | .i2, .i3 => g.e23 | .i3, .i2 => g.e23
  | _, _ => false

private def applyPerm4 (σ : Perm4) (g : R4z) : R4z :=
  ⟨g.col σ.p0, g.col σ.p1, g.col σ.p2, g.col σ.p3,
   g.adj σ.p0 σ.p1, g.adj σ.p0 σ.p2, g.adj σ.p0 σ.p3,
   g.adj σ.p1 σ.p2, g.adj σ.p1 σ.p3, g.adj σ.p2 σ.p3⟩

private def compPerm4 (τ σ : Perm4) : Perm4 :=
  let eval : I4 → I4 := fun i => match i with
    | .i0 => τ.p0 | .i1 => τ.p1 | .i2 => τ.p2 | .i3 => τ.p3
  ⟨eval σ.p0, eval σ.p1, eval σ.p2, eval σ.p3⟩

private def allPerm4 : List Perm4 := [
  ⟨.i0, .i1, .i2, .i3⟩, ⟨.i0, .i1, .i3, .i2⟩, ⟨.i0, .i2, .i1, .i3⟩, ⟨.i0, .i2, .i3, .i1⟩,
  ⟨.i0, .i3, .i1, .i2⟩, ⟨.i0, .i3, .i2, .i1⟩, ⟨.i1, .i0, .i2, .i3⟩, ⟨.i1, .i0, .i3, .i2⟩,
  ⟨.i1, .i2, .i0, .i3⟩, ⟨.i1, .i2, .i3, .i0⟩, ⟨.i1, .i3, .i0, .i2⟩, ⟨.i1, .i3, .i2, .i0⟩,
  ⟨.i2, .i0, .i1, .i3⟩, ⟨.i2, .i0, .i3, .i1⟩, ⟨.i2, .i1, .i0, .i3⟩, ⟨.i2, .i1, .i3, .i0⟩,
  ⟨.i2, .i3, .i0, .i1⟩, ⟨.i2, .i3, .i1, .i0⟩, ⟨.i3, .i0, .i1, .i2⟩, ⟨.i3, .i0, .i2, .i1⟩,
  ⟨.i3, .i1, .i0, .i2⟩, ⟨.i3, .i1, .i2, .i0⟩, ⟨.i3, .i2, .i0, .i1⟩, ⟨.i3, .i2, .i1, .i0⟩
]

private def r4zKey (g : R4z) : Nat :=
  let cc := ((g.c0.toNat * 4 + g.c1.toNat) * 4 + g.c2.toNat) * 4 + g.c3.toNat
  let b : Bool → Nat := fun x => if x then 1 else 0
  let em := b g.e01 + 2 * b g.e02 + 4 * b g.e03 + 8 * b g.e12 + 16 * b g.e13 + 32 * b g.e23
  cc * 64 + em

private def sortColorsZ : C4 → C4 → C4 → C4 → Perm4
  | .a, .a, .a, .a => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .a, .b => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .a, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .a, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .b, .a => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .a, .b, .b => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .b, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .b, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .r, .a => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .a, .r, .b => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .a, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .r, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .z, .a => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .a, .z, .b => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .a, .z, .r => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .a, .z, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .b, .a, .a => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .b, .a, .b => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .b, .a, .r => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .b, .a, .z => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .b, .b, .a => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .b, .b, .b => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .b, .b, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .b, .b, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .b, .r, .a => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .b, .r, .b => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .b, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .b, .r, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .b, .z, .a => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .b, .z, .b => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .b, .z, .r => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .b, .z, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .r, .a, .a => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .r, .a, .b => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .r, .a, .r => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .r, .a, .z => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .r, .b, .a => ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩
  | .a, .r, .b, .b => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .r, .b, .r => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .r, .b, .z => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .r, .r, .a => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .r, .r, .b => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .r, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .r, .r, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .r, .z, .a => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .r, .z, .b => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .r, .z, .r => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .r, .z, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .z, .a, .a => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .z, .a, .b => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .z, .a, .r => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .z, .a, .z => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .z, .b, .a => ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩
  | .a, .z, .b, .b => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .z, .b, .r => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .z, .b, .z => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .z, .r, .a => ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩
  | .a, .z, .r, .b => ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩
  | .a, .z, .r, .r => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .z, .r, .z => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .z, .z, .a => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .z, .z, .b => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .z, .z, .r => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .z, .z, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .a, .a, .a => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .b, .a, .a, .b => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .b, .a, .a, .r => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .b, .a, .a, .z => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .b, .a, .b, .a => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .b, .a, .b, .b => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .b, .a, .b, .r => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .b, .a, .b, .z => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .b, .a, .r, .a => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .b, .a, .r, .b => ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩
  | .b, .a, .r, .r => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .b, .a, .r, .z => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .b, .a, .z, .a => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .b, .a, .z, .b => ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩
  | .b, .a, .z, .r => ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩
  | .b, .a, .z, .z => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .b, .b, .a, .a => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .b, .b, .a, .b => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .b, .b, .a, .r => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .b, .b, .a, .z => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .b, .b, .b, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .b, .b, .b, .b => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .b, .b, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .b, .b, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .b, .r, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .b, .b, .r, .b => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .b, .b, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .b, .r, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .b, .z, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .b, .b, .z, .b => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .b, .b, .z, .r => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .b, .b, .z, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .r, .a, .a => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .b, .r, .a, .b => ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩
  | .b, .r, .a, .r => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .b, .r, .a, .z => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .b, .r, .b, .a => ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩
  | .b, .r, .b, .b => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .b, .r, .b, .r => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .b, .r, .b, .z => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .b, .r, .r, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .b, .r, .r, .b => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .b, .r, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .r, .r, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .r, .z, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .b, .r, .z, .b => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .b, .r, .z, .r => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .b, .r, .z, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .z, .a, .a => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .b, .z, .a, .b => ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩
  | .b, .z, .a, .r => ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩
  | .b, .z, .a, .z => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .b, .z, .b, .a => ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩
  | .b, .z, .b, .b => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .b, .z, .b, .r => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .b, .z, .b, .z => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .b, .z, .r, .a => ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩
  | .b, .z, .r, .b => ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩
  | .b, .z, .r, .r => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .b, .z, .r, .z => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .b, .z, .z, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .b, .z, .z, .b => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .b, .z, .z, .r => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .b, .z, .z, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .r, .a, .a, .a => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .r, .a, .a, .b => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .r, .a, .a, .r => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .r, .a, .a, .z => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .r, .a, .b, .a => ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩
  | .r, .a, .b, .b => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .r, .a, .b, .r => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .r, .a, .b, .z => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .r, .a, .r, .a => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .r, .a, .r, .b => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .r, .a, .r, .r => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .r, .a, .r, .z => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .r, .a, .z, .a => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .r, .a, .z, .b => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .r, .a, .z, .r => ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩
  | .r, .a, .z, .z => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .r, .b, .a, .a => ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩
  | .r, .b, .a, .b => ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩
  | .r, .b, .a, .r => ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩
  | .r, .b, .a, .z => ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩
  | .r, .b, .b, .a => ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩
  | .r, .b, .b, .b => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .r, .b, .b, .r => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .r, .b, .b, .z => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .r, .b, .r, .a => ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩
  | .r, .b, .r, .b => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .r, .b, .r, .r => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .r, .b, .r, .z => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .r, .b, .z, .a => ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩
  | .r, .b, .z, .b => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .r, .b, .z, .r => ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩
  | .r, .b, .z, .z => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .r, .r, .a, .a => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .r, .r, .a, .b => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .r, .r, .a, .r => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .r, .r, .a, .z => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .r, .r, .b, .a => ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩
  | .r, .r, .b, .b => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .r, .r, .b, .r => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .r, .r, .b, .z => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .r, .r, .r, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .r, .r, .r, .b => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .r, .r, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .r, .r, .r, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .r, .r, .z, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .r, .r, .z, .b => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .r, .r, .z, .r => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .r, .r, .z, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .r, .z, .a, .a => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .r, .z, .a, .b => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .r, .z, .a, .r => ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩
  | .r, .z, .a, .z => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .r, .z, .b, .a => ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩
  | .r, .z, .b, .b => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .r, .z, .b, .r => ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩
  | .r, .z, .b, .z => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .r, .z, .r, .a => ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩
  | .r, .z, .r, .b => ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩
  | .r, .z, .r, .r => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .r, .z, .r, .z => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .r, .z, .z, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .r, .z, .z, .b => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .r, .z, .z, .r => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .r, .z, .z, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .z, .a, .a, .a => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .z, .a, .a, .b => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .z, .a, .a, .r => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .z, .a, .a, .z => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .z, .a, .b, .a => ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩
  | .z, .a, .b, .b => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .z, .a, .b, .r => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .z, .a, .b, .z => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .z, .a, .r, .a => ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩
  | .z, .a, .r, .b => ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩
  | .z, .a, .r, .r => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .z, .a, .r, .z => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .z, .a, .z, .a => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .z, .a, .z, .b => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .z, .a, .z, .r => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .z, .a, .z, .z => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .z, .b, .a, .a => ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩
  | .z, .b, .a, .b => ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩
  | .z, .b, .a, .r => ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩
  | .z, .b, .a, .z => ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩
  | .z, .b, .b, .a => ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩
  | .z, .b, .b, .b => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .z, .b, .b, .r => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .z, .b, .b, .z => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .z, .b, .r, .a => ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩
  | .z, .b, .r, .b => ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩
  | .z, .b, .r, .r => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .z, .b, .r, .z => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .z, .b, .z, .a => ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩
  | .z, .b, .z, .b => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .z, .b, .z, .r => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .z, .b, .z, .z => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .z, .r, .a, .a => ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩
  | .z, .r, .a, .b => ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩
  | .z, .r, .a, .r => ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩
  | .z, .r, .a, .z => ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩
  | .z, .r, .b, .a => ⟨I4.i3, I4.i2, I4.i1, I4.i0⟩
  | .z, .r, .b, .b => ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩
  | .z, .r, .b, .r => ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩
  | .z, .r, .b, .z => ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩
  | .z, .r, .r, .a => ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩
  | .z, .r, .r, .b => ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩
  | .z, .r, .r, .r => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .z, .r, .r, .z => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .z, .r, .z, .a => ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩
  | .z, .r, .z, .b => ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩
  | .z, .r, .z, .r => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .z, .r, .z, .z => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .z, .z, .a, .a => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .z, .z, .a, .b => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .z, .z, .a, .r => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .z, .z, .a, .z => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .z, .z, .b, .a => ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩
  | .z, .z, .b, .b => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .z, .z, .b, .r => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .z, .z, .b, .z => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .z, .z, .r, .a => ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩
  | .z, .z, .r, .b => ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩
  | .z, .z, .r, .r => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .z, .z, .r, .z => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .z, .z, .z, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .z, .z, .z, .b => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .z, .z, .z, .r => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .z, .z, .z, .z => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩

private def profilePermsZ : C4 → C4 → C4 → C4 → List Perm4
  | .a, .a, .a, .a => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, ⟨I4.i3, I4.i2, I4.i1, I4.i0⟩]
  | .a, .a, .a, .b => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩]
  | .a, .a, .a, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩]
  | .a, .a, .a, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩]
  | .a, .a, .b, .b => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩]
  | .a, .a, .b, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩]
  | .a, .a, .b, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩]
  | .a, .a, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩]
  | .a, .a, .r, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩]
  | .a, .a, .z, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩]
  | .a, .b, .b, .b => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩]
  | .a, .b, .b, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩]
  | .a, .b, .b, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩]
  | .a, .b, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩]
  | .a, .b, .r, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩]
  | .a, .b, .z, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩]
  | .a, .r, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩]
  | .a, .r, .r, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩]
  | .a, .r, .z, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩]
  | .a, .z, .z, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩]
  | .b, .b, .b, .b => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, ⟨I4.i3, I4.i2, I4.i1, I4.i0⟩]
  | .b, .b, .b, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩]
  | .b, .b, .b, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩]
  | .b, .b, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩]
  | .b, .b, .r, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩]
  | .b, .b, .z, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩]
  | .b, .r, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩]
  | .b, .r, .r, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩]
  | .b, .r, .z, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩]
  | .b, .z, .z, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩]
  | .r, .r, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, ⟨I4.i3, I4.i2, I4.i1, I4.i0⟩]
  | .r, .r, .r, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩]
  | .r, .r, .z, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩]
  | .r, .z, .z, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩]
  | .z, .z, .z, .z => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, ⟨I4.i3, I4.i2, I4.i1, I4.i0⟩]
  | _, _, _, _ => []

private def canonR4z (x : Nat) : R4z :=
  (if x == 91 then ⟨C4.a, C4.b, C4.r, C4.r, true, false, false, false, false, true⟩ else if x < 91 then (if x == 45 then ⟨C4.a, C4.a, C4.r, C4.r, false, true, false, true, false, true⟩ else if x < 45 then (if x == 22 then ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, true, false, false⟩ else if x < 22 then (if x == 11 then ⟨C4.a, C4.a, C4.b, C4.b, false, true, false, false, false, false⟩ else if x < 11 then (if x == 5 then ⟨C4.a, C4.a, C4.a, C4.r, false, false, false, false, false, false⟩ else if x < 5 then (if x == 2 then ⟨C4.a, C4.a, C4.a, C4.b, false, false, true, false, false, false⟩ else if x < 2 then (if x == 1 then ⟨C4.a, C4.a, C4.a, C4.b, false, false, false, false, false, false⟩ else if x < 1 then (if x == 0 then ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 4 then ⟨C4.a, C4.a, C4.a, C4.b, false, false, true, false, true, true⟩ else if x < 4 then (if x == 3 then ⟨C4.a, C4.a, C4.a, C4.b, false, false, true, false, true, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 8 then ⟨C4.a, C4.a, C4.a, C4.r, false, false, true, false, true, true⟩ else if x < 8 then (if x == 7 then ⟨C4.a, C4.a, C4.a, C4.r, false, false, true, false, true, false⟩ else if x < 7 then (if x == 6 then ⟨C4.a, C4.a, C4.a, C4.r, false, false, true, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 10 then ⟨C4.a, C4.a, C4.b, C4.b, false, false, false, false, false, false⟩ else if x < 10 then (if x == 9 then ⟨C4.a, C4.a, C4.a, C4.z, false, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩))) else (if x == 17 then ⟨C4.a, C4.a, C4.b, C4.r, false, false, false, false, false, false⟩ else if x < 17 then (if x == 14 then ⟨C4.a, C4.a, C4.b, C4.b, false, false, true, true, false, false⟩ else if x < 14 then (if x == 13 then ⟨C4.a, C4.a, C4.b, C4.b, false, true, false, true, false, false⟩ else if x < 13 then (if x == 12 then ⟨C4.a, C4.a, C4.b, C4.b, false, true, true, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 16 then ⟨C4.a, C4.a, C4.b, C4.b, false, true, true, true, true, false⟩ else if x < 16 then (if x == 15 then ⟨C4.a, C4.a, C4.b, C4.b, false, true, true, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 20 then ⟨C4.a, C4.a, C4.b, C4.r, false, true, true, false, false, false⟩ else if x < 20 then (if x == 19 then ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, false, false, false⟩ else if x < 19 then (if x == 18 then ⟨C4.a, C4.a, C4.b, C4.r, false, true, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 21 then ⟨C4.a, C4.a, C4.b, C4.r, false, true, false, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)))) else (if x == 34 then ⟨C4.a, C4.a, C4.b, C4.z, false, true, false, false, false, false⟩ else if x < 34 then (if x == 28 then ⟨C4.a, C4.a, C4.b, C4.r, false, true, false, false, false, true⟩ else if x < 28 then (if x == 25 then ⟨C4.a, C4.a, C4.b, C4.r, false, true, true, false, true, false⟩ else if x < 25 then (if x == 24 then ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, false, true, false⟩ else if x < 24 then (if x == 23 then ⟨C4.a, C4.a, C4.b, C4.r, false, true, true, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 27 then ⟨C4.a, C4.a, C4.b, C4.r, false, false, false, false, false, true⟩ else if x < 27 then (if x == 26 then ⟨C4.a, C4.a, C4.b, C4.r, false, true, true, true, true, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 31 then ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, true, false, true⟩ else if x < 31 then (if x == 30 then ⟨C4.a, C4.a, C4.b, C4.r, false, true, false, true, false, true⟩ else if x < 30 then (if x == 29 then ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, false, false, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 33 then ⟨C4.a, C4.a, C4.b, C4.z, false, false, false, false, false, false⟩ else if x < 33 then (if x == 32 then ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, false, true, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩))) else (if x == 40 then ⟨C4.a, C4.a, C4.r, C4.r, false, false, true, true, false, false⟩ else if x < 40 then (if x == 37 then ⟨C4.a, C4.a, C4.r, C4.r, false, true, false, false, false, false⟩ else if x < 37 then (if x == 36 then ⟨C4.a, C4.a, C4.r, C4.r, false, false, false, false, false, false⟩ else if x < 36 then (if x == 35 then ⟨C4.a, C4.a, C4.b, C4.z, false, true, false, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 39 then ⟨C4.a, C4.a, C4.r, C4.r, false, true, false, true, false, false⟩ else if x < 39 then (if x == 38 then ⟨C4.a, C4.a, C4.r, C4.r, false, true, true, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 43 then ⟨C4.a, C4.a, C4.r, C4.r, false, false, false, false, false, true⟩ else if x < 43 then (if x == 42 then ⟨C4.a, C4.a, C4.r, C4.r, false, true, true, true, true, false⟩ else if x < 42 then (if x == 41 then ⟨C4.a, C4.a, C4.r, C4.r, false, true, true, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 44 then ⟨C4.a, C4.a, C4.r, C4.r, false, true, false, false, false, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩))))) else (if x == 68 then ⟨C4.a, C4.b, C4.b, C4.r, true, false, false, false, true, true⟩ else if x < 68 then (if x == 57 then ⟨C4.a, C4.b, C4.b, C4.r, true, true, false, false, false, false⟩ else if x < 57 then (if x == 51 then ⟨C4.a, C4.b, C4.b, C4.b, false, false, false, false, false, false⟩ else if x < 51 then (if x == 48 then ⟨C4.a, C4.a, C4.r, C4.z, false, true, false, false, false, false⟩ else if x < 48 then (if x == 47 then ⟨C4.a, C4.a, C4.r, C4.z, false, false, false, false, false, false⟩ else if x < 47 then (if x == 46 then ⟨C4.a, C4.a, C4.r, C4.r, false, false, true, true, false, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 50 then ⟨C4.a, C4.a, C4.z, C4.z, false, false, false, false, false, false⟩ else if x < 50 then (if x == 49 then ⟨C4.a, C4.a, C4.r, C4.z, false, true, false, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 54 then ⟨C4.a, C4.b, C4.b, C4.b, true, true, true, false, false, false⟩ else if x < 54 then (if x == 53 then ⟨C4.a, C4.b, C4.b, C4.b, true, true, false, false, false, false⟩ else if x < 53 then (if x == 52 then ⟨C4.a, C4.b, C4.b, C4.b, true, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 56 then ⟨C4.a, C4.b, C4.b, C4.r, true, false, false, false, false, false⟩ else if x < 56 then (if x == 55 then ⟨C4.a, C4.b, C4.b, C4.r, false, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩))) else (if x == 63 then ⟨C4.a, C4.b, C4.b, C4.r, false, true, false, false, true, false⟩ else if x < 63 then (if x == 60 then ⟨C4.a, C4.b, C4.b, C4.r, true, true, true, false, false, false⟩ else if x < 60 then (if x == 59 then ⟨C4.a, C4.b, C4.b, C4.r, true, false, true, false, false, false⟩ else if x < 59 then (if x == 58 then ⟨C4.a, C4.b, C4.b, C4.r, false, false, true, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 62 then ⟨C4.a, C4.b, C4.b, C4.r, true, false, false, false, true, false⟩ else if x < 62 then (if x == 61 then ⟨C4.a, C4.b, C4.b, C4.r, false, false, false, false, true, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 66 then ⟨C4.a, C4.b, C4.b, C4.r, false, true, true, false, true, false⟩ else if x < 66 then (if x == 65 then ⟨C4.a, C4.b, C4.b, C4.r, false, false, true, false, true, false⟩ else if x < 65 then (if x == 64 then ⟨C4.a, C4.b, C4.b, C4.r, true, true, false, false, true, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 67 then ⟨C4.a, C4.b, C4.b, C4.r, false, false, false, false, true, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)))) else (if x == 80 then ⟨C4.a, C4.b, C4.r, C4.r, false, false, false, true, false, false⟩ else if x < 80 then (if x == 74 then ⟨C4.a, C4.b, C4.r, C4.r, false, false, false, false, false, false⟩ else if x < 74 then (if x == 71 then ⟨C4.a, C4.b, C4.b, C4.z, false, false, false, false, false, false⟩ else if x < 71 then (if x == 70 then ⟨C4.a, C4.b, C4.b, C4.r, false, false, true, false, true, true⟩ else if x < 70 then (if x == 69 then ⟨C4.a, C4.b, C4.b, C4.r, true, true, false, false, true, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 73 then ⟨C4.a, C4.b, C4.b, C4.z, true, true, false, false, false, false⟩ else if x < 73 then (if x == 72 then ⟨C4.a, C4.b, C4.b, C4.z, true, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 77 then ⟨C4.a, C4.b, C4.r, C4.r, true, true, false, false, false, false⟩ else if x < 77 then (if x == 76 then ⟨C4.a, C4.b, C4.r, C4.r, false, true, false, false, false, false⟩ else if x < 76 then (if x == 75 then ⟨C4.a, C4.b, C4.r, C4.r, true, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 79 then ⟨C4.a, C4.b, C4.r, C4.r, true, true, true, false, false, false⟩ else if x < 79 then (if x == 78 then ⟨C4.a, C4.b, C4.r, C4.r, false, true, true, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩))) else (if x == 86 then ⟨C4.a, C4.b, C4.r, C4.r, false, false, false, true, true, false⟩ else if x < 86 then (if x == 83 then ⟨C4.a, C4.b, C4.r, C4.r, false, false, true, true, false, false⟩ else if x < 83 then (if x == 82 then ⟨C4.a, C4.b, C4.r, C4.r, false, true, false, true, false, false⟩ else if x < 82 then (if x == 81 then ⟨C4.a, C4.b, C4.r, C4.r, true, false, false, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 85 then ⟨C4.a, C4.b, C4.r, C4.r, false, true, true, true, false, false⟩ else if x < 85 then (if x == 84 then ⟨C4.a, C4.b, C4.r, C4.r, true, false, true, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 89 then ⟨C4.a, C4.b, C4.r, C4.r, false, true, true, true, true, false⟩ else if x < 89 then (if x == 88 then ⟨C4.a, C4.b, C4.r, C4.r, false, true, false, true, true, false⟩ else if x < 88 then (if x == 87 then ⟨C4.a, C4.b, C4.r, C4.r, true, false, false, true, true, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 90 then ⟨C4.a, C4.b, C4.r, C4.r, false, false, false, false, false, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)))))) else (if x == 137 then ⟨C4.b, C4.b, C4.r, C4.r, false, true, false, true, false, false⟩ else if x < 137 then (if x == 114 then ⟨C4.a, C4.r, C4.r, C4.r, false, false, true, true, false, false⟩ else if x < 114 then (if x == 103 then ⟨C4.a, C4.b, C4.r, C4.z, false, false, false, true, false, false⟩ else if x < 103 then (if x == 97 then ⟨C4.a, C4.b, C4.r, C4.r, false, false, true, true, false, true⟩ else if x < 97 then (if x == 94 then ⟨C4.a, C4.b, C4.r, C4.r, false, false, false, true, false, true⟩ else if x < 94 then (if x == 93 then ⟨C4.a, C4.b, C4.r, C4.r, true, true, false, false, false, true⟩ else if x < 93 then (if x == 92 then ⟨C4.a, C4.b, C4.r, C4.r, false, true, false, false, false, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 96 then ⟨C4.a, C4.b, C4.r, C4.r, false, true, false, true, false, true⟩ else if x < 96 then (if x == 95 then ⟨C4.a, C4.b, C4.r, C4.r, true, false, false, true, false, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 100 then ⟨C4.a, C4.b, C4.r, C4.z, true, false, false, false, false, false⟩ else if x < 100 then (if x == 99 then ⟨C4.a, C4.b, C4.r, C4.z, false, false, false, false, false, false⟩ else if x < 99 then (if x == 98 then ⟨C4.a, C4.b, C4.r, C4.r, true, false, true, true, false, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 102 then ⟨C4.a, C4.b, C4.r, C4.z, true, true, false, false, false, false⟩ else if x < 102 then (if x == 101 then ⟨C4.a, C4.b, C4.r, C4.z, false, true, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩))) else (if x == 109 then ⟨C4.a, C4.r, C4.r, C4.r, true, false, false, false, false, false⟩ else if x < 109 then (if x == 106 then ⟨C4.a, C4.b, C4.z, C4.z, false, false, false, false, false, false⟩ else if x < 106 then (if x == 105 then ⟨C4.a, C4.b, C4.r, C4.z, false, true, false, true, false, false⟩ else if x < 105 then (if x == 104 then ⟨C4.a, C4.b, C4.r, C4.z, true, false, false, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 108 then ⟨C4.a, C4.r, C4.r, C4.r, false, false, false, false, false, false⟩ else if x < 108 then (if x == 107 then ⟨C4.a, C4.b, C4.z, C4.z, true, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 112 then ⟨C4.a, C4.r, C4.r, C4.r, false, false, false, true, false, false⟩ else if x < 112 then (if x == 111 then ⟨C4.a, C4.r, C4.r, C4.r, true, true, true, false, false, false⟩ else if x < 111 then (if x == 110 then ⟨C4.a, C4.r, C4.r, C4.r, true, true, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 113 then ⟨C4.a, C4.r, C4.r, C4.r, true, false, false, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)))) else (if x == 126 then ⟨C4.a, C4.r, C4.z, C4.z, true, false, false, false, false, false⟩ else if x < 126 then (if x == 120 then ⟨C4.a, C4.r, C4.r, C4.z, false, false, false, false, false, false⟩ else if x < 120 then (if x == 117 then ⟨C4.a, C4.r, C4.r, C4.r, true, false, false, true, true, false⟩ else if x < 117 then (if x == 116 then ⟨C4.a, C4.r, C4.r, C4.r, false, false, false, true, true, false⟩ else if x < 116 then (if x == 115 then ⟨C4.a, C4.r, C4.r, C4.r, true, false, true, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 119 then ⟨C4.a, C4.r, C4.r, C4.r, false, true, true, true, true, false⟩ else if x < 119 then (if x == 118 then ⟨C4.a, C4.r, C4.r, C4.r, false, true, false, true, true, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 123 then ⟨C4.a, C4.r, C4.r, C4.z, false, false, false, true, false, false⟩ else if x < 123 then (if x == 122 then ⟨C4.a, C4.r, C4.r, C4.z, true, true, false, false, false, false⟩ else if x < 122 then (if x == 121 then ⟨C4.a, C4.r, C4.r, C4.z, true, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 125 then ⟨C4.a, C4.r, C4.z, C4.z, false, false, false, false, false, false⟩ else if x < 125 then (if x == 124 then ⟨C4.a, C4.r, C4.r, C4.z, true, false, false, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩))) else (if x == 132 then ⟨C4.b, C4.b, C4.b, C4.r, false, false, true, false, true, true⟩ else if x < 132 then (if x == 129 then ⟨C4.b, C4.b, C4.b, C4.r, false, false, false, false, false, false⟩ else if x < 129 then (if x == 128 then ⟨C4.b, C4.b, C4.b, C4.b, false, false, false, false, false, false⟩ else if x < 128 then (if x == 127 then ⟨C4.a, C4.z, C4.z, C4.z, false, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 131 then ⟨C4.b, C4.b, C4.b, C4.r, false, false, true, false, true, false⟩ else if x < 131 then (if x == 130 then ⟨C4.b, C4.b, C4.b, C4.r, false, false, true, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 135 then ⟨C4.b, C4.b, C4.r, C4.r, false, true, false, false, false, false⟩ else if x < 135 then (if x == 134 then ⟨C4.b, C4.b, C4.r, C4.r, false, false, false, false, false, false⟩ else if x < 134 then (if x == 133 then ⟨C4.b, C4.b, C4.b, C4.z, false, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 136 then ⟨C4.b, C4.b, C4.r, C4.r, false, true, true, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩))))) else (if x == 160 then ⟨C4.b, C4.r, C4.r, C4.r, false, true, true, true, true, false⟩ else if x < 160 then (if x == 149 then ⟨C4.b, C4.r, C4.r, C4.r, false, false, false, false, false, false⟩ else if x < 149 then (if x == 143 then ⟨C4.b, C4.b, C4.r, C4.r, false, true, false, true, false, true⟩ else if x < 143 then (if x == 140 then ⟨C4.b, C4.b, C4.r, C4.r, false, true, true, true, true, false⟩ else if x < 140 then (if x == 139 then ⟨C4.b, C4.b, C4.r, C4.r, false, true, true, true, false, false⟩ else if x < 139 then (if x == 138 then ⟨C4.b, C4.b, C4.r, C4.r, false, false, true, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 142 then ⟨C4.b, C4.b, C4.r, C4.r, false, true, false, false, false, true⟩ else if x < 142 then (if x == 141 then ⟨C4.b, C4.b, C4.r, C4.r, false, false, false, false, false, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 146 then ⟨C4.b, C4.b, C4.r, C4.z, false, true, false, false, false, false⟩ else if x < 146 then (if x == 145 then ⟨C4.b, C4.b, C4.r, C4.z, false, false, false, false, false, false⟩ else if x < 145 then (if x == 144 then ⟨C4.b, C4.b, C4.r, C4.r, false, false, true, true, false, true⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 148 then ⟨C4.b, C4.b, C4.z, C4.z, false, false, false, false, false, false⟩ else if x < 148 then (if x == 147 then ⟨C4.b, C4.b, C4.r, C4.z, false, true, false, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩))) else (if x == 155 then ⟨C4.b, C4.r, C4.r, C4.r, false, false, true, true, false, false⟩ else if x < 155 then (if x == 152 then ⟨C4.b, C4.r, C4.r, C4.r, true, true, true, false, false, false⟩ else if x < 152 then (if x == 151 then ⟨C4.b, C4.r, C4.r, C4.r, true, true, false, false, false, false⟩ else if x < 151 then (if x == 150 then ⟨C4.b, C4.r, C4.r, C4.r, true, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 154 then ⟨C4.b, C4.r, C4.r, C4.r, true, false, false, true, false, false⟩ else if x < 154 then (if x == 153 then ⟨C4.b, C4.r, C4.r, C4.r, false, false, false, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 158 then ⟨C4.b, C4.r, C4.r, C4.r, true, false, false, true, true, false⟩ else if x < 158 then (if x == 157 then ⟨C4.b, C4.r, C4.r, C4.r, false, false, false, true, true, false⟩ else if x < 157 then (if x == 156 then ⟨C4.b, C4.r, C4.r, C4.r, true, false, true, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 159 then ⟨C4.b, C4.r, C4.r, C4.r, false, true, false, true, true, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)))) else (if x == 172 then ⟨C4.r, C4.r, C4.r, C4.r, true, true, true, false, false, false⟩ else if x < 172 then (if x == 166 then ⟨C4.b, C4.r, C4.z, C4.z, false, false, false, false, false, false⟩ else if x < 166 then (if x == 163 then ⟨C4.b, C4.r, C4.r, C4.z, true, true, false, false, false, false⟩ else if x < 163 then (if x == 162 then ⟨C4.b, C4.r, C4.r, C4.z, true, false, false, false, false, false⟩ else if x < 162 then (if x == 161 then ⟨C4.b, C4.r, C4.r, C4.z, false, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 165 then ⟨C4.b, C4.r, C4.r, C4.z, true, false, false, true, false, false⟩ else if x < 165 then (if x == 164 then ⟨C4.b, C4.r, C4.r, C4.z, false, false, false, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 169 then ⟨C4.r, C4.r, C4.r, C4.r, false, false, false, false, false, false⟩ else if x < 169 then (if x == 168 then ⟨C4.b, C4.z, C4.z, C4.z, false, false, false, false, false, false⟩ else if x < 168 then (if x == 167 then ⟨C4.b, C4.r, C4.z, C4.z, true, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 171 then ⟨C4.r, C4.r, C4.r, C4.r, true, true, false, false, false, false⟩ else if x < 171 then (if x == 170 then ⟨C4.r, C4.r, C4.r, C4.r, true, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩))) else (if x == 178 then ⟨C4.r, C4.r, C4.r, C4.z, true, true, false, false, false, false⟩ else if x < 178 then (if x == 175 then ⟨C4.r, C4.r, C4.r, C4.r, false, true, true, true, true, false⟩ else if x < 175 then (if x == 174 then ⟨C4.r, C4.r, C4.r, C4.r, true, false, true, true, false, false⟩ else if x < 174 then (if x == 173 then ⟨C4.r, C4.r, C4.r, C4.r, false, false, true, true, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 177 then ⟨C4.r, C4.r, C4.r, C4.z, true, false, false, false, false, false⟩ else if x < 177 then (if x == 176 then ⟨C4.r, C4.r, C4.r, C4.z, false, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)) else (if x == 181 then ⟨C4.r, C4.z, C4.z, C4.z, false, false, false, false, false, false⟩ else if x < 181 then (if x == 180 then ⟨C4.r, C4.r, C4.z, C4.z, true, false, false, false, false, false⟩ else if x < 180 then (if x == 179 then ⟨C4.r, C4.r, C4.z, C4.z, false, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩) else (if x == 182 then ⟨C4.z, C4.z, C4.z, C4.z, false, false, false, false, false, false⟩ else ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩)))))))

private def allCanonsZ : List R4z := [
  ⟨C4.a, C4.a, C4.a, C4.a, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.a, C4.b, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.a, C4.b, false, false, true, false, false, false⟩,
  ⟨C4.a, C4.a, C4.a, C4.b, false, false, true, false, true, false⟩,
  ⟨C4.a, C4.a, C4.a, C4.b, false, false, true, false, true, true⟩,
  ⟨C4.a, C4.a, C4.a, C4.r, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.a, C4.r, false, false, true, false, false, false⟩,
  ⟨C4.a, C4.a, C4.a, C4.r, false, false, true, false, true, false⟩,
  ⟨C4.a, C4.a, C4.a, C4.r, false, false, true, false, true, true⟩,
  ⟨C4.a, C4.a, C4.a, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.b, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.b, false, true, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.b, false, true, true, false, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.b, false, true, false, true, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.b, false, false, true, true, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.b, false, true, true, true, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.b, false, true, true, true, true, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, true, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, false, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, true, true, false, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, true, false, true, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, true, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, true, true, true, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, false, true, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, true, true, false, true, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, true, true, true, true, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, false, false, false, false, true⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, true, false, false, false, true⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, false, false, true⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, true, false, true, false, true⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, true, false, true⟩,
  ⟨C4.a, C4.a, C4.b, C4.r, false, false, true, false, true, true⟩,
  ⟨C4.a, C4.a, C4.b, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.z, false, true, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.b, C4.z, false, true, false, true, false, false⟩,
  ⟨C4.a, C4.a, C4.r, C4.r, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.r, C4.r, false, true, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.r, C4.r, false, true, true, false, false, false⟩,
  ⟨C4.a, C4.a, C4.r, C4.r, false, true, false, true, false, false⟩,
  ⟨C4.a, C4.a, C4.r, C4.r, false, false, true, true, false, false⟩,
  ⟨C4.a, C4.a, C4.r, C4.r, false, true, true, true, false, false⟩,
  ⟨C4.a, C4.a, C4.r, C4.r, false, true, true, true, true, false⟩,
  ⟨C4.a, C4.a, C4.r, C4.r, false, false, false, false, false, true⟩,
  ⟨C4.a, C4.a, C4.r, C4.r, false, true, false, false, false, true⟩,
  ⟨C4.a, C4.a, C4.r, C4.r, false, true, false, true, false, true⟩,
  ⟨C4.a, C4.a, C4.r, C4.r, false, false, true, true, false, true⟩,
  ⟨C4.a, C4.a, C4.r, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.r, C4.z, false, true, false, false, false, false⟩,
  ⟨C4.a, C4.a, C4.r, C4.z, false, true, false, true, false, false⟩,
  ⟨C4.a, C4.a, C4.z, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.b, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.b, true, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.b, true, true, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.b, true, true, true, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, true, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, true, true, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, false, false, true, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, true, false, true, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, true, true, true, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, false, false, false, false, true, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, true, false, false, false, true, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, false, true, false, false, true, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, true, true, false, false, true, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, false, false, true, false, true, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, false, true, true, false, true, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, false, false, false, false, true, true⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, true, false, false, false, true, true⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, true, true, false, false, true, true⟩,
  ⟨C4.a, C4.b, C4.b, C4.r, false, false, true, false, true, true⟩,
  ⟨C4.a, C4.b, C4.b, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.z, true, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.b, C4.z, true, true, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, true, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, true, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, true, true, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, true, true, false, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, true, true, true, false, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, false, false, true, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, true, false, false, true, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, true, false, true, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, false, true, true, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, true, false, true, true, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, true, true, true, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, false, false, true, true, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, true, false, false, true, true, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, true, false, true, true, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, true, true, true, true, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, false, false, false, false, true⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, true, false, false, false, false, true⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, true, false, false, false, true⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, true, true, false, false, false, true⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, false, false, true, false, true⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, true, false, false, true, false, true⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, true, false, true, false, true⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, false, false, true, true, false, true⟩,
  ⟨C4.a, C4.b, C4.r, C4.r, true, false, true, true, false, true⟩,
  ⟨C4.a, C4.b, C4.r, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.z, true, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.z, false, true, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.z, true, true, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.z, false, false, false, true, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.z, true, false, false, true, false, false⟩,
  ⟨C4.a, C4.b, C4.r, C4.z, false, true, false, true, false, false⟩,
  ⟨C4.a, C4.b, C4.z, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.b, C4.z, C4.z, true, false, false, false, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, true, false, false, false, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, true, true, false, false, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, true, true, true, false, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, false, false, false, true, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, true, false, false, true, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, false, false, true, true, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, true, false, true, true, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, false, false, false, true, true, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, true, false, false, true, true, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, false, true, false, true, true, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.r, false, true, true, true, true, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.z, true, false, false, false, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.z, true, true, false, false, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.z, false, false, false, true, false, false⟩,
  ⟨C4.a, C4.r, C4.r, C4.z, true, false, false, true, false, false⟩,
  ⟨C4.a, C4.r, C4.z, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.a, C4.r, C4.z, C4.z, true, false, false, false, false, false⟩,
  ⟨C4.a, C4.z, C4.z, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.b, C4.b, C4.b, C4.b, false, false, false, false, false, false⟩,
  ⟨C4.b, C4.b, C4.b, C4.r, false, false, false, false, false, false⟩,
  ⟨C4.b, C4.b, C4.b, C4.r, false, false, true, false, false, false⟩,
  ⟨C4.b, C4.b, C4.b, C4.r, false, false, true, false, true, false⟩,
  ⟨C4.b, C4.b, C4.b, C4.r, false, false, true, false, true, true⟩,
  ⟨C4.b, C4.b, C4.b, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.b, C4.b, C4.r, C4.r, false, false, false, false, false, false⟩,
  ⟨C4.b, C4.b, C4.r, C4.r, false, true, false, false, false, false⟩,
  ⟨C4.b, C4.b, C4.r, C4.r, false, true, true, false, false, false⟩,
  ⟨C4.b, C4.b, C4.r, C4.r, false, true, false, true, false, false⟩,
  ⟨C4.b, C4.b, C4.r, C4.r, false, false, true, true, false, false⟩,
  ⟨C4.b, C4.b, C4.r, C4.r, false, true, true, true, false, false⟩,
  ⟨C4.b, C4.b, C4.r, C4.r, false, true, true, true, true, false⟩,
  ⟨C4.b, C4.b, C4.r, C4.r, false, false, false, false, false, true⟩,
  ⟨C4.b, C4.b, C4.r, C4.r, false, true, false, false, false, true⟩,
  ⟨C4.b, C4.b, C4.r, C4.r, false, true, false, true, false, true⟩,
  ⟨C4.b, C4.b, C4.r, C4.r, false, false, true, true, false, true⟩,
  ⟨C4.b, C4.b, C4.r, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.b, C4.b, C4.r, C4.z, false, true, false, false, false, false⟩,
  ⟨C4.b, C4.b, C4.r, C4.z, false, true, false, true, false, false⟩,
  ⟨C4.b, C4.b, C4.z, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, false, false, false, false, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, true, false, false, false, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, true, true, false, false, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, true, true, true, false, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, false, false, false, true, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, true, false, false, true, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, false, false, true, true, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, true, false, true, true, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, false, false, false, true, true, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, true, false, false, true, true, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, false, true, false, true, true, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.r, false, true, true, true, true, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.z, true, false, false, false, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.z, true, true, false, false, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.z, false, false, false, true, false, false⟩,
  ⟨C4.b, C4.r, C4.r, C4.z, true, false, false, true, false, false⟩,
  ⟨C4.b, C4.r, C4.z, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.b, C4.r, C4.z, C4.z, true, false, false, false, false, false⟩,
  ⟨C4.b, C4.z, C4.z, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.r, C4.r, C4.r, C4.r, false, false, false, false, false, false⟩,
  ⟨C4.r, C4.r, C4.r, C4.r, true, false, false, false, false, false⟩,
  ⟨C4.r, C4.r, C4.r, C4.r, true, true, false, false, false, false⟩,
  ⟨C4.r, C4.r, C4.r, C4.r, true, true, true, false, false, false⟩,
  ⟨C4.r, C4.r, C4.r, C4.r, false, false, true, true, false, false⟩,
  ⟨C4.r, C4.r, C4.r, C4.r, true, false, true, true, false, false⟩,
  ⟨C4.r, C4.r, C4.r, C4.r, false, true, true, true, true, false⟩,
  ⟨C4.r, C4.r, C4.r, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.r, C4.r, C4.r, C4.z, true, false, false, false, false, false⟩,
  ⟨C4.r, C4.r, C4.r, C4.z, true, true, false, false, false, false⟩,
  ⟨C4.r, C4.r, C4.z, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.r, C4.r, C4.z, C4.z, true, false, false, false, false, false⟩,
  ⟨C4.r, C4.z, C4.z, C4.z, false, false, false, false, false, false⟩,
  ⟨C4.z, C4.z, C4.z, C4.z, false, false, false, false, false, false⟩
]

private def keyToCanonIdxZ (x : Nat) : Nat :=
  (if x == 1697 then 91 else if x < 1697 then (if x == 682 then 45 else if x < 682 then (if x == 396 then 22 else if x < 396 then (if x == 322 then 11 else if x < 322 then (if x == 128 then 5 else if x < 128 then (if x == 68 then 2 else if x < 68 then (if x == 64 then 1 else if x < 64 then (if x == 0 then 0 else 183) else 183) else (if x == 116 then 4 else if x < 116 then (if x == 84 then 3 else 183) else 183)) else (if x == 180 then 8 else if x < 180 then (if x == 148 then 7 else if x < 148 then (if x == 132 then 6 else 183) else 183) else (if x == 320 then 10 else if x < 320 then (if x == 192 then 9 else 183) else 183))) else (if x == 384 then 17 else if x < 384 then (if x == 332 then 14 else if x < 332 then (if x == 330 then 13 else if x < 330 then (if x == 326 then 12 else 183) else 183) else (if x == 350 then 16 else if x < 350 then (if x == 334 then 15 else 183) else 183)) else (if x == 390 then 20 else if x < 390 then (if x == 388 then 19 else if x < 388 then (if x == 386 then 18 else 183) else 183) else (if x == 394 then 21 else 183)))) else (if x == 450 then 34 else if x < 450 then (if x == 418 then 28 else if x < 418 then (if x == 406 then 25 else if x < 406 then (if x == 404 then 24 else if x < 404 then (if x == 398 then 23 else 183) else 183) else (if x == 416 then 27 else if x < 416 then (if x == 414 then 26 else 183) else 183)) else (if x == 428 then 31 else if x < 428 then (if x == 426 then 30 else if x < 426 then (if x == 420 then 29 else 183) else 183) else (if x == 448 then 33 else if x < 448 then (if x == 436 then 32 else 183) else 183))) else (if x == 652 then 40 else if x < 652 then (if x == 642 then 37 else if x < 642 then (if x == 640 then 36 else if x < 640 then (if x == 458 then 35 else 183) else 183) else (if x == 650 then 39 else if x < 650 then (if x == 646 then 38 else 183) else 183)) else (if x == 672 then 43 else if x < 672 then (if x == 670 then 42 else if x < 670 then (if x == 654 then 41 else 183) else 183) else (if x == 674 then 44 else 183))))) else (if x == 1457 then 68 else if x < 1457 then (if x == 1411 then 57 else if x < 1411 then (if x == 1344 then 51 else if x < 1344 then (if x == 706 then 48 else if x < 706 then (if x == 704 then 47 else if x < 704 then (if x == 684 then 46 else 183) else 183) else (if x == 960 then 50 else if x < 960 then (if x == 714 then 49 else 183) else 183)) else (if x == 1351 then 54 else if x < 1351 then (if x == 1347 then 53 else if x < 1347 then (if x == 1345 then 52 else 183) else 183) else (if x == 1409 then 56 else if x < 1409 then (if x == 1408 then 55 else 183) else 183))) else (if x == 1426 then 63 else if x < 1426 then (if x == 1415 then 60 else if x < 1415 then (if x == 1413 then 59 else if x < 1413 then (if x == 1412 then 58 else 183) else 183) else (if x == 1425 then 62 else if x < 1425 then (if x == 1424 then 61 else 183) else 183)) else (if x == 1430 then 66 else if x < 1430 then (if x == 1428 then 65 else if x < 1428 then (if x == 1427 then 64 else 183) else 183) else (if x == 1456 then 67 else 183)))) else (if x == 1672 then 80 else if x < 1672 then (if x == 1664 then 74 else if x < 1664 then (if x == 1472 then 71 else if x < 1472 then (if x == 1460 then 70 else if x < 1460 then (if x == 1459 then 69 else 183) else 183) else (if x == 1475 then 73 else if x < 1475 then (if x == 1473 then 72 else 183) else 183)) else (if x == 1667 then 77 else if x < 1667 then (if x == 1666 then 76 else if x < 1666 then (if x == 1665 then 75 else 183) else 183) else (if x == 1671 then 79 else if x < 1671 then (if x == 1670 then 78 else 183) else 183))) else (if x == 1688 then 86 else if x < 1688 then (if x == 1676 then 83 else if x < 1676 then (if x == 1674 then 82 else if x < 1674 then (if x == 1673 then 81 else 183) else 183) else (if x == 1678 then 85 else if x < 1678 then (if x == 1677 then 84 else 183) else 183)) else (if x == 1694 then 89 else if x < 1694 then (if x == 1690 then 88 else if x < 1690 then (if x == 1689 then 87 else 183) else 183) else (if x == 1696 then 90 else 183)))))) else (if x == 5770 then 137 else if x < 5770 then (if x == 2700 then 114 else if x < 2700 then (if x == 1736 then 103 else if x < 1736 then (if x == 1708 then 97 else if x < 1708 then (if x == 1704 then 94 else if x < 1704 then (if x == 1699 then 93 else if x < 1699 then (if x == 1698 then 92 else 183) else 183) else (if x == 1706 then 96 else if x < 1706 then (if x == 1705 then 95 else 183) else 183)) else (if x == 1729 then 100 else if x < 1729 then (if x == 1728 then 99 else if x < 1728 then (if x == 1709 then 98 else 183) else 183) else (if x == 1731 then 102 else if x < 1731 then (if x == 1730 then 101 else 183) else 183))) else (if x == 2689 then 109 else if x < 2689 then (if x == 1984 then 106 else if x < 1984 then (if x == 1738 then 105 else if x < 1738 then (if x == 1737 then 104 else 183) else 183) else (if x == 2688 then 108 else if x < 2688 then (if x == 1985 then 107 else 183) else 183)) else (if x == 2696 then 112 else if x < 2696 then (if x == 2695 then 111 else if x < 2695 then (if x == 2691 then 110 else 183) else 183) else (if x == 2697 then 113 else 183)))) else (if x == 3009 then 126 else if x < 3009 then (if x == 2752 then 120 else if x < 2752 then (if x == 2713 then 117 else if x < 2713 then (if x == 2712 then 116 else if x < 2712 then (if x == 2701 then 115 else 183) else 183) else (if x == 2718 then 119 else if x < 2718 then (if x == 2714 then 118 else 183) else 183)) else (if x == 2760 then 123 else if x < 2760 then (if x == 2755 then 122 else if x < 2755 then (if x == 2753 then 121 else 183) else 183) else (if x == 3008 then 125 else if x < 3008 then (if x == 2761 then 124 else 183) else 183))) else (if x == 5556 then 132 else if x < 5556 then (if x == 5504 then 129 else if x < 5504 then (if x == 5440 then 128 else if x < 5440 then (if x == 4032 then 127 else 183) else 183) else (if x == 5524 then 131 else if x < 5524 then (if x == 5508 then 130 else 183) else 183)) else (if x == 5762 then 135 else if x < 5762 then (if x == 5760 then 134 else if x < 5760 then (if x == 5568 then 133 else 183) else 183) else (if x == 5766 then 136 else 183))))) else (if x == 6814 then 160 else if x < 6814 then (if x == 6784 then 149 else if x < 6784 then (if x == 5802 then 143 else if x < 5802 then (if x == 5790 then 140 else if x < 5790 then (if x == 5774 then 139 else if x < 5774 then (if x == 5772 then 138 else 183) else 183) else (if x == 5794 then 142 else if x < 5794 then (if x == 5792 then 141 else 183) else 183)) else (if x == 5826 then 146 else if x < 5826 then (if x == 5824 then 145 else if x < 5824 then (if x == 5804 then 144 else 183) else 183) else (if x == 6080 then 148 else if x < 6080 then (if x == 5834 then 147 else 183) else 183))) else (if x == 6796 then 155 else if x < 6796 then (if x == 6791 then 152 else if x < 6791 then (if x == 6787 then 151 else if x < 6787 then (if x == 6785 then 150 else 183) else 183) else (if x == 6793 then 154 else if x < 6793 then (if x == 6792 then 153 else 183) else 183)) else (if x == 6809 then 158 else if x < 6809 then (if x == 6808 then 157 else if x < 6808 then (if x == 6797 then 156 else 183) else 183) else (if x == 6810 then 159 else 183)))) else (if x == 10887 then 172 else if x < 10887 then (if x == 7104 then 166 else if x < 7104 then (if x == 6851 then 163 else if x < 6851 then (if x == 6849 then 162 else if x < 6849 then (if x == 6848 then 161 else 183) else 183) else (if x == 6857 then 165 else if x < 6857 then (if x == 6856 then 164 else 183) else 183)) else (if x == 10880 then 169 else if x < 10880 then (if x == 8128 then 168 else if x < 8128 then (if x == 7105 then 167 else 183) else 183) else (if x == 10883 then 171 else if x < 10883 then (if x == 10881 then 170 else 183) else 183))) else (if x == 10947 then 178 else if x < 10947 then (if x == 10910 then 175 else if x < 10910 then (if x == 10893 then 174 else if x < 10893 then (if x == 10892 then 173 else 183) else 183) else (if x == 10945 then 177 else if x < 10945 then (if x == 10944 then 176 else 183) else 183)) else (if x == 12224 then 181 else if x < 12224 then (if x == 11201 then 180 else if x < 11201 then (if x == 11200 then 179 else 183) else 183) else (if x == 16320 then 182 else 183)))))))

private def canonProfilesZ : List (C4 × C4 × C4 × C4) := [(.a,.a,.a,.a), (.a,.a,.a,.b), (.a,.a,.a,.r), (.a,.a,.a,.z), (.a,.a,.b,.b), (.a,.a,.b,.r), (.a,.a,.b,.z), (.a,.a,.r,.r), (.a,.a,.r,.z), (.a,.a,.z,.z), (.a,.b,.b,.b), (.a,.b,.b,.r), (.a,.b,.b,.z), (.a,.b,.r,.r), (.a,.b,.r,.z), (.a,.b,.z,.z), (.a,.r,.r,.r), (.a,.r,.r,.z), (.a,.r,.z,.z), (.a,.z,.z,.z), (.b,.b,.b,.b), (.b,.b,.b,.r), (.b,.b,.b,.z), (.b,.b,.r,.r), (.b,.b,.r,.z), (.b,.b,.z,.z), (.b,.r,.r,.r), (.b,.r,.r,.z), (.b,.r,.z,.z), (.b,.z,.z,.z), (.r,.r,.r,.r), (.r,.r,.r,.z), (.r,.r,.z,.z), (.r,.z,.z,.z), (.z,.z,.z,.z)]

private def symEvalZ (f : R4z → Int) (g : R4z) : Int :=
  (allPerm4.map (fun σ => f (applyPerm4 σ g))).sum

private def isNegInt (x : Int) : Bool := decide (x < 0)

private def Perm4.eval (τ : Perm4) : I4 → I4
  | .i0 => τ.p0 | .i1 => τ.p1 | .i2 => τ.p2 | .i3 => τ.p3

private lemma R4z.adj_self (g : R4z) (i : I4) : g.adj i i = false := by cases i <;> rfl

private lemma R4z.adj_symm (g : R4z) (i j : I4) : g.adj i j = g.adj j i := by
  cases i <;> cases j <;> rfl

private lemma applyPerm4_col (τ : Perm4) (g : R4z) (i : I4) :
    (applyPerm4 τ g).col i = g.col (τ.eval i) := by
  cases i <;> rfl

private lemma applyPerm4_adj (τ : Perm4) (g : R4z) (i j : I4) :
    (applyPerm4 τ g).adj i j = g.adj (τ.eval i) (τ.eval j) := by
  cases i <;> cases j <;> dsimp [applyPerm4, Perm4.eval] <;>
    first | rfl | exact (R4z.adj_self g _).symm | exact R4z.adj_symm g _ _

private lemma R4z_eq_of_fields {x y : R4z}
    (hc : ∀ i : I4, x.col i = y.col i) (ha : ∀ i j : I4, x.adj i j = y.adj i j) : x = y := by
  have hc0 : x.c0 = y.c0 := hc .i0
  have hc1 : x.c1 = y.c1 := hc .i1
  have hc2 : x.c2 = y.c2 := hc .i2
  have hc3 : x.c3 = y.c3 := hc .i3
  have h01 : x.e01 = y.e01 := ha .i0 .i1
  have h02 : x.e02 = y.e02 := ha .i0 .i2
  have h03 : x.e03 = y.e03 := ha .i0 .i3
  have h12 : x.e12 = y.e12 := ha .i1 .i2
  have h13 : x.e13 = y.e13 := ha .i1 .i3
  have h23 : x.e23 = y.e23 := ha .i2 .i3
  cases x; cases y; congr

private lemma compPerm4_eval (τ σ : Perm4) (i : I4) :
    (compPerm4 τ σ).eval i = τ.eval (σ.eval i) := by
  cases i <;> rfl

private lemma applyPerm4_comp (τ σ : Perm4) (g : R4z) :
    applyPerm4 σ (applyPerm4 τ g) = applyPerm4 (compPerm4 τ σ) g := by
  apply R4z_eq_of_fields <;> simp [applyPerm4_col, applyPerm4_adj, compPerm4_eval]

private lemma compPerm4_perm : ∀ τ ∈ allPerm4,
    List.Perm (allPerm4.map (compPerm4 τ)) allPerm4 := by
  decide +kernel

private lemma symEvalZ_perm (f : R4z → Int) (g : R4z) (τ : Perm4) (hτ : τ ∈ allPerm4) :
    symEvalZ f (applyPerm4 τ g) = symEvalZ f g := by
  unfold symEvalZ
  have h1 : allPerm4.map (fun σ => f (applyPerm4 σ (applyPerm4 τ g))) =
      (allPerm4.map (compPerm4 τ)).map (fun ρ => f (applyPerm4 ρ g)) := by
    rw [List.map_map]; refine List.map_congr_left fun σ _ => ?_
    change f (applyPerm4 σ (applyPerm4 τ g)) = f (applyPerm4 (compPerm4 τ σ) g)
    rw [applyPerm4_comp]
  rw [h1]
  exact ((compPerm4_perm τ hτ).map (fun ρ => f (applyPerm4 ρ g))).sum_eq

private def minByPermList (g : R4z) : List Perm4 → R4z
  | [] => g
  | [σ] => applyPerm4 σ g
  | σ :: rest =>
    let x := applyPerm4 σ g
    let y := minByPermList g rest
    if r4zKey x ≤ r4zKey y then x else y

private lemma minByPermList_mem (g : R4z) : ∀ ps : List Perm4, ps ≠ [] →
    ∃ σ ∈ ps, minByPermList g ps = applyPerm4 σ g
  | [], h => absurd rfl h
  | [σ], _ => ⟨σ, by simp, rfl⟩
  | σ :: τ :: rest, _ => by
    simp only [minByPermList]
    split_ifs
    · exact ⟨σ, by simp, rfl⟩
    · obtain ⟨ρ, hρ, heq⟩ := minByPermList_mem g (τ :: rest) (by simp)
      exact ⟨ρ, by simp [hρ], heq⟩

private def checkOneProf (c0 c1 c2 c3 : C4) : Bool :=
  let perms := profilePermsZ c0 c1 c2 c3
  let bools := [false, true]
  !perms.isEmpty &&
  perms.all (fun σ => allPerm4.contains σ) &&
  bools.all fun e01 => bools.all fun e02 => bools.all fun e03 =>
  bools.all fun e12 => bools.all fun e13 => bools.all fun e23 =>
    let g : R4z := ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
    if isTF4z g then
      let m := minByPermList g perms
      let idx := keyToCanonIdxZ (r4zKey m)
      idx < 183 && (canonR4z idx == m) && (allCanonsZ[idx]? == some m)
    else true

private def checkSortColors : Bool :=
  let cols := [C4.a, .b, .r, .z]
  cols.all fun c0 => cols.all fun c1 => cols.all fun c2 => cols.all fun c3 =>
    let σ := sortColorsZ c0 c1 c2 c3
    let g0 : R4z := ⟨c0, c1, c2, c3, false, false, false, false, false, false⟩
    let g1 := applyPerm4 σ g0
    allPerm4.contains σ &&
    (g1.c0.toNat ≤ g1.c1.toNat) && (g1.c1.toNat ≤ g1.c2.toNat) && (g1.c2.toNat ≤ g1.c3.toNat) &&
    canonProfilesZ.contains (g1.c0, g1.c1, g1.c2, g1.c3)

private lemma checkSortColors_ok : checkSortColors = true := by decide +kernel
private lemma checkAllProf_ok : canonProfilesZ.all (fun p => checkOneProf p.1 p.2.1 p.2.2.1 p.2.2.2) = true := by decide +kernel

private lemma allPerm4_mem_of_contains (σ : Perm4) (h : allPerm4.contains σ = true) : σ ∈ allPerm4 := by
  simpa using h

private lemma isTF4z_iff_adj (g : R4z) :
    isTF4z g = true ↔
      (∀ i j : I4, g.adj i j = true →
        ¬ (g.col i = .z ∨ g.col j = .z ∨ (g.col i = g.col j ∧ (g.col i = .a ∨ g.col i = .b)))) ∧
      (∀ i j k : I4, g.adj i j = true → g.adj i k = true → g.adj j k = true → False) := by
  constructor
  · intro hg
    have hc : ∀ (c1 c2 : C4) (e : Bool),
        (e && (C4.beq c1 .z || C4.beq c2 .z || (C4.beq c1 c2 && (C4.beq c1 .a || C4.beq c1 .b)))) = false →
        e = true → ¬ c1 = .z ∧ ¬ c2 = .z ∧ (c1 = c2 → ¬ c1 = .a ∧ ¬ c1 = .b) := by
      intro c1 c2 e hb he; subst he; cases c1 <;> cases c2 <;> simp [C4.beq] at hb ⊢
    simp only [isTF4z, Bool.not_eq_true', Bool.or_eq_false_iff] at hg
    rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, t012⟩, t013⟩, t023⟩, t123⟩
    constructor
    · intro i j hij
      cases i <;> cases j <;> simp only [R4z.adj, R4z.col] at hij ⊢
      all_goals simp only [not_or, not_and]
      all_goals try exact absurd hij Bool.false_ne_true
      · exact hc _ _ _ h01 hij
      · exact hc _ _ _ h02 hij
      · exact hc _ _ _ h03 hij
      · have h := hc _ _ _ h01 hij
        exact ⟨h.2.1, h.1, fun heq => by simpa only [heq] using h.2.2 heq.symm⟩
      · exact hc _ _ _ h12 hij
      · exact hc _ _ _ h13 hij
      · have h := hc _ _ _ h02 hij
        exact ⟨h.2.1, h.1, fun heq => by simpa only [heq] using h.2.2 heq.symm⟩
      · have h := hc _ _ _ h12 hij
        exact ⟨h.2.1, h.1, fun heq => by simpa only [heq] using h.2.2 heq.symm⟩
      · exact hc _ _ _ h23 hij
      · have h := hc _ _ _ h03 hij
        exact ⟨h.2.1, h.1, fun heq => by simpa only [heq] using h.2.2 heq.symm⟩
      · have h := hc _ _ _ h13 hij
        exact ⟨h.2.1, h.1, fun heq => by simpa only [heq] using h.2.2 heq.symm⟩
      · have h := hc _ _ _ h23 hij
        exact ⟨h.2.1, h.1, fun heq => by simpa only [heq] using h.2.2 heq.symm⟩
    · intro i j k hij hik hjk
      cases i <;> cases j <;> cases k <;> simp [R4z.adj] at hij hik hjk <;>
        simp [hij, hik, hjk] at t012 t013 t023 t123
  · rintro ⟨hbad, htri⟩
    have hc : ∀ i j : I4,
        (g.adj i j && (C4.beq (g.col i) .z || C4.beq (g.col j) .z ||
          (C4.beq (g.col i) (g.col j) && (C4.beq (g.col i) .a || C4.beq (g.col i) .b)))) = false := by
      intro i j
      by_cases h : g.adj i j = true
      · have hb := hbad i j h
        cases hi : g.col i <;> cases hj : g.col j <;> simp_all [C4.beq]
      · simp [Bool.not_eq_true] at h; simp [h]
    have ht : ∀ i j k : I4, (g.adj i j && g.adj i k && g.adj j k) = false := by
      intro i j k
      by_cases h1 : g.adj i j = true <;> by_cases h2 : g.adj i k = true <;> by_cases h3 : g.adj j k = true <;>
        simp [h1, h2, h3]
      exact htri i j k h1 h2 h3
    simp only [isTF4z, Bool.not_eq_true', Bool.or_eq_false_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc .i0 .i1, hc .i0 .i2⟩, hc .i0 .i3⟩, hc .i1 .i2⟩, hc .i1 .i3⟩, hc .i2 .i3⟩,
      ht .i0 .i1 .i2⟩, ht .i0 .i1 .i3⟩, ht .i0 .i2 .i3⟩, ht .i1 .i2 .i3⟩

private lemma isTF4z_perm (σ : Perm4) (_hσ : σ ∈ allPerm4) (g : R4z) (hg : isTF4z g = true) :
    isTF4z (applyPerm4 σ g) = true := by
  rw [isTF4z_iff_adj] at hg ⊢
  refine ⟨fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩
  · rw [applyPerm4_col, applyPerm4_col]; rw [applyPerm4_adj] at hij; exact hg.1 _ _ hij
  · rw [applyPerm4_adj] at hij hik hjk; exact hg.2 _ _ _ hij hik hjk

private lemma extract_canon_equiv (g : R4z) (hg : isTF4z g = true) :
    ∃ m ∈ allCanonsZ, ∃ ρ ∈ allPerm4, m = applyPerm4 ρ g := by
  have hcmem : ∀ c : C4, c ∈ ([C4.a, .b, .r, .z] : List C4) := fun c => by cases c <;> simp
  have hsc := (List.all_eq_true.mp checkSortColors_ok) g.c0 (hcmem _)
  have hsc1 := (List.all_eq_true.mp hsc) g.c1 (hcmem _)
  have hsc2 := (List.all_eq_true.mp hsc1) g.c2 (hcmem _)
  have hsc3 := (List.all_eq_true.mp hsc2) g.c3 (hcmem _)
  dsimp only at hsc3
  set σ := sortColorsZ g.c0 g.c1 g.c2 g.c3
  set g1 := applyPerm4 σ g
  have hσ_mem : σ ∈ allPerm4 := by
    have : allPerm4.contains σ = true := by
      simp only [Bool.and_eq_true] at hsc3
      exact hsc3.1.1.1.1
    exact allPerm4_mem_of_contains σ this
  have hprof : (g1.c0, g1.c1, g1.c2, g1.c3) ∈ canonProfilesZ := by
    have : canonProfilesZ.contains (g1.c0, g1.c1, g1.c2, g1.c3) = true := by
      simp only [Bool.and_eq_true] at hsc3
      exact hsc3.2
    simpa using this
  have hcp := (List.all_eq_true.mp checkAllProf_ok) (g1.c0, g1.c1, g1.c2, g1.c3) hprof
  simp only [checkOneProf, Bool.and_eq_true] at hcp
  set perms := profilePermsZ g1.c0 g1.c1 g1.c2 g1.c3
  have hne : (!perms.isEmpty) = true := hcp.1.1
  have hpal : perms.all (fun τ => allPerm4.contains τ) = true := hcp.1.2
  have hbool : ∀ (b : Bool), b ∈ ([false, true] : List Bool) := by intro b; cases b <;> simp
  have hmain : (if isTF4z g1 then
      let m := minByPermList g1 perms
      let idx := keyToCanonIdxZ (r4zKey m)
      idx < 183 && (canonR4z idx == m) && (allCanonsZ[idx]? == some m)
      else true) = true := by
    have h6 := hcp.2
    have t1 := (List.all_eq_true.mp h6) g1.e01 (hbool _)
    have t2 := (List.all_eq_true.mp t1) g1.e02 (hbool _)
    have t3 := (List.all_eq_true.mp t2) g1.e03 (hbool _)
    have t4 := (List.all_eq_true.mp t3) g1.e12 (hbool _)
    have t5 := (List.all_eq_true.mp t4) g1.e13 (hbool _)
    exact (List.all_eq_true.mp t5) g1.e23 (hbool _)
  have htf1 : isTF4z g1 = true := isTF4z_perm σ hσ_mem g hg
  rw [if_pos htf1] at hmain
  have hne' : perms ≠ [] := by intro he; rw [he] at hne; simp at hne
  obtain ⟨τ, hτ_mem, hm_eq⟩ := minByPermList_mem g1 perms hne'
  have hτ_all : τ ∈ allPerm4 := allPerm4_mem_of_contains τ ((List.all_eq_true.mp hpal) τ hτ_mem)
  have hall_mem : allCanonsZ[keyToCanonIdxZ (r4zKey (minByPermList g1 perms))]? =
      some (minByPermList g1 perms) := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hmain; exact hmain.2
  have hm_in : minByPermList g1 perms ∈ allCanonsZ := List.mem_of_getElem? hall_mem
  have hρ_in : compPerm4 σ τ ∈ allPerm4 :=
    (compPerm4_perm σ hσ_mem).mem_iff.mp (List.mem_map.mpr ⟨τ, hτ_all, rfl⟩)
  refine ⟨minByPermList g1 perms, hm_in, compPerm4 σ τ, hρ_in, ?_⟩
  rw [hm_eq, ← applyPerm4_comp]

private lemma sum_foldl_nonneg {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : 0 ≤ f x := h x (by simp)
    have hxs : 0 ≤ (xs.map f).sum := ih (fun y hy => h y (by simp [hy]))
    omega

set_option maxHeartbeats 3200000 in
private lemma flagR4z_refute {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (vcol : V → C4)
    (hz : ∀ x : V, vcol x = .z → ∀ y : V, ¬ G.Adj x y)
    (haa : ∀ x y : V, vcol x = .a → vcol y = .a → ¬ G.Adj x y)
    (hbb : ∀ x y : V, vcol x = .b → vcol y = .b → ¬ G.Adj x y)
    (f : R4z → Int)
    (hneg : allCanonsZ.all (fun g => isNegInt (symEvalZ f g)) = true)
    (hsum : 0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      f ⟨vcol a0, vcol a1, vcol a2, vcol a3,
        decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a0 a3),
        decide (G.Adj a1 a2), decide (G.Adj a1 a3), decide (G.Adj a2 a3)⟩)
    (hne : Nonempty V) : False := by
  let ext : V → V → V → V → R4z := fun a0 a1 a2 a3 =>
    ⟨vcol a0, vcol a1, vcol a2, vcol a3,
      decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a0 a3),
      decide (G.Adj a1 a2), decide (G.Adj a1 a3), decide (G.Adj a2 a3)⟩
  have htf_ext : ∀ a0 a1 a2 a3 : V, isTF4z (ext a0 a1 a2 a3) = true := by
    intro a0 a1 a2 a3
    have hbad : ∀ x y : V, ¬ (G.Adj x y ∧ (vcol x = .z ∨ vcol y = .z ∨
        (vcol x = vcol y ∧ (vcol x = .a ∨ vcol x = .b)))) := by
      intro x y ⟨hadj, hc⟩
      rcases hc with hxz | hyz | ⟨heq, ha | hb⟩
      · exact hz x hxz y hadj
      · exact hz y hyz x hadj.symm
      · exact haa x y ha (heq ▸ ha) hadj
      · exact hbb x y hb (heq ▸ hb) hadj
    have htri : ∀ x y w : V, ¬ (G.Adj x y ∧ G.Adj x w ∧ G.Adj y w) := fun x y w ⟨hxy, hxw, hyw⟩ =>
      not_adj_of_common_nbr hTF hxy hxw hyw
    rw [isTF4z_iff_adj]
    let v : I4 → V | .i0 => a0 | .i1 => a1 | .i2 => a2 | .i3 => a3
    have hcol_v : ∀ i : I4, (ext a0 a1 a2 a3).col i = vcol (v i) := fun i => by cases i <;> rfl
    have hadj_v : ∀ i j : I4, (ext a0 a1 a2 a3).adj i j = true → G.Adj (v i) (v j) := fun i j h => by
      cases i <;> cases j <;> simp [ext, R4z.adj, v] at h ⊢
      · exact h
      · exact h
      · exact h
      · exact h.symm
      · exact h
      · exact h
      · exact h.symm
      · exact h.symm
      · exact h
      · exact h.symm
      · exact h.symm
      · exact h.symm
    refine ⟨fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩
    · rw [hcol_v, hcol_v]; exact fun hc => hbad (v i) (v j) ⟨hadj_v i j hij, hc⟩
    · exact htri (v i) (v j) (v k) ⟨hadj_v i j hij, hadj_v i k hik, hadj_v j k hjk⟩
  have hterm_neg : ∀ a0 a1 a2 a3 : V, symEvalZ f (ext a0 a1 a2 a3) ≤ -1 := by
    intro a0 a1 a2 a3
    obtain ⟨m, hm_in, ρ, hρ_in, hm_eq⟩ := extract_canon_equiv (ext a0 a1 a2 a3) (htf_ext a0 a1 a2 a3)
    have hmn := (List.all_eq_true.mp hneg) m hm_in
    simp only [isNegInt, decide_eq_true_eq] at hmn
    rw [hm_eq, symEvalZ_perm f (ext a0 a1 a2 a3) ρ hρ_in] at hmn
    omega
  let pick : I4 → V → V → V → V → V
    | .i0, a0, _, _, _ => a0
    | .i1, _, a1, _, _ => a1
    | .i2, _, _, a2, _ => a2
    | .i3, _, _, _, a3 => a3
  have hperm_sum : ∀ σ ∈ allPerm4,
      (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, f (applyPerm4 σ (ext a0 a1 a2 a3))) =
      ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, f (ext a0 a1 a2 a3) := by
    intro σ hσ
    have hbij : ∀ (g : V → V → V → V → Int),
        (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
          g (pick σ.p0 a0 a1 a2 a3) (pick σ.p1 a0 a1 a2 a3) (pick σ.p2 a0 a1 a2 a3) (pick σ.p3 a0 a1 a2 a3)) =
        ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, g a0 a1 a2 a3 := by
      intro g
      have hinv_b : allPerm4.all (fun σ => allPerm4.any (fun τ =>
          ([I4.i0, .i1, .i2, .i3].all (fun i => τ.eval (σ.eval i) == i)) &&
          ([I4.i0, .i1, .i2, .i3].all (fun i => σ.eval (τ.eval i) == i)))) = true := by
        decide +kernel
      have hex := List.any_eq_true.mp ((List.all_eq_true.mp hinv_b) σ hσ)
      rcases hex with ⟨τ, _, hτ⟩
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hτ
      have hi : ∀ i : I4, i ∈ ([I4.i0, .i1, .i2, .i3] : List I4) := fun i => by cases i <;> simp
      have hL : ∀ i : I4, τ.eval (σ.eval i) = i := fun i => hτ.1 i (hi i)
      have hR : ∀ i : I4, σ.eval (τ.eval i) = i := fun i => hτ.2 i (hi i)
      let eTuple : (V × V × V × V) ≃ (I4 → V) :=
        { toFun := fun p i => match i with | .i0 => p.1 | .i1 => p.2.1 | .i2 => p.2.2.1 | .i3 => p.2.2.2
          invFun := fun v => (v .i0, v .i1, v .i2, v .i3)
          left_inv := fun _ => rfl
          right_inv := fun v => funext fun i => by cases i <;> rfl }
      letI : Fintype (I4 → V) := Fintype.ofEquiv (V × V × V × V) eTuple
      let ePerm : (I4 → V) ≃ (I4 → V) :=
        { toFun := fun v i => v (σ.eval i)
          invFun := fun v i => v (τ.eval i)
          left_inv := fun v => funext fun i => congrArg v (hR i)
          right_inv := fun v => funext fun i => congrArg v (hL i) }
      have hpick : ∀ (i : I4) (a0 a1 a2 a3 : V),
          pick (σ.eval i) a0 a1 a2 a3 = eTuple (a0, a1, a2, a3) (σ.eval i) := fun i _ _ _ _ => by
        cases σ.eval i <;> rfl
      have heqL : (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
          g (pick σ.p0 a0 a1 a2 a3) (pick σ.p1 a0 a1 a2 a3) (pick σ.p2 a0 a1 a2 a3) (pick σ.p3 a0 a1 a2 a3)) =
          ∑ p : V × V × V × V, g (eTuple p (σ.eval .i0)) (eTuple p (σ.eval .i1))
            (eTuple p (σ.eval .i2)) (eTuple p (σ.eval .i3)) := by
        simp_rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun p _ => ?_
        change g (pick (σ.eval .i0) p.1 p.2.1 p.2.2.1 p.2.2.2) (pick (σ.eval .i1) p.1 p.2.1 p.2.2.1 p.2.2.2)
            (pick (σ.eval .i2) p.1 p.2.1 p.2.2.1 p.2.2.2) (pick (σ.eval .i3) p.1 p.2.1 p.2.2.1 p.2.2.2) = _
        rw [hpick .i0, hpick .i1, hpick .i2, hpick .i3]
      have heqR : (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, g a0 a1 a2 a3) =
          ∑ v : I4 → V, g (v .i0) (v .i1) (v .i2) (v .i3) := by
        simp_rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv eTuple _ _ (fun _ => rfl)
      rw [heqL, heqR]
      exact Fintype.sum_equiv (eTuple.trans ePerm) _ _ (fun _ => rfl)
    have heq_ext : ∀ a0 a1 a2 a3 : V,
        applyPerm4 σ (ext a0 a1 a2 a3) =
        ext (pick σ.p0 a0 a1 a2 a3) (pick σ.p1 a0 a1 a2 a3) (pick σ.p2 a0 a1 a2 a3) (pick σ.p3 a0 a1 a2 a3) := by
      intro a0 a1 a2 a3
      cases σ with | mk p0 p1 p2 p3 =>
      cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
        simp [applyPerm4, ext, pick, R4z.col, R4z.adj, G.adj_comm]
    simp_rw [heq_ext]
    exact hbij (fun b0 b1 b2 b3 => f (ext b0 b1 b2 b3))
  have hS_sym : (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, symEvalZ f (ext a0 a1 a2 a3)) =
      24 * (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, f (ext a0 a1 a2 a3)) := by
    have hmap : ∀ a0 a1 a2 a3 : V, symEvalZ f (ext a0 a1 a2 a3) =
        ∑ σ ∈ allPerm4.toFinset, f (applyPerm4 σ (ext a0 a1 a2 a3)) := by
      intro a0 a1 a2 a3
      unfold symEvalZ
      have hnodup : allPerm4.Nodup := by decide +kernel
      rw [← List.sum_toFinset _ hnodup]
    have hlen : #(allPerm4.toFinset) = 24 := by decide +kernel
    simp_rw [hmap]
    calc (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, ∑ σ ∈ allPerm4.toFinset, f (applyPerm4 σ (ext a0 a1 a2 a3)))
        = ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ σ ∈ allPerm4.toFinset, ∑ a3 : V, f (applyPerm4 σ (ext a0 a1 a2 a3)) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a0 : V, ∑ a1 : V, ∑ σ ∈ allPerm4.toFinset, ∑ a2 : V, ∑ a3 : V, f (applyPerm4 σ (ext a0 a1 a2 a3)) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a0 : V, ∑ σ ∈ allPerm4.toFinset, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, f (applyPerm4 σ (ext a0 a1 a2 a3)) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ σ ∈ allPerm4.toFinset, ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, f (applyPerm4 σ (ext a0 a1 a2 a3)) :=
          Finset.sum_comm
      _ = ∑ _σ ∈ allPerm4.toFinset, ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, f (ext a0 a1 a2 a3) := by
          refine Finset.sum_congr rfl fun σ hσ => hperm_sum σ (List.mem_toFinset.mp hσ)
      _ = 24 * (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, f (ext a0 a1 a2 a3)) := by
          rw [Finset.sum_const, hlen, nsmul_eq_mul]; ring
  have hneg_sum : (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, symEvalZ f (ext a0 a1 a2 a3)) ≤ -1 := by
    obtain ⟨v0⟩ := hne
    have hle : (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, symEvalZ f (ext a0 a1 a2 a3)) ≤
        ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, if a0 = v0 ∧ a1 = v0 ∧ a2 = v0 ∧ a3 = v0 then (-1 : ℤ) else 0 := by
      refine Finset.sum_le_sum fun a0 _ => Finset.sum_le_sum fun a1 _ =>
        Finset.sum_le_sum fun a2 _ => Finset.sum_le_sum fun a3 _ => ?_
      split_ifs with h
      · exact hterm_neg a0 a1 a2 a3
      · linarith [hterm_neg a0 a1 a2 a3]
    have heq1 : (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
        if a0 = v0 ∧ a1 = v0 ∧ a2 = v0 ∧ a3 = v0 then (-1 : ℤ) else 0) = -1 := by
      simp_rw [← Fintype.sum_prod_type']
      have hsingle (p : V × V × V × V) :
          (p.1 = v0 ∧ p.2.1 = v0 ∧ p.2.2.1 = v0 ∧ p.2.2.2 = v0) ↔
            p = (v0, v0, v0, v0) := by
        rcases p with ⟨a, b, c, d⟩
        simp
      simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith
  rw [hS_sym] at hneg_sum
  linarith

end R4zEngine

/- ## Section 3: Linear and SOS Certificate Engine for R4z -/

section CertEngineZ

private def b2i (b : Bool) : Int := if b then 1 else 0

private structure V8 where
  (v0 v1 v2 v3 v4 v5 v6 v7 : Int)
  deriving DecidableEq

private def V8.get (v : V8) : C4 → Bool → Int
  | .a, false => v.v0 | .a, true => v.v1
  | .b, false => v.v2 | .b, true => v.v3
  | .r, false => v.v4 | .r, true => v.v5
  | .z, false => v.v6 | .z, true => v.v7

private abbrev v8 (a0 a1 a2 a3 a4 a5 a6 a7 : Int) : V8 :=
  ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩

private structure V16 where
  (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Int)
  deriving DecidableEq

private def V16.get (v : V16) : C4 → Bool → Bool → Int
  | .a, false, false => v.v0 | .a, false, true => v.v1
  | .a, true, false  => v.v2 | .a, true, true  => v.v3
  | .b, false, false => v.v4 | .b, false, true => v.v5
  | .b, true, false  => v.v6 | .b, true, true  => v.v7
  | .r, false, false => v.v8 | .r, false, true => v.v9
  | .r, true, false  => v.v10 | .r, true, true  => v.v11
  | .z, false, false => v.v12 | .z, false, true => v.v13
  | .z, true, false  => v.v14 | .z, true, true  => v.v15

private abbrev v16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Int) : V16 :=
  ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

private structure V23 where
  (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 : Int)
  deriving DecidableEq

private def V23.get (v : V23) : C4 → C4 → Bool → Int
  | .a, .a, false => v.v0
  | .a, .b, false => v.v1  | .a, .b, true  => v.v2
  | .a, .r, false => v.v3  | .a, .r, true  => v.v4
  | .a, .z, false => v.v5
  | .b, .a, false => v.v6  | .b, .a, true  => v.v7
  | .b, .b, false => v.v8
  | .b, .r, false => v.v9  | .b, .r, true  => v.v10
  | .b, .z, false => v.v11
  | .r, .a, false => v.v12 | .r, .a, true  => v.v13
  | .r, .b, false => v.v14 | .r, .b, true  => v.v15
  | .r, .r, false => v.v16 | .r, .r, true  => v.v17
  | .r, .z, false => v.v18
  | .z, .a, false => v.v19
  | .z, .b, false => v.v20
  | .z, .r, false => v.v21
  | .z, .z, false => v.v22
  | _, _, _ => 0

private abbrev v23 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : Int) : V23 :=
  ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22⟩

private inductive LinItemZ
  | e_lb (w : Int) (c0 c1 : C4) (e01 : Bool) (lo den : Int)
  | e_ub (w : Int) (c0 c1 : C4) (e01 : Bool) (hi den : Int)
  | R01 (w : Int) (c0 c1 : C4) (e01 : Bool)
  | Ru0 (w : Int) (c0 c1 : C4) (e01 : Bool)
  | Rv0 (w : Int) (c0 c1 : C4) (e01 : Bool)
  | eqAB_uv_z (w : Int) (c0 c1 : C4) (e01 : Bool)
  | eqAB_01_z (w : Int) (c0 c1 : C4) (e01 : Bool)
  | deg0_lb (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool) (lo den : Int)
  | deg0_ub_z (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool)
  | degu_lb (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool) (lo den : Int)
  | degu_ub (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool) (hi den : Int)
  | z_lb (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool) (lo den : Int)
  | ab_lb_uv (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool) (lo den : Int)
  | ab_ub_uv (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool) (hi den : Int)
  | ab_ub_01 (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool) (hi den : Int)
  | ab_ub_v0 (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool) (hi den : Int)
  | he_01 (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool) (lo den : Int)
  | cb_01 (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool)
  | cb_u0 (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool)
  | cb_v0 (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool)
  | mindeg0 (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool)
  | maxnbr (w : Int) (c0 c1 c2 : C4) (e01 e02 e12 : Bool)
  | hcut_uv_z (w : Int) (c0 : C4)
  | hcut_vu_z (w : Int) (c0 : C4)
  | fcut_10R_Az (w : Int)
  | fcut_10R_Bz (w : Int)
  | fcut_xR1_Az (w : Int) (c0 : C4)
  | fcut_xR1_Bz (w : Int) (c0 : C4)
  | fcut_ARx_z (w : Int) (c0 : C4)
  | fcut_BRx_z (w : Int) (c0 : C4)
  deriving DecidableEq

private inductive SosItemZ
  | q0v (w : Int) (v : V23)
  | q2v (w : Int) (c0 c1 : C4) (e01 : Bool) (v : V16)
  | q1w_heuv (w : Int) (c0 : C4) (v : V8)
  | q1w_d0 (w : Int) (c0 : C4) (v : V8)
  | q1w_cbu0 (w : Int) (c0 : C4) (v : V8)
  | q1w_cbv0 (w : Int) (c0 : C4) (v : V8)
  | q1w_heu0 (w : Int) (c0 : C4) (v : V8)
  | q1w_hev0 (w : Int) (c0 : C4) (v : V8)
  | q1w_maxnbr (w : Int) (c0 : C4) (v : V8)
  | q1w_mindeg0 (w : Int) (c0 : C4) (v : V8)
  deriving DecidableEq

private structure CertCfgZ where
  (eLoNum eLoDen eHiNum eHiDen degLoNum degLoDen duLoNum duLoDen : Int)
  (duHiNum duHiDen zLoNum zLoDen abHiNum abHiDen abLoUvNum abLoUvDen : Int)

private def linValidZ (cfg : CertCfgZ) : LinItemZ → Bool
  | .e_lb w _ _ _ lo den => decide (0 ≤ w) && decide (lo == cfg.eLoNum) && decide (den == cfg.eLoDen)
  | .e_ub w _ _ _ hi den => decide (0 ≤ w) && decide (hi == cfg.eHiNum) && decide (den == cfg.eHiDen)
  | .R01 w _ _ e01 => decide (0 ≤ w) && !e01
  | .Ru0 w c0 _ _ => decide (0 ≤ w) && !(c0.beq .a)
  | .Rv0 w c0 _ _ => decide (0 ≤ w) && !(c0.beq .b)
  | .eqAB_uv_z w _ _ _ => decide (0 ≤ w)
  | .eqAB_01_z w _ _ e01 => decide (0 ≤ w) && e01
  | .deg0_lb w c0 _ _ _ _ _ lo den => decide (0 ≤ w) && !(c0.beq .z) && decide (lo == cfg.degLoNum) && decide (den == cfg.degLoDen)
  | .deg0_ub_z w _ _ _ _ _ _ => decide (0 ≤ w)
  | .degu_lb w _ _ _ _ _ _ lo den => decide (0 ≤ w) && decide (lo == cfg.duLoNum) && decide (den == cfg.duLoDen)
  | .degu_ub w _ _ _ _ _ _ hi den => decide (0 ≤ w) && decide (hi == cfg.duHiNum) && decide (den == cfg.duHiDen)
  | .z_lb w _ _ _ _ _ _ lo den => decide (0 ≤ w) && decide (lo == cfg.zLoNum) && decide (den == cfg.zLoDen)
  | .ab_lb_uv w _ _ _ _ _ _ lo den => decide (0 ≤ w) && decide (lo == cfg.abLoUvNum) && decide (den == cfg.abLoUvDen)
  | .ab_ub_uv w _ _ _ _ _ _ hi den => decide (0 ≤ w) && decide (hi == cfg.abHiNum) && decide (den == cfg.abHiDen)
  | .ab_ub_01 w _ _ _ e01 _ _ hi den => decide (0 ≤ w) && e01 && decide (hi == cfg.abHiNum) && decide (den == cfg.abHiDen)
  | .ab_ub_v0 w c0 _ _ _ _ _ hi den => decide (0 ≤ w) && c0.beq .b && decide (hi == cfg.abHiNum) && decide (den == cfg.abHiDen)
  | .he_01 w _ _ _ e01 _ _ lo den => decide (0 ≤ w) && e01 && decide (lo == cfg.abLoUvNum) && decide (den == cfg.abLoUvDen)
  | .cb_01 w _ _ _ e01 _ _ => decide (0 ≤ w) && !e01
  | .cb_u0 w c0 _ _ _ _ _ => decide (0 ≤ w) && !(c0.beq .a)
  | .cb_v0 w c0 _ _ _ _ _ => decide (0 ≤ w) && !(c0.beq .b)
  | .mindeg0 w c0 _ _ _ _ _ => decide (0 ≤ w) && !(c0.beq .z)
  | .maxnbr w c0 _ _ _ _ _ => decide (0 ≤ w) && c0.beq .a
  | .hcut_uv_z w _ => decide (0 ≤ w)
  | .hcut_vu_z w _ => decide (0 ≤ w)
  | .fcut_10R_Az w => decide (0 ≤ w)
  | .fcut_10R_Bz w => decide (0 ≤ w)
  | .fcut_xR1_Az w _ => decide (0 ≤ w)
  | .fcut_xR1_Bz w _ => decide (0 ≤ w)
  | .fcut_ARx_z w c0 => decide (0 ≤ w) && !(c0.beq .b)
  | .fcut_BRx_z w c0 => decide (0 ≤ w) && !(c0.beq .a)

private def sosValidZ : SosItemZ → Bool
  | .q0v w _ => decide (0 ≤ w)
  | .q2v w _ _ _ _ => decide (0 ≤ w)
  | .q1w_heuv w _ _ => decide (0 ≤ w)
  | .q1w_d0 w _ _ => decide (0 ≤ w)
  | .q1w_cbu0 w c0 _ => decide (0 ≤ w) && !(c0.beq .a)
  | .q1w_cbv0 w c0 _ => decide (0 ≤ w) && !(c0.beq .b)
  | .q1w_heu0 w c0 _ => decide (0 ≤ w) && c0.beq .a
  | .q1w_hev0 w c0 _ => decide (0 ≤ w) && c0.beq .b
  | .q1w_maxnbr w c0 _ => decide (0 ≤ w) && c0.beq .a
  | .q1w_mindeg0 w c0 _ => decide (0 ≤ w) && !(c0.beq .z)

private def certValidZ (cfg : CertCfgZ) (lin : List LinItemZ) (sos : List SosItemZ) : Bool :=
  lin.all (linValidZ cfg) && sos.all sosValidZ

private def evalLinZ (it : LinItemZ) (g : R4z) : Int :=
  match it with
  | .e_lb w c0 c1 e01 lo den =>
    if g.c0 == c0 && g.c1 == c1 && g.e01 == e01 then w * (den * b2i g.e23 - 2 * lo) else 0
  | .e_ub w c0 c1 e01 hi den =>
    if g.c0 == c0 && g.c1 == c1 && g.e01 == e01 then w * (2 * hi - den * b2i g.e23) else 0
  | .R01 w c0 c1 e01 =>
    if g.c0 == c0 && g.c1 == c1 && g.e01 == e01 then
      if !g.e02 && !g.e13 && !g.e03 && !g.e12 then w * (25 * b2i g.e23 - 4) else 0
    else 0
  | .Ru0 w c0 c1 e01 =>
    if g.c0 == c0 && g.c1 == c1 && g.e01 == e01 then
      if !(g.c2.beq .a) && !g.e02 && !(g.c3.beq .a) && !g.e03 then w * (25 * b2i g.e23 - 4) else 0
    else 0
  | .Rv0 w c0 c1 e01 =>
    if g.c0 == c0 && g.c1 == c1 && g.e01 == e01 then
      if !(g.c2.beq .b) && !g.e02 && !(g.c3.beq .b) && !g.e03 then w * (25 * b2i g.e23 - 4) else 0
    else 0
  | .eqAB_uv_z w c0 c1 e01 =>
    if g.c0 == c0 && g.c1 == c1 && g.e01 == e01 then
      w * (25 * b2i (g.c2.beq .a && g.c3.beq .b && g.e23) -
        2 * b2i ((g.c2.beq .a || g.c2.beq .b || g.c2.beq .z) &&
                 (g.c3.beq .a || g.c3.beq .b || g.c3.beq .z)))
    else 0
  | .eqAB_01_z w c0 c1 e01 =>
    if g.c0 == c0 && g.c1 == c1 && g.e01 == e01 then
      w * (25 * b2i (g.e02 && g.e13 && g.e23) -
        2 * b2i ((g.e02 || g.e12 || g.c2.beq .z) && (g.e03 || g.e13 || g.c3.beq .z)))
    else 0
  | .deg0_lb w c0 c1 c2 e01 e02 e12 lo den =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (den * b2i g.e03 - lo)
    else 0
  | .deg0_ub_z w c0 c1 c2 e01 e02 e12 =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (2 - 5 * (b2i g.e03 + b2i (g.c3.beq .z)))
    else 0
  | .degu_lb w c0 c1 c2 e01 e02 e12 lo den =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (den * b2i (g.c3.beq .a) - lo)
    else 0
  | .degu_ub w c0 c1 c2 e01 e02 e12 hi den =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (hi - den * b2i (g.c3.beq .a))
    else 0
  | .z_lb w c0 c1 c2 e01 e02 e12 lo den =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (den * b2i (g.c3.beq .z) - lo)
    else 0
  | .ab_lb_uv w c0 c1 c2 e01 e02 e12 lo den =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (den * b2i (g.c3.beq .a || g.c3.beq .b) - lo)
    else 0
  | .ab_ub_uv w c0 c1 c2 e01 e02 e12 hi den =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (hi - den * b2i (g.c3.beq .a || g.c3.beq .b))
    else 0
  | .ab_ub_01 w c0 c1 c2 e01 e02 e12 hi den =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (hi - den * b2i (g.e03 || g.e13))
    else 0
  | .ab_ub_v0 w c0 c1 c2 e01 e02 e12 hi den =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (hi - den * b2i (g.c3.beq .b || g.e03))
    else 0
  | .he_01 w c0 c1 c2 e01 e02 e12 lo den =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (den * b2i (g.e03 || g.e13) - lo)
    else 0
  | .cb_01 w c0 c1 c2 e01 e02 e12 =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (1 - 2 * b2i (g.e03 || g.e13))
    else 0
  | .cb_u0 w c0 c1 c2 e01 e02 e12 =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (1 - 2 * b2i (g.c3.beq .a || g.e03))
    else 0
  | .cb_v0 w c0 c1 c2 e01 e02 e12 =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (1 - 2 * b2i (g.c3.beq .b || g.e03))
    else 0
  | .mindeg0 w c0 c1 c2 e01 e02 e12 =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (b2i g.e03 - b2i (g.c3.beq .a))
    else 0
  | .maxnbr w c0 c1 c2 e01 e02 e12 =>
    if g.c0 == c0 && g.c1 == c1 && g.c2 == c2 && g.e01 == e01 && g.e02 == e02 && g.e12 == e12 then
      w * (b2i (g.c3.beq .b) - b2i g.e03)
    else 0
  | .hcut_uv_z w c0 =>
    if g.c0 == c0 then
      w * (25 * b2i (g.c2.beq .a && g.c3.beq .b && g.e23) * (1 - 2 * b2i (g.c1.beq .a || g.c1.beq .z)) -
        b2i (g.c3.beq .b))
    else 0
  | .hcut_vu_z w c0 =>
    if g.c0 == c0 then
      w * (25 * b2i (g.c2.beq .b && g.c3.beq .a && g.e23) * (1 - 2 * b2i (g.c1.beq .b || g.c1.beq .z)) -
        b2i (g.c3.beq .a))
    else 0
  | .fcut_10R_Az w =>
    w * (200 * b2i ((g.c2.beq .a || g.c2.beq .z) && g.c3.beq .r && g.e23 && g.c0.beq .r) *
           (1 - 2 * b2i (g.c1.beq .a || g.c1.beq .z)) +
         50 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23) *
           (1 - 2 * b2i (g.c0.beq .a || g.c0.beq .z)) *
           (1 - 2 * b2i (g.c1.beq .a || g.c1.beq .z)) -
         8 * b2i (g.c0.beq .r && g.c1.beq .r))
  | .fcut_10R_Bz w =>
    w * (200 * b2i ((g.c2.beq .b || g.c2.beq .z) && g.c3.beq .r && g.e23 && g.c0.beq .r) *
           (1 - 2 * b2i (g.c1.beq .b || g.c1.beq .z)) +
         50 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23) *
           (1 - 2 * b2i (g.c0.beq .b || g.c0.beq .z)) *
           (1 - 2 * b2i (g.c1.beq .b || g.c1.beq .z)) -
         8 * b2i (g.c0.beq .r && g.c1.beq .r))
  | .fcut_xR1_Az w c0 =>
    if g.c0 == c0 then
      w * (50 * b2i ((g.c2.beq .a || g.c2.beq .z) && g.c3.beq .r && g.e23) *
             (if !(g.c1.beq .r) then 1 else -1) +
           50 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23 && (g.c1.beq .a || g.c1.beq .z)) -
           2 * b2i (g.c1.beq .a || g.c1.beq .z))
    else 0
  | .fcut_xR1_Bz w c0 =>
    if g.c0 == c0 then
      w * (50 * b2i ((g.c2.beq .b || g.c2.beq .z) && g.c3.beq .r && g.e23) *
             (if !(g.c1.beq .r) then 1 else -1) +
           50 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23 && (g.c1.beq .b || g.c1.beq .z)) -
           2 * b2i (g.c1.beq .b || g.c1.beq .z))
    else 0
  | .fcut_ARx_z w c0 =>
    if g.c0 == c0 then
      w * (50 * b2i ((g.c2.beq .a || g.c2.beq .z) && !g.e02 && g.c3.beq .r && !g.e03 && g.e23) *
             (if !(g.c1.beq .r && !g.e01) then 1 else -1) +
           50 * b2i (g.c2.beq .r && !g.e02 && g.c3.beq .r && !g.e03 && g.e23 &&
                     (g.c1.beq .a || g.c1.beq .z) && !g.e01) -
           2 * b2i ((g.c1.beq .a || g.c1.beq .z) && !g.e01))
    else 0
  | .fcut_BRx_z w c0 =>
    if g.c0 == c0 then
      w * (50 * b2i ((g.c2.beq .b || g.c2.beq .z) && !g.e02 && g.c3.beq .r && !g.e03 && g.e23) *
             (if !(g.c1.beq .r && !g.e01) then 1 else -1) +
           50 * b2i (g.c2.beq .r && !g.e02 && g.c3.beq .r && !g.e03 && g.e23 &&
                     (g.c1.beq .b || g.c1.beq .z) && !g.e01) -
           2 * b2i ((g.c1.beq .b || g.c1.beq .z) && !g.e01))
    else 0

private def evalSosZ (it : SosItemZ) (g : R4z) : Int :=
  match it with
  | .q0v w v => w * v.get g.c0 g.c1 g.e01 * v.get g.c2 g.c3 g.e23
  | .q2v w c0 c1 e01 v =>
    if g.c0 == c0 && g.c1 == c1 && g.e01 == e01 then
      w * v.get g.c2 g.e02 g.e12 * v.get g.c3 g.e03 g.e13
    else 0
  | .q1w_heuv w c0 v =>
    if g.c0 == c0 then
      w * (if g.c3.beq .a || g.c3.beq .b then 1 else -1) *
        v.get g.c1 g.e01 * v.get g.c2 g.e02
    else 0
  | .q1w_d0 w c0 v =>
    if g.c0 == c0 then
      w * (2 - 5 * (b2i g.e03 + b2i (g.c3.beq .z))) *
        v.get g.c1 g.e01 * v.get g.c2 g.e02
    else 0
  | .q1w_cbu0 w c0 v =>
    if g.c0 == c0 then
      w * (1 - 2 * b2i (g.c3.beq .a || g.e03)) *
        v.get g.c1 g.e01 * v.get g.c2 g.e02
    else 0
  | .q1w_cbv0 w c0 v =>
    if g.c0 == c0 then
      w * (1 - 2 * b2i (g.c3.beq .b || g.e03)) *
        v.get g.c1 g.e01 * v.get g.c2 g.e02
    else 0
  | .q1w_heu0 w c0 v =>
    if g.c0 == c0 then
      w * (if g.c3.beq .a || g.e03 then 1 else -1) *
        v.get g.c1 g.e01 * v.get g.c2 g.e02
    else 0
  | .q1w_hev0 w c0 v =>
    if g.c0 == c0 then
      w * (if g.c3.beq .b || g.e03 then 1 else -1) *
        v.get g.c1 g.e01 * v.get g.c2 g.e02
    else 0
  | .q1w_maxnbr w c0 v =>
    if g.c0 == c0 then
      w * (b2i (g.c3.beq .b) - b2i g.e03) *
        v.get g.c1 g.e01 * v.get g.c2 g.e02
    else 0
  | .q1w_mindeg0 w c0 v =>
    if g.c0 == c0 then
      w * (b2i g.e03 - b2i (g.c3.beq .a)) *
        v.get g.c1 g.e01 * v.get g.c2 g.e02
    else 0

private def evalCertZ (lin : List LinItemZ) (sos : List SosItemZ) (g : R4z) : Int :=
  (lin.map (fun it => evalLinZ it g)).sum + (sos.map (fun it => evalSosZ it g)).sum


private structure CertHypZ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (vcol : V → C4) (cfg : CertCfgZ) : Prop where
  hTF : G.CliqueFree 3
  hn_pos : 0 < Fintype.card V
  hno : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2
  hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V
  hCaseB : ∀ x y : V, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V
  hsum_edge : ∀ x y : V, G.Adj x y → Fintype.card V ≤ 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard)
  huv : G.Adj u v
  hmindeg : ∀ x : V, 0 < (G.neighborSet x).ncard → (G.neighborSet u).ncard ≤ (G.neighborSet x).ncard
  hmaxnbr : ∀ x : V, G.Adj u x → (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard
  hvcol_a : ∀ x : V, vcol x = .a ↔ G.Adj u x
  hvcol_b : ∀ x : V, vcol x = .b ↔ G.Adj v x
  hvcol_r : ∀ x : V, vcol x = .r ↔ ¬ G.Adj u x ∧ ¬ G.Adj v x ∧ 0 < (G.neighborSet x).ncard
  hvcol_z : ∀ x : V, vcol x = .z ↔ (G.neighborSet x).ncard = 0
  he_lo : cfg.eLoNum * (Fintype.card V : ℤ) ^ 2 ≤ cfg.eLoDen * (G.edgeSet.ncard : ℤ)
  he_hi : cfg.eHiDen * (G.edgeSet.ncard : ℤ) ≤ cfg.eHiNum * (Fintype.card V : ℤ) ^ 2
  hdeg_lo : ∀ x : V, 0 < (G.neighborSet x).ncard →
    cfg.degLoNum * (Fintype.card V : ℤ) ≤ cfg.degLoDen * ((G.neighborSet x).ncard : ℤ)
  hdu_lo : cfg.duLoNum * (Fintype.card V : ℤ) ≤ cfg.duLoDen * ((G.neighborSet u).ncard : ℤ)
  hdu_hi : cfg.duHiDen * ((G.neighborSet u).ncard : ℤ) ≤ cfg.duHiNum * (Fintype.card V : ℤ)
  hz_lo : cfg.zLoNum * (Fintype.card V : ℤ) ≤
    cfg.zLoDen * (({x : V | (G.neighborSet x).ncard = 0} : Set V).ncard : ℤ)
  hab_lo : ∀ x y : V, G.Adj x y →
    cfg.abLoUvNum * (Fintype.card V : ℤ) ≤
      cfg.abLoUvDen * (((G.neighborSet x).ncard + (G.neighborSet y).ncard : ℕ) : ℤ)
  hab_hi : ∀ x y : V, G.Adj x y →
    cfg.abHiDen * (((G.neighborSet x).ncard + (G.neighborSet y).ncard : ℕ) : ℤ) ≤
      cfg.abHiNum * (Fintype.card V : ℤ)

private lemma sum_tri_nonneg {V : Type} [Fintype V]
    (P : V → V → V → Prop) [∀ a0 a1 a2, Decidable (P a0 a1 a2)]
    (f : V → V → V → V → Int) (w : Int) (hw : 0 ≤ w)
    (hf : ∀ a0 a1 a2 : V, P a0 a1 a2 → 0 ≤ ∑ a3 : V, f a0 a1 a2 a3) :
    0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      if P a0 a1 a2 then w * f a0 a1 a2 a3 else 0 := by
  refine Finset.sum_nonneg fun a0 _ => Finset.sum_nonneg fun a1 _ => Finset.sum_nonneg fun a2 _ => ?_
  split_ifs with hP
  · simp_rw [← Finset.mul_sum]
    exact mul_nonneg hw (hf a0 a1 a2 hP)
  · simp

private lemma sum_pair_nonneg {V : Type} [Fintype V]
    (P : V → V → Prop) [∀ a0 a1, Decidable (P a0 a1)]
    (f : V → V → V → V → Int) (w : Int) (hw : 0 ≤ w)
    (hf : ∀ a0 a1 : V, P a0 a1 → 0 ≤ ∑ a2 : V, ∑ a3 : V, f a0 a1 a2 a3) :
    0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      if P a0 a1 then w * f a0 a1 a2 a3 else 0 := by
  refine Finset.sum_nonneg fun a0 _ => Finset.sum_nonneg fun a1 _ => ?_
  split_ifs with hP
  · simp_rw [← Finset.mul_sum]
    exact mul_nonneg hw (hf a0 a1 hP)
  · simp

private lemma sum_pair_two_guards_nonneg {V : Type} [Fintype V]
    (P : V → V → Prop) [∀ a0 a1, Decidable (P a0 a1)]
    (Q : V → V → V → V → Prop) [∀ a0 a1 a2 a3, Decidable (Q a0 a1 a2 a3)]
    (f : V → V → V → V → Int) (w : Int) (hw : 0 ≤ w)
    (hf : ∀ a0 a1 : V, P a0 a1 →
      0 ≤ ∑ a2 : V, ∑ a3 : V, if Q a0 a1 a2 a3 then f a0 a1 a2 a3 else 0) :
    0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      if P a0 a1 then if Q a0 a1 a2 a3 then w * f a0 a1 a2 a3 else 0 else 0 := by
  simpa only [mul_ite, mul_zero] using
    (sum_pair_nonneg P (fun a0 a1 a2 a3 => if Q a0 a1 a2 a3 then f a0 a1 a2 a3 else 0) w hw hf)

private lemma sum_c0_nonneg {V : Type} [Fintype V]
    (P : V → Prop) [DecidablePred P]
    (f : V → V → V → V → Int) (w : Int) (hw : 0 ≤ w)
    (hf : ∀ a0 : V, P a0 → 0 ≤ ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, f a0 a1 a2 a3) :
    0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      if P a0 then w * f a0 a1 a2 a3 else 0 := by
  refine Finset.sum_nonneg fun a0 _ => ?_
  split_ifs with hP
  · simp_rw [← Finset.mul_sum]
    exact mul_nonneg hw (hf a0 hP)
  · simp

private lemma sum_q1w_nonneg_aux {V : Type} [Fintype V]
    (P : V → Prop) [DecidablePred P]
    (wt : V → V → Int) (val : V → V → Int) (w : Int) (hw : 0 ≤ w)
    (hwt : ∀ a0 : V, P a0 → 0 ≤ ∑ a3 : V, wt a0 a3) :
    0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      if P a0 then w * wt a0 a3 * val a0 a1 * val a0 a2 else 0 := by
  refine Finset.sum_nonneg fun a0 _ => ?_
  by_cases hP : P a0
  · have hfac : (∑ a1 : V, ∑ a2 : V, ∑ a3 : V, w * wt a0 a3 * val a0 a1 * val a0 a2) =
        w * (∑ a3 : V, wt a0 a3) * (∑ a1 : V, val a0 a1) ^ 2 := by
      have h3 : ∀ a1 a2 : V, (∑ a3 : V, w * wt a0 a3 * val a0 a1 * val a0 a2) =
          (w * (∑ a3 : V, wt a0 a3)) * val a0 a1 * val a0 a2 := by
        intro a1 a2
        calc ∑ a3 : V, w * wt a0 a3 * val a0 a1 * val a0 a2
            = ∑ a3 : V, (w * val a0 a1 * val a0 a2) * wt a0 a3 :=
              Finset.sum_congr rfl fun a3 _ => by ring
          _ = (w * val a0 a1 * val a0 a2) * (∑ a3 : V, wt a0 a3) := by rw [← Finset.mul_sum]
          _ = (w * (∑ a3 : V, wt a0 a3)) * val a0 a1 * val a0 a2 := by ring
      simp_rw [h3]
      have h2 : ∀ a1 : V, (∑ a2 : V, (w * (∑ a3 : V, wt a0 a3)) * val a0 a1 * val a0 a2) =
          (w * (∑ a3 : V, wt a0 a3)) * val a0 a1 * (∑ a2 : V, val a0 a2) := by
        intro a1; rw [← Finset.mul_sum]
      simp_rw [h2]
      calc ∑ a1 : V, (w * (∑ a3 : V, wt a0 a3)) * val a0 a1 * (∑ a2 : V, val a0 a2)
          = ∑ a1 : V, (w * (∑ a3 : V, wt a0 a3) * (∑ a2 : V, val a0 a2)) * val a0 a1 :=
            Finset.sum_congr rfl fun a1 _ => by ring
        _ = (w * (∑ a3 : V, wt a0 a3) * (∑ a2 : V, val a0 a2)) * (∑ a1 : V, val a0 a1) := by
            rw [← Finset.mul_sum]
        _ = w * (∑ a3 : V, wt a0 a3) * (∑ a1 : V, val a0 a1) ^ 2 := by ring
    simp_rw [if_pos hP]; rw [hfac]
    exact mul_nonneg (mul_nonneg hw (hwt a0 hP)) (sq_nonneg _)
  · simp [hP]



private lemma sum2_const_mul {V : Type} [Fintype V] (c : Int) (f : V → V → Int) :
    (∑ a2 : V, ∑ a3 : V, c * f a2 a3) = c * ∑ a2 : V, ∑ a3 : V, f a2 a3 := by
  simp_rw [← Finset.mul_sum]

private lemma sum_fcut_10R_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (w : Int) (hw : 0 ≤ w)
    (S R : Finset V) (hdisj : Disjoint S R) (hS_indep : G.IsIndepSet (S : Set V))
    (h2S : 2 * #S < Fintype.card V) (hnSR : Fintype.card V ≤ 2 * (#S + #R))
    (pS pR : V → Bool) (hpS : ∀ x : V, pS x = true ↔ x ∈ S) (hpR : ∀ x : V, pR x = true ↔ x ∈ R) :
    0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      w * (200 * b2i (pS a2 && pR a3 && decide (G.Adj a2 a3) && pR a0) * (1 - 2 * b2i (pS a1)) +
        50 * b2i (pR a2 && pR a3 && decide (G.Adj a2 a3)) * (1 - 2 * b2i (pS a0)) * (1 - 2 * b2i (pS a1)) -
        8 * b2i (pR a0 && pR a1)) := by
  set n := Fintype.card V
  have hf := fcut_10R_ineq G hH S R hdisj hS_indep h2S hnSR
  have hsS0 : (∑ x : V, b2i (pS x)) = (#S : ℤ) := by
    have hfl : Finset.univ.filter (fun x : V => pS x = true) = S := by ext x; simp [hpS]
    rw [← hfl, ← sum_ite_int_eq_card]
    refine Finset.sum_congr rfl fun x _ => by cases pS x <;> simp [b2i]
  have hsS : (∑ x : V, (1 - 2 * b2i (pS x))) = (n : ℤ) - 2 * (#S : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsS0]
  have hsR : (∑ x : V, b2i (pR x)) = (#R : ℤ) := by
    have hfl : Finset.univ.filter (fun x : V => pR x = true) = R := by ext x; simp [hpR]
    rw [← hfl, ← sum_ite_int_eq_card]
    refine Finset.sum_congr rfl fun x _ => by cases pR x <;> simp [b2i]
  have hceSR : (∑ a2 : V, ∑ a3 : V, b2i (pS a2 && pR a3 && decide (G.Adj a2 a3))) = (crossEdges G S R : ℤ) := by
    rw [crossEdges_eq_sum_univ_ite]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
    simp [b2i, Bool.and_eq_true, hpS, hpR]; split_ifs <;> simp_all
  have hceRR : (∑ a2 : V, ∑ a3 : V, b2i (pR a2 && pR a3 && decide (G.Adj a2 a3))) = (crossEdges G R R : ℤ) := by
    rw [crossEdges_eq_sum_univ_ite]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
    simp [b2i, Bool.and_eq_true, hpR]; split_ifs <;> simp_all
  have ht1 : (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      200 * b2i (pS a2 && pR a3 && decide (G.Adj a2 a3) && pR a0) * (1 - 2 * b2i (pS a1))) =
      200 * (#R : ℤ) * ((n : ℤ) - 2 * (#S : ℤ)) * (crossEdges G S R : ℤ) := by
    have hsep : ∀ a0 a1 a2 a3 : V,
        200 * b2i (pS a2 && pR a3 && decide (G.Adj a2 a3) && pR a0) * (1 - 2 * b2i (pS a1)) =
        (200 * b2i (pR a0) * (1 - 2 * b2i (pS a1))) * b2i (pS a2 && pR a3 && decide (G.Adj a2 a3)) := by
      intro a0 a1 a2 a3; cases pR a0 <;> cases pS a2 && pR a3 && decide (G.Adj a2 a3) <;> simp [b2i] <;> ring
    simp_rw [hsep, sum2_const_mul, hceSR]
    have h1 : ∀ a0 : V, (∑ a1 : V, 200 * b2i (pR a0) * (1 - 2 * b2i (pS a1)) * (crossEdges G S R : ℤ)) =
        (200 * b2i (pR a0) * (crossEdges G S R : ℤ)) * ((n : ℤ) - 2 * (#S : ℤ)) := by
      intro a0
      rw [← hsS, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h1]
    rw [← Finset.sum_mul, ← Finset.sum_mul]; rw [← Finset.mul_sum, hsR]; ring
  have ht2 : (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      50 * b2i (pR a2 && pR a3 && decide (G.Adj a2 a3)) * (1 - 2 * b2i (pS a0)) * (1 - 2 * b2i (pS a1))) =
      50 * ((n : ℤ) - 2 * (#S : ℤ)) ^ 2 * (crossEdges G R R : ℤ) := by
    have hsep : ∀ a0 a1 a2 a3 : V,
        50 * b2i (pR a2 && pR a3 && decide (G.Adj a2 a3)) * (1 - 2 * b2i (pS a0)) * (1 - 2 * b2i (pS a1)) =
        (50 * (1 - 2 * b2i (pS a0)) * (1 - 2 * b2i (pS a1))) * b2i (pR a2 && pR a3 && decide (G.Adj a2 a3)) := by
      intro a0 a1 a2 a3; ring
    simp_rw [hsep, sum2_const_mul, hceRR]
    have h1 : ∀ a0 : V, (∑ a1 : V, 50 * (1 - 2 * b2i (pS a0)) * (1 - 2 * b2i (pS a1)) * (crossEdges G R R : ℤ)) =
        (50 * (1 - 2 * b2i (pS a0)) * (crossEdges G R R : ℤ)) * ((n : ℤ) - 2 * (#S : ℤ)) := by
      intro a0; rw [← hsS, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h1]
    have h0 : (∑ a0 : V, 50 * (1 - 2 * b2i (pS a0)) * (crossEdges G R R : ℤ) * ((n : ℤ) - 2 * (#S : ℤ))) =
        (50 * (crossEdges G R R : ℤ) * ((n : ℤ) - 2 * (#S : ℤ))) * ∑ a0 : V, (1 - 2 * b2i (pS a0)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h0, hsS]; ring
  have ht3 : (∑ a0 : V, ∑ a1 : V, ∑ _a2 : V, ∑ _a3 : V, 8 * b2i (pR a0 && pR a1)) =
      8 * (n : ℤ) ^ 2 * (#R : ℤ) ^ 2 := by
    have h23 : ∀ a0 a1 : V, (∑ _a2 : V, ∑ _a3 : V, 8 * b2i (pR a0 && pR a1)) =
        8 * (n : ℤ) ^ 2 * b2i (pR a0) * b2i (pR a1) := by
      intro a0 a1; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases h0 : pR a0 = true <;> by_cases h1 : pR a1 = true <;> simp [b2i, h0, h1] <;> ring
    simp only [h23]
    calc
      (∑ a0 : V, ∑ a1 : V, 8 * (n : ℤ) ^ 2 * b2i (pR a0) * b2i (pR a1)) =
          ∑ a0 : V, (8 * (n : ℤ) ^ 2 * (#R : ℤ)) * b2i (pR a0) := by
        refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [← Finset.mul_sum, hsR]; ring
      _ = _ := by rw [← Finset.mul_sum, hsR]; ring
  have hsub : (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      (200 * b2i (pS a2 && pR a3 && decide (G.Adj a2 a3) && pR a0) * (1 - 2 * b2i (pS a1)) +
        50 * b2i (pR a2 && pR a3 && decide (G.Adj a2 a3)) * (1 - 2 * b2i (pS a0)) * (1 - 2 * b2i (pS a1)) -
        8 * b2i (pR a0 && pR a1))) =
      200 * (#R : ℤ) * ((n : ℤ) - 2 * (#S : ℤ)) * (crossEdges G S R : ℤ) +
      50 * ((n : ℤ) - 2 * (#S : ℤ)) ^ 2 * (crossEdges G R R : ℤ) -
      8 * (n : ℤ) ^ 2 * (#R : ℤ) ^ 2 := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [ht1, ht2, ht3]
  have hmul : (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      w * (200 * b2i (pS a2 && pR a3 && decide (G.Adj a2 a3) && pR a0) * (1 - 2 * b2i (pS a1)) +
        50 * b2i (pR a2 && pR a3 && decide (G.Adj a2 a3)) * (1 - 2 * b2i (pS a0)) * (1 - 2 * b2i (pS a1)) -
        8 * b2i (pR a0 && pR a1))) =
      w * (200 * (#R : ℤ) * ((n : ℤ) - 2 * (#S : ℤ)) * (crossEdges G S R : ℤ) +
        50 * ((n : ℤ) - 2 * (#S : ℤ)) ^ 2 * (crossEdges G R R : ℤ) -
        8 * (n : ℤ) ^ 2 * (#R : ℤ) ^ 2) := by
    simp_rw [← Finset.mul_sum, hsub]
  rw [hmul]; exact mul_nonneg hw (by linarith [hf])

private lemma sum_fcut_xR1_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (S R : Finset V) (hdisj : Disjoint S R) (hS_indep : G.IsIndepSet (S : Set V))
    (hS_pos : 0 < #S) (h2R : 2 * #R ≤ Fintype.card V) (hnSR : Fintype.card V ≤ 2 * (#S + #R))
    (pS pR : V → Bool) (hpS : ∀ x : V, pS x = true ↔ x ∈ S) (hpR : ∀ x : V, pR x = true ↔ x ∈ R) :
    0 ≤ ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      (50 * b2i (pS a2 && pR a3 && decide (G.Adj a2 a3)) * (if !pR a1 then (1 : ℤ) else -1) +
       50 * b2i (pR a2 && pR a3 && decide (G.Adj a2 a3) && pS a1) -
       2 * b2i (pS a1)) := by
  set n := Fintype.card V
  have hf := fcut_xR1_ineq G hH S R hdisj hS_indep hS_pos h2R hnSR
  have hsS : (∑ x : V, b2i (pS x)) = (#S : ℤ) := by
    have hfl : Finset.univ.filter (fun x : V => pS x = true) = S := by ext x; simp [hpS]
    rw [← hfl, ← sum_ite_int_eq_card]
    refine Finset.sum_congr rfl fun x _ => by cases pS x <;> simp [b2i]
  have hsR0 : (∑ x : V, b2i (pR x)) = (#R : ℤ) := by
    have hfl : Finset.univ.filter (fun x : V => pR x = true) = R := by ext x; simp [hpR]
    rw [← hfl, ← sum_ite_int_eq_card]
    refine Finset.sum_congr rfl fun x _ => by cases pR x <;> simp [b2i]
  have hsR_diff : (∑ x : V, if !pR x then (1 : ℤ) else -1) = (n : ℤ) - 2 * (#R : ℤ) := by
    have hsplit : ∀ x : V, (if !pR x then (1 : ℤ) else -1) = 1 - 2 * b2i (pR x) := fun x => by
      by_cases hx : pR x = true <;> simp [hx, b2i]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, hsR0]
    rfl
  have hceSR : (∑ a2 : V, ∑ a3 : V, b2i (pS a2 && pR a3 && decide (G.Adj a2 a3))) = (crossEdges G S R : ℤ) := by
    rw [crossEdges_eq_sum_univ_ite]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
    simp [b2i, Bool.and_eq_true, hpS, hpR]; split_ifs <;> simp_all
  have hceRR : (∑ a2 : V, ∑ a3 : V, b2i (pR a2 && pR a3 && decide (G.Adj a2 a3))) = (crossEdges G R R : ℤ) := by
    rw [crossEdges_eq_sum_univ_ite]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
    simp [b2i, Bool.and_eq_true, hpR]; split_ifs <;> simp_all
  have ht1 : (∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      50 * b2i (pS a2 && pR a3 && decide (G.Adj a2 a3)) * (if !pR a1 then (1 : ℤ) else -1)) =
      50 * ((n : ℤ) - 2 * (#R : ℤ)) * (crossEdges G S R : ℤ) := by
    have hsep : ∀ a1 a2 a3 : V,
        50 * b2i (pS a2 && pR a3 && decide (G.Adj a2 a3)) * (if !pR a1 then (1 : ℤ) else -1) =
        (50 * (if !pR a1 then (1 : ℤ) else -1)) * b2i (pS a2 && pR a3 && decide (G.Adj a2 a3)) := by
      intro a1 a2 a3; ring
    simp_rw [hsep, sum2_const_mul, hceSR]
    have h0 : (∑ a1 : V, 50 * (if !pR a1 then (1 : ℤ) else -1) * (crossEdges G S R : ℤ)) =
        (50 * (crossEdges G S R : ℤ)) * ∑ a1 : V, (if !pR a1 then (1 : ℤ) else -1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h0, hsR_diff]; ring
  have ht2 : (∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      50 * b2i (pR a2 && pR a3 && decide (G.Adj a2 a3) && pS a1)) =
      50 * (#S : ℤ) * (crossEdges G R R : ℤ) := by
    have hsep : ∀ a1 a2 a3 : V,
        50 * b2i (pR a2 && pR a3 && decide (G.Adj a2 a3) && pS a1) =
        (50 * b2i (pS a1)) * b2i (pR a2 && pR a3 && decide (G.Adj a2 a3)) := by
      intro a1 a2 a3; by_cases h1 : pS a1 = true <;> by_cases h23 : (pR a2 && pR a3 && decide (G.Adj a2 a3)) = true <;>
        simp [b2i, h1, h23]
    simp_rw [hsep, sum2_const_mul, hceRR]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsS]
  have ht3 : (∑ a1 : V, ∑ _a2 : V, ∑ _a3 : V, 2 * b2i (pS a1)) = 2 * (n : ℤ) ^ 2 * (#S : ℤ) := by
    have h23 : ∀ a1 : V, (∑ _a2 : V, ∑ _a3 : V, 2 * b2i (pS a1)) = 2 * (n : ℤ) ^ 2 * b2i (pS a1) := fun a1 => by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    simp_rw [h23, ← Finset.mul_sum, hsS]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [ht1, ht2, ht3]
  linarith [hf]
set_option maxHeartbeats 3200000 in
private lemma sum_linItemZ_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (vcol : V → C4) (cfg : CertCfgZ)
    (hyp : CertHypZ G u v vcol cfg) (it : LinItemZ) (hit : linValidZ cfg it = true) :
    0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      evalLinZ it ⟨vcol a0, vcol a1, vcol a2, vcol a3,
        decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a0 a3),
        decide (G.Adj a1 a2), decide (G.Adj a1 a3), decide (G.Adj a2 a3)⟩ := by
  classical
  set n := Fintype.card V
  let I0 : Finset V := Finset.univ.filter (fun x => (G.neighborSet x).ncard = 0)
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nv : Finset V := Finset.univ.filter (G.Adj v)
  let A : Finset V := Nu ∪ I0
  let B : Finset V := Nv ∪ I0
  let R' : Finset V := Finset.univ.filter (fun x => vcol x = .r)
  have hI0_card : #I0 = ({x : V | (G.neighborSet x).ncard = 0} : Set V).ncard := by
    rw [← Set.ncard_coe_finset I0]; congr 1; ext x; simp [I0]
  have hNu_card : #Nu = (G.neighborSet u).ncard := (ncard_neighborSet_eq_card_filter G u).symm
  have hNv_card : #Nv = (G.neighborSet v).ncard := (ncard_neighborSet_eq_card_filter G v).symm
  have hdisj_uv : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]; intro z hzu hzv
    exact not_adj_of_cliqueFree_three hyp.hTF hyp.huv (Finset.mem_filter.mp hzv).2 (Finset.mem_filter.mp hzu).2
  have hdisj_NuI0 : Disjoint Nu I0 := by
    rw [Finset.disjoint_left]; intro z hzu hz0
    have hzu' : G.Adj u z := (Finset.mem_filter.mp hzu).2
    have hz_pos : 0 < (G.neighborSet z).ncard := by
      rw [ncard_neighborSet_eq_card_filter]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu'.symm⟩⟩
    have := (Finset.mem_filter.mp hz0).2; omega
  have hdisj_NvI0 : Disjoint Nv I0 := by
    rw [Finset.disjoint_left]; intro z hzv hz0
    have hzv' : G.Adj v z := (Finset.mem_filter.mp hzv).2
    have hz_pos : 0 < (G.neighborSet z).ncard := by
      rw [ncard_neighborSet_eq_card_filter]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv'.symm⟩⟩
    have := (Finset.mem_filter.mp hz0).2; omega
  have hI0_indep_adj : ∀ z ∈ I0, ∀ y : V, ¬ G.Adj z y := by
    intro z hz y hadj
    have hz0 := (Finset.mem_filter.mp hz).2
    have hc : 0 < (G.neighborSet z).ncard := by
      rw [ncard_neighborSet_eq_card_filter]
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    omega
  have hI0_indep : G.IsIndepSet (I0 : Set V) := fun z hz y _ _ hadj => hI0_indep_adj z hz y hadj
  have hNu_indep : G.IsIndepSet (Nu : Set V) := fun x hx y hy _ hadj =>
    not_adj_of_common_nbr hyp.hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hadj
  have hNv_indep : G.IsIndepSet (Nv : Set V) := fun x hx y hy _ hadj =>
    not_adj_of_common_nbr hyp.hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hadj
  have hA_indep : G.IsIndepSet (A : Set V) := by
    intro x hx y hy _ hadj
    rcases Finset.mem_union.mp hx with hxu | hx0
    · rcases Finset.mem_union.mp hy with hyu | hy0
      · exact hNu_indep hxu hyu (G.ne_of_adj hadj) hadj
      · exact hI0_indep_adj y hy0 x hadj.symm
    · exact hI0_indep_adj x hx0 y hadj
  have hB_indep : G.IsIndepSet (B : Set V) := by
    intro x hx y hy _ hadj
    rcases Finset.mem_union.mp hx with hxv | hx0
    · rcases Finset.mem_union.mp hy with hyv | hy0
      · exact hNv_indep hxv hyv (G.ne_of_adj hadj) hadj
      · exact hI0_indep_adj y hy0 x hadj.symm
    · exact hI0_indep_adj x hx0 y hadj
  have hdisj_ANv : Disjoint A Nv := Finset.disjoint_union_left.mpr ⟨hdisj_uv, hdisj_NvI0.symm⟩
  have hdisj_BNu : Disjoint B Nu := Finset.disjoint_union_left.mpr ⟨hdisj_uv.symm, hdisj_NuI0.symm⟩
  have hA_card : #A = (G.neighborSet u).ncard + #I0 := by
    dsimp [A]; rw [Finset.card_union_of_disjoint hdisj_NuI0, hNu_card]
  have hB_card : #B = (G.neighborSet v).ncard + #I0 := by
    dsimp [B]; rw [Finset.card_union_of_disjoint hdisj_NvI0, hNv_card]
  have hA_lt : 5 * #A < 2 * n := by
    have := hyp.hα (A : Set V) hA_indep; rwa [Set.ncard_coe_finset] at this
  have hB_lt : 5 * #B < 2 * n := by
    have := hyp.hα (B : Set V) hB_indep; rwa [Set.ncard_coe_finset] at this
  have huv_cov : n ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) :=
    hyp.hsum_edge u v hyp.huv
  have hAB_cov : n ≤ 2 * (#A + #Nv) := by omega
  have hBA_cov : n ≤ 2 * (#B + #Nu) := by omega
  have hAR'_disj : Disjoint A R' := by
    rw [Finset.disjoint_left]; intro z hzA hzR
    have hzr : vcol z = .r := (Finset.mem_filter.mp hzR).2
    rcases Finset.mem_union.mp hzA with hzu | hz0
    · have ha : vcol z = .a := (hyp.hvcol_a z).mpr (Finset.mem_filter.mp hzu).2
      rw [ha] at hzr; cases hzr
    · have hz' : vcol z = .z := (hyp.hvcol_z z).mpr (Finset.mem_filter.mp hz0).2
      rw [hz'] at hzr; cases hzr
  have hBR'_disj : Disjoint B R' := by
    rw [Finset.disjoint_left]; intro z hzB hzR
    have hzr : vcol z = .r := (Finset.mem_filter.mp hzR).2
    rcases Finset.mem_union.mp hzB with hzv | hz0
    · have hb : vcol z = .b := (hyp.hvcol_b z).mpr (Finset.mem_filter.mp hzv).2
      rw [hb] at hzr; cases hzr
    · have hz' : vcol z = .z := (hyp.hvcol_z z).mpr (Finset.mem_filter.mp hz0).2
      rw [hz'] at hzr; cases hzr
  have hAR'_univ : A ∪ R' = Finset.univ \ Nv := by
    ext z
    simp only [A, Nu, Nv, I0, R', Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, hyp.hvcol_r]
    constructor
    · rintro ((hzu | hz0) | ⟨_, hzv, _⟩)
      · exact fun hzv => not_adj_of_cliqueFree_three hyp.hTF hyp.huv hzv hzu
      · exact fun hzv => hI0_indep_adj z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩) v hzv.symm
      · exact hzv
    · intro hzv
      by_cases hzu : G.Adj u z
      · exact Or.inl (Or.inl hzu)
      · by_cases hz0 : (G.neighborSet z).ncard = 0
        · exact Or.inl (Or.inr hz0)
        · exact Or.inr ⟨hzu, hzv, Nat.pos_of_ne_zero hz0⟩
  have hBR'_univ : B ∪ R' = Finset.univ \ Nu := by
    ext z
    simp only [B, Nu, Nv, I0, R', Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, hyp.hvcol_r]
    constructor
    · rintro ((hzv | hz0) | ⟨hzu, _, _⟩)
      · exact fun hzu => not_adj_of_cliqueFree_three hyp.hTF hyp.huv.symm hzu hzv
      · exact fun hzu => hI0_indep_adj z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩) u hzu.symm
      · exact hzu
    · intro hzu
      by_cases hzv : G.Adj v z
      · exact Or.inl (Or.inl hzv)
      · by_cases hz0 : (G.neighborSet z).ncard = 0
        · exact Or.inl (Or.inr hz0)
        · exact Or.inr ⟨hzu, hzv, Nat.pos_of_ne_zero hz0⟩
  have hAR'_card : #A + #R' = n - #Nv := by
    rw [← Finset.card_union_of_disjoint hAR'_disj, hAR'_univ, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hBR'_card : #B + #R' = n - #Nu := by
    rw [← Finset.card_union_of_disjoint hBR'_disj, hBR'_univ, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hNv_lt : 5 * #Nv < 2 * n := by
    have := hyp.hα (Nv : Set V) hNv_indep; rwa [Set.ncard_coe_finset] at this
  have hNu_lt : 5 * #Nu < 2 * n := by
    have := hyp.hα (Nu : Set V) hNu_indep; rwa [Set.ncard_coe_finset] at this
  have h2R'_le : 2 * #R' ≤ n := by omega
  have hAR'_cov : n ≤ 2 * (#A + #R') := by omega
  have hBR'_cov : n ≤ 2 * (#B + #R') := by omega
  have hc_a : ∀ x : V, vcol x = .a ↔ x ∈ Nu := fun x => (hyp.hvcol_a x).trans (by simp [Nu])
  have hc_b : ∀ x : V, vcol x = .b ↔ x ∈ Nv := fun x => (hyp.hvcol_b x).trans (by simp [Nv])
  have hc_z : ∀ x : V, vcol x = .z ↔ x ∈ I0 := fun x => (hyp.hvcol_z x).trans (by simp [I0])
  have hc_r : ∀ x : V, vcol x = .r ↔ x ∈ R' := fun x => by simp [R']
  have hc_A : ∀ x : V, ((vcol x).beq .a || (vcol x).beq .z) = true ↔ x ∈ A := fun x => by
    simp only [Bool.or_eq_true, C4.beq_eq, hc_a, hc_z, A, Finset.mem_union]
  have hc_B : ∀ x : V, ((vcol x).beq .b || (vcol x).beq .z) = true ↔ x ∈ B := fun x => by
    simp only [Bool.or_eq_true, C4.beq_eq, hc_b, hc_z, B, Finset.mem_union]
  have hn_sum : ∀ (P : V → Prop) [DecidablePred P],
      (∑ x : V, (1 - 2 * (if P x then 1 else 0) : ℤ)) = (n : ℤ) - 2 * (#(Finset.univ.filter P) : ℤ) := by
    intro P _; simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, sum_ite_int_eq_card]; simp
    rfl
  have hed_univ : (∑ a2 : V, ∑ a3 : V, (if G.Adj a2 a3 then (1 : ℤ) else 0)) = 2 * (G.edgeSet.ncard : ℤ) := by
    have := crossEdges_univ_eq_two_mul G
    rw [crossEdges_eq_sum_ite] at this
    exact_mod_cast this
  cases it with
  | e_lb w c0 c1 e01 lo den =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    rcases hit with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_pair_nonneg (fun a0 a1 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ decide (G.Adj a0 a1) = e01) _ w hw ?_
    intro a0 a1 _
    simp only [b2i, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [decide_eq_true_eq]
    rw [hed_univ]
    nlinarith only [hyp.he_lo]
  | e_ub w c0 c1 e01 hi den =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    rcases hit with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_pair_nonneg (fun a0 a1 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ decide (G.Adj a0 a1) = e01) _ w hw ?_
    intro a0 a1 _
    simp only [b2i, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, decide_eq_true_eq]
    rw [hed_univ]
    nlinarith only [hyp.he_hi]
  | R01 w c0 c1 e01 =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hit
    rcases hit with ⟨hw, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_pair_two_guards_nonneg (fun a0 a1 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ decide (G.Adj a0 a1) = false) _ _ w hw ?_
    intro a0 a1 ⟨_, _, hn01d⟩
    have hn01 : ¬ G.Adj a0 a1 := decide_eq_false_iff_not.mp hn01d
    let U : Set V := G.neighborSet a0 ∪ G.neighborSet a1
    have hU : 2 * U.ncard ≤ n := (hyp.hCaseB a0 a1 hn01).le
    have hcb := complement_edge_lower_bound G hyp.hn_pos hyp.hno U hU
    let Uf : Finset V := Finset.univ.filter (fun z => G.Adj a0 z ∨ G.Adj a1 z)
    have hUf_eq : (Uf : Set V) = U := by ext z; simp [Uf, U, Set.mem_union, SimpleGraph.mem_neighborSet]
    have hUf_card : U.ncard = #Uf := by rw [← hUf_eq, Set.ncard_coe_finset]
    let R01f : Finset V := Finset.univ \ Uf
    have hR01f_set : (R01f : Set V) = Set.univ \ U := by
      dsimp [R01f]; rw [Finset.coe_sdiff, Finset.coe_univ, hUf_eq]
    have hR01f_card : #R01f = n - U.ncard := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hUf_card]
    have h2eR : crossEdges G R01f R01f = 2 * (G.induce (Set.univ \ U)).edgeSet.ncard := by
      rw [crossEdges_self_eq_two_mul_induce, hR01f_set]
    have hsum_eq : (∑ a2 : V, ∑ a3 : V,
        if !decide (G.Adj a0 a2) && !decide (G.Adj a1 a3) && !decide (G.Adj a0 a3) && !decide (G.Adj a1 a2) then
          25 * b2i (decide (G.Adj a2 a3)) - 4 else 0) =
        25 * (crossEdges G R01f R01f : ℤ) - 4 * (#R01f : ℤ) ^ 2 := by
      have hmem : ∀ z : V, (!decide (G.Adj a0 z) && !decide (G.Adj a1 z)) = true ↔ z ∈ R01f := fun z => by
        simp [R01f, Uf, not_or]
      have hpred : ∀ a2 a3 : V,
          (!decide (G.Adj a0 a2) && !decide (G.Adj a1 a3) && !decide (G.Adj a0 a3) && !decide (G.Adj a1 a2)) = true ↔
          (a2 ∈ R01f ∧ a3 ∈ R01f) := fun a2 a3 => by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, R01f, Uf, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_filter, not_or]
        tauto
      trans ∑ a2 ∈ R01f, ∑ a3 ∈ R01f, (25 * (if G.Adj a2 a3 then (1 : ℤ) else 0) - 4)
      · rw [← Finset.sum_subset (Finset.subset_univ R01f)]
        · refine Finset.sum_congr rfl fun a2 h2 => ?_
          rw [← Finset.sum_subset (Finset.subset_univ R01f)]
          · refine Finset.sum_congr rfl fun a3 h3 => by
              have hp := (hpred a2 a3).mpr ⟨h2, h3⟩
              simp [hp, b2i]
          · intro a3 _ h3; have hp : ¬ (a2 ∈ R01f ∧ a3 ∈ R01f) := fun hh => h3 hh.2
            rw [← hpred a2 a3] at hp; simp [hp]
        · intro a2 _ h2; exact Finset.sum_eq_zero fun a3 _ => by
            have hp : ¬ (a2 ∈ R01f ∧ a3 ∈ R01f) := fun hh => h2 hh.1
            rw [← hpred a2 a3] at hp; simp [hp]
      · simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [crossEdges_eq_sum_ite]; push_cast
        simp_rw [← Finset.mul_sum]; ring
    simp only [Bool.and_eq_true, and_assoc] at hsum_eq
    rw [hsum_eq]
    have hcut : 2 * #R01f ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard := by
      simpa only [hR01f_card] using hcb
    have hcutInt : 2 * (#R01f : ℤ) ^ 2 < 25 * ((G.induce (Set.univ \ U)).edgeSet.ncard : ℤ) := by
      exact_mod_cast hcut
    have hEdges : (crossEdges G R01f R01f : ℤ) = 2 * ((G.induce (Set.univ \ U)).edgeSet.ncard : ℤ) := by
      exact_mod_cast h2eR
    rw [hEdges]
    linarith only [hcutInt]
  | Ru0 w c0 c1 e01 =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', C4.beq_eq, C4.beq_eq_false] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_pair_two_guards_nonneg (fun a0 a1 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ decide (G.Adj a0 a1) = e01) _ _ w hw ?_
    intro a0 a1 ⟨ha0, _, _⟩
    have hn_ua0 : ¬ G.Adj u a0 := fun h => hc0 (ha0 ▸ (hyp.hvcol_a a0).mpr h)
    let U : Set V := G.neighborSet u ∪ G.neighborSet a0
    have hU : 2 * U.ncard ≤ n := (hyp.hCaseB u a0 hn_ua0).le
    have hcb := complement_edge_lower_bound G hyp.hn_pos hyp.hno U hU
    let Uf : Finset V := Finset.univ.filter (fun z => G.Adj u z ∨ G.Adj a0 z)
    have hUf_eq : (Uf : Set V) = U := by ext z; simp [Uf, U, Set.mem_union, SimpleGraph.mem_neighborSet]
    have hUf_card : U.ncard = #Uf := by rw [← hUf_eq, Set.ncard_coe_finset]
    let Rf : Finset V := Finset.univ \ Uf
    have hRf_set : (Rf : Set V) = Set.univ \ U := by dsimp [Rf]; rw [Finset.coe_sdiff, Finset.coe_univ, hUf_eq]
    have hRf_card : #Rf = n - U.ncard := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hUf_card]
    have h2eR : crossEdges G Rf Rf = 2 * (G.induce (Set.univ \ U)).edgeSet.ncard := by
      rw [crossEdges_self_eq_two_mul_induce, hRf_set]
    have hpred : ∀ a2 a3 : V,
        (!(vcol a2).beq .a && !decide (G.Adj a0 a2) && !(vcol a3).beq .a && !decide (G.Adj a0 a3)) = true ↔
        (a2 ∈ Rf ∧ a3 ∈ Rf) := fun a2 a3 => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', C4.beq_eq_false, ne_eq, decide_eq_false_iff_not, hyp.hvcol_a,
        Rf, Uf, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, not_or]
      tauto
    have hsum_eq : (∑ a2 : V, ∑ a3 : V,
        if !(vcol a2).beq .a && !decide (G.Adj a0 a2) && !(vcol a3).beq .a && !decide (G.Adj a0 a3) then
          25 * b2i (decide (G.Adj a2 a3)) - 4 else 0) =
        25 * (crossEdges G Rf Rf : ℤ) - 4 * (#Rf : ℤ) ^ 2 := by
      trans ∑ a2 ∈ Rf, ∑ a3 ∈ Rf, (25 * (if G.Adj a2 a3 then (1 : ℤ) else 0) - 4)
      · rw [← Finset.sum_subset (Finset.subset_univ Rf)]
        · refine Finset.sum_congr rfl fun a2 h2 => ?_
          rw [← Finset.sum_subset (Finset.subset_univ Rf)]
          · refine Finset.sum_congr rfl fun a3 h3 => by simp [(hpred a2 a3).mpr ⟨h2, h3⟩, b2i]
          · intro a3 _ h3; have hp : ¬ (a2 ∈ Rf ∧ a3 ∈ Rf) := fun hh => h3 hh.2
            rw [← hpred a2 a3] at hp; simp [hp]
        · intro a2 _ h2; exact Finset.sum_eq_zero fun a3 _ => by
            have hp : ¬ (a2 ∈ Rf ∧ a3 ∈ Rf) := fun hh => h2 hh.1
            rw [← hpred a2 a3] at hp; simp [hp]
      · simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [crossEdges_eq_sum_ite]; push_cast; simp_rw [← Finset.mul_sum]; ring
    simp only [Bool.and_eq_true, and_assoc] at hsum_eq
    rw [hsum_eq]
    have hcut : 2 * #Rf ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard := by
      simpa only [hRf_card] using hcb
    have hcutInt : 2 * (#Rf : ℤ) ^ 2 < 25 * ((G.induce (Set.univ \ U)).edgeSet.ncard : ℤ) := by
      exact_mod_cast hcut
    have hEdges : (crossEdges G Rf Rf : ℤ) = 2 * ((G.induce (Set.univ \ U)).edgeSet.ncard : ℤ) := by
      exact_mod_cast h2eR
    rw [hEdges]
    linarith only [hcutInt]
  | Rv0 w c0 c1 e01 =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', C4.beq_eq, C4.beq_eq_false] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_pair_two_guards_nonneg (fun a0 a1 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ decide (G.Adj a0 a1) = e01) _ _ w hw ?_
    intro a0 a1 ⟨ha0, _, _⟩
    have hn_va0 : ¬ G.Adj v a0 := fun h => hc0 (ha0 ▸ (hyp.hvcol_b a0).mpr h)
    let U : Set V := G.neighborSet v ∪ G.neighborSet a0
    have hU : 2 * U.ncard ≤ n := (hyp.hCaseB v a0 hn_va0).le
    have hcb := complement_edge_lower_bound G hyp.hn_pos hyp.hno U hU
    let Uf : Finset V := Finset.univ.filter (fun z => G.Adj v z ∨ G.Adj a0 z)
    have hUf_eq : (Uf : Set V) = U := by ext z; simp [Uf, U, Set.mem_union, SimpleGraph.mem_neighborSet]
    have hUf_card : U.ncard = #Uf := by rw [← hUf_eq, Set.ncard_coe_finset]
    let Rf : Finset V := Finset.univ \ Uf
    have hRf_set : (Rf : Set V) = Set.univ \ U := by dsimp [Rf]; rw [Finset.coe_sdiff, Finset.coe_univ, hUf_eq]
    have hRf_card : #Rf = n - U.ncard := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hUf_card]
    have h2eR : crossEdges G Rf Rf = 2 * (G.induce (Set.univ \ U)).edgeSet.ncard := by
      rw [crossEdges_self_eq_two_mul_induce, hRf_set]
    have hpred : ∀ a2 a3 : V,
        (!(vcol a2).beq .b && !decide (G.Adj a0 a2) && !(vcol a3).beq .b && !decide (G.Adj a0 a3)) = true ↔
        (a2 ∈ Rf ∧ a3 ∈ Rf) := fun a2 a3 => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', C4.beq_eq_false, ne_eq, decide_eq_false_iff_not, hyp.hvcol_b,
        Rf, Uf, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, not_or]
      tauto
    have hsum_eq : (∑ a2 : V, ∑ a3 : V,
        if !(vcol a2).beq .b && !decide (G.Adj a0 a2) && !(vcol a3).beq .b && !decide (G.Adj a0 a3) then
          25 * b2i (decide (G.Adj a2 a3)) - 4 else 0) =
        25 * (crossEdges G Rf Rf : ℤ) - 4 * (#Rf : ℤ) ^ 2 := by
      trans ∑ a2 ∈ Rf, ∑ a3 ∈ Rf, (25 * (if G.Adj a2 a3 then (1 : ℤ) else 0) - 4)
      · rw [← Finset.sum_subset (Finset.subset_univ Rf)]
        · refine Finset.sum_congr rfl fun a2 h2 => ?_
          rw [← Finset.sum_subset (Finset.subset_univ Rf)]
          · refine Finset.sum_congr rfl fun a3 h3 => by simp [(hpred a2 a3).mpr ⟨h2, h3⟩, b2i]
          · intro a3 _ h3; have hp : ¬ (a2 ∈ Rf ∧ a3 ∈ Rf) := fun hh => h3 hh.2
            rw [← hpred a2 a3] at hp; simp [hp]
        · intro a2 _ h2; exact Finset.sum_eq_zero fun a3 _ => by
            have hp : ¬ (a2 ∈ Rf ∧ a3 ∈ Rf) := fun hh => h2 hh.1
            rw [← hpred a2 a3] at hp; simp [hp]
      · simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [crossEdges_eq_sum_ite]; push_cast; simp_rw [← Finset.mul_sum]; ring
    simp only [Bool.and_eq_true, and_assoc] at hsum_eq
    rw [hsum_eq]
    have hcut : 2 * #Rf ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard := by
      simpa only [hRf_card] using hcb
    have hcutInt : 2 * (#Rf : ℤ) ^ 2 < 25 * ((G.induce (Set.univ \ U)).edgeSet.ncard : ℤ) := by
      exact_mod_cast hcut
    have hEdges : (crossEdges G Rf Rf : ℤ) = 2 * ((G.induce (Set.univ \ U)).edgeSet.ncard : ℤ) := by
      exact_mod_cast h2eR
    rw [hEdges]
    linarith only [hcutInt]
  | eqAB_uv_z w c0 c1 e01 =>
    simp only [linValidZ, decide_eq_true_eq] at hit
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_pair_nonneg (fun a0 a1 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ decide (G.Adj a0 a1) = e01) _ w hit ?_
    intro a0 a1 _
    have hcut := bipartite_eqAB_cut G hyp.hn_pos hyp.hno A Nv hdisj_ANv hA_indep hNv_indep hAB_cov
    have hce : crossEdges G A Nv = crossEdges G Nu Nv := by
      rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_union hdisj_NuI0]
      have h0 : (∑ x ∈ I0, ∑ y ∈ Nv, if G.Adj x y then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by simp [hI0_indep_adj x hx y]
      omega
    rw [hce] at hcut
    have hterm1 : (∑ a2 : V, ∑ a3 : V, 25 * b2i ((vcol a2).beq .a && (vcol a3).beq .b && decide (G.Adj a2 a3))) =
        25 * (crossEdges G Nu Nv : ℤ) := by
      simp_rw [← Finset.mul_sum]; congr 1
      rw [crossEdges_eq_sum_univ_ite]
      refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
      simp [b2i, Bool.and_eq_true, C4.beq_eq, hc_a, hc_b]; split_ifs <;> simp_all
    have hterm2 : (∑ a2 : V, ∑ a3 : V, 2 * b2i (((vcol a2).beq .a || (vcol a2).beq .b || (vcol a2).beq .z) &&
        ((vcol a3).beq .a || (vcol a3).beq .b || (vcol a3).beq .z))) =
        2 * (((#A + #Nv : ℕ) : ℤ) ^ 2) := by
      have hm : ∀ x : V, ((vcol x).beq .a || (vcol x).beq .b || (vcol x).beq .z) = true ↔ x ∈ A ∪ Nv := fun x => by
        simp [Bool.or_eq_true, C4.beq_eq, hc_a, hc_b, hc_z, A, Finset.mem_union] <;> tauto
      simp_rw [← Finset.mul_sum]; congr 1
      have hsum1 : (∑ x : V, if x ∈ A ∪ Nv then (1 : ℤ) else 0) = (#A + #Nv : ℤ) := by
        rw [sum_ite_int_eq_card, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_union_of_disjoint hdisj_ANv]; push_cast; rfl
      have hsq : (∑ a2 : V, ∑ a3 : V, b2i (((vcol a2).beq .a || (vcol a2).beq .b || (vcol a2).beq .z) &&
          ((vcol a3).beq .a || (vcol a3).beq .b || (vcol a3).beq .z))) =
          (∑ a2 : V, if a2 ∈ A ∪ Nv then (1 : ℤ) else 0) * (∑ a3 : V, if a3 ∈ A ∪ Nv then (1 : ℤ) else 0) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
        by_cases h2 : a2 ∈ A ∪ Nv <;> by_cases h3 : a3 ∈ A ∪ Nv <;>
          simp [b2i, hm, h2, h3]
      rw [hsq, hsum1]; push_cast; ring
    simp_rw [Finset.sum_sub_distrib]
    rw [hterm1, hterm2]
    omega
  | eqAB_01_z w c0 c1 e01 =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with ⟨hw, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_pair_nonneg (fun a0 a1 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ decide (G.Adj a0 a1) = true) _ w hw ?_
    intro a0 a1 ⟨_, _, ha01d⟩
    have ha01 : G.Adj a0 a1 := of_decide_eq_true ha01d
    let N0 : Finset V := Finset.univ.filter (G.Adj a0)
    let N1 : Finset V := Finset.univ.filter (G.Adj a1)
    let N0z : Finset V := N0 ∪ I0
    have hdisj_01 : Disjoint N0 N1 := by
      rw [Finset.disjoint_left]; intro z hz0 hz1
      exact not_adj_of_cliqueFree_three hyp.hTF ha01 (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz0).2
    have hdisj_0I0 : Disjoint N0 I0 := by
      rw [Finset.disjoint_left]; intro z hz0 hzi
      exact hI0_indep_adj z hzi a0 (Finset.mem_filter.mp hz0).2.symm
    have hdisj_1I0 : Disjoint N1 I0 := by
      rw [Finset.disjoint_left]; intro z hz1 hzi
      exact hI0_indep_adj z hzi a1 (Finset.mem_filter.mp hz1).2.symm
    have hdisj_0z1 : Disjoint N0z N1 := Finset.disjoint_union_left.mpr ⟨hdisj_01, hdisj_1I0.symm⟩
    have hN0_indep : G.IsIndepSet (N0 : Set V) := fun x hx y hy _ hadj =>
      not_adj_of_common_nbr hyp.hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hadj
    have hN1_indep : G.IsIndepSet (N1 : Set V) := fun x hx y hy _ hadj =>
      not_adj_of_common_nbr hyp.hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hadj
    have hN0z_indep : G.IsIndepSet (N0z : Set V) := by
      intro x hx y hy _ hadj
      rcases Finset.mem_union.mp hx with hx0 | hxi
      · rcases Finset.mem_union.mp hy with hy0 | hyi
        · exact hN0_indep hx0 hy0 (G.ne_of_adj hadj) hadj
        · exact hI0_indep_adj y hyi x hadj.symm
      · exact hI0_indep_adj x hxi y hadj
    have hcov : n ≤ 2 * (#N0z + #N1) := by
      have hs := hyp.hsum_edge a0 a1 ha01
      rw [ncard_neighborSet_eq_card_filter, ncard_neighborSet_eq_card_filter] at hs
      change n ≤ 2 * (#N0 + #N1) at hs
      have : #N0z = #N0 + #I0 := Finset.card_union_of_disjoint hdisj_0I0
      omega
    have hcut := bipartite_eqAB_cut G hyp.hn_pos hyp.hno N0z N1 hdisj_0z1 hN0z_indep hN1_indep hcov
    have hce : crossEdges G N0z N1 = crossEdges G N0 N1 := by
      rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_union hdisj_0I0]
      have h0 : (∑ x ∈ I0, ∑ y ∈ N1, if G.Adj x y then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by simp [hI0_indep_adj x hx y]
      omega
    rw [hce] at hcut
    have hterm1 : (∑ a2 : V, ∑ a3 : V, 25 * b2i (decide (G.Adj a0 a2) && decide (G.Adj a1 a3) && decide (G.Adj a2 a3))) =
        25 * (crossEdges G N0 N1 : ℤ) := by
      simp_rw [← Finset.mul_sum]; congr 1
      rw [crossEdges_eq_sum_univ_ite]
      refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
      simp [b2i, N0, N1]; split_ifs <;> simp_all
    have hterm2 : (∑ a2 : V, ∑ a3 : V, 2 * b2i ((decide (G.Adj a0 a2) || decide (G.Adj a1 a2) || (vcol a2).beq .z) &&
        (decide (G.Adj a0 a3) || decide (G.Adj a1 a3) || (vcol a3).beq .z))) =
        2 * (((#N0z + #N1 : ℕ) : ℤ) ^ 2) := by
      have hm : ∀ x : V, (decide (G.Adj a0 x) || decide (G.Adj a1 x) || (vcol x).beq .z) = true ↔ x ∈ N0z ∪ N1 := fun x => by
        simp [Bool.or_eq_true, decide_eq_true_eq, C4.beq_eq, hc_z, N0z, N0, N1, Finset.mem_union]
        tauto
      simp_rw [← Finset.mul_sum]; congr 1
      have hsum1 : (∑ x : V, if x ∈ N0z ∪ N1 then (1 : ℤ) else 0) = (#N0z + #N1 : ℤ) := by
        rw [sum_ite_int_eq_card, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_union_of_disjoint hdisj_0z1]; push_cast; rfl
      have hsq : (∑ a2 : V, ∑ a3 : V, b2i ((decide (G.Adj a0 a2) || decide (G.Adj a1 a2) || (vcol a2).beq .z) &&
          (decide (G.Adj a0 a3) || decide (G.Adj a1 a3) || (vcol a3).beq .z))) =
          (∑ a2 : V, if a2 ∈ N0z ∪ N1 then (1 : ℤ) else 0) * (∑ a3 : V, if a3 ∈ N0z ∪ N1 then (1 : ℤ) else 0) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
        by_cases h2 : a2 ∈ N0z ∪ N1 <;> by_cases h3 : a3 ∈ N0z ∪ N1 <;>
          simp [b2i, hm, h2, h3]
      rw [hsq, hsum1]; push_cast; ring
    simp_rw [Finset.sum_sub_distrib]
    rw [hterm1, hterm2]; omega
  | deg0_lb w c0 c1 c2 e01 e02 e12 lo den =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', C4.beq_eq, C4.beq_eq_false, beq_iff_eq] at hit
    rcases hit with ⟨⟨⟨hw, hc0⟩, rfl⟩, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro a0 a1 a2 ⟨ha0, _⟩
    have ha0_pos : 0 < (G.neighborSet a0).ncard := by
      by_contra h0; have : (G.neighborSet a0).ncard = 0 := by omega
      exact hc0 (ha0 ▸ (hyp.hvcol_z a0).mpr this)
    simp only [b2i, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      decide_eq_true_eq, sum_ite_int_eq_card, ← ncard_neighborSet_eq_card_filter]
    linarith [hyp.hdeg_lo a0 ha0_pos]
  | deg0_ub_z w c0 c1 c2 e01 e02 e12 =>
    simp only [linValidZ, decide_eq_true_eq] at hit
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hit ?_
    intro a0 _ _ _
    let S0 : Finset V := Finset.univ.filter (G.Adj a0) ∪ I0
    have hdisj_S0 : Disjoint (Finset.univ.filter (G.Adj a0)) I0 := by
      rw [Finset.disjoint_left]; intro z hz hzi
      exact hI0_indep_adj z hzi a0 (Finset.mem_filter.mp hz).2.symm
    have hS0_indep : G.IsIndepSet (S0 : Set V) := by
      intro x hx y hy _ hadj
      rcases Finset.mem_union.mp hx with hx0 | hxi
      · rcases Finset.mem_union.mp hy with hy0 | hyi
        · exact not_adj_of_common_nbr hyp.hTF (Finset.mem_filter.mp hx0).2 (Finset.mem_filter.mp hy0).2 hadj
        · exact hI0_indep_adj y hyi x hadj.symm
      · exact hI0_indep_adj x hxi y hadj
    have hS0_lt : 5 * #S0 < 2 * n := by
      have := hyp.hα (S0 : Set V) hS0_indep; rwa [Set.ncard_coe_finset] at this
    have hS0_card : #S0 = (G.neighborSet a0).ncard + #I0 := by
      dsimp [S0]; rw [Finset.card_union_of_disjoint hdisj_S0, ← ncard_neighborSet_eq_card_filter]
    have hsum1 : (∑ a3 : V, ((2 : ℤ) - 5 * (b2i (decide (G.Adj a0 a3)) + b2i ((vcol a3).beq .z)))) =
        2 * (n : ℤ) - 5 * (((G.neighborSet a0).ncard + #I0 : ℕ) : ℤ) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, b2i, decide_eq_true_eq,
        C4.beq_eq, sum_ite_int_eq_card]
      have hzset : Finset.univ.filter (fun x : V => vcol x = .z) = I0 := by
        ext x; simp [I0, hyp.hvcol_z]
      rw [hzset, ← ncard_neighborSet_eq_card_filter]; push_cast; ring
    rw [hsum1]; omega
  | degu_lb w c0 c1 c2 e01 e02 e12 lo den =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    rcases hit with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro _ _ _ _
    simp only [b2i, C4.beq_eq, hc_a, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, sum_ite_int_eq_card]
    have : Finset.univ.filter (fun x : V => x ∈ Nu) = Nu := by ext x; simp
    rw [this, hNu_card]; linarith [hyp.hdu_lo]
  | degu_ub w c0 c1 c2 e01 e02 e12 hi den =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    rcases hit with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro _ _ _ _
    simp only [b2i, C4.beq_eq, hc_a, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, sum_ite_int_eq_card]
    have : Finset.univ.filter (fun x : V => x ∈ Nu) = Nu := by ext x; simp
    rw [this, hNu_card]; linarith [hyp.hdu_hi]
  | z_lb w c0 c1 c2 e01 e02 e12 lo den =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    rcases hit with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro _ _ _ _
    simp only [b2i, C4.beq_eq, hc_z, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, sum_ite_int_eq_card]
    have : Finset.univ.filter (fun x : V => x ∈ I0) = I0 := by ext x; simp
    rw [this, hI0_card]; linarith [hyp.hz_lo]
  | ab_lb_uv w c0 c1 c2 e01 e02 e12 lo den =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    rcases hit with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro _ _ _ _
    have hsum1 : (∑ a3 : V, b2i ((vcol a3).beq .a || (vcol a3).beq .b)) =
        ((G.neighborSet u).ncard + (G.neighborSet v).ncard : ℤ) := by
      have hf : Finset.univ.filter (fun x : V => ((vcol x).beq .a || (vcol x).beq .b) = true) = Nu ∪ Nv := by
        ext x; simp [Bool.or_eq_true, C4.beq_eq, hc_a, hc_b]
      simp only [b2i, sum_ite_int_eq_card, hf, Finset.card_union_of_disjoint hdisj_uv, hNu_card, hNv_card]
      push_cast; rfl
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hbound := hyp.hab_lo u v hyp.huv
    push_cast at hbound
    linarith only [hbound]
  | ab_ub_uv w c0 c1 c2 e01 e02 e12 hi den =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    rcases hit with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro _ _ _ _
    have hsum1 : (∑ a3 : V, b2i ((vcol a3).beq .a || (vcol a3).beq .b)) =
        ((G.neighborSet u).ncard + (G.neighborSet v).ncard : ℤ) := by
      have hf : Finset.univ.filter (fun x : V => ((vcol x).beq .a || (vcol x).beq .b) = true) = Nu ∪ Nv := by
        ext x; simp [Bool.or_eq_true, C4.beq_eq, hc_a, hc_b]
      simp only [b2i, sum_ite_int_eq_card, hf, Finset.card_union_of_disjoint hdisj_uv, hNu_card, hNv_card]
      push_cast; rfl
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hbound := hyp.hab_hi u v hyp.huv
    push_cast at hbound
    linarith only [hbound]
  | ab_ub_01 w c0 c1 c2 e01 e02 e12 hi den =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    rcases hit with ⟨⟨⟨hw, rfl⟩, rfl⟩, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = true ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro a0 a1 _ ⟨_, _, _, ha01d, _⟩
    have ha01 : G.Adj a0 a1 := of_decide_eq_true ha01d
    let N0 := Finset.univ.filter (G.Adj a0)
    let N1 := Finset.univ.filter (G.Adj a1)
    have hdisj : Disjoint N0 N1 := by
      rw [Finset.disjoint_left]; intro z h0 h1
      exact not_adj_of_cliqueFree_three hyp.hTF ha01 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
    have hsum1 : (∑ a3 : V, b2i (decide (G.Adj a0 a3) || decide (G.Adj a1 a3))) =
        ((G.neighborSet a0).ncard + (G.neighborSet a1).ncard : ℤ) := by
      have hf : Finset.univ.filter (fun x : V => (decide (G.Adj a0 x) || decide (G.Adj a1 x)) = true) = N0 ∪ N1 := by
        ext x; simp [Bool.or_eq_true, N0, N1]
      simp only [b2i, sum_ite_int_eq_card, hf, Finset.card_union_of_disjoint hdisj,
        N0, N1, ← ncard_neighborSet_eq_card_filter]; push_cast; rfl
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hbound := hyp.hab_hi a0 a1 ha01
    push_cast at hbound
    linarith only [hbound]
  | ab_ub_v0 w c0 c1 c2 e01 e02 e12 hi den =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, C4.beq_eq, beq_iff_eq] at hit
    rcases hit with ⟨⟨⟨hw, hc0⟩, rfl⟩, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro a0 _ _ ⟨ha0, _⟩
    have hva0 : G.Adj v a0 := (hyp.hvcol_b a0).mp (ha0 ▸ hc0)
    let N0 := Finset.univ.filter (G.Adj a0)
    have hdisj : Disjoint Nv N0 := by
      rw [Finset.disjoint_left]; intro z hvz h0z
      exact not_adj_of_cliqueFree_three hyp.hTF hva0 (Finset.mem_filter.mp h0z).2 (Finset.mem_filter.mp hvz).2
    have hsum1 : (∑ a3 : V, b2i ((vcol a3).beq .b || decide (G.Adj a0 a3))) =
        ((G.neighborSet v).ncard + (G.neighborSet a0).ncard : ℤ) := by
      have hf : Finset.univ.filter (fun x : V => ((vcol x).beq .b || decide (G.Adj a0 x)) = true) = Nv ∪ N0 := by
        ext x; simp [Bool.or_eq_true, C4.beq_eq, hc_b, N0]
      simp only [b2i, sum_ite_int_eq_card, hf, Finset.card_union_of_disjoint hdisj,
        N0, hNv_card, ← ncard_neighborSet_eq_card_filter]; push_cast; rfl
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hbound := hyp.hab_hi v a0 hva0
    push_cast at hbound
    linarith only [hbound]
  | he_01 w c0 c1 c2 e01 e02 e12 lo den =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    rcases hit with ⟨⟨⟨hw, rfl⟩, rfl⟩, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = true ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro a0 a1 _ ⟨_, _, _, ha01d, _⟩
    have ha01 : G.Adj a0 a1 := of_decide_eq_true ha01d
    let N0 := Finset.univ.filter (G.Adj a0)
    let N1 := Finset.univ.filter (G.Adj a1)
    have hdisj : Disjoint N0 N1 := by
      rw [Finset.disjoint_left]; intro z h0 h1
      exact not_adj_of_cliqueFree_three hyp.hTF ha01 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
    have hsum1 : (∑ a3 : V, b2i (decide (G.Adj a0 a3) || decide (G.Adj a1 a3))) =
        ((G.neighborSet a0).ncard + (G.neighborSet a1).ncard : ℤ) := by
      have hf : Finset.univ.filter (fun x : V => (decide (G.Adj a0 x) || decide (G.Adj a1 x)) = true) = N0 ∪ N1 := by
        ext x; simp [Bool.or_eq_true, N0, N1]
      simp only [b2i, sum_ite_int_eq_card, hf, Finset.card_union_of_disjoint hdisj,
        N0, N1, ← ncard_neighborSet_eq_card_filter]; push_cast; rfl
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hbound := hyp.hab_lo a0 a1 ha01
    push_cast at hbound
    linarith only [hbound]
  | cb_01 w c0 c1 c2 e01 e02 e12 =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hit
    rcases hit with ⟨hw, rfl⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = false ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro a0 a1 _ ⟨_, _, _, hn01d, _⟩
    have hn01 : ¬ G.Adj a0 a1 := decide_eq_false_iff_not.mp hn01d
    have hsum1 : (∑ a3 : V, b2i (decide (G.Adj a0 a3) || decide (G.Adj a1 a3))) =
        ((G.neighborSet a0 ∪ G.neighborSet a1).ncard : ℤ) := by
      have hf : (Finset.univ.filter (fun x : V => (decide (G.Adj a0 x) || decide (G.Adj a1 x)) = true) : Set V) =
          G.neighborSet a0 ∪ G.neighborSet a1 := by
        ext x; simp [Bool.or_eq_true, SimpleGraph.mem_neighborSet]
      simp only [b2i, sum_ite_int_eq_card, ← Set.ncard_coe_finset, hf]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := hyp.hCaseB a0 a1 hn01; omega
  | cb_u0 w c0 c1 c2 e01 e02 e12 =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', C4.beq_eq, C4.beq_eq_false] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro a0 _ _ ⟨ha0, _⟩
    have hn_ua0 : ¬ G.Adj u a0 := fun h => hc0 (ha0 ▸ (hyp.hvcol_a a0).mpr h)
    have hsum1 : (∑ a3 : V, b2i ((vcol a3).beq .a || decide (G.Adj a0 a3))) =
        ((G.neighborSet u ∪ G.neighborSet a0).ncard : ℤ) := by
      have hf : (Finset.univ.filter (fun x : V => ((vcol x).beq .a || decide (G.Adj a0 x)) = true) : Set V) =
          G.neighborSet u ∪ G.neighborSet a0 := by
        ext x; simp [Bool.or_eq_true, C4.beq_eq, hyp.hvcol_a, SimpleGraph.mem_neighborSet]
      simp only [b2i, sum_ite_int_eq_card, ← Set.ncard_coe_finset, hf]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := hyp.hCaseB u a0 hn_ua0; omega
  | cb_v0 w c0 c1 c2 e01 e02 e12 =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', C4.beq_eq, C4.beq_eq_false] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro a0 _ _ ⟨ha0, _⟩
    have hn_va0 : ¬ G.Adj v a0 := fun h => hc0 (ha0 ▸ (hyp.hvcol_b a0).mpr h)
    have hsum1 : (∑ a3 : V, b2i ((vcol a3).beq .b || decide (G.Adj a0 a3))) =
        ((G.neighborSet v ∪ G.neighborSet a0).ncard : ℤ) := by
      have hf : (Finset.univ.filter (fun x : V => ((vcol x).beq .b || decide (G.Adj a0 x)) = true) : Set V) =
          G.neighborSet v ∪ G.neighborSet a0 := by
        ext x; simp [Bool.or_eq_true, C4.beq_eq, hyp.hvcol_b, SimpleGraph.mem_neighborSet]
      simp only [b2i, sum_ite_int_eq_card, ← Set.ncard_coe_finset, hf]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := hyp.hCaseB v a0 hn_va0; omega
  | mindeg0 w c0 c1 c2 e01 e02 e12 =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', C4.beq_eq, C4.beq_eq_false] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro a0 _ _ ⟨ha0, _⟩
    have ha0_pos : 0 < (G.neighborSet a0).ncard := by
      by_contra h0; have : (G.neighborSet a0).ncard = 0 := by omega
      exact hc0 (ha0 ▸ (hyp.hvcol_z a0).mpr this)
    simp only [b2i, C4.beq_eq, hc_a, Finset.sum_sub_distrib, sum_ite_int_eq_card, decide_eq_true_eq]
    have hfa0 : Finset.univ.filter (fun x : V => G.Adj a0 x) = Finset.univ.filter (G.Adj a0) := by ext x; simp
    have hfnu : Finset.univ.filter (fun x : V => x ∈ Nu) = Nu := by ext x; simp
    rw [hfa0, hfnu, hNu_card, ← ncard_neighborSet_eq_card_filter]
    have := hyp.hmindeg a0 ha0_pos; omega
  | maxnbr w c0 c1 c2 e01 e02 e12 =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, C4.beq_eq] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_tri_nonneg (fun a0 a1 a2 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ vcol a2 = c2 ∧
        decide (G.Adj a0 a1) = e01 ∧ decide (G.Adj a0 a2) = e02 ∧ decide (G.Adj a1 a2) = e12) _ w hw ?_
    intro a0 _ _ ⟨ha0, _⟩
    have hua0 : G.Adj u a0 := (hyp.hvcol_a a0).mp (ha0 ▸ hc0)
    simp only [b2i, C4.beq_eq, hc_b, Finset.sum_sub_distrib, sum_ite_int_eq_card, decide_eq_true_eq]
    have hfa0 : Finset.univ.filter (fun x : V => G.Adj a0 x) = Finset.univ.filter (G.Adj a0) := by ext x; simp
    have hfnv : Finset.univ.filter (fun x : V => x ∈ Nv) = Nv := by ext x; simp
    rw [hfa0, hfnv, hNv_card, ← ncard_neighborSet_eq_card_filter]
    have := hyp.hmaxnbr a0 hua0; omega
  | hcut_uv_z w c0 =>
    simp only [linValidZ, decide_eq_true_eq] at hit
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_c0_nonneg (fun a0 => vcol a0 = c0) _ w hit ?_
    intro _ _
    have h2A : 2 * #A < n := by omega
    have hcut := bipartite_hcut_ineq G hyp.hno A Nv hdisj_ANv hA_indep hNv_indep h2A hAB_cov
    have hce : crossEdges G A Nv = crossEdges G Nu Nv := by
      rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_union hdisj_NuI0]
      have h0 : (∑ x ∈ I0, ∑ y ∈ Nv, if G.Adj x y then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by simp [hI0_indep_adj x hx y]
      omega
    rw [hce] at hcut
    have h1 : (∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
        25 * b2i ((vcol a2).beq .a && (vcol a3).beq .b && decide (G.Adj a2 a3)) *
          (1 - 2 * b2i ((vcol a1).beq .a || (vcol a1).beq .z))) =
        25 * (crossEdges G Nu Nv : ℤ) * ((n : ℤ) - 2 * (#A : ℤ)) := by
      have hs1 : (∑ a1 : V, (1 - 2 * b2i ((vcol a1).beq .a || (vcol a1).beq .z))) = (n : ℤ) - 2 * (#A : ℤ) := by
        simp_rw [b2i, hc_A]; rw [hn_sum]
        have hf : Finset.univ.filter (fun x : V => x ∈ A) = A := by ext x; simp
        rw [hf]
      have hs23 : (∑ a2 : V, ∑ a3 : V, b2i ((vcol a2).beq .a && (vcol a3).beq .b && decide (G.Adj a2 a3))) =
          (crossEdges G Nu Nv : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite]
        refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
        simp [b2i, Bool.and_eq_true, C4.beq_eq, hc_a, hc_b]; split_ifs <;> simp_all
      calc ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, 25 * b2i ((vcol a2).beq .a && (vcol a3).beq .b && decide (G.Adj a2 a3)) *
              (1 - 2 * b2i ((vcol a1).beq .a || (vcol a1).beq .z))
          = ∑ a1 : V, (1 - 2 * b2i ((vcol a1).beq .a || (vcol a1).beq .z)) *
              (25 * ∑ a2 : V, ∑ a3 : V, b2i ((vcol a2).beq .a && (vcol a3).beq .b && decide (G.Adj a2 a3))) := by
            refine Finset.sum_congr rfl fun a1 _ => ?_
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => by ring
        _ = (∑ a1 : V, (1 - 2 * b2i ((vcol a1).beq .a || (vcol a1).beq .z))) * (25 * (crossEdges G Nu Nv : ℤ)) := by
            rw [← Finset.sum_mul, hs23]
        _ = 25 * (crossEdges G Nu Nv : ℤ) * ((n : ℤ) - 2 * (#A : ℤ)) := by rw [hs1]; ring
    have h2 : (∑ a1 : V, ∑ a2 : V, ∑ a3 : V, b2i ((vcol a3).beq .b)) = (n : ℤ) ^ 2 * (#Nv : ℤ) := by
      have hs3 : (∑ a3 : V, b2i ((vcol a3).beq .b)) = (#Nv : ℤ) := by
        simp only [b2i, C4.beq_eq, hc_b, sum_ite_int_eq_card]
        have : Finset.univ.filter (fun x : V => x ∈ Nv) = Nv := by ext x; simp
        rw [this]
      simp_rw [hs3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    simp_rw [Finset.sum_sub_distrib]; rw [h1, h2]; linarith
  | hcut_vu_z w c0 =>
    simp only [linValidZ, decide_eq_true_eq] at hit
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_c0_nonneg (fun a0 => vcol a0 = c0) _ w hit ?_
    intro _ _
    have h2B : 2 * #B < n := by omega
    have hcut := bipartite_hcut_ineq G hyp.hno B Nu hdisj_BNu hB_indep hNu_indep h2B hBA_cov
    have hce : crossEdges G B Nu = crossEdges G Nv Nu := by
      rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_union hdisj_NvI0]
      have h0 : (∑ x ∈ I0, ∑ y ∈ Nu, if G.Adj x y then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by simp [hI0_indep_adj x hx y]
      omega
    rw [hce] at hcut
    have h1 : (∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
        25 * b2i ((vcol a2).beq .b && (vcol a3).beq .a && decide (G.Adj a2 a3)) *
          (1 - 2 * b2i ((vcol a1).beq .b || (vcol a1).beq .z))) =
        25 * (crossEdges G Nv Nu : ℤ) * ((n : ℤ) - 2 * (#B : ℤ)) := by
      have hs1 : (∑ a1 : V, (1 - 2 * b2i ((vcol a1).beq .b || (vcol a1).beq .z))) = (n : ℤ) - 2 * (#B : ℤ) := by
        simp_rw [b2i, hc_B]; rw [hn_sum]
        have hf : Finset.univ.filter (fun x : V => x ∈ B) = B := by ext x; simp
        rw [hf]
      have hs23 : (∑ a2 : V, ∑ a3 : V, b2i ((vcol a2).beq .b && (vcol a3).beq .a && decide (G.Adj a2 a3))) =
          (crossEdges G Nv Nu : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite]
        refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
        simp [b2i, Bool.and_eq_true, C4.beq_eq, hc_a, hc_b]; split_ifs <;> simp_all
      calc ∑ a1 : V, ∑ a2 : V, ∑ a3 : V, 25 * b2i ((vcol a2).beq .b && (vcol a3).beq .a && decide (G.Adj a2 a3)) *
              (1 - 2 * b2i ((vcol a1).beq .b || (vcol a1).beq .z))
          = ∑ a1 : V, (1 - 2 * b2i ((vcol a1).beq .b || (vcol a1).beq .z)) *
              (25 * ∑ a2 : V, ∑ a3 : V, b2i ((vcol a2).beq .b && (vcol a3).beq .a && decide (G.Adj a2 a3))) := by
            refine Finset.sum_congr rfl fun a1 _ => ?_
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => by ring
        _ = (∑ a1 : V, (1 - 2 * b2i ((vcol a1).beq .b || (vcol a1).beq .z))) * (25 * (crossEdges G Nv Nu : ℤ)) := by
            rw [← Finset.sum_mul, hs23]
        _ = 25 * (crossEdges G Nv Nu : ℤ) * ((n : ℤ) - 2 * (#B : ℤ)) := by rw [hs1]; ring
    have h2 : (∑ a1 : V, ∑ a2 : V, ∑ a3 : V, b2i ((vcol a3).beq .a)) = (n : ℤ) ^ 2 * (#Nu : ℤ) := by
      have hs3 : (∑ a3 : V, b2i ((vcol a3).beq .a)) = (#Nu : ℤ) := by
        simp only [b2i, C4.beq_eq, hc_a, sum_ite_int_eq_card]
        have : Finset.univ.filter (fun x : V => x ∈ Nu) = Nu := by ext x; simp
        rw [this]
      simp_rw [hs3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    simp_rw [Finset.sum_sub_distrib]; rw [h1, h2]; linarith

  | fcut_10R_Az w =>
    simp only [linValidZ, decide_eq_true_eq] at hit
    exact sum_fcut_10R_nonneg G hyp.hno w hit A R' hAR'_disj hA_indep (by omega) hAR'_cov
      (fun x => (vcol x).beq .a || (vcol x).beq .z) (fun x => (vcol x).beq .r) hc_A (fun x => by simp [C4.beq_eq, hc_r])
  | fcut_10R_Bz w =>
    simp only [linValidZ, decide_eq_true_eq] at hit
    exact sum_fcut_10R_nonneg G hyp.hno w hit B R' hBR'_disj hB_indep (by omega) hBR'_cov
      (fun x => (vcol x).beq .b || (vcol x).beq .z) (fun x => (vcol x).beq .r) hc_B (fun x => by simp [C4.beq_eq, hc_r])
  | fcut_xR1_Az w c0 =>
    simp only [linValidZ, decide_eq_true_eq] at hit
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_c0_nonneg (fun a0 => vcol a0 = c0) _ w hit ?_
    intro _ _
    have hA_pos : 0 < #A := by
      rw [hA_card]; have : 0 < (G.neighborSet u).ncard := by
        rw [ncard_neighborSet_eq_card_filter]; exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyp.huv⟩⟩
      omega
    exact sum_fcut_xR1_nonneg G hyp.hno A R' hAR'_disj hA_indep hA_pos h2R'_le hAR'_cov
      (fun x => (vcol x).beq .a || (vcol x).beq .z) (fun x => (vcol x).beq .r) hc_A (fun x => by simp [C4.beq_eq, hc_r])
  | fcut_xR1_Bz w c0 =>
    simp only [linValidZ, decide_eq_true_eq] at hit
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_c0_nonneg (fun a0 => vcol a0 = c0) _ w hit ?_
    intro _ _
    have hB_pos : 0 < #B := by
      rw [hB_card]; have : 0 < (G.neighborSet v).ncard := by
        rw [ncard_neighborSet_eq_card_filter]; exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyp.huv.symm⟩⟩
      omega
    exact sum_fcut_xR1_nonneg G hyp.hno B R' hBR'_disj hB_indep hB_pos h2R'_le hBR'_cov
      (fun x => (vcol x).beq .b || (vcol x).beq .z) (fun x => (vcol x).beq .r) hc_B (fun x => by simp [C4.beq_eq, hc_r])
  | fcut_ARx_z w c0 =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', C4.beq_eq, C4.beq_eq_false] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_c0_nonneg (fun a0 => vcol a0 = c0) _ w hw ?_
    intro a0 ha0
    have hn_va0 : ¬ G.Adj v a0 := fun h => hc0 (ha0 ▸ (hyp.hvcol_b a0).mpr h)
    let pS : V → Bool := fun x => (vcol x).beq .a || (vcol x).beq .z
    let pR : V → Bool := fun x => (vcol x).beq .r
    let S0 : Finset V := Finset.univ.filter (fun x => (pS x && !decide (G.Adj a0 x)) = true)
    let R0 : Finset V := Finset.univ.filter (fun x => (pR x && !decide (G.Adj a0 x)) = true)
    have hdisj0 : Disjoint S0 R0 := by
      rw [Finset.disjoint_left]; intro z hS hR
      have hzA : z ∈ A := (hc_A z).mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hS).2).1
      have hzR : z ∈ R' := (hc_r z).mp (C4.beq_eq _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hR).2).1)
      exact Finset.disjoint_left.mp hAR'_disj hzA hzR
    have hS0_sub : S0 ⊆ A := fun z hz => (hc_A z).mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hz).2).1
    have hR0_sub : R0 ⊆ R' := fun z hz => (hc_r z).mp (C4.beq_eq _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hz).2).1)
    have hS0_indep : G.IsIndepSet (S0 : Set V) := fun x hx y hy hne hadj => hA_indep (hS0_sub hx) (hS0_sub hy) hne hadj
    have h2R0 : 2 * #R0 ≤ n := by
      have : #R0 ≤ #R' := Finset.card_le_card hR0_sub; omega
    have hSR0_univ : S0 ∪ R0 = Finset.univ.filter (fun x => ¬ G.Adj v x ∧ ¬ G.Adj a0 x) := by
      ext z; simp only [S0, R0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, pS, pR]
      rw [hc_A, C4.beq_eq, hc_r]
      have hARz : z ∈ A ∨ z ∈ R' ↔ ¬ G.Adj v z := by
        rw [← Finset.mem_union, hAR'_univ, Finset.mem_sdiff]; simp [Nv]
      tauto
    have hcb : 2 * (G.neighborSet v ∪ G.neighborSet a0).ncard < n := hyp.hCaseB v a0 hn_va0
    have hSR0_cov : n < 2 * (#S0 + #R0) := by
      let Uf := Finset.univ.filter (fun x : V => G.Adj v x ∨ G.Adj a0 x)
      have hUf : (Uf : Set V) = G.neighborSet v ∪ G.neighborSet a0 := by ext x; simp [Uf, SimpleGraph.mem_neighborSet]
      have hUf_c : #Uf = (G.neighborSet v ∪ G.neighborSet a0).ncard := by rw [← hUf, Set.ncard_coe_finset]
      have hcomp : S0 ∪ R0 = Finset.univ \ Uf := by
        rw [hSR0_univ]; ext x; simp [Uf, not_or]
      have hc : #(S0 ∪ R0) = n - #Uf := by rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      rw [Finset.card_union_of_disjoint hdisj0] at hc; omega
    have hS0_pos : 0 < #S0 := by omega
    have hres := sum_fcut_xR1_nonneg G hyp.hno S0 R0 hdisj0 hS0_indep hS0_pos h2R0 hSR0_cov.le
      (fun x => pS x && !decide (G.Adj a0 x)) (fun x => pR x && !decide (G.Adj a0 x))
      (fun x => by simp [S0]) (fun x => by simp [R0])
    have heq_f : ∀ a1 a2 a3 : V,
        (50 * b2i (((vcol a2).beq .a || (vcol a2).beq .z) && !decide (G.Adj a0 a2) && (vcol a3).beq .r && !decide (G.Adj a0 a3) && decide (G.Adj a2 a3)) *
            (if !((vcol a1).beq .r && !decide (G.Adj a0 a1)) then (1 : ℤ) else -1) +
          50 * b2i ((vcol a2).beq .r && !decide (G.Adj a0 a2) && (vcol a3).beq .r && !decide (G.Adj a0 a3) && decide (G.Adj a2 a3) &&
            ((vcol a1).beq .a || (vcol a1).beq .z) && !decide (G.Adj a0 a1)) -
          2 * b2i (((vcol a1).beq .a || (vcol a1).beq .z) && !decide (G.Adj a0 a1))) =
        (50 * b2i (((pS a2 && !decide (G.Adj a0 a2)) && (pR a3 && !decide (G.Adj a0 a3)) && decide (G.Adj a2 a3))) *
            (if !(pR a1 && !decide (G.Adj a0 a1)) then (1 : ℤ) else -1) +
          50 * b2i ((pR a2 && !decide (G.Adj a0 a2)) && (pR a3 && !decide (G.Adj a0 a3)) && decide (G.Adj a2 a3) &&
            (pS a1 && !decide (G.Adj a0 a1))) -
          2 * b2i (pS a1 && !decide (G.Adj a0 a1))) := by
      intro a1 a2 a3
      simp only [pS, pR, Bool.and_assoc]
    simp_rw [heq_f]; exact hres
  | fcut_BRx_z w c0 =>
    simp only [linValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', C4.beq_eq, C4.beq_eq_false] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalLinZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_c0_nonneg (fun a0 => vcol a0 = c0) _ w hw ?_
    intro a0 ha0
    have hn_ua0 : ¬ G.Adj u a0 := fun h => hc0 (ha0 ▸ (hyp.hvcol_a a0).mpr h)
    let pS : V → Bool := fun x => (vcol x).beq .b || (vcol x).beq .z
    let pR : V → Bool := fun x => (vcol x).beq .r
    let S0 : Finset V := Finset.univ.filter (fun x => (pS x && !decide (G.Adj a0 x)) = true)
    let R0 : Finset V := Finset.univ.filter (fun x => (pR x && !decide (G.Adj a0 x)) = true)
    have hdisj0 : Disjoint S0 R0 := by
      rw [Finset.disjoint_left]; intro z hS hR
      have hzB : z ∈ B := (hc_B z).mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hS).2).1
      have hzR : z ∈ R' := (hc_r z).mp (C4.beq_eq _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hR).2).1)
      exact Finset.disjoint_left.mp hBR'_disj hzB hzR
    have hS0_sub : S0 ⊆ B := fun z hz => (hc_B z).mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hz).2).1
    have hR0_sub : R0 ⊆ R' := fun z hz => (hc_r z).mp (C4.beq_eq _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hz).2).1)
    have hS0_indep : G.IsIndepSet (S0 : Set V) := fun x hx y hy hne hadj => hB_indep (hS0_sub hx) (hS0_sub hy) hne hadj
    have h2R0 : 2 * #R0 ≤ n := by
      have : #R0 ≤ #R' := Finset.card_le_card hR0_sub; omega
    have hSR0_univ : S0 ∪ R0 = Finset.univ.filter (fun x => ¬ G.Adj u x ∧ ¬ G.Adj a0 x) := by
      ext z; simp only [S0, R0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, pS, pR]
      rw [hc_B, C4.beq_eq, hc_r]
      have hBRz : z ∈ B ∨ z ∈ R' ↔ ¬ G.Adj u z := by
        rw [← Finset.mem_union, hBR'_univ, Finset.mem_sdiff]; simp [Nu]
      tauto
    have hcb : 2 * (G.neighborSet u ∪ G.neighborSet a0).ncard < n := hyp.hCaseB u a0 hn_ua0
    have hSR0_cov : n < 2 * (#S0 + #R0) := by
      let Uf := Finset.univ.filter (fun x : V => G.Adj u x ∨ G.Adj a0 x)
      have hUf : (Uf : Set V) = G.neighborSet u ∪ G.neighborSet a0 := by ext x; simp [Uf, SimpleGraph.mem_neighborSet]
      have hUf_c : #Uf = (G.neighborSet u ∪ G.neighborSet a0).ncard := by rw [← hUf, Set.ncard_coe_finset]
      have hcomp : S0 ∪ R0 = Finset.univ \ Uf := by
        rw [hSR0_univ]; ext x; simp [Uf, not_or]
      have hc : #(S0 ∪ R0) = n - #Uf := by rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      rw [Finset.card_union_of_disjoint hdisj0] at hc; omega
    have hS0_pos : 0 < #S0 := by omega
    have hres := sum_fcut_xR1_nonneg G hyp.hno S0 R0 hdisj0 hS0_indep hS0_pos h2R0 hSR0_cov.le
      (fun x => pS x && !decide (G.Adj a0 x)) (fun x => pR x && !decide (G.Adj a0 x))
      (fun x => by simp [S0]) (fun x => by simp [R0])
    have heq_f : ∀ a1 a2 a3 : V,
        (50 * b2i (((vcol a2).beq .b || (vcol a2).beq .z) && !decide (G.Adj a0 a2) && (vcol a3).beq .r && !decide (G.Adj a0 a3) && decide (G.Adj a2 a3)) *
            (if !((vcol a1).beq .r && !decide (G.Adj a0 a1)) then (1 : ℤ) else -1) +
          50 * b2i ((vcol a2).beq .r && !decide (G.Adj a0 a2) && (vcol a3).beq .r && !decide (G.Adj a0 a3) && decide (G.Adj a2 a3) &&
            ((vcol a1).beq .b || (vcol a1).beq .z) && !decide (G.Adj a0 a1)) -
          2 * b2i (((vcol a1).beq .b || (vcol a1).beq .z) && !decide (G.Adj a0 a1))) =
        (50 * b2i (((pS a2 && !decide (G.Adj a0 a2)) && (pR a3 && !decide (G.Adj a0 a3)) && decide (G.Adj a2 a3))) *
            (if !(pR a1 && !decide (G.Adj a0 a1)) then (1 : ℤ) else -1) +
          50 * b2i ((pR a2 && !decide (G.Adj a0 a2)) && (pR a3 && !decide (G.Adj a0 a3)) && decide (G.Adj a2 a3) &&
            (pS a1 && !decide (G.Adj a0 a1))) -
          2 * b2i (pS a1 && !decide (G.Adj a0 a1))) := by
      intro a1 a2 a3
      simp only [pS, pR, Bool.and_assoc]
    simp_rw [heq_f]; exact hres


set_option maxHeartbeats 3200000 in
private lemma sum_sosItemZ_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (vcol : V → C4) (cfg : CertCfgZ)
    (hyp : CertHypZ G u v vcol cfg) (it : SosItemZ) (hit : sosValidZ it = true) :
    0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      evalSosZ it ⟨vcol a0, vcol a1, vcol a2, vcol a3,
        decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a0 a3),
        decide (G.Adj a1 a2), decide (G.Adj a1 a3), decide (G.Adj a2 a3)⟩ := by
  classical
  set n := Fintype.card V
  cases it with
  | q0v w x =>
    simp only [sosValidZ, decide_eq_true_eq] at hit
    simp only [evalSosZ]
    let S : ℤ := ∑ a0 : V, ∑ a1 : V, x.get (vcol a0) (vcol a1) (decide (G.Adj a0 a1))
    have hfac : (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
        w * x.get (vcol a0) (vcol a1) (decide (G.Adj a0 a1)) *
          x.get (vcol a2) (vcol a3) (decide (G.Adj a2 a3))) = w * S ^ 2 := by
      have h23 : ∀ a0 a1 : V, (∑ a2 : V, ∑ a3 : V,
          w * x.get (vcol a0) (vcol a1) (decide (G.Adj a0 a1)) *
            x.get (vcol a2) (vcol a3) (decide (G.Adj a2 a3))) =
          (w * x.get (vcol a0) (vcol a1) (decide (G.Adj a0 a1))) * S := fun a0 a1 => by
        simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
      simp_rw [h23, ← Finset.sum_mul, ← Finset.mul_sum]
      change w * S * S = w * S ^ 2; ring
    rw [hfac]
    exact mul_nonneg hit (sq_nonneg _)
  | q2v w c0 c1 e01 x =>
    simp only [sosValidZ, decide_eq_true_eq] at hit
    simp only [evalSosZ, Bool.and_eq_true, beq_iff_eq, and_assoc, mul_assoc]
    refine sum_pair_nonneg (fun a0 a1 => vcol a0 = c0 ∧ vcol a1 = c1 ∧ decide (G.Adj a0 a1) = e01) _ w hit ?_
    intro a0 a1 _
    let S : ℤ := ∑ a2 : V, x.get (vcol a2) (decide (G.Adj a0 a2)) (decide (G.Adj a1 a2))
    have hfac : (∑ a2 : V, ∑ a3 : V,
        x.get (vcol a2) (decide (G.Adj a0 a2)) (decide (G.Adj a1 a2)) *
          x.get (vcol a3) (decide (G.Adj a0 a3)) (decide (G.Adj a1 a3))) = S ^ 2 := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, sq]
    rw [hfac]; exact sq_nonneg S
  | q1w_heuv w c0 x =>
    simp only [sosValidZ, decide_eq_true_eq] at hit
    simp only [evalSosZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_q1w_nonneg_aux (fun a0 => vcol a0 = c0)
      (fun _ a3 => if (vcol a3).beq .a || (vcol a3).beq .b then 1 else -1)
      (fun a0 a1 => x.get (vcol a1) (decide (G.Adj a0 a1))) w hit ?_
    intro _ _
    have hsep : ∀ a3 : V, (if (vcol a3).beq .a || (vcol a3).beq .b then (1 : ℤ) else -1) =
        2 * b2i ((vcol a3).beq .a || (vcol a3).beq .b) - 1 := fun a3 => by
      cases (vcol a3).beq .a <;> cases (vcol a3).beq .b <;> simp [b2i]
    simp_rw [hsep, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    let Nu := Finset.univ.filter (G.Adj u); let Nv := Finset.univ.filter (G.Adj v)
    have hdisj : Disjoint Nu Nv := by
      rw [Finset.disjoint_left]; intro z hzu hzv
      exact not_adj_of_cliqueFree_three hyp.hTF hyp.huv (Finset.mem_filter.mp hzv).2 (Finset.mem_filter.mp hzu).2
    have hcard : (∑ a3 : V, b2i ((vcol a3).beq .a || (vcol a3).beq .b)) =
        ((G.neighborSet u).ncard + (G.neighborSet v).ncard : ℤ) := by
      have hf : Finset.univ.filter (fun z : V => ((vcol z).beq .a || (vcol z).beq .b) = true) = Nu ∪ Nv := by
        ext z; simp [Bool.or_eq_true, C4.beq_eq, hyp.hvcol_a, hyp.hvcol_b, Nu, Nv]
      simp only [b2i, sum_ite_int_eq_card, hf, Finset.card_union_of_disjoint hdisj,
        Nu, Nv, ← ncard_neighborSet_eq_card_filter]; push_cast; rfl
    rw [hcard]; have := hyp.hsum_edge u v hyp.huv; omega
  | q1w_d0 w c0 x =>
    simp only [sosValidZ, decide_eq_true_eq] at hit
    simp only [evalSosZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_q1w_nonneg_aux (fun a0 => vcol a0 = c0)
      (fun a0 a3 => 2 - 5 * (b2i (decide (G.Adj a0 a3)) + b2i ((vcol a3).beq .z)))
      (fun a0 a1 => x.get (vcol a1) (decide (G.Adj a0 a1))) w hit ?_
    intro a0 _
    let I0 := Finset.univ.filter (fun z : V => (G.neighborSet z).ncard = 0)
    let S0 := Finset.univ.filter (G.Adj a0) ∪ I0
    have hI0_adj : ∀ z ∈ I0, ∀ y : V, ¬ G.Adj z y := fun z hz y hadj => by
      have hz0 := (Finset.mem_filter.mp hz).2
      have : 0 < (G.neighborSet z).ncard := by
        rw [ncard_neighborSet_eq_card_filter]; exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
      omega
    have hdisj : Disjoint (Finset.univ.filter (G.Adj a0)) I0 := by
      rw [Finset.disjoint_left]; intro z hz hzi; exact hI0_adj z hzi a0 (Finset.mem_filter.mp hz).2.symm
    have hS0_indep : G.IsIndepSet (S0 : Set V) := by
      intro a ha b hb _ hadj
      rcases Finset.mem_union.mp ha with hau | hai
      · rcases Finset.mem_union.mp hb with hbu | hbi
        · exact not_adj_of_common_nbr hyp.hTF (Finset.mem_filter.mp hau).2 (Finset.mem_filter.mp hbu).2 hadj
        · exact hI0_adj b hbi a hadj.symm
      · exact hI0_adj a hai b hadj
    have hlt : 5 * #S0 < 2 * n := by have := hyp.hα (S0 : Set V) hS0_indep; rwa [Set.ncard_coe_finset] at this
    have hS0_c : #S0 = (G.neighborSet a0).ncard + #I0 := by
      dsimp [S0]; rw [Finset.card_union_of_disjoint hdisj, ← ncard_neighborSet_eq_card_filter]
    have hsum1 : (∑ a3 : V, (2 - 5 * (b2i (decide (G.Adj a0 a3)) + b2i ((vcol a3).beq .z)))) =
        2 * (n : ℤ) - 5 * (((G.neighborSet a0).ncard + #I0 : ℕ) : ℤ) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, b2i, decide_eq_true_eq,
        C4.beq_eq, sum_ite_int_eq_card]
      have hzset : Finset.univ.filter (fun z : V => vcol z = .z) = I0 := by ext z; simp [I0, hyp.hvcol_z]
      rw [hzset, ← ncard_neighborSet_eq_card_filter]; push_cast; ring
    rw [hsum1]; omega
  | q1w_cbu0 w c0 x =>
    simp only [sosValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', C4.beq_eq, C4.beq_eq_false] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalSosZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_q1w_nonneg_aux (fun a0 => vcol a0 = c0)
      (fun a0 a3 => 1 - 2 * b2i ((vcol a3).beq .a || decide (G.Adj a0 a3)))
      (fun a0 a1 => x.get (vcol a1) (decide (G.Adj a0 a1))) w hw ?_
    intro a0 ha0
    have hn : ¬ G.Adj u a0 := fun h => hc0 (ha0 ▸ (hyp.hvcol_a a0).mpr h)
    have hf : (Finset.univ.filter (fun z : V => ((vcol z).beq .a || decide (G.Adj a0 z)) = true) : Set V) =
        G.neighborSet u ∪ G.neighborSet a0 := by
      ext z; simp [Bool.or_eq_true, C4.beq_eq, hyp.hvcol_a, SimpleGraph.mem_neighborSet]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, b2i,
      sum_ite_int_eq_card, ← Set.ncard_coe_finset, hf]
    have := hyp.hCaseB u a0 hn; omega
  | q1w_cbv0 w c0 x =>
    simp only [sosValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', C4.beq_eq, C4.beq_eq_false] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalSosZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_q1w_nonneg_aux (fun a0 => vcol a0 = c0)
      (fun a0 a3 => 1 - 2 * b2i ((vcol a3).beq .b || decide (G.Adj a0 a3)))
      (fun a0 a1 => x.get (vcol a1) (decide (G.Adj a0 a1))) w hw ?_
    intro a0 ha0
    have hn : ¬ G.Adj v a0 := fun h => hc0 (ha0 ▸ (hyp.hvcol_b a0).mpr h)
    have hf : (Finset.univ.filter (fun z : V => ((vcol z).beq .b || decide (G.Adj a0 z)) = true) : Set V) =
        G.neighborSet v ∪ G.neighborSet a0 := by
      ext z; simp [Bool.or_eq_true, C4.beq_eq, hyp.hvcol_b, SimpleGraph.mem_neighborSet]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, b2i,
      sum_ite_int_eq_card, ← Set.ncard_coe_finset, hf]
    have := hyp.hCaseB v a0 hn; omega
  | q1w_heu0 w c0 x =>
    simp only [sosValidZ, Bool.and_eq_true, decide_eq_true_eq, C4.beq_eq] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalSosZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_q1w_nonneg_aux (fun a0 => vcol a0 = c0)
      (fun a0 a3 => if (vcol a3).beq .a || decide (G.Adj a0 a3) then 1 else -1)
      (fun a0 a1 => x.get (vcol a1) (decide (G.Adj a0 a1))) w hw ?_
    intro a0 ha0
    have hua0 : G.Adj u a0 := (hyp.hvcol_a a0).mp (ha0 ▸ hc0)
    let Nu := Finset.univ.filter (G.Adj u); let N0 := Finset.univ.filter (G.Adj a0)
    have hdisj : Disjoint Nu N0 := by
      rw [Finset.disjoint_left]; intro z hzu hz0
      exact not_adj_of_cliqueFree_three hyp.hTF hua0 (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hzu).2
    have hsep : ∀ a3 : V, (if (vcol a3).beq .a || decide (G.Adj a0 a3) then (1 : ℤ) else -1) =
        2 * b2i ((vcol a3).beq .a || decide (G.Adj a0 a3)) - 1 := fun a3 => by
      cases (vcol a3).beq .a <;> cases decide (G.Adj a0 a3) <;> simp [b2i]
    have hcard : (∑ a3 : V, b2i ((vcol a3).beq .a || decide (G.Adj a0 a3))) =
        ((G.neighborSet u).ncard + (G.neighborSet a0).ncard : ℤ) := by
      have hf : Finset.univ.filter (fun z : V => ((vcol z).beq .a || decide (G.Adj a0 z)) = true) = Nu ∪ N0 := by
        ext z; simp [Bool.or_eq_true, C4.beq_eq, hyp.hvcol_a, Nu, N0]
      simp only [b2i, sum_ite_int_eq_card, hf, Finset.card_union_of_disjoint hdisj,
        Nu, N0, ← ncard_neighborSet_eq_card_filter]; push_cast; rfl
    simp_rw [hsep, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := hyp.hsum_edge u a0 hua0; omega
  | q1w_hev0 w c0 x =>
    simp only [sosValidZ, Bool.and_eq_true, decide_eq_true_eq, C4.beq_eq] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalSosZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_q1w_nonneg_aux (fun a0 => vcol a0 = c0)
      (fun a0 a3 => if (vcol a3).beq .b || decide (G.Adj a0 a3) then 1 else -1)
      (fun a0 a1 => x.get (vcol a1) (decide (G.Adj a0 a1))) w hw ?_
    intro a0 ha0
    have hva0 : G.Adj v a0 := (hyp.hvcol_b a0).mp (ha0 ▸ hc0)
    let Nv := Finset.univ.filter (G.Adj v); let N0 := Finset.univ.filter (G.Adj a0)
    have hdisj : Disjoint Nv N0 := by
      rw [Finset.disjoint_left]; intro z hzv hz0
      exact not_adj_of_cliqueFree_three hyp.hTF hva0 (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hzv).2
    have hsep : ∀ a3 : V, (if (vcol a3).beq .b || decide (G.Adj a0 a3) then (1 : ℤ) else -1) =
        2 * b2i ((vcol a3).beq .b || decide (G.Adj a0 a3)) - 1 := fun a3 => by
      by_cases h1 : (vcol a3).beq .b = true <;> by_cases h2 : decide (G.Adj a0 a3) = true <;>
        simp [b2i, h1, h2]
    have hcard : (∑ a3 : V, b2i ((vcol a3).beq .b || decide (G.Adj a0 a3))) =
        ((G.neighborSet v).ncard + (G.neighborSet a0).ncard : ℤ) := by
      have hf : Finset.univ.filter (fun z : V => ((vcol z).beq .b || decide (G.Adj a0 z)) = true) = Nv ∪ N0 := by
        ext z; simp [Bool.or_eq_true, C4.beq_eq, hyp.hvcol_b, Nv, N0]
      simp only [b2i, sum_ite_int_eq_card, hf, Finset.card_union_of_disjoint hdisj,
        Nv, N0, ← ncard_neighborSet_eq_card_filter]; push_cast; rfl
    simp_rw [hsep, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := hyp.hsum_edge v a0 hva0; omega
  | q1w_maxnbr w c0 x =>
    simp only [sosValidZ, Bool.and_eq_true, decide_eq_true_eq, C4.beq_eq] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalSosZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_q1w_nonneg_aux (fun a0 => vcol a0 = c0)
      (fun a0 a3 => b2i ((vcol a3).beq .b) - b2i (decide (G.Adj a0 a3)))
      (fun a0 a1 => x.get (vcol a1) (decide (G.Adj a0 a1))) w hw ?_
    intro a0 ha0
    have hua0 : G.Adj u a0 := (hyp.hvcol_a a0).mp (ha0 ▸ hc0)
    simp only [b2i, C4.beq_eq, decide_eq_true_eq, Finset.sum_sub_distrib, sum_ite_int_eq_card]
    have hfb : Finset.univ.filter (fun z : V => vcol z = .b) = Finset.univ.filter (G.Adj v) := by
      ext z; simp [hyp.hvcol_b]
    have hf0 : Finset.univ.filter (fun z : V => G.Adj a0 z) = Finset.univ.filter (G.Adj a0) := by ext z; simp
    rw [hfb, hf0, ← ncard_neighborSet_eq_card_filter, ← ncard_neighborSet_eq_card_filter]
    have := hyp.hmaxnbr a0 hua0; omega
  | q1w_mindeg0 w c0 x =>
    simp only [sosValidZ, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', C4.beq_eq, C4.beq_eq_false] at hit
    rcases hit with ⟨hw, hc0⟩
    simp only [evalSosZ, Bool.and_eq_true, beq_iff_eq, and_assoc]
    refine sum_q1w_nonneg_aux (fun a0 => vcol a0 = c0)
      (fun a0 a3 => b2i (decide (G.Adj a0 a3)) - b2i ((vcol a3).beq .a))
      (fun a0 a1 => x.get (vcol a1) (decide (G.Adj a0 a1))) w hw ?_
    intro a0 ha0
    have ha0_pos : 0 < (G.neighborSet a0).ncard := by
      by_contra h0; have : (G.neighborSet a0).ncard = 0 := by omega
      exact hc0 (ha0 ▸ (hyp.hvcol_z a0).mpr this)
    simp only [b2i, C4.beq_eq, decide_eq_true_eq, Finset.sum_sub_distrib, sum_ite_int_eq_card]
    have hfa : Finset.univ.filter (fun z : V => vcol z = .a) = Finset.univ.filter (G.Adj u) := by
      ext z; simp [hyp.hvcol_a]
    have hf0 : Finset.univ.filter (fun z : V => G.Adj a0 z) = Finset.univ.filter (G.Adj a0) := by ext z; simp
    rw [hfa, hf0, ← ncard_neighborSet_eq_card_filter, ← ncard_neighborSet_eq_card_filter]
    have := hyp.hmindeg a0 ha0_pos; omega


private lemma certZ_refute {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (vcol : V → C4)
    (cfg : CertCfgZ) (lin : List LinItemZ) (sos : List SosItemZ)
    (hyp : CertHypZ G u v vcol cfg)
    (hvalid : certValidZ cfg lin sos = true)
    (hneg : allCanonsZ.all (fun g => isNegInt (symEvalZ (evalCertZ lin sos) g)) = true) :
    False := by
  have hlin_v : ∀ it ∈ lin, linValidZ cfg it = true := by
    simp only [certValidZ, Bool.and_eq_true, List.all_eq_true] at hvalid
    exact hvalid.1
  have hsos_v : ∀ it ∈ sos, sosValidZ it = true := by
    simp only [certValidZ, Bool.and_eq_true, List.all_eq_true] at hvalid
    exact hvalid.2
  have hlin_nn : 0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      (lin.map (fun it => evalLinZ it ⟨vcol a0, vcol a1, vcol a2, vcol a3,
        decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a0 a3),
        decide (G.Adj a1 a2), decide (G.Adj a1 a3), decide (G.Adj a2 a3)⟩)).sum := by
    have hswap : ∀ l : List LinItemZ,
        (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
          (l.map (fun it => evalLinZ it ⟨vcol a0, vcol a1, vcol a2, vcol a3,
            decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a0 a3),
            decide (G.Adj a1 a2), decide (G.Adj a1 a3), decide (G.Adj a2 a3)⟩)).sum) =
        (l.map (fun it => ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
          evalLinZ it ⟨vcol a0, vcol a1, vcol a2, vcol a3,
            decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a0 a3),
            decide (G.Adj a1 a2), decide (G.Adj a1 a3), decide (G.Adj a2 a3)⟩)).sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    rw [hswap]
    exact sum_foldl_nonneg lin _ fun it hit => sum_linItemZ_nonneg G u v vcol cfg hyp it (hlin_v it hit)
  have hsos_nn : 0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      (sos.map (fun it => evalSosZ it ⟨vcol a0, vcol a1, vcol a2, vcol a3,
        decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a0 a3),
        decide (G.Adj a1 a2), decide (G.Adj a1 a3), decide (G.Adj a2 a3)⟩)).sum := by
    have hswap : ∀ l : List SosItemZ,
        (∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
          (l.map (fun it => evalSosZ it ⟨vcol a0, vcol a1, vcol a2, vcol a3,
            decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a0 a3),
            decide (G.Adj a1 a2), decide (G.Adj a1 a3), decide (G.Adj a2 a3)⟩)).sum) =
        (l.map (fun it => ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
          evalSosZ it ⟨vcol a0, vcol a1, vcol a2, vcol a3,
            decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a0 a3),
            decide (G.Adj a1 a2), decide (G.Adj a1 a3), decide (G.Adj a2 a3)⟩)).sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    rw [hswap]
    exact sum_foldl_nonneg sos _ fun it hit => sum_sosItemZ_nonneg G u v vcol cfg hyp it (hsos_v it hit)
  have hsum : 0 ≤ ∑ a0 : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
      evalCertZ lin sos ⟨vcol a0, vcol a1, vcol a2, vcol a3,
        decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a0 a3),
        decide (G.Adj a1 a2), decide (G.Adj a1 a3), decide (G.Adj a2 a3)⟩ := by
    simp only [evalCertZ, Finset.sum_add_distrib]
    exact add_nonneg hlin_nn hsos_nn
  have hz_adj : ∀ x : V, vcol x = .z → ∀ y : V, ¬ G.Adj x y := by
    intro x hxz y hadj
    have hx0 := (hyp.hvcol_z x).mp hxz
    have hc : 0 < (G.neighborSet x).ncard := by
      rw [ncard_neighborSet_eq_card_filter]
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    omega
  have haa : ∀ x y : V, vcol x = .a → vcol y = .a → ¬ G.Adj x y := fun x y hx hy =>
    not_adj_of_common_nbr hyp.hTF ((hyp.hvcol_a x).mp hx) ((hyp.hvcol_a y).mp hy)
  have hbb : ∀ x y : V, vcol x = .b → vcol y = .b → ¬ G.Adj x y := fun x y hx hy =>
    not_adj_of_common_nbr hyp.hTF ((hyp.hvcol_b x).mp hx) ((hyp.hvcol_b y).mp hy)
  exact flagR4z_refute G hyp.hTF vcol hz_adj haa hbb (evalCertZ lin sos) hneg hsum
    (Fintype.card_pos_iff.mp hyp.hn_pos)

/- ### Fast bucketed evaluation and orbit verification -/

private structure C4BucketsZ (α : Type) where
  (a b r z : List α)

private def C4BucketsZ.get {α : Type} (bk : C4BucketsZ α) : C4 → List α
  | .a => bk.a | .b => bk.b | .r => bk.r | .z => bk.z

private def C4BucketsZ.all {α : Type} (bk : C4BucketsZ α) : List α :=
  bk.a ++ bk.b ++ bk.r ++ bk.z

private structure PairBucketsZ (α : Type) where
  (aa0 ab0 ab1 ar0 ar1 az0 ba0 ba1 bb0 br0 br1 bz0 ra0 ra1 rb0 rb1 rr0 rr1 rz0 za0 zb0 zr0 zz0 : List α)

private def PairBucketsZ.get {α : Type} (bk : PairBucketsZ α) : C4 → C4 → Bool → List α
  | .a, .a, false => bk.aa0
  | .a, .b, false => bk.ab0 | .a, .b, true => bk.ab1
  | .a, .r, false => bk.ar0 | .a, .r, true => bk.ar1
  | .a, .z, false => bk.az0
  | .b, .a, false => bk.ba0 | .b, .a, true => bk.ba1
  | .b, .b, false => bk.bb0
  | .b, .r, false => bk.br0 | .b, .r, true => bk.br1
  | .b, .z, false => bk.bz0
  | .r, .a, false => bk.ra0 | .r, .a, true => bk.ra1
  | .r, .b, false => bk.rb0 | .r, .b, true => bk.rb1
  | .r, .r, false => bk.rr0 | .r, .r, true => bk.rr1
  | .r, .z, false => bk.rz0
  | .z, .a, false => bk.za0
  | .z, .b, false => bk.zb0
  | .z, .r, false => bk.zr0
  | .z, .z, false => bk.zz0
  | _, _, _ => []

private def PairBucketsZ.entries {α : Type} (bk : PairBucketsZ α) : List ((C4 × C4 × Bool) × List α) := [
  ((.a, .a, false), bk.aa0),
  ((.a, .b, false), bk.ab0), ((.a, .b, true), bk.ab1),
  ((.a, .r, false), bk.ar0), ((.a, .r, true), bk.ar1),
  ((.a, .z, false), bk.az0),
  ((.b, .a, false), bk.ba0), ((.b, .a, true), bk.ba1),
  ((.b, .b, false), bk.bb0),
  ((.b, .r, false), bk.br0), ((.b, .r, true), bk.br1),
  ((.b, .z, false), bk.bz0),
  ((.r, .a, false), bk.ra0), ((.r, .a, true), bk.ra1),
  ((.r, .b, false), bk.rb0), ((.r, .b, true), bk.rb1),
  ((.r, .r, false), bk.rr0), ((.r, .r, true), bk.rr1),
  ((.r, .z, false), bk.rz0),
  ((.z, .a, false), bk.za0),
  ((.z, .b, false), bk.zb0),
  ((.z, .r, false), bk.zr0),
  ((.z, .z, false), bk.zz0)
]

private def PairBucketsZ.all {α : Type} (bk : PairBucketsZ α) : List α :=
  bk.entries.flatMap Prod.snd

private structure CertBucketsZ where
  linAny : List LinItemZ
  linC0 : C4BucketsZ LinItemZ
  linPair : PairBucketsZ LinItemZ
  sosAny : List SosItemZ
  sosC0 : C4BucketsZ SosItemZ
  sosPair : PairBucketsZ SosItemZ

private def CertBucketsZ.allLin (b : CertBucketsZ) : List LinItemZ :=
  b.linAny ++ b.linC0.all ++ b.linPair.all

private def CertBucketsZ.allSos (b : CertBucketsZ) : List SosItemZ :=
  b.sosAny ++ b.sosC0.all ++ b.sosPair.all

private def linAnyTag : LinItemZ → Bool
  | .fcut_10R_Az _ => true
  | .fcut_10R_Bz _ => true
  | _ => false

private def linC0Tag : LinItemZ → Option C4
  | .hcut_uv_z _ c0 => some c0
  | .hcut_vu_z _ c0 => some c0
  | .fcut_xR1_Az _ c0 => some c0
  | .fcut_xR1_Bz _ c0 => some c0
  | .fcut_ARx_z _ c0 => some c0
  | .fcut_BRx_z _ c0 => some c0
  | _ => none

private def linPairTag : LinItemZ → Option (C4 × C4 × Bool)
  | .e_lb _ c0 c1 e01 _ _ => some (c0, c1, e01)
  | .e_ub _ c0 c1 e01 _ _ => some (c0, c1, e01)
  | .R01 _ c0 c1 e01 => some (c0, c1, e01)
  | .Ru0 _ c0 c1 e01 => some (c0, c1, e01)
  | .Rv0 _ c0 c1 e01 => some (c0, c1, e01)
  | .eqAB_uv_z _ c0 c1 e01 => some (c0, c1, e01)
  | .eqAB_01_z _ c0 c1 e01 => some (c0, c1, e01)
  | .deg0_lb _ c0 c1 _ e01 _ _ _ _ => some (c0, c1, e01)
  | .deg0_ub_z _ c0 c1 _ e01 _ _ => some (c0, c1, e01)
  | .degu_lb _ c0 c1 _ e01 _ _ _ _ => some (c0, c1, e01)
  | .degu_ub _ c0 c1 _ e01 _ _ _ _ => some (c0, c1, e01)
  | .z_lb _ c0 c1 _ e01 _ _ _ _ => some (c0, c1, e01)
  | .ab_lb_uv _ c0 c1 _ e01 _ _ _ _ => some (c0, c1, e01)
  | .ab_ub_uv _ c0 c1 _ e01 _ _ _ _ => some (c0, c1, e01)
  | .ab_ub_01 _ c0 c1 _ e01 _ _ _ _ => some (c0, c1, e01)
  | .ab_ub_v0 _ c0 c1 _ e01 _ _ _ _ => some (c0, c1, e01)
  | .he_01 _ c0 c1 _ e01 _ _ _ _ => some (c0, c1, e01)
  | .cb_01 _ c0 c1 _ e01 _ _ => some (c0, c1, e01)
  | .cb_u0 _ c0 c1 _ e01 _ _ => some (c0, c1, e01)
  | .cb_v0 _ c0 c1 _ e01 _ _ => some (c0, c1, e01)
  | .mindeg0 _ c0 c1 _ e01 _ _ => some (c0, c1, e01)
  | .maxnbr _ c0 c1 _ e01 _ _ => some (c0, c1, e01)
  | _ => none

private def sosAnyTag : SosItemZ → Bool
  | .q0v _ _ => true
  | _ => false

private def sosC0Tag : SosItemZ → Option C4
  | .q1w_heuv _ c0 _ => some c0
  | .q1w_d0 _ c0 _ => some c0
  | .q1w_cbu0 _ c0 _ => some c0
  | .q1w_cbv0 _ c0 _ => some c0
  | .q1w_heu0 _ c0 _ => some c0
  | .q1w_hev0 _ c0 _ => some c0
  | .q1w_maxnbr _ c0 _ => some c0
  | .q1w_mindeg0 _ c0 _ => some c0
  | _ => none

private def sosPairTag : SosItemZ → Option (C4 × C4 × Bool)
  | .q2v _ c0 c1 e01 _ => some (c0, c1, e01)
  | _ => none

private def CertBucketsZ.ok (b : CertBucketsZ) : Bool :=
  b.linAny.all linAnyTag &&
  b.linC0.a.all (fun it => linC0Tag it == some .a) &&
  b.linC0.b.all (fun it => linC0Tag it == some .b) &&
  b.linC0.r.all (fun it => linC0Tag it == some .r) &&
  b.linC0.z.all (fun it => linC0Tag it == some .z) &&
  b.linPair.entries.all (fun pr => pr.2.all (fun it => linPairTag it == some pr.1)) &&
  b.sosAny.all sosAnyTag &&
  b.sosC0.a.all (fun it => sosC0Tag it == some .a) &&
  b.sosC0.b.all (fun it => sosC0Tag it == some .b) &&
  b.sosC0.r.all (fun it => sosC0Tag it == some .r) &&
  b.sosC0.z.all (fun it => sosC0Tag it == some .z) &&
  b.sosPair.entries.all (fun pr => pr.2.all (fun it => sosPairTag it == some pr.1))

private def evalBucketsFastZ (b : CertBucketsZ) (g : R4z) : Int :=
  (b.linAny.map (fun it => evalLinZ it g)).sum +
  ((b.linC0.get g.c0).map (fun it => evalLinZ it g)).sum +
  ((b.linPair.get g.c0 g.c1 g.e01).map (fun it => evalLinZ it g)).sum +
  (b.sosAny.map (fun it => evalSosZ it g)).sum +
  ((b.sosC0.get g.c0).map (fun it => evalSosZ it g)).sum +
  ((b.sosPair.get g.c0 g.c1 g.e01).map (fun it => evalSosZ it g)).sum

private lemma evalLinZ_c0_zero (it : LinItemZ) (g : R4z) (c : C4)
    (ht : linC0Tag it = some c) (hne : g.c0 ≠ c) : evalLinZ it g = 0 := by
  cases it <;> simp [linC0Tag] at ht <;> subst ht <;> simp [evalLinZ, hne]

private lemma evalLinZ_pair_zero (it : LinItemZ) (g : R4z) (pk : C4 × C4 × Bool)
    (ht : linPairTag it = some pk) (hne : (g.c0, g.c1, g.e01) ≠ pk) : evalLinZ it g = 0 := by
  have hb : ∀ (c0 c1 : C4) (e01 : Bool), (g.c0, g.c1, g.e01) ≠ (c0, c1, e01) →
      (g.c0 == c0 && g.c1 == c1 && g.e01 == e01) = false := by
    intro c0 c1 e01 h; rw [Bool.eq_false_iff]; intro hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact h (by rw [hm.1.1, hm.1.2, hm.2])
  cases it <;> simp [linPairTag] at ht <;> subst pk <;> simp [evalLinZ, hb _ _ _ hne]
  all_goals intros; simp_all

private lemma evalSosZ_c0_zero (it : SosItemZ) (g : R4z) (c : C4)
    (ht : sosC0Tag it = some c) (hne : g.c0 ≠ c) : evalSosZ it g = 0 := by
  cases it <;> simp [sosC0Tag] at ht <;> subst ht <;> simp [evalSosZ, hne]

private lemma evalSosZ_pair_zero (it : SosItemZ) (g : R4z) (pk : C4 × C4 × Bool)
    (ht : sosPairTag it = some pk) (hne : (g.c0, g.c1, g.e01) ≠ pk) : evalSosZ it g = 0 := by
  have hb : ∀ (c0 c1 : C4) (e01 : Bool), (g.c0, g.c1, g.e01) ≠ (c0, c1, e01) →
      (g.c0 == c0 && g.c1 == c1 && g.e01 == e01) = false := by
    intro c0 c1 e01 h; rw [Bool.eq_false_iff]; intro hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact h (by rw [hm.1.1, hm.1.2, hm.2])
  cases it <;> simp [sosPairTag] at ht <;> subst pk <;> simp [evalSosZ, hb _ _ _ hne]

private lemma list_sum_map_zero {α : Type} (xs : List α) (f : α → Int) (hz : ∀ x ∈ xs, f x = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [hz x (by simp), ih (fun y hy => hz y (by simp [hy]))]; simp

private lemma flatMap_entries_sum_eq {α β : Type} [DecidableEq β]
    (bs : List (β × List α)) (k0 : β) (f : α → Int) (tag : α → Option β)
    (hnodup : (bs.map Prod.fst).Nodup)
    (htag : ∀ pr ∈ bs, ∀ x ∈ pr.2, tag x = some pr.1)
    (hzero : ∀ x k, tag x = some k → k0 ≠ k → f x = 0) :
    ((bs.flatMap Prod.snd).map f).sum = ((bs.find? (fun pr => decide (pr.1 = k0))).elim [] Prod.snd |>.map f).sum := by
  induction bs with
  | nil => simp
  | cons pr rest ih =>
    rcases pr with ⟨k, xs⟩
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.find?_cons]
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hrest := ih hnodup.2 (fun q hq => htag q (by simp [hq]))
    by_cases hk : k = k0
    · subst hk
      simp only [decide_true, Option.elim_some]
      have hrest0 : ((rest.flatMap Prod.snd).map f).sum = 0 := by
        refine list_sum_map_zero _ f fun x hx => ?_
        obtain ⟨q, hq_mem, hx_q⟩ := List.mem_flatMap.mp hx
        have hq_ne : k ≠ q.1 := fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨q, hq_mem, rfl⟩)
        exact hzero x q.1 (htag q (by simp [hq_mem]) x hx_q) hq_ne
      rw [hrest0, add_zero]
    · simp only [decide_eq_false hk]
      have hk_ne : k0 ≠ k := fun heq => hk heq.symm
      have hxs0 : (xs.map f).sum = 0 :=
        list_sum_map_zero xs f fun x hx => hzero x k (htag (k, xs) (by simp) x hx) hk_ne
      rw [hxs0, zero_add, hrest]

private lemma pairBuckets_get_eq_find {α : Type} (bk : PairBucketsZ α) (c0 c1 : C4) (e01 : Bool) :
    ((bk.entries.find? (fun pr => decide (pr.1 = (c0, c1, e01)))).elim [] Prod.snd) = bk.get c0 c1 e01 := by
  cases c0 <;> cases c1 <;> cases e01 <;> rfl

private def pairKeysZ : List (C4 × C4 × Bool) := [
  (.a, .a, false), (.a, .b, false), (.a, .b, true), (.a, .r, false), (.a, .r, true), (.a, .z, false),
  (.b, .a, false), (.b, .a, true), (.b, .b, false), (.b, .r, false), (.b, .r, true), (.b, .z, false),
  (.r, .a, false), (.r, .a, true), (.r, .b, false), (.r, .b, true), (.r, .r, false), (.r, .r, true),
  (.r, .z, false), (.z, .a, false), (.z, .b, false), (.z, .r, false), (.z, .z, false)
]

private lemma pairKeysZ_nodup : pairKeysZ.Nodup := by decide +kernel

private lemma pairBuckets_keys_nodup {α : Type} (bk : PairBucketsZ α) :
    (bk.entries.map Prod.fst).Nodup := pairKeysZ_nodup

private lemma evalBucketsFastZ_eq (b : CertBucketsZ) (hok : b.ok = true) (g : R4z) :
    evalBucketsFastZ b g = evalCertZ b.allLin b.allSos g := by
  dsimp [CertBucketsZ.ok] at hok
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hla⟩, hlb⟩, hlr⟩, hlz⟩, hlp⟩, _⟩, hsa⟩, hsb⟩, hsr⟩, hsz⟩, hsp⟩
  have hc4 : ∀ (bk : C4BucketsZ LinItemZ),
      (∀ it ∈ bk.a, linC0Tag it = some .a) →
      (∀ it ∈ bk.b, linC0Tag it = some .b) →
      (∀ it ∈ bk.r, linC0Tag it = some .r) →
      (∀ it ∈ bk.z, linC0Tag it = some .z) →
      (bk.all.map (fun it => evalLinZ it g)).sum = ((bk.get g.c0).map (fun it => evalLinZ it g)).sum := by
    intro bk ha hb hr hz
    dsimp [C4BucketsZ.all]; simp only [List.map_append, List.sum_append]
    cases hgc : g.c0 <;> simp only [C4BucketsZ.get]
    · rw [list_sum_map_zero bk.b _ (fun it hit => evalLinZ_c0_zero it g .b (hb it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.r _ (fun it hit => evalLinZ_c0_zero it g .r (hr it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.z _ (fun it hit => evalLinZ_c0_zero it g .z (hz it hit) (by rw [hgc]; decide))]; ring
    · rw [list_sum_map_zero bk.a _ (fun it hit => evalLinZ_c0_zero it g .a (ha it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.r _ (fun it hit => evalLinZ_c0_zero it g .r (hr it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.z _ (fun it hit => evalLinZ_c0_zero it g .z (hz it hit) (by rw [hgc]; decide))]; ring
    · rw [list_sum_map_zero bk.a _ (fun it hit => evalLinZ_c0_zero it g .a (ha it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.b _ (fun it hit => evalLinZ_c0_zero it g .b (hb it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.z _ (fun it hit => evalLinZ_c0_zero it g .z (hz it hit) (by rw [hgc]; decide))]; ring
    · rw [list_sum_map_zero bk.a _ (fun it hit => evalLinZ_c0_zero it g .a (ha it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.b _ (fun it hit => evalLinZ_c0_zero it g .b (hb it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.r _ (fun it hit => evalLinZ_c0_zero it g .r (hr it hit) (by rw [hgc]; decide))]; ring
  have hc4s : ∀ (bk : C4BucketsZ SosItemZ),
      (∀ it ∈ bk.a, sosC0Tag it = some .a) →
      (∀ it ∈ bk.b, sosC0Tag it = some .b) →
      (∀ it ∈ bk.r, sosC0Tag it = some .r) →
      (∀ it ∈ bk.z, sosC0Tag it = some .z) →
      (bk.all.map (fun it => evalSosZ it g)).sum = ((bk.get g.c0).map (fun it => evalSosZ it g)).sum := by
    intro bk ha hb hr hz
    dsimp [C4BucketsZ.all]; simp only [List.map_append, List.sum_append]
    cases hgc : g.c0 <;> simp only [C4BucketsZ.get]
    · rw [list_sum_map_zero bk.b _ (fun it hit => evalSosZ_c0_zero it g .b (hb it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.r _ (fun it hit => evalSosZ_c0_zero it g .r (hr it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.z _ (fun it hit => evalSosZ_c0_zero it g .z (hz it hit) (by rw [hgc]; decide))]; ring
    · rw [list_sum_map_zero bk.a _ (fun it hit => evalSosZ_c0_zero it g .a (ha it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.r _ (fun it hit => evalSosZ_c0_zero it g .r (hr it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.z _ (fun it hit => evalSosZ_c0_zero it g .z (hz it hit) (by rw [hgc]; decide))]; ring
    · rw [list_sum_map_zero bk.a _ (fun it hit => evalSosZ_c0_zero it g .a (ha it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.b _ (fun it hit => evalSosZ_c0_zero it g .b (hb it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.z _ (fun it hit => evalSosZ_c0_zero it g .z (hz it hit) (by rw [hgc]; decide))]; ring
    · rw [list_sum_map_zero bk.a _ (fun it hit => evalSosZ_c0_zero it g .a (ha it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.b _ (fun it hit => evalSosZ_c0_zero it g .b (hb it hit) (by rw [hgc]; decide)),
          list_sum_map_zero bk.r _ (fun it hit => evalSosZ_c0_zero it g .r (hr it hit) (by rw [hgc]; decide))]; ring
  have hlp_eq : (b.linPair.all.map (fun it => evalLinZ it g)).sum =
      ((b.linPair.get g.c0 g.c1 g.e01).map (fun it => evalLinZ it g)).sum := by
    dsimp [PairBucketsZ.all]
    rw [flatMap_entries_sum_eq b.linPair.entries (g.c0, g.c1, g.e01) (fun it => evalLinZ it g) linPairTag
      (pairBuckets_keys_nodup _) (fun pr hpr it hit => hlp pr hpr it hit)
      (fun it k ht hne => evalLinZ_pair_zero it g k ht hne), pairBuckets_get_eq_find]
  have hsp_eq : (b.sosPair.all.map (fun it => evalSosZ it g)).sum =
      ((b.sosPair.get g.c0 g.c1 g.e01).map (fun it => evalSosZ it g)).sum := by
    dsimp [PairBucketsZ.all]
    rw [flatMap_entries_sum_eq b.sosPair.entries (g.c0, g.c1, g.e01) (fun it => evalSosZ it g) sosPairTag
      (pairBuckets_keys_nodup _) (fun pr hpr it hit => hsp pr hpr it hit)
      (fun it k ht hne => evalSosZ_pair_zero it g k ht hne), pairBuckets_get_eq_find]
  dsimp [evalCertZ, CertBucketsZ.allLin, CertBucketsZ.allSos, evalBucketsFastZ]
  simp only [List.map_append, List.sum_append]
  rw [hc4 b.linC0 hla hlb hlr hlz, hc4s b.sosC0 hsa hsb hsr hsz, hlp_eq, hsp_eq]; ring

private def insertSortedR4z (x : R4z) : List R4z → List R4z
  | [] => [x]
  | y :: ys => if r4zKey x ≤ r4zKey y then x :: y :: ys else y :: insertSortedR4z x ys

private lemma insertSortedR4z_perm (x : R4z) : ∀ l : List R4z, List.Perm (insertSortedR4z x l) (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertSortedR4z
    split_ifs
    · exact List.Perm.refl _
    · exact ((insertSortedR4z_perm x ys).cons y).trans (List.Perm.swap x y ys)

private def sortR4z : List R4z → List R4z
  | [] => []
  | x :: xs => insertSortedR4z x (sortR4z xs)

private lemma sortR4z_perm : ∀ l : List R4z, List.Perm (sortR4z l) l
  | [] => List.Perm.refl _
  | x :: xs => (insertSortedR4z_perm x (sortR4z xs)).trans ((sortR4z_perm xs).cons x)

private def rleAux (cur : R4z) (cnt : Nat) : List R4z → List (R4z × Nat)
  | [] => [(cur, cnt)]
  | x :: xs => if x == cur then rleAux cur (cnt + 1) xs else (cur, cnt) :: rleAux x 1 xs

private lemma rleAux_sum (f : R4z → Int) (cur : R4z) (cnt : Nat) : ∀ l : List R4z,
    ((rleAux cur cnt l).map (fun p => (p.2 : Int) * f p.1)).sum = (cnt : Int) * f cur + (l.map f).sum
  | [] => by simp [rleAux]
  | x :: xs => by
    unfold rleAux
    split_ifs with hx
    · have hxeq : x = cur := beq_iff_eq.mp hx
      subst hxeq
      rw [rleAux_sum f x (cnt + 1) xs]
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      try ring
    · simp only [List.map_cons, List.sum_cons, rleAux_sum f x 1 xs, Nat.cast_one, one_mul]
      try ring

private def rleR4z : List R4z → List (R4z × Nat)
  | [] => []
  | x :: xs => rleAux x 1 xs

private lemma rleR4z_sum (f : R4z → Int) : ∀ l : List R4z,
    ((rleR4z l).map (fun p => (p.2 : Int) * f p.1)).sum = (l.map f).sum
  | [] => by simp [rleR4z]
  | x :: xs => by
    simp only [rleR4z, rleAux_sum f x 1 xs, List.map_cons, List.sum_cons, Nat.cast_one, one_mul]

private def canonOrbitOf (g : R4z) : List (R4z × Nat) :=
  rleR4z (sortR4z (allPerm4.map (fun σ => applyPerm4 σ g)))

private def symEvalOrbitZ (f : R4z → Int) (orb : List (R4z × Nat)) : Int :=
  (orb.map (fun p => (p.2 : Int) * f p.1)).sum

private lemma symEvalZ_eq_canonOrbitOf (f : R4z → Int) (g : R4z) :
    symEvalZ f g = symEvalOrbitZ f (canonOrbitOf g) := by
  unfold symEvalZ symEvalOrbitZ canonOrbitOf
  rw [rleR4z_sum f]
  exact ((sortR4z_perm (allPerm4.map (fun σ => applyPerm4 σ g))).map f).sum_eq.symm

private def allCanonOrbitsZ_c0 : List (List (R4z × ℕ)) := [
[(⟨.a, .a, .a, .a,bf, bf, bf, bf, bf, bf⟩,24)],
[(⟨.a, .a, .a, .b,bf, bf, bf, bf, bf, bf⟩,6),(⟨.a, .a, .b, .a,bf, bf, bf, bf, bf, bf⟩,6),(⟨.a, .b, .a, .a,bf, bf, bf, bf, bf, bf⟩,6),(⟨.b, .a, .a, .a,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.a, .a, .a, .b,bf, bf, bt, bf, bf, bf⟩,2),(⟨.a, .a, .a, .b,bf, bf, bf, bf, bt, bf⟩,2),(⟨.a, .a, .a, .b,bf, bf, bf, bf, bf, bt⟩,2),(⟨.a, .a, .b, .a,bf, bt, bf, bf, bf, bf⟩,2),(⟨.a, .a, .b, .a,bf, bf, bf, bt, bf, bf⟩,2),(⟨.a, .a, .b, .a,bf, bf, bf, bf, bf, bt⟩,2),(⟨.a, .b, .a, .a,bt, bf, bf, bf, bf, bf⟩,2),(⟨.a, .b, .a, .a,bf, bf, bf, bt, bf, bf⟩,2),(⟨.a, .b, .a, .a,bf, bf, bf, bf, bt, bf⟩,2),(⟨.b, .a, .a, .a,bt, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .a, .a,bf, bt, bf, bf, bf, bf⟩,2),(⟨.b, .a, .a, .a,bf, bf, bt, bf, bf, bf⟩,2)],
[(⟨.a, .a, .a, .b,bf, bf, bt, bf, bt, bf⟩,2),(⟨.a, .a, .a, .b,bf, bf, bt, bf, bf, bt⟩,2),(⟨.a, .a, .a, .b,bf, bf, bf, bf, bt, bt⟩,2),(⟨.a, .a, .b, .a,bf, bt, bf, bt, bf, bf⟩,2),(⟨.a, .a, .b, .a,bf, bt, bf, bf, bf, bt⟩,2),(⟨.a, .a, .b, .a,bf, bf, bf, bt, bf, bt⟩,2),(⟨.a, .b, .a, .a,bt, bf, bf, bt, bf, bf⟩,2),(⟨.a, .b, .a, .a,bt, bf, bf, bf, bt, bf⟩,2),(⟨.a, .b, .a, .a,bf, bf, bf, bt, bt, bf⟩,2),(⟨.b, .a, .a, .a,bt, bt, bf, bf, bf, bf⟩,2),(⟨.b, .a, .a, .a,bt, bf, bt, bf, bf, bf⟩,2),(⟨.b, .a, .a, .a,bf, bt, bt, bf, bf, bf⟩,2)],
[(⟨.a, .a, .a, .b,bf, bf, bt, bf, bt, bt⟩,6),(⟨.a, .a, .b, .a,bf, bt, bf, bt, bf, bt⟩,6),(⟨.a, .b, .a, .a,bt, bf, bf, bt, bt, bf⟩,6),(⟨.b, .a, .a, .a,bt, bt, bt, bf, bf, bf⟩,6)],
[(⟨.a, .a, .a, .r,bf, bf, bf, bf, bf, bf⟩,6),(⟨.a, .a, .r, .a,bf, bf, bf, bf, bf, bf⟩,6),(⟨.a, .r, .a, .a,bf, bf, bf, bf, bf, bf⟩,6),(⟨.r, .a, .a, .a,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.a, .a, .a, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.a, .a, .a, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.a, .a, .a, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.a, .a, .r, .a,bf, bt, bf, bf, bf, bf⟩,2),(⟨.a, .a, .r, .a,bf, bf, bf, bt, bf, bf⟩,2),(⟨.a, .a, .r, .a,bf, bf, bf, bf, bf, bt⟩,2),(⟨.a, .r, .a, .a,bt, bf, bf, bf, bf, bf⟩,2),(⟨.a, .r, .a, .a,bf, bf, bf, bt, bf, bf⟩,2),(⟨.a, .r, .a, .a,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .a, .a, .a,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .a, .a,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .a, .a, .a,bf, bf, bt, bf, bf, bf⟩,2)],
[(⟨.a, .a, .a, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.a, .a, .a, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.a, .a, .a, .r,bf, bf, bf, bf, bt, bt⟩,2),(⟨.a, .a, .r, .a,bf, bt, bf, bt, bf, bf⟩,2),(⟨.a, .a, .r, .a,bf, bt, bf, bf, bf, bt⟩,2),(⟨.a, .a, .r, .a,bf, bf, bf, bt, bf, bt⟩,2),(⟨.a, .r, .a, .a,bt, bf, bf, bt, bf, bf⟩,2),(⟨.a, .r, .a, .a,bt, bf, bf, bf, bt, bf⟩,2),(⟨.a, .r, .a, .a,bf, bf, bf, bt, bt, bf⟩,2),(⟨.r, .a, .a, .a,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .a, .a, .a,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .a, .a, .a,bf, bt, bt, bf, bf, bf⟩,2)],
[(⟨.a, .a, .a, .r,bf, bf, bt, bf, bt, bt⟩,6),(⟨.a, .a, .r, .a,bf, bt, bf, bt, bf, bt⟩,6),(⟨.a, .r, .a, .a,bt, bf, bf, bt, bt, bf⟩,6),(⟨.r, .a, .a, .a,bt, bt, bt, bf, bf, bf⟩,6)],
[(⟨.a, .a, .a, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.a, .a, .z, .a,bf, bf, bf, bf, bf, bf⟩,6),(⟨.a, .z, .a, .a,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .a, .a, .a,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.a, .a, .b, .b,bf, bf, bf, bf, bf, bf⟩,4),(⟨.a, .b, .a, .b,bf, bf, bf, bf, bf, bf⟩,4),(⟨.a, .b, .b, .a,bf, bf, bf, bf, bf, bf⟩,4),(⟨.b, .a, .a, .b,bf, bf, bf, bf, bf, bf⟩,4),(⟨.b, .a, .b, .a,bf, bf, bf, bf, bf, bf⟩,4),(⟨.b, .b, .a, .a,bf, bf, bf, bf, bf, bf⟩,4)],
[(⟨.a, .a, .b, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .a, .b, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .a, .b, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .a, .b, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .b, .a, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .a, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .b, .a, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .b, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.a, .b, .b, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .b, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .b, .b, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .b, .b, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .a, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .a, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .a, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .a, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .b, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .b, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .a, .b, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .a, .b, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .b, .a, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .b, .a, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .b, .a, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .b, .a, .a,bf, bf, bf, bf, bt, bf⟩,1)],
[(⟨.a, .a, .b, .b,bf, bt, bt, bf, bf, bf⟩,2),(⟨.a, .a, .b, .b,bf, bf, bf, bt, bt, bf⟩,2),(⟨.a, .b, .a, .b,bt, bf, bt, bf, bf, bf⟩,2),(⟨.a, .b, .a, .b,bf, bf, bf, bt, bf, bt⟩,2),(⟨.a, .b, .b, .a,bt, bt, bf, bf, bf, bf⟩,2),(⟨.a, .b, .b, .a,bf, bf, bf, bf, bt, bt⟩,2),(⟨.b, .a, .a, .b,bt, bf, bf, bf, bt, bf⟩,2),(⟨.b, .a, .a, .b,bf, bt, bf, bf, bf, bt⟩,2),(⟨.b, .a, .b, .a,bt, bf, bf, bt, bf, bf⟩,2),(⟨.b, .a, .b, .a,bf, bf, bt, bf, bf, bt⟩,2),(⟨.b, .b, .a, .a,bf, bt, bf, bt, bf, bf⟩,2),(⟨.b, .b, .a, .a,bf, bf, bt, bf, bt, bf⟩,2)],
[(⟨.a, .a, .b, .b,bf, bt, bf, bt, bf, bf⟩,2),(⟨.a, .a, .b, .b,bf, bf, bt, bf, bt, bf⟩,2),(⟨.a, .b, .a, .b,bt, bf, bf, bt, bf, bf⟩,2),(⟨.a, .b, .a, .b,bf, bf, bt, bf, bf, bt⟩,2),(⟨.a, .b, .b, .a,bt, bf, bf, bf, bt, bf⟩,2),(⟨.a, .b, .b, .a,bf, bt, bf, bf, bf, bt⟩,2),(⟨.b, .a, .a, .b,bt, bt, bf, bf, bf, bf⟩,2),(⟨.b, .a, .a, .b,bf, bf, bf, bf, bt, bt⟩,2),(⟨.b, .a, .b, .a,bt, bf, bt, bf, bf, bf⟩,2),(⟨.b, .a, .b, .a,bf, bf, bf, bt, bf, bt⟩,2),(⟨.b, .b, .a, .a,bf, bt, bt, bf, bf, bf⟩,2),(⟨.b, .b, .a, .a,bf, bf, bf, bt, bt, bf⟩,2)],
[(⟨.a, .a, .b, .b,bf, bf, bt, bt, bf, bf⟩,2),(⟨.a, .a, .b, .b,bf, bt, bf, bf, bt, bf⟩,2),(⟨.a, .b, .a, .b,bf, bf, bt, bt, bf, bf⟩,2),(⟨.a, .b, .a, .b,bt, bf, bf, bf, bf, bt⟩,2),(⟨.a, .b, .b, .a,bf, bt, bf, bf, bt, bf⟩,2),(⟨.a, .b, .b, .a,bt, bf, bf, bf, bf, bt⟩,2),(⟨.b, .a, .a, .b,bf, bt, bf, bf, bt, bf⟩,2),(⟨.b, .a, .a, .b,bt, bf, bf, bf, bf, bt⟩,2),(⟨.b, .a, .b, .a,bf, bf, bt, bt, bf, bf⟩,2),(⟨.b, .a, .b, .a,bt, bf, bf, bf, bf, bt⟩,2),(⟨.b, .b, .a, .a,bf, bf, bt, bt, bf, bf⟩,2),(⟨.b, .b, .a, .a,bf, bt, bf, bf, bt, bf⟩,2)],
[(⟨.a, .a, .b, .b,bf, bt, bt, bt, bf, bf⟩,1),(⟨.a, .a, .b, .b,bf, bt, bt, bf, bt, bf⟩,1),(⟨.a, .a, .b, .b,bf, bt, bf, bt, bt, bf⟩,1),(⟨.a, .a, .b, .b,bf, bf, bt, bt, bt, bf⟩,1),(⟨.a, .b, .a, .b,bt, bf, bt, bt, bf, bf⟩,1),(⟨.a, .b, .a, .b,bt, bf, bt, bf, bf, bt⟩,1),(⟨.a, .b, .a, .b,bt, bf, bf, bt, bf, bt⟩,1),(⟨.a, .b, .a, .b,bf, bf, bt, bt, bf, bt⟩,1),(⟨.a, .b, .b, .a,bt, bt, bf, bf, bt, bf⟩,1),(⟨.a, .b, .b, .a,bt, bt, bf, bf, bf, bt⟩,1),(⟨.a, .b, .b, .a,bt, bf, bf, bf, bt, bt⟩,1),(⟨.a, .b, .b, .a,bf, bt, bf, bf, bt, bt⟩,1),(⟨.b, .a, .a, .b,bt, bt, bf, bf, bt, bf⟩,1),(⟨.b, .a, .a, .b,bt, bt, bf, bf, bf, bt⟩,1),(⟨.b, .a, .a, .b,bt, bf, bf, bf, bt, bt⟩,1),(⟨.b, .a, .a, .b,bf, bt, bf, bf, bt, bt⟩,1),(⟨.b, .a, .b, .a,bt, bf, bt, bt, bf, bf⟩,1),(⟨.b, .a, .b, .a,bt, bf, bt, bf, bf, bt⟩,1),(⟨.b, .a, .b, .a,bt, bf, bf, bt, bf, bt⟩,1),(⟨.b, .a, .b, .a,bf, bf, bt, bt, bf, bt⟩,1),(⟨.b, .b, .a, .a,bf, bt, bt, bt, bf, bf⟩,1),(⟨.b, .b, .a, .a,bf, bt, bt, bf, bt, bf⟩,1),(⟨.b, .b, .a, .a,bf, bt, bf, bt, bt, bf⟩,1),(⟨.b, .b, .a, .a,bf, bf, bt, bt, bt, bf⟩,1)]
]
private def allCanonOrbitsZ_c1 : List (List (R4z × ℕ)) := [
[(⟨.a, .a, .b, .b,bf, bt, bt, bt, bt, bf⟩,4),(⟨.a, .b, .a, .b,bt, bf, bt, bt, bf, bt⟩,4),(⟨.a, .b, .b, .a,bt, bt, bf, bf, bt, bt⟩,4),(⟨.b, .a, .a, .b,bt, bt, bf, bf, bt, bt⟩,4),(⟨.b, .a, .b, .a,bt, bf, bt, bt, bf, bt⟩,4),(⟨.b, .b, .a, .a,bf, bt, bt, bt, bt, bf⟩,4)],
[(⟨.a, .a, .b, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .a, .r, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .b, .a, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .b, .r, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .r, .a, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .r, .b, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .a, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .r, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .r, .a, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .a, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .b, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .a, .a,bf, bf, bf, bf, bf, bf⟩,2)],
[(⟨.a, .a, .b, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .a, .b, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .a, .r, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .a, .r, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .b, .a, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .a, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .b, .r, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .r, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .a, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .r, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.a, .r, .b, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .r, .b, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .a, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .a, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .r, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .r, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .r, .a, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .r, .a, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .a, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .a, .b, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .b, .a, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .b, .a, .a,bf, bf, bf, bf, bt, bf⟩,1)],
[(⟨.a, .a, .b, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .a, .b, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .a, .r, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .a, .r, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .b, .a, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .b, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.a, .b, .r, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .b, .r, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.a, .r, .a, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .a, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .b, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .b, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .a, .a, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .a, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .a, .r, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .r, .a, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .a, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .a, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .b, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .b, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .a, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .a, .a,bf, bf, bt, bf, bf, bf⟩,1)],
[(⟨.a, .a, .b, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.a, .a, .b, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.a, .a, .r, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.a, .a, .r, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.a, .b, .a, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.a, .b, .a, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.a, .b, .r, .a,bt, bt, bf, bf, bf, bf⟩,1),(⟨.a, .b, .r, .a,bf, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .a, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.a, .r, .a, .b,bf, bf, bf, bt, bf, bt⟩,1),(⟨.a, .r, .b, .a,bt, bt, bf, bf, bf, bf⟩,1),(⟨.a, .r, .b, .a,bf, bf, bf, bf, bt, bt⟩,1),(⟨.b, .a, .a, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .a, .a, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .a,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .a, .r, .a,bf, bf, bt, bf, bf, bt⟩,1),(⟨.b, .r, .a, .a,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .r, .a, .a,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .a,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .a, .b, .a,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .a, .a,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .b, .a, .a,bf, bf, bt, bf, bt, bf⟩,1)],
[(⟨.a, .a, .b, .r,bf, bt, bf, bt, bf, bf⟩,2),(⟨.a, .a, .r, .b,bf, bf, bt, bf, bt, bf⟩,2),(⟨.a, .b, .a, .r,bt, bf, bf, bt, bf, bf⟩,2),(⟨.a, .b, .r, .a,bt, bf, bf, bf, bt, bf⟩,2),(⟨.a, .r, .a, .b,bf, bf, bt, bf, bf, bt⟩,2),(⟨.a, .r, .b, .a,bf, bt, bf, bf, bf, bt⟩,2),(⟨.b, .a, .a, .r,bt, bt, bf, bf, bf, bf⟩,2),(⟨.b, .a, .r, .a,bt, bf, bt, bf, bf, bf⟩,2),(⟨.b, .r, .a, .a,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .a, .a, .b,bf, bf, bf, bf, bt, bt⟩,2),(⟨.r, .a, .b, .a,bf, bf, bf, bt, bf, bt⟩,2),(⟨.r, .b, .a, .a,bf, bf, bf, bt, bt, bf⟩,2)],
[(⟨.a, .a, .b, .r,bf, bf, bt, bt, bf, bf⟩,1),(⟨.a, .a, .b, .r,bf, bt, bf, bf, bt, bf⟩,1),(⟨.a, .a, .r, .b,bf, bf, bt, bt, bf, bf⟩,1),(⟨.a, .a, .r, .b,bf, bt, bf, bf, bt, bf⟩,1),(⟨.a, .b, .a, .r,bf, bf, bt, bt, bf, bf⟩,1),(⟨.a, .b, .a, .r,bt, bf, bf, bf, bf, bt⟩,1),(⟨.a, .b, .r, .a,bf, bt, bf, bf, bt, bf⟩,1),(⟨.a, .b, .r, .a,bt, bf, bf, bf, bf, bt⟩,1),(⟨.a, .r, .a, .b,bf, bf, bt, bt, bf, bf⟩,1),(⟨.a, .r, .a, .b,bt, bf, bf, bf, bf, bt⟩,1),(⟨.a, .r, .b, .a,bf, bt, bf, bf, bt, bf⟩,1),(⟨.a, .r, .b, .a,bt, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .a, .r,bf, bt, bf, bf, bt, bf⟩,1),(⟨.b, .a, .a, .r,bt, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .a,bf, bf, bt, bt, bf, bf⟩,1),(⟨.b, .a, .r, .a,bt, bf, bf, bf, bf, bt⟩,1),(⟨.b, .r, .a, .a,bf, bf, bt, bt, bf, bf⟩,1),(⟨.b, .r, .a, .a,bf, bt, bf, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bf, bt, bf, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bt, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .a,bf, bf, bt, bt, bf, bf⟩,1),(⟨.r, .a, .b, .a,bt, bf, bf, bf, bf, bt⟩,1),(⟨.r, .b, .a, .a,bf, bf, bt, bt, bf, bf⟩,1),(⟨.r, .b, .a, .a,bf, bt, bf, bf, bt, bf⟩,1)],
[(⟨.a, .a, .b, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.a, .a, .b, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.a, .a, .r, .b,bf, bt, bt, bf, bt, bf⟩,1),(⟨.a, .a, .r, .b,bf, bf, bt, bt, bt, bf⟩,1),(⟨.a, .b, .a, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.a, .b, .a, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.a, .b, .r, .a,bt, bt, bf, bf, bt, bf⟩,1),(⟨.a, .b, .r, .a,bt, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .a, .b,bt, bf, bt, bf, bf, bt⟩,1),(⟨.a, .r, .a, .b,bf, bf, bt, bt, bf, bt⟩,1),(⟨.a, .r, .b, .a,bt, bt, bf, bf, bf, bt⟩,1),(⟨.a, .r, .b, .a,bf, bt, bf, bf, bt, bt⟩,1),(⟨.b, .a, .a, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.b, .a, .a, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .a,bt, bf, bt, bt, bf, bf⟩,1),(⟨.b, .a, .r, .a,bt, bf, bt, bf, bf, bt⟩,1),(⟨.b, .r, .a, .a,bf, bt, bt, bt, bf, bf⟩,1),(⟨.b, .r, .a, .a,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .a, .a, .b,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .a, .b, .a,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .a, .b, .a,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .b, .a, .a,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .b, .a, .a,bf, bf, bt, bt, bt, bf⟩,1)],
[(⟨.a, .a, .b, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.a, .a, .r, .b,bf, bt, bf, bt, bf, bf⟩,2),(⟨.a, .b, .a, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.a, .b, .r, .a,bf, bt, bf, bf, bf, bt⟩,2),(⟨.a, .r, .a, .b,bt, bf, bf, bt, bf, bf⟩,2),(⟨.a, .r, .b, .a,bt, bf, bf, bf, bt, bf⟩,2),(⟨.b, .a, .a, .r,bf, bf, bf, bf, bt, bt⟩,2),(⟨.b, .a, .r, .a,bf, bf, bf, bt, bf, bt⟩,2),(⟨.b, .r, .a, .a,bf, bf, bf, bt, bt, bf⟩,2),(⟨.r, .a, .a, .b,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .a, .b, .a,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .b, .a, .a,bf, bt, bt, bf, bf, bf⟩,2)],
[(⟨.a, .a, .b, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.a, .a, .b, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.a, .a, .r, .b,bf, bt, bt, bt, bf, bf⟩,1),(⟨.a, .a, .r, .b,bf, bt, bf, bt, bt, bf⟩,1),(⟨.a, .b, .a, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.a, .b, .a, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.a, .b, .r, .a,bt, bt, bf, bf, bf, bt⟩,1),(⟨.a, .b, .r, .a,bf, bt, bf, bf, bt, bt⟩,1),(⟨.a, .r, .a, .b,bt, bf, bt, bt, bf, bf⟩,1),(⟨.a, .r, .a, .b,bt, bf, bf, bt, bf, bt⟩,1),(⟨.a, .r, .b, .a,bt, bt, bf, bf, bt, bf⟩,1),(⟨.a, .r, .b, .a,bt, bf, bf, bf, bt, bt⟩,1),(⟨.b, .a, .a, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.b, .a, .a, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.b, .a, .r, .a,bt, bf, bf, bt, bf, bt⟩,1),(⟨.b, .a, .r, .a,bf, bf, bt, bt, bf, bt⟩,1),(⟨.b, .r, .a, .a,bf, bt, bf, bt, bt, bf⟩,1),(⟨.b, .r, .a, .a,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .a, .a, .b,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .a,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .a, .b, .a,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .a, .a,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .b, .a, .a,bf, bt, bt, bf, bt, bf⟩,1)],
[(⟨.a, .a, .b, .r,bf, bt, bt, bt, bt, bf⟩,2),(⟨.a, .a, .r, .b,bf, bt, bt, bt, bt, bf⟩,2),(⟨.a, .b, .a, .r,bt, bf, bt, bt, bf, bt⟩,2),(⟨.a, .b, .r, .a,bt, bt, bf, bf, bt, bt⟩,2),(⟨.a, .r, .a, .b,bt, bf, bt, bt, bf, bt⟩,2),(⟨.a, .r, .b, .a,bt, bt, bf, bf, bt, bt⟩,2),(⟨.b, .a, .a, .r,bt, bt, bf, bf, bt, bt⟩,2),(⟨.b, .a, .r, .a,bt, bf, bt, bt, bf, bt⟩,2),(⟨.b, .r, .a, .a,bf, bt, bt, bt, bt, bf⟩,2),(⟨.r, .a, .a, .b,bt, bt, bf, bf, bt, bt⟩,2),(⟨.r, .a, .b, .a,bt, bf, bt, bt, bf, bt⟩,2),(⟨.r, .b, .a, .a,bf, bt, bt, bt, bt, bf⟩,2)],
[(⟨.a, .a, .b, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.a, .a, .r, .b,bf, bf, bf, bf, bf, bt⟩,2),(⟨.a, .b, .a, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.a, .b, .r, .a,bf, bf, bf, bt, bf, bf⟩,2),(⟨.a, .r, .a, .b,bf, bf, bf, bf, bt, bf⟩,2),(⟨.a, .r, .b, .a,bf, bf, bf, bt, bf, bf⟩,2),(⟨.b, .a, .a, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.b, .a, .r, .a,bf, bt, bf, bf, bf, bf⟩,2),(⟨.b, .r, .a, .a,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .a, .b,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .a, .b, .a,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .b, .a, .a,bt, bf, bf, bf, bf, bf⟩,2)],
[(⟨.a, .a, .b, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.a, .a, .b, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.a, .a, .r, .b,bf, bf, bt, bf, bf, bt⟩,1),(⟨.a, .a, .r, .b,bf, bf, bf, bf, bt, bt⟩,1),(⟨.a, .b, .a, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.a, .b, .a, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.a, .b, .r, .a,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .b, .r, .a,bf, bf, bf, bt, bt, bf⟩,1),(⟨.a, .r, .a, .b,bf, bf, bt, bf, bt, bf⟩,1),(⟨.a, .r, .a, .b,bf, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .b, .a,bf, bt, bf, bt, bf, bf⟩,1),(⟨.a, .r, .b, .a,bf, bf, bf, bt, bf, bt⟩,1),(⟨.b, .a, .a, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.b, .a, .a, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.b, .a, .r, .a,bt, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .r, .a,bf, bt, bt, bf, bf, bf⟩,1),(⟨.b, .r, .a, .a,bt, bt, bf, bf, bf, bf⟩,1),(⟨.b, .r, .a, .a,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .a, .b,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .b, .a,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .a, .b, .a,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .b, .a, .a,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .b, .a, .a,bt, bf, bf, bf, bt, bf⟩,1)],
[(⟨.a, .a, .b, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.a, .a, .b, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.a, .a, .r, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.a, .a, .r, .b,bf, bf, bf, bt, bf, bt⟩,1),(⟨.a, .b, .a, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.a, .b, .a, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.a, .b, .r, .a,bf, bt, bf, bt, bf, bf⟩,1),(⟨.a, .b, .r, .a,bf, bf, bf, bt, bf, bt⟩,1),(⟨.a, .r, .a, .b,bt, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .a, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.a, .r, .b, .a,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .b, .a,bf, bf, bf, bt, bt, bf⟩,1),(⟨.b, .a, .a, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .a, .a, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.b, .a, .r, .a,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .a, .r, .a,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .r, .a, .a,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .a, .a,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .a, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .a, .b, .a,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .b, .a,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .b, .a, .a,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .a, .a,bt, bf, bt, bf, bf, bf⟩,1)],
[(⟨.a, .a, .b, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.a, .a, .r, .b,bf, bf, bt, bf, bt, bt⟩,2),(⟨.a, .b, .a, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.a, .b, .r, .a,bt, bf, bf, bt, bt, bf⟩,2),(⟨.a, .r, .a, .b,bf, bf, bt, bf, bt, bt⟩,2),(⟨.a, .r, .b, .a,bf, bt, bf, bt, bf, bt⟩,2),(⟨.b, .a, .a, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.b, .a, .r, .a,bt, bt, bt, bf, bf, bf⟩,2),(⟨.b, .r, .a, .a,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .a, .a, .b,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .a, .b, .a,bf, bt, bf, bt, bf, bt⟩,2),(⟨.r, .b, .a, .a,bt, bf, bf, bt, bt, bf⟩,2)]
]
private def allCanonOrbitsZ_c2 : List (List (R4z × ℕ)) := [
[(⟨.a, .a, .b, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.a, .a, .b, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.a, .a, .r, .b,bf, bf, bt, bt, bf, bt⟩,1),(⟨.a, .a, .r, .b,bf, bt, bf, bf, bt, bt⟩,1),(⟨.a, .b, .a, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.a, .b, .a, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.a, .b, .r, .a,bf, bt, bf, bt, bt, bf⟩,1),(⟨.a, .b, .r, .a,bt, bf, bf, bt, bf, bt⟩,1),(⟨.a, .r, .a, .b,bf, bf, bt, bt, bt, bf⟩,1),(⟨.a, .r, .a, .b,bt, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .b, .a,bf, bt, bf, bt, bt, bf⟩,1),(⟨.a, .r, .b, .a,bt, bf, bf, bt, bf, bt⟩,1),(⟨.b, .a, .a, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.b, .a, .a, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.b, .a, .r, .a,bf, bt, bt, bt, bf, bf⟩,1),(⟨.b, .a, .r, .a,bt, bt, bf, bf, bf, bt⟩,1),(⟨.b, .r, .a, .a,bt, bf, bt, bt, bf, bf⟩,1),(⟨.b, .r, .a, .a,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .a, .a, .b,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .b, .a,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .a, .b, .a,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .b, .a, .a,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .b, .a, .a,bt, bt, bf, bf, bt, bf⟩,1)],
[(⟨.a, .a, .b, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.a, .a, .r, .b,bf, bt, bf, bt, bf, bt⟩,2),(⟨.a, .b, .a, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.a, .b, .r, .a,bf, bt, bf, bt, bf, bt⟩,2),(⟨.a, .r, .a, .b,bt, bf, bf, bt, bt, bf⟩,2),(⟨.a, .r, .b, .a,bt, bf, bf, bt, bt, bf⟩,2),(⟨.b, .a, .a, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.b, .a, .r, .a,bf, bt, bf, bt, bf, bt⟩,2),(⟨.b, .r, .a, .a,bt, bf, bf, bt, bt, bf⟩,2),(⟨.r, .a, .a, .b,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .a, .b, .a,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .b, .a, .a,bt, bt, bt, bf, bf, bf⟩,2)],
[(⟨.a, .a, .b, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .a, .z, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .b, .a, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .b, .z, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .a, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .b, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .a, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .z, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .a, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .a, .a, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .a, .b, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .b, .a, .a,bf, bf, bf, bf, bf, bf⟩,2)],
[(⟨.a, .a, .b, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .a, .b, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .a, .z, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .a, .z, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .b, .a, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .a, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .b, .z, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .z, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .z, .a, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .z, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.a, .z, .b, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .z, .b, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .a, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .a, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .z, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .z, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .z, .a, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .z, .a, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.z, .a, .a, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .a, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .a, .b, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .a, .b, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .b, .a, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .b, .a, .a,bf, bf, bf, bf, bt, bf⟩,1)],
[(⟨.a, .a, .b, .z,bf, bt, bf, bt, bf, bf⟩,2),(⟨.a, .a, .z, .b,bf, bf, bt, bf, bt, bf⟩,2),(⟨.a, .b, .a, .z,bt, bf, bf, bt, bf, bf⟩,2),(⟨.a, .b, .z, .a,bt, bf, bf, bf, bt, bf⟩,2),(⟨.a, .z, .a, .b,bf, bf, bt, bf, bf, bt⟩,2),(⟨.a, .z, .b, .a,bf, bt, bf, bf, bf, bt⟩,2),(⟨.b, .a, .a, .z,bt, bt, bf, bf, bf, bf⟩,2),(⟨.b, .a, .z, .a,bt, bf, bt, bf, bf, bf⟩,2),(⟨.b, .z, .a, .a,bf, bt, bt, bf, bf, bf⟩,2),(⟨.z, .a, .a, .b,bf, bf, bf, bf, bt, bt⟩,2),(⟨.z, .a, .b, .a,bf, bf, bf, bt, bf, bt⟩,2),(⟨.z, .b, .a, .a,bf, bf, bf, bt, bt, bf⟩,2)],
[(⟨.a, .a, .r, .r,bf, bf, bf, bf, bf, bf⟩,4),(⟨.a, .r, .a, .r,bf, bf, bf, bf, bf, bf⟩,4),(⟨.a, .r, .r, .a,bf, bf, bf, bf, bf, bf⟩,4),(⟨.r, .a, .a, .r,bf, bf, bf, bf, bf, bf⟩,4),(⟨.r, .a, .r, .a,bf, bf, bf, bf, bf, bf⟩,4),(⟨.r, .r, .a, .a,bf, bf, bf, bf, bf, bf⟩,4)],
[(⟨.a, .a, .r, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .a, .r, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .a, .r, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .a, .r, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .a, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .a, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .r, .a, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.a, .r, .r, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .r, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .r, .r, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .r, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .a, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .a, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .a, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .a, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .r, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .r, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .r, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .a, .r, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .r, .a, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .a, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .a, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .a, .a,bf, bf, bf, bf, bt, bf⟩,1)],
[(⟨.a, .a, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.a, .a, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.a, .r, .a, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.a, .r, .a, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.a, .r, .r, .a,bt, bt, bf, bf, bf, bf⟩,2),(⟨.a, .r, .r, .a,bf, bf, bf, bf, bt, bt⟩,2),(⟨.r, .a, .a, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .a, .a, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .a, .r, .a,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .a, .r, .a,bf, bf, bt, bf, bf, bt⟩,2),(⟨.r, .r, .a, .a,bf, bt, bf, bt, bf, bf⟩,2),(⟨.r, .r, .a, .a,bf, bf, bt, bf, bt, bf⟩,2)],
[(⟨.a, .a, .r, .r,bf, bt, bf, bt, bf, bf⟩,2),(⟨.a, .a, .r, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.a, .r, .a, .r,bt, bf, bf, bt, bf, bf⟩,2),(⟨.a, .r, .a, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.a, .r, .r, .a,bt, bf, bf, bf, bt, bf⟩,2),(⟨.a, .r, .r, .a,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .a, .a, .r,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .a, .a, .r,bf, bf, bf, bf, bt, bt⟩,2),(⟨.r, .a, .r, .a,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .a, .r, .a,bf, bf, bf, bt, bf, bt⟩,2),(⟨.r, .r, .a, .a,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .r, .a, .a,bf, bf, bf, bt, bt, bf⟩,2)],
[(⟨.a, .a, .r, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.a, .a, .r, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.a, .r, .a, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.a, .r, .a, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.a, .r, .r, .a,bf, bt, bf, bf, bt, bf⟩,2),(⟨.a, .r, .r, .a,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .a, .a, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.r, .a, .a, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .a, .r, .a,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .a, .r, .a,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .a, .a,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .r, .a, .a,bf, bt, bf, bf, bt, bf⟩,2)],
[(⟨.a, .a, .r, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.a, .a, .r, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.a, .a, .r, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.a, .a, .r, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.a, .r, .a, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.a, .r, .a, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.a, .r, .a, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.a, .r, .a, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.a, .r, .r, .a,bt, bt, bf, bf, bt, bf⟩,1),(⟨.a, .r, .r, .a,bt, bt, bf, bf, bf, bt⟩,1),(⟨.a, .r, .r, .a,bt, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .r, .a,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .a, .a, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .a, .a, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .a, .a, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .a, .a, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .a, .r, .a,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .a, .r, .a,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .r, .a,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .a, .r, .a,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .r, .a, .a,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .r, .a, .a,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .r, .a, .a,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .r, .a, .a,bf, bf, bt, bt, bt, bf⟩,1)],
[(⟨.a, .a, .r, .r,bf, bt, bt, bt, bt, bf⟩,4),(⟨.a, .r, .a, .r,bt, bf, bt, bt, bf, bt⟩,4),(⟨.a, .r, .r, .a,bt, bt, bf, bf, bt, bt⟩,4),(⟨.r, .a, .a, .r,bt, bt, bf, bf, bt, bt⟩,4),(⟨.r, .a, .r, .a,bt, bf, bt, bt, bf, bt⟩,4),(⟨.r, .r, .a, .a,bf, bt, bt, bt, bt, bf⟩,4)],
[(⟨.a, .a, .r, .r,bf, bf, bf, bf, bf, bt⟩,4),(⟨.a, .r, .a, .r,bf, bf, bf, bf, bt, bf⟩,4),(⟨.a, .r, .r, .a,bf, bf, bf, bt, bf, bf⟩,4),(⟨.r, .a, .a, .r,bf, bf, bt, bf, bf, bf⟩,4),(⟨.r, .a, .r, .a,bf, bt, bf, bf, bf, bf⟩,4),(⟨.r, .r, .a, .a,bt, bf, bf, bf, bf, bf⟩,4)],
[(⟨.a, .a, .r, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.a, .a, .r, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.a, .a, .r, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.a, .a, .r, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .a, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .a, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.a, .r, .a, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.a, .r, .a, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .r, .a,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .r, .a,bf, bt, bf, bt, bf, bf⟩,1),(⟨.a, .r, .r, .a,bf, bf, bf, bt, bt, bf⟩,1),(⟨.a, .r, .r, .a,bf, bf, bf, bt, bf, bt⟩,1),(⟨.r, .a, .a, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .a, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .a, .a, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .a, .a, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .r, .a,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .r, .a,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .a, .r, .a,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .a, .r, .a,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .a, .a,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .a, .a,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .a, .a,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .a, .a,bt, bf, bf, bf, bt, bf⟩,1)],
[(⟨.a, .a, .r, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.a, .a, .r, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.a, .r, .a, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.a, .r, .a, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.a, .r, .r, .a,bt, bf, bf, bt, bt, bf⟩,2),(⟨.a, .r, .r, .a,bf, bt, bf, bt, bf, bt⟩,2),(⟨.r, .a, .a, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .a, .a, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .a, .r, .a,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .a, .r, .a,bf, bt, bf, bt, bf, bt⟩,2),(⟨.r, .r, .a, .a,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .r, .a, .a,bt, bf, bf, bt, bt, bf⟩,2)]
]
private def allCanonOrbitsZ_c3 : List (List (R4z × ℕ)) := [
[(⟨.a, .a, .r, .r,bf, bf, bt, bt, bf, bt⟩,2),(⟨.a, .a, .r, .r,bf, bt, bf, bf, bt, bt⟩,2),(⟨.a, .r, .a, .r,bf, bf, bt, bt, bt, bf⟩,2),(⟨.a, .r, .a, .r,bt, bf, bf, bf, bt, bt⟩,2),(⟨.a, .r, .r, .a,bf, bt, bf, bt, bt, bf⟩,2),(⟨.a, .r, .r, .a,bt, bf, bf, bt, bf, bt⟩,2),(⟨.r, .a, .a, .r,bf, bt, bt, bf, bt, bf⟩,2),(⟨.r, .a, .a, .r,bt, bf, bt, bf, bf, bt⟩,2),(⟨.r, .a, .r, .a,bf, bt, bt, bt, bf, bf⟩,2),(⟨.r, .a, .r, .a,bt, bt, bf, bf, bf, bt⟩,2),(⟨.r, .r, .a, .a,bt, bf, bt, bt, bf, bf⟩,2),(⟨.r, .r, .a, .a,bt, bt, bf, bf, bt, bf⟩,2)],
[(⟨.a, .a, .r, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .a, .z, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .r, .a, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .r, .z, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .a, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .r, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .a, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .z, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .a, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .a, .a, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .a, .r, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .r, .a, .a,bf, bf, bf, bf, bf, bf⟩,2)],
[(⟨.a, .a, .r, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .a, .r, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .a, .z, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .a, .z, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .a, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .a, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .z, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .z, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .z, .a, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .z, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.a, .z, .r, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .z, .r, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .a, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .a, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .z, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .z, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .z, .a, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .z, .a, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.z, .a, .a, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .a, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .a, .r, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .a, .r, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .r, .a, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .r, .a, .a,bf, bf, bf, bf, bt, bf⟩,1)],
[(⟨.a, .a, .r, .z,bf, bt, bf, bt, bf, bf⟩,2),(⟨.a, .a, .z, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.a, .r, .a, .z,bt, bf, bf, bt, bf, bf⟩,2),(⟨.a, .r, .z, .a,bt, bf, bf, bf, bt, bf⟩,2),(⟨.a, .z, .a, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.a, .z, .r, .a,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .a, .a, .z,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .a, .z, .a,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .z, .a, .a,bf, bt, bt, bf, bf, bf⟩,2),(⟨.z, .a, .a, .r,bf, bf, bf, bf, bt, bt⟩,2),(⟨.z, .a, .r, .a,bf, bf, bf, bt, bf, bt⟩,2),(⟨.z, .r, .a, .a,bf, bf, bf, bt, bt, bf⟩,2)],
[(⟨.a, .a, .z, .z,bf, bf, bf, bf, bf, bf⟩,4),(⟨.a, .z, .a, .z,bf, bf, bf, bf, bf, bf⟩,4),(⟨.a, .z, .z, .a,bf, bf, bf, bf, bf, bf⟩,4),(⟨.z, .a, .a, .z,bf, bf, bf, bf, bf, bf⟩,4),(⟨.z, .a, .z, .a,bf, bf, bf, bf, bf, bf⟩,4),(⟨.z, .z, .a, .a,bf, bf, bf, bf, bf, bf⟩,4)],
[(⟨.a, .b, .b, .b,bf, bf, bf, bf, bf, bf⟩,6),(⟨.b, .a, .b, .b,bf, bf, bf, bf, bf, bf⟩,6),(⟨.b, .b, .a, .b,bf, bf, bf, bf, bf, bf⟩,6),(⟨.b, .b, .b, .a,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.a, .b, .b, .b,bt, bf, bf, bf, bf, bf⟩,2),(⟨.a, .b, .b, .b,bf, bt, bf, bf, bf, bf⟩,2),(⟨.a, .b, .b, .b,bf, bf, bt, bf, bf, bf⟩,2),(⟨.b, .a, .b, .b,bt, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .b, .b,bf, bf, bf, bt, bf, bf⟩,2),(⟨.b, .a, .b, .b,bf, bf, bf, bf, bt, bf⟩,2),(⟨.b, .b, .a, .b,bf, bt, bf, bf, bf, bf⟩,2),(⟨.b, .b, .a, .b,bf, bf, bf, bt, bf, bf⟩,2),(⟨.b, .b, .a, .b,bf, bf, bf, bf, bf, bt⟩,2),(⟨.b, .b, .b, .a,bf, bf, bt, bf, bf, bf⟩,2),(⟨.b, .b, .b, .a,bf, bf, bf, bf, bt, bf⟩,2),(⟨.b, .b, .b, .a,bf, bf, bf, bf, bf, bt⟩,2)],
[(⟨.a, .b, .b, .b,bt, bt, bf, bf, bf, bf⟩,2),(⟨.a, .b, .b, .b,bt, bf, bt, bf, bf, bf⟩,2),(⟨.a, .b, .b, .b,bf, bt, bt, bf, bf, bf⟩,2),(⟨.b, .a, .b, .b,bt, bf, bf, bt, bf, bf⟩,2),(⟨.b, .a, .b, .b,bt, bf, bf, bf, bt, bf⟩,2),(⟨.b, .a, .b, .b,bf, bf, bf, bt, bt, bf⟩,2),(⟨.b, .b, .a, .b,bf, bt, bf, bt, bf, bf⟩,2),(⟨.b, .b, .a, .b,bf, bt, bf, bf, bf, bt⟩,2),(⟨.b, .b, .a, .b,bf, bf, bf, bt, bf, bt⟩,2),(⟨.b, .b, .b, .a,bf, bf, bt, bf, bt, bf⟩,2),(⟨.b, .b, .b, .a,bf, bf, bt, bf, bf, bt⟩,2),(⟨.b, .b, .b, .a,bf, bf, bf, bf, bt, bt⟩,2)],
[(⟨.a, .b, .b, .b,bt, bt, bt, bf, bf, bf⟩,6),(⟨.b, .a, .b, .b,bt, bf, bf, bt, bt, bf⟩,6),(⟨.b, .b, .a, .b,bf, bt, bf, bt, bf, bt⟩,6),(⟨.b, .b, .b, .a,bf, bf, bt, bf, bt, bt⟩,6)],
[(⟨.a, .b, .b, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .b, .r, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .r, .b, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .b, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .r, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .b, .a, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .b, .r, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .r, .a, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .r, .b, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .b, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .a, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .b, .a,bf, bf, bf, bf, bf, bf⟩,2)],
[(⟨.a, .b, .b, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .b, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .b, .r, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .r, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .r, .b, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .r, .b, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .a, .b, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .b, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .a, .r, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .r, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .b, .a, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .b, .a, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .b, .r, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .b, .r, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .r, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .r, .b, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .r, .b, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .a, .b, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .b, .a, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .b, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .b, .b, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .b, .b, .a,bf, bf, bf, bf, bf, bt⟩,1)],
[(⟨.a, .b, .b, .r,bt, bt, bf, bf, bf, bf⟩,2),(⟨.a, .b, .r, .b,bt, bf, bt, bf, bf, bf⟩,2),(⟨.a, .r, .b, .b,bf, bt, bt, bf, bf, bf⟩,2),(⟨.b, .a, .b, .r,bt, bf, bf, bt, bf, bf⟩,2),(⟨.b, .a, .r, .b,bt, bf, bf, bf, bt, bf⟩,2),(⟨.b, .b, .a, .r,bf, bt, bf, bt, bf, bf⟩,2),(⟨.b, .b, .r, .a,bf, bf, bt, bf, bt, bf⟩,2),(⟨.b, .r, .a, .b,bf, bt, bf, bf, bf, bt⟩,2),(⟨.b, .r, .b, .a,bf, bf, bt, bf, bf, bt⟩,2),(⟨.r, .a, .b, .b,bf, bf, bf, bt, bt, bf⟩,2),(⟨.r, .b, .a, .b,bf, bf, bf, bt, bf, bt⟩,2),(⟨.r, .b, .b, .a,bf, bf, bf, bf, bt, bt⟩,2)],
[(⟨.a, .b, .b, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.a, .b, .r, .b,bf, bt, bf, bf, bf, bf⟩,2),(⟨.a, .r, .b, .b,bt, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .b, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.b, .a, .r, .b,bf, bf, bf, bt, bf, bf⟩,2),(⟨.b, .b, .a, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.b, .b, .r, .a,bf, bf, bf, bf, bf, bt⟩,2),(⟨.b, .r, .a, .b,bf, bf, bf, bt, bf, bf⟩,2),(⟨.b, .r, .b, .a,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .a, .b, .b,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .a, .b,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .b, .b, .a,bf, bf, bt, bf, bf, bf⟩,2)],
[(⟨.a, .b, .b, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.a, .b, .b, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.a, .b, .r, .b,bt, bt, bf, bf, bf, bf⟩,1),(⟨.a, .b, .r, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.a, .r, .b, .b,bt, bt, bf, bf, bf, bf⟩,1),(⟨.a, .r, .b, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.b, .a, .b, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .a, .b, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.b, .a, .r, .b,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .a, .r, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.b, .b, .a, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .b, .a, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.b, .b, .r, .a,bf, bf, bt, bf, bf, bt⟩,1),(⟨.b, .b, .r, .a,bf, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .a, .b,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .r, .a, .b,bf, bf, bf, bt, bf, bt⟩,1),(⟨.b, .r, .b, .a,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .r, .b, .a,bf, bf, bf, bf, bt, bt⟩,1),(⟨.r, .a, .b, .b,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .a, .b, .b,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .b, .a, .b,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .b, .a, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .b, .b, .a,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .b, .b, .a,bf, bf, bt, bf, bf, bt⟩,1)],
[(⟨.a, .b, .b, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.a, .b, .r, .b,bt, bt, bt, bf, bf, bf⟩,2),(⟨.a, .r, .b, .b,bt, bt, bt, bf, bf, bf⟩,2),(⟨.b, .a, .b, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.b, .a, .r, .b,bt, bf, bf, bt, bt, bf⟩,2),(⟨.b, .b, .a, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.b, .b, .r, .a,bf, bf, bt, bf, bt, bt⟩,2),(⟨.b, .r, .a, .b,bf, bt, bf, bt, bf, bt⟩,2),(⟨.b, .r, .b, .a,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .a, .b, .b,bt, bf, bf, bt, bt, bf⟩,2),(⟨.r, .b, .a, .b,bf, bt, bf, bt, bf, bt⟩,2),(⟨.r, .b, .b, .a,bf, bf, bt, bf, bt, bt⟩,2)]
]
private def allCanonOrbitsZ_c4 : List (List (R4z × ℕ)) := [
[(⟨.a, .b, .b, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .b, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.a, .b, .r, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .b, .r, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.a, .r, .b, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .b, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .a, .b, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .a, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .r, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .b, .a, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .b, .a, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .b, .r, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .b, .r, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .a, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .a, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .b, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .b, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .a, .b, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .b, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .a, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .a, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .b, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .b, .a,bf, bt, bf, bf, bf, bf⟩,1)],
[(⟨.a, .b, .b, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.a, .b, .b, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.a, .b, .r, .b,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .b, .r, .b,bf, bf, bt, bf, bf, bt⟩,1),(⟨.a, .r, .b, .b,bf, bt, bf, bt, bf, bf⟩,1),(⟨.a, .r, .b, .b,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .a, .b, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.b, .a, .b, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.b, .a, .r, .b,bt, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .r, .b,bf, bf, bf, bf, bt, bt⟩,1),(⟨.b, .b, .a, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.b, .b, .a, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.b, .b, .r, .a,bf, bt, bt, bf, bf, bf⟩,1),(⟨.b, .b, .r, .a,bf, bf, bf, bt, bt, bf⟩,1),(⟨.b, .r, .a, .b,bt, bt, bf, bf, bf, bf⟩,1),(⟨.b, .r, .a, .b,bf, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .b, .a,bt, bf, bt, bf, bf, bf⟩,1),(⟨.b, .r, .b, .a,bf, bf, bf, bt, bf, bt⟩,1),(⟨.r, .a, .b, .b,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .a, .b, .b,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .b, .a, .b,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .b, .a, .b,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .b, .a,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .b, .b, .a,bf, bt, bf, bf, bf, bt⟩,1)],
[(⟨.a, .b, .b, .r,bf, bt, bf, bf, bt, bf⟩,1),(⟨.a, .b, .b, .r,bt, bf, bf, bf, bf, bt⟩,1),(⟨.a, .b, .r, .b,bf, bf, bt, bt, bf, bf⟩,1),(⟨.a, .b, .r, .b,bt, bf, bf, bf, bf, bt⟩,1),(⟨.a, .r, .b, .b,bf, bf, bt, bt, bf, bf⟩,1),(⟨.a, .r, .b, .b,bf, bt, bf, bf, bt, bf⟩,1),(⟨.b, .a, .b, .r,bf, bf, bt, bt, bf, bf⟩,1),(⟨.b, .a, .b, .r,bt, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .b,bf, bt, bf, bf, bt, bf⟩,1),(⟨.b, .a, .r, .b,bt, bf, bf, bf, bf, bt⟩,1),(⟨.b, .b, .a, .r,bf, bf, bt, bt, bf, bf⟩,1),(⟨.b, .b, .a, .r,bf, bt, bf, bf, bt, bf⟩,1),(⟨.b, .b, .r, .a,bf, bf, bt, bt, bf, bf⟩,1),(⟨.b, .b, .r, .a,bf, bt, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .b,bf, bt, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .b,bt, bf, bf, bf, bf, bt⟩,1),(⟨.b, .r, .b, .a,bf, bf, bt, bt, bf, bf⟩,1),(⟨.b, .r, .b, .a,bt, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .b,bf, bf, bt, bt, bf, bf⟩,1),(⟨.r, .a, .b, .b,bf, bt, bf, bf, bt, bf⟩,1),(⟨.r, .b, .a, .b,bf, bf, bt, bt, bf, bf⟩,1),(⟨.r, .b, .a, .b,bt, bf, bf, bf, bf, bt⟩,1),(⟨.r, .b, .b, .a,bf, bt, bf, bf, bt, bf⟩,1),(⟨.r, .b, .b, .a,bt, bf, bf, bf, bf, bt⟩,1)],
[(⟨.a, .b, .b, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.a, .b, .b, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.a, .b, .r, .b,bt, bf, bt, bt, bf, bf⟩,1),(⟨.a, .b, .r, .b,bt, bf, bt, bf, bf, bt⟩,1),(⟨.a, .r, .b, .b,bf, bt, bt, bt, bf, bf⟩,1),(⟨.a, .r, .b, .b,bf, bt, bt, bf, bt, bf⟩,1),(⟨.b, .a, .b, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.b, .a, .b, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.b, .a, .r, .b,bt, bt, bf, bf, bt, bf⟩,1),(⟨.b, .a, .r, .b,bt, bf, bf, bf, bt, bt⟩,1),(⟨.b, .b, .a, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.b, .b, .a, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.b, .b, .r, .a,bf, bt, bt, bf, bt, bf⟩,1),(⟨.b, .b, .r, .a,bf, bf, bt, bt, bt, bf⟩,1),(⟨.b, .r, .a, .b,bt, bt, bf, bf, bf, bt⟩,1),(⟨.b, .r, .a, .b,bf, bt, bf, bf, bt, bt⟩,1),(⟨.b, .r, .b, .a,bt, bf, bt, bf, bf, bt⟩,1),(⟨.b, .r, .b, .a,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .a, .b, .b,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .a, .b, .b,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .b, .a, .b,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .b, .a, .b,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .b, .b, .a,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .b, .b, .a,bf, bt, bf, bf, bt, bt⟩,1)],
[(⟨.a, .b, .b, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.a, .b, .b, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.a, .b, .r, .b,bf, bt, bf, bt, bf, bf⟩,1),(⟨.a, .b, .r, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.a, .r, .b, .b,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .b, .b,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .a, .b, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .a, .b, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.b, .a, .r, .b,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .a, .r, .b,bf, bf, bf, bt, bf, bt⟩,1),(⟨.b, .b, .a, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.b, .b, .a, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.b, .b, .r, .a,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .b, .r, .a,bf, bf, bf, bt, bf, bt⟩,1),(⟨.b, .r, .a, .b,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .a, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.b, .r, .b, .a,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .b, .a,bf, bf, bf, bt, bt, bf⟩,1),(⟨.r, .a, .b, .b,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .b, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .a, .b,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .a, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .b, .b, .a,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .b, .a,bf, bt, bt, bf, bf, bf⟩,1)],
[(⟨.a, .b, .b, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.a, .b, .b, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.a, .b, .r, .b,bf, bt, bt, bt, bf, bf⟩,1),(⟨.a, .b, .r, .b,bt, bt, bf, bf, bf, bt⟩,1),(⟨.a, .r, .b, .b,bt, bf, bt, bt, bf, bf⟩,1),(⟨.a, .r, .b, .b,bt, bt, bf, bf, bt, bf⟩,1),(⟨.b, .a, .b, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.b, .a, .b, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.b, .a, .r, .b,bf, bt, bf, bt, bt, bf⟩,1),(⟨.b, .a, .r, .b,bt, bf, bf, bt, bf, bt⟩,1),(⟨.b, .b, .a, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.b, .b, .a, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.b, .b, .r, .a,bf, bf, bt, bt, bf, bt⟩,1),(⟨.b, .b, .r, .a,bf, bt, bf, bf, bt, bt⟩,1),(⟨.b, .r, .a, .b,bf, bt, bf, bt, bt, bf⟩,1),(⟨.b, .r, .a, .b,bt, bf, bf, bt, bf, bt⟩,1),(⟨.b, .r, .b, .a,bf, bf, bt, bt, bt, bf⟩,1),(⟨.b, .r, .b, .a,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .a, .b, .b,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .a, .b, .b,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .b, .a, .b,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .b, .a, .b,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .b, .b, .a,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .b, .b, .a,bt, bf, bt, bf, bf, bt⟩,1)],
[(⟨.a, .b, .b, .r,bf, bf, bf, bf, bt, bt⟩,2),(⟨.a, .b, .r, .b,bf, bf, bf, bt, bf, bt⟩,2),(⟨.a, .r, .b, .b,bf, bf, bf, bt, bt, bf⟩,2),(⟨.b, .a, .b, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.b, .a, .r, .b,bf, bt, bf, bf, bf, bt⟩,2),(⟨.b, .b, .a, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.b, .b, .r, .a,bf, bt, bf, bt, bf, bf⟩,2),(⟨.b, .r, .a, .b,bt, bf, bf, bf, bt, bf⟩,2),(⟨.b, .r, .b, .a,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .a, .b, .b,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .b, .a, .b,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .b, .b, .a,bt, bt, bf, bf, bf, bf⟩,2)],
[(⟨.a, .b, .b, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.a, .b, .b, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.a, .b, .r, .b,bt, bf, bf, bt, bf, bt⟩,1),(⟨.a, .b, .r, .b,bf, bf, bt, bt, bf, bt⟩,1),(⟨.a, .r, .b, .b,bf, bt, bf, bt, bt, bf⟩,1),(⟨.a, .r, .b, .b,bf, bf, bt, bt, bt, bf⟩,1),(⟨.b, .a, .b, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.b, .a, .b, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.b, .a, .r, .b,bt, bt, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .b,bf, bt, bf, bf, bt, bt⟩,1),(⟨.b, .b, .a, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.b, .b, .a, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.b, .b, .r, .a,bf, bt, bt, bt, bf, bf⟩,1),(⟨.b, .b, .r, .a,bf, bt, bf, bt, bt, bf⟩,1),(⟨.b, .r, .a, .b,bt, bt, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .b,bt, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .b, .a,bt, bf, bt, bt, bf, bf⟩,1),(⟨.b, .r, .b, .a,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .a, .b, .b,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .a, .b, .b,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .b, .a, .b,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .b, .a, .b,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .b, .a,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .b, .b, .a,bt, bt, bf, bf, bf, bt⟩,1)],
[(⟨.a, .b, .b, .r,bt, bt, bf, bf, bt, bt⟩,2),(⟨.a, .b, .r, .b,bt, bf, bt, bt, bf, bt⟩,2),(⟨.a, .r, .b, .b,bf, bt, bt, bt, bt, bf⟩,2),(⟨.b, .a, .b, .r,bt, bf, bt, bt, bf, bt⟩,2),(⟨.b, .a, .r, .b,bt, bt, bf, bf, bt, bt⟩,2),(⟨.b, .b, .a, .r,bf, bt, bt, bt, bt, bf⟩,2),(⟨.b, .b, .r, .a,bf, bt, bt, bt, bt, bf⟩,2),(⟨.b, .r, .a, .b,bt, bt, bf, bf, bt, bt⟩,2),(⟨.b, .r, .b, .a,bt, bf, bt, bt, bf, bt⟩,2),(⟨.r, .a, .b, .b,bf, bt, bt, bt, bt, bf⟩,2),(⟨.r, .b, .a, .b,bt, bf, bt, bt, bf, bt⟩,2),(⟨.r, .b, .b, .a,bt, bt, bf, bf, bt, bt⟩,2)],
[(⟨.a, .b, .b, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.a, .b, .r, .b,bf, bt, bf, bt, bf, bt⟩,2),(⟨.a, .r, .b, .b,bt, bf, bf, bt, bt, bf⟩,2),(⟨.b, .a, .b, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.b, .a, .r, .b,bf, bt, bf, bt, bf, bt⟩,2),(⟨.b, .b, .a, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.b, .b, .r, .a,bf, bt, bf, bt, bf, bt⟩,2),(⟨.b, .r, .a, .b,bt, bf, bf, bt, bt, bf⟩,2),(⟨.b, .r, .b, .a,bt, bf, bf, bt, bt, bf⟩,2),(⟨.r, .a, .b, .b,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .b, .a, .b,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .b, .b, .a,bt, bt, bt, bf, bf, bf⟩,2)],
[(⟨.a, .b, .b, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .b, .z, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .b, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .b, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .z, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .b, .a, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .b, .z, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .a, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .b, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .a, .b, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .b, .a, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .b, .b, .a,bf, bf, bf, bf, bf, bf⟩,2)],
[(⟨.a, .b, .b, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .b, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .b, .z, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .z, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .z, .b, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .z, .b, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .a, .b, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .b, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .a, .z, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .z, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .b, .a, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .b, .a, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .b, .z, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .b, .z, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .z, .a, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .z, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .z, .b, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .z, .b, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .a, .b, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .a, .b, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .b, .a, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .b, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .b, .b, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .b, .b, .a,bf, bf, bf, bf, bf, bt⟩,1)],
[(⟨.a, .b, .b, .z,bt, bt, bf, bf, bf, bf⟩,2),(⟨.a, .b, .z, .b,bt, bf, bt, bf, bf, bf⟩,2),(⟨.a, .z, .b, .b,bf, bt, bt, bf, bf, bf⟩,2),(⟨.b, .a, .b, .z,bt, bf, bf, bt, bf, bf⟩,2),(⟨.b, .a, .z, .b,bt, bf, bf, bf, bt, bf⟩,2),(⟨.b, .b, .a, .z,bf, bt, bf, bt, bf, bf⟩,2),(⟨.b, .b, .z, .a,bf, bf, bt, bf, bt, bf⟩,2),(⟨.b, .z, .a, .b,bf, bt, bf, bf, bf, bt⟩,2),(⟨.b, .z, .b, .a,bf, bf, bt, bf, bf, bt⟩,2),(⟨.z, .a, .b, .b,bf, bf, bf, bt, bt, bf⟩,2),(⟨.z, .b, .a, .b,bf, bf, bf, bt, bf, bt⟩,2),(⟨.z, .b, .b, .a,bf, bf, bf, bf, bt, bt⟩,2)],
[(⟨.a, .b, .r, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .r, .b, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .r, .r, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .r, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .r, .a, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .r, .r, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .b, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .r, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .a, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .r, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .a, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .b, .a,bf, bf, bf, bf, bf, bf⟩,2)],
[(⟨.a, .b, .r, .r,bt, bf, bf, bf, bf, bf⟩,2),(⟨.a, .r, .b, .r,bf, bt, bf, bf, bf, bf⟩,2),(⟨.a, .r, .r, .b,bf, bf, bt, bf, bf, bf⟩,2),(⟨.b, .a, .r, .r,bt, bf, bf, bf, bf, bf⟩,2),(⟨.b, .r, .a, .r,bf, bt, bf, bf, bf, bf⟩,2),(⟨.b, .r, .r, .a,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .a, .b, .r,bf, bf, bf, bt, bf, bf⟩,2),(⟨.r, .a, .r, .b,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .b, .a, .r,bf, bf, bf, bt, bf, bf⟩,2),(⟨.r, .b, .r, .a,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .a, .b,bf, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .b, .a,bf, bf, bf, bf, bf, bt⟩,2)],
[(⟨.a, .b, .r, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .b, .r, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .r, .b, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .b, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .r, .r, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .r, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .r, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .a, .r, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .r, .r, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .r, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .a, .r, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .r, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .b, .r, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .r, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .r, .a, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .a, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .b, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .b, .a,bf, bf, bf, bf, bt, bf⟩,1)]
]
private def allCanonOrbitsZ_c5 : List (List (R4z × ℕ)) := [
[(⟨.a, .b, .r, .r,bt, bt, bf, bf, bf, bf⟩,1),(⟨.a, .b, .r, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.a, .r, .b, .r,bt, bt, bf, bf, bf, bf⟩,1),(⟨.a, .r, .b, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.a, .r, .r, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.a, .r, .r, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.b, .a, .r, .r,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .a, .r, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .r,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .r, .a, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .r, .r, .a,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .r, .r, .a,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .b, .r,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.r, .a, .r, .b,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .a, .r, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.r, .b, .a, .r,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.r, .b, .r, .a,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .b, .r, .a,bf, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .a, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .a, .b,bf, bf, bf, bt, bf, bt⟩,1),(⟨.r, .r, .b, .a,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .r, .b, .a,bf, bf, bf, bf, bt, bt⟩,1)],
[(⟨.a, .b, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.a, .r, .b, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.a, .r, .r, .b,bt, bt, bf, bf, bf, bf⟩,2),(⟨.b, .a, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.b, .r, .a, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.b, .r, .r, .a,bf, bf, bf, bf, bt, bt⟩,2),(⟨.r, .a, .b, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .a, .r, .b,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .b, .a, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .b, .r, .a,bf, bf, bt, bf, bf, bt⟩,2),(⟨.r, .r, .a, .b,bf, bt, bf, bt, bf, bf⟩,2),(⟨.r, .r, .b, .a,bf, bf, bt, bf, bt, bf⟩,2)],
[(⟨.a, .b, .r, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.a, .r, .b, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.a, .r, .r, .b,bt, bt, bt, bf, bf, bf⟩,2),(⟨.b, .a, .r, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.b, .r, .a, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.b, .r, .r, .a,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .a, .b, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.r, .a, .r, .b,bt, bf, bf, bt, bt, bf⟩,2),(⟨.r, .b, .a, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.r, .b, .r, .a,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .r, .a, .b,bf, bt, bf, bt, bf, bt⟩,2),(⟨.r, .r, .b, .a,bf, bf, bt, bf, bt, bt⟩,2)],
[(⟨.a, .b, .r, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .b, .r, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .b, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.a, .r, .r, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .r, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .r, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .r, .a, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .a, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .r, .r, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .r, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .r, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .r, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .b, .a, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .b, .r, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .r, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .a, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .a, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .r, .b, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .b, .a,bf, bf, bf, bt, bf, bf⟩,1)],
[(⟨.a, .b, .r, .r,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .b, .r, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .b, .r,bf, bt, bf, bt, bf, bf⟩,1),(⟨.a, .r, .b, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.a, .r, .r, .b,bf, bf, bt, bf, bt, bf⟩,1),(⟨.a, .r, .r, .b,bf, bf, bt, bf, bf, bt⟩,1),(⟨.b, .a, .r, .r,bt, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .r, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.b, .r, .a, .r,bt, bt, bf, bf, bf, bf⟩,1),(⟨.b, .r, .a, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.b, .r, .r, .a,bt, bf, bt, bf, bf, bf⟩,1),(⟨.b, .r, .r, .a,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.r, .a, .r, .b,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .a, .r, .b,bf, bf, bf, bf, bt, bt⟩,1),(⟨.r, .b, .a, .r,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.r, .b, .r, .a,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .b, .r, .a,bf, bf, bf, bt, bt, bf⟩,1),(⟨.r, .r, .a, .b,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .r, .a, .b,bf, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .b, .a,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .b, .a,bf, bf, bf, bt, bf, bt⟩,1)],
[(⟨.a, .b, .r, .r,bf, bt, bf, bt, bf, bf⟩,1),(⟨.a, .b, .r, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.a, .r, .b, .r,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .b, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.a, .r, .r, .b,bt, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .r, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .r,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .a, .r, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .r, .a, .r,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .a, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.b, .r, .r, .a,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .r, .a,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .r,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.r, .a, .r, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .r, .b,bf, bf, bf, bt, bf, bt⟩,1),(⟨.r, .b, .a, .r,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.r, .b, .r, .a,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .r, .a,bf, bf, bf, bt, bf, bt⟩,1),(⟨.r, .r, .a, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .r, .a, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.r, .r, .b, .a,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .r, .b, .a,bf, bf, bf, bt, bt, bf⟩,1)],
[(⟨.a, .b, .r, .r,bf, bf, bt, bt, bf, bf⟩,1),(⟨.a, .b, .r, .r,bf, bt, bf, bf, bt, bf⟩,1),(⟨.a, .r, .b, .r,bf, bf, bt, bt, bf, bf⟩,1),(⟨.a, .r, .b, .r,bt, bf, bf, bf, bf, bt⟩,1),(⟨.a, .r, .r, .b,bf, bt, bf, bf, bt, bf⟩,1),(⟨.a, .r, .r, .b,bt, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .r,bf, bf, bt, bt, bf, bf⟩,1),(⟨.b, .a, .r, .r,bf, bt, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .r,bf, bf, bt, bt, bf, bf⟩,1),(⟨.b, .r, .a, .r,bt, bf, bf, bf, bf, bt⟩,1),(⟨.b, .r, .r, .a,bf, bt, bf, bf, bt, bf⟩,1),(⟨.b, .r, .r, .a,bt, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .r,bf, bt, bf, bf, bt, bf⟩,1),(⟨.r, .a, .b, .r,bt, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .r, .b,bf, bf, bt, bt, bf, bf⟩,1),(⟨.r, .a, .r, .b,bt, bf, bf, bf, bf, bt⟩,1),(⟨.r, .b, .a, .r,bf, bt, bf, bf, bt, bf⟩,1),(⟨.r, .b, .a, .r,bt, bf, bf, bf, bf, bt⟩,1),(⟨.r, .b, .r, .a,bf, bf, bt, bt, bf, bf⟩,1),(⟨.r, .b, .r, .a,bt, bf, bf, bf, bf, bt⟩,1),(⟨.r, .r, .a, .b,bf, bf, bt, bt, bf, bf⟩,1),(⟨.r, .r, .a, .b,bf, bt, bf, bf, bt, bf⟩,1),(⟨.r, .r, .b, .a,bf, bf, bt, bt, bf, bf⟩,1),(⟨.r, .r, .b, .a,bf, bt, bf, bf, bt, bf⟩,1)],
[(⟨.a, .b, .r, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.a, .b, .r, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.a, .r, .b, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.a, .r, .b, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.a, .r, .r, .b,bf, bt, bt, bf, bt, bf⟩,1),(⟨.a, .r, .r, .b,bt, bf, bt, bf, bf, bt⟩,1),(⟨.b, .a, .r, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.b, .a, .r, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.b, .r, .a, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.b, .r, .r, .a,bf, bt, bt, bf, bt, bf⟩,1),(⟨.b, .r, .r, .a,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .b, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .a, .b, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .a, .r, .b,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .a, .r, .b,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .b, .a, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .b, .a, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .b, .r, .a,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .b, .r, .a,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .a, .b,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .r, .a, .b,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .r, .b, .a,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .r, .b, .a,bf, bt, bf, bf, bt, bt⟩,1)],
[(⟨.a, .b, .r, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.a, .b, .r, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.a, .r, .b, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.a, .r, .b, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.a, .r, .r, .b,bt, bt, bf, bf, bt, bf⟩,1),(⟨.a, .r, .r, .b,bt, bt, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.b, .a, .r, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.b, .r, .a, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.b, .r, .a, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.b, .r, .r, .a,bt, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .r, .a,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .a, .b, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .a, .b, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .a, .r, .b,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .a, .r, .b,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .b, .a, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .b, .a, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .b, .r, .a,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .r, .a,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .r, .a, .b,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .r, .a, .b,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .r, .b, .a,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .r, .b, .a,bf, bf, bt, bt, bt, bf⟩,1)],
[(⟨.a, .b, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.a, .r, .b, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.a, .r, .r, .b,bf, bf, bf, bf, bt, bt⟩,2),(⟨.b, .a, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.b, .r, .a, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.b, .r, .r, .a,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .a, .b, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .a, .r, .b,bf, bf, bt, bf, bf, bt⟩,2),(⟨.r, .b, .a, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .b, .r, .a,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .r, .a, .b,bf, bf, bt, bf, bt, bf⟩,2),(⟨.r, .r, .b, .a,bf, bt, bf, bt, bf, bf⟩,2)],
[(⟨.a, .b, .r, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.a, .r, .b, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.a, .r, .r, .b,bf, bf, bt, bf, bt, bt⟩,2),(⟨.b, .a, .r, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.b, .r, .a, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.b, .r, .r, .a,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .a, .b, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.r, .a, .r, .b,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .b, .a, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.r, .b, .r, .a,bt, bf, bf, bt, bt, bf⟩,2),(⟨.r, .r, .a, .b,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .r, .b, .a,bf, bt, bf, bt, bf, bt⟩,2)],
[(⟨.a, .b, .r, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.a, .b, .r, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.a, .r, .b, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.a, .r, .b, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.a, .r, .r, .b,bt, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .r, .b,bf, bt, bf, bf, bt, bt⟩,1),(⟨.b, .a, .r, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.b, .a, .r, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.b, .r, .a, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.b, .r, .a, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.b, .r, .r, .a,bt, bt, bf, bf, bt, bf⟩,1),(⟨.b, .r, .r, .a,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .a, .r, .b,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .r, .b,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .b, .a, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .b, .a, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .b, .r, .a,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .b, .r, .a,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .r, .a, .b,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .r, .a, .b,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .r, .b, .a,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .r, .b, .a,bf, bt, bf, bt, bt, bf⟩,1)],
[(⟨.a, .b, .r, .r,bf, bt, bt, bt, bt, bf⟩,2),(⟨.a, .r, .b, .r,bt, bf, bt, bt, bf, bt⟩,2),(⟨.a, .r, .r, .b,bt, bt, bf, bf, bt, bt⟩,2),(⟨.b, .a, .r, .r,bf, bt, bt, bt, bt, bf⟩,2),(⟨.b, .r, .a, .r,bt, bf, bt, bt, bf, bt⟩,2),(⟨.b, .r, .r, .a,bt, bt, bf, bf, bt, bt⟩,2),(⟨.r, .a, .b, .r,bt, bt, bf, bf, bt, bt⟩,2),(⟨.r, .a, .r, .b,bt, bf, bt, bt, bf, bt⟩,2),(⟨.r, .b, .a, .r,bt, bt, bf, bf, bt, bt⟩,2),(⟨.r, .b, .r, .a,bt, bf, bt, bt, bf, bt⟩,2),(⟨.r, .r, .a, .b,bf, bt, bt, bt, bt, bf⟩,2),(⟨.r, .r, .b, .a,bf, bt, bt, bt, bt, bf⟩,2)],
[(⟨.a, .b, .r, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.a, .r, .b, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.a, .r, .r, .b,bf, bf, bf, bt, bf, bf⟩,2),(⟨.b, .a, .r, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.b, .r, .a, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.b, .r, .r, .a,bf, bf, bf, bt, bf, bf⟩,2),(⟨.r, .a, .b, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .a, .r, .b,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .b, .a, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .b, .r, .a,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .r, .a, .b,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .b, .a,bt, bf, bf, bf, bf, bf⟩,2)],
[(⟨.a, .b, .r, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.a, .r, .b, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.a, .r, .r, .b,bf, bf, bt, bt, bf, bf⟩,2),(⟨.b, .a, .r, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.b, .r, .a, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.b, .r, .r, .a,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .a, .b, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .a, .r, .b,bf, bt, bf, bf, bt, bf⟩,2),(⟨.r, .b, .a, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .b, .r, .a,bf, bt, bf, bf, bt, bf⟩,2),(⟨.r, .r, .a, .b,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .b, .a,bt, bf, bf, bf, bf, bt⟩,2)]
]
private def allCanonOrbitsZ_c6 : List (List (R4z × ℕ)) := [
[(⟨.a, .b, .r, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.a, .b, .r, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.a, .r, .b, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .b, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.a, .r, .r, .b,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .r, .b,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .a, .r, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.b, .a, .r, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .a, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.b, .r, .a, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .r, .a,bf, bf, bf, bt, bt, bf⟩,1),(⟨.b, .r, .r, .a,bf, bf, bf, bt, bf, bt⟩,1),(⟨.r, .a, .b, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .a, .r, .b,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .r, .b,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .r, .a,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .b, .r, .a,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .a, .b,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .a, .b,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .b, .a,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .b, .a,bt, bf, bf, bf, bt, bf⟩,1)],
[(⟨.a, .b, .r, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.a, .b, .r, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.a, .r, .b, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.a, .r, .b, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.a, .r, .r, .b,bt, bf, bt, bt, bf, bf⟩,1),(⟨.a, .r, .r, .b,bf, bt, bt, bt, bf, bf⟩,1),(⟨.b, .a, .r, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.b, .a, .r, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .a, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.b, .r, .a, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.b, .r, .r, .a,bf, bf, bt, bt, bt, bf⟩,1),(⟨.b, .r, .r, .a,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .a, .b, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .a, .r, .b,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .a, .r, .b,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .b, .a, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .b, .r, .a,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .b, .r, .a,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .r, .a, .b,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .a, .b,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .r, .b, .a,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .r, .b, .a,bt, bf, bf, bf, bt, bt⟩,1)],
[(⟨.a, .b, .r, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.a, .b, .r, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .b, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.a, .r, .b, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .r, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.a, .r, .r, .b,bf, bf, bf, bt, bf, bt⟩,1),(⟨.b, .a, .r, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.b, .r, .a, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .r, .r, .a,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .r, .a,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .r, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .a, .r, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .b, .a, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .b, .r, .a,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .r, .a,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .r, .a, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .a, .b,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .r, .b, .a,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .b, .a,bt, bf, bf, bt, bf, bf⟩,1)],
[(⟨.a, .b, .r, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.a, .b, .r, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .b, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.a, .r, .b, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.a, .r, .r, .b,bf, bf, bt, bt, bt, bf⟩,1),(⟨.a, .r, .r, .b,bf, bf, bt, bt, bf, bt⟩,1),(⟨.b, .a, .r, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.b, .r, .a, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.b, .r, .r, .a,bt, bf, bt, bt, bf, bf⟩,1),(⟨.b, .r, .r, .a,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .a, .r, .b,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .a, .r, .b,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .b, .a, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .b, .r, .a,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .b, .r, .a,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .r, .a, .b,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .r, .a, .b,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .b, .a,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .b, .a,bt, bf, bf, bt, bf, bt⟩,1)],
[(⟨.a, .b, .r, .r,bf, bt, bf, bt, bf, bt⟩,1),(⟨.a, .b, .r, .r,bf, bf, bt, bf, bt, bt⟩,1),(⟨.a, .r, .b, .r,bt, bf, bf, bt, bt, bf⟩,1),(⟨.a, .r, .b, .r,bf, bf, bt, bf, bt, bt⟩,1),(⟨.a, .r, .r, .b,bt, bf, bf, bt, bt, bf⟩,1),(⟨.a, .r, .r, .b,bf, bt, bf, bt, bf, bt⟩,1),(⟨.b, .a, .r, .r,bf, bt, bf, bt, bf, bt⟩,1),(⟨.b, .a, .r, .r,bf, bf, bt, bf, bt, bt⟩,1),(⟨.b, .r, .a, .r,bt, bf, bf, bt, bt, bf⟩,1),(⟨.b, .r, .a, .r,bf, bf, bt, bf, bt, bt⟩,1),(⟨.b, .r, .r, .a,bt, bf, bf, bt, bt, bf⟩,1),(⟨.b, .r, .r, .a,bf, bt, bf, bt, bf, bt⟩,1),(⟨.r, .a, .b, .r,bt, bt, bt, bf, bf, bf⟩,1),(⟨.r, .a, .b, .r,bf, bf, bt, bf, bt, bt⟩,1),(⟨.r, .a, .r, .b,bt, bt, bt, bf, bf, bf⟩,1),(⟨.r, .a, .r, .b,bf, bt, bf, bt, bf, bt⟩,1),(⟨.r, .b, .a, .r,bt, bt, bt, bf, bf, bf⟩,1),(⟨.r, .b, .a, .r,bf, bf, bt, bf, bt, bt⟩,1),(⟨.r, .b, .r, .a,bt, bt, bt, bf, bf, bf⟩,1),(⟨.r, .b, .r, .a,bf, bt, bf, bt, bf, bt⟩,1),(⟨.r, .r, .a, .b,bt, bt, bt, bf, bf, bf⟩,1),(⟨.r, .r, .a, .b,bt, bf, bf, bt, bt, bf⟩,1),(⟨.r, .r, .b, .a,bt, bt, bt, bf, bf, bf⟩,1),(⟨.r, .r, .b, .a,bt, bf, bf, bt, bt, bf⟩,1)],
[(⟨.a, .b, .r, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.a, .b, .r, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.a, .r, .b, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.a, .r, .b, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .r, .b,bf, bt, bf, bt, bt, bf⟩,1),(⟨.a, .r, .r, .b,bt, bf, bf, bt, bf, bt⟩,1),(⟨.b, .a, .r, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.b, .a, .r, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.b, .r, .a, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.b, .r, .a, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .r, .a,bf, bt, bf, bt, bt, bf⟩,1),(⟨.b, .r, .r, .a,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .a, .b, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .a, .b, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .r, .b,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .a, .r, .b,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .b, .a, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .b, .a, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .r, .a,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .b, .r, .a,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .a, .b,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .r, .a, .b,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .r, .b, .a,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .r, .b, .a,bt, bt, bf, bf, bt, bf⟩,1)],
[(⟨.a, .b, .r, .r,bt, bf, bt, bt, bf, bt⟩,1),(⟨.a, .b, .r, .r,bt, bt, bf, bf, bt, bt⟩,1),(⟨.a, .r, .b, .r,bf, bt, bt, bt, bt, bf⟩,1),(⟨.a, .r, .b, .r,bt, bt, bf, bf, bt, bt⟩,1),(⟨.a, .r, .r, .b,bf, bt, bt, bt, bt, bf⟩,1),(⟨.a, .r, .r, .b,bt, bf, bt, bt, bf, bt⟩,1),(⟨.b, .a, .r, .r,bt, bf, bt, bt, bf, bt⟩,1),(⟨.b, .a, .r, .r,bt, bt, bf, bf, bt, bt⟩,1),(⟨.b, .r, .a, .r,bf, bt, bt, bt, bt, bf⟩,1),(⟨.b, .r, .a, .r,bt, bt, bf, bf, bt, bt⟩,1),(⟨.b, .r, .r, .a,bf, bt, bt, bt, bt, bf⟩,1),(⟨.b, .r, .r, .a,bt, bf, bt, bt, bf, bt⟩,1),(⟨.r, .a, .b, .r,bf, bt, bt, bt, bt, bf⟩,1),(⟨.r, .a, .b, .r,bt, bf, bt, bt, bf, bt⟩,1),(⟨.r, .a, .r, .b,bf, bt, bt, bt, bt, bf⟩,1),(⟨.r, .a, .r, .b,bt, bt, bf, bf, bt, bt⟩,1),(⟨.r, .b, .a, .r,bf, bt, bt, bt, bt, bf⟩,1),(⟨.r, .b, .a, .r,bt, bf, bt, bt, bf, bt⟩,1),(⟨.r, .b, .r, .a,bf, bt, bt, bt, bt, bf⟩,1),(⟨.r, .b, .r, .a,bt, bt, bf, bf, bt, bt⟩,1),(⟨.r, .r, .a, .b,bt, bf, bt, bt, bf, bt⟩,1),(⟨.r, .r, .a, .b,bt, bt, bf, bf, bt, bt⟩,1),(⟨.r, .r, .b, .a,bt, bf, bt, bt, bf, bt⟩,1),(⟨.r, .r, .b, .a,bt, bt, bf, bf, bt, bt⟩,1)],
[(⟨.a, .b, .r, .z,bf, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .z, .r,bf, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .b, .z,bf, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .z, .b,bf, bf, bf, bf, bf, bf⟩,1),(⟨.a, .z, .b, .r,bf, bf, bf, bf, bf, bf⟩,1),(⟨.a, .z, .r, .b,bf, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .r, .z,bf, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .z, .r,bf, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .a, .z,bf, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .z, .a,bf, bf, bf, bf, bf, bf⟩,1),(⟨.b, .z, .a, .r,bf, bf, bf, bf, bf, bf⟩,1),(⟨.b, .z, .r, .a,bf, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .b, .z,bf, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .z, .b,bf, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .a, .z,bf, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .z, .a,bf, bf, bf, bf, bf, bf⟩,1),(⟨.r, .z, .a, .b,bf, bf, bf, bf, bf, bf⟩,1),(⟨.r, .z, .b, .a,bf, bf, bf, bf, bf, bf⟩,1),(⟨.z, .a, .b, .r,bf, bf, bf, bf, bf, bf⟩,1),(⟨.z, .a, .r, .b,bf, bf, bf, bf, bf, bf⟩,1),(⟨.z, .b, .a, .r,bf, bf, bf, bf, bf, bf⟩,1),(⟨.z, .b, .r, .a,bf, bf, bf, bf, bf, bf⟩,1),(⟨.z, .r, .a, .b,bf, bf, bf, bf, bf, bf⟩,1),(⟨.z, .r, .b, .a,bf, bf, bf, bf, bf, bf⟩,1)],
[(⟨.a, .b, .r, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .b, .z, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .b, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .r, .z, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .z, .b, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .z, .r, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .a, .r, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .a, .z, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .a, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .r, .z, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .z, .a, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .z, .r, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .b, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .a, .z, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .b, .a, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .b, .z, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .z, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .z, .b, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .a, .b, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .a, .r, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .b, .a, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .b, .r, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .r, .a, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .r, .b, .a,bf, bf, bf, bf, bf, bt⟩,1)],
[(⟨.a, .b, .r, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .b, .z, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .r, .b, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .z, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .z, .b, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .z, .r, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .r, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .a, .z, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .z, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .z, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .z, .r, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .z, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .a, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .z, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .z, .a, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .z, .b, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.z, .a, .b, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .a, .r, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .b, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .b, .r, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .r, .a, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .r, .b, .a,bf, bf, bf, bf, bt, bf⟩,1)],
[(⟨.a, .b, .r, .z,bt, bt, bf, bf, bf, bf⟩,1),(⟨.a, .b, .z, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.a, .r, .b, .z,bt, bt, bf, bf, bf, bf⟩,1),(⟨.a, .r, .z, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.a, .z, .b, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.a, .z, .r, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.b, .a, .r, .z,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .a, .z, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .a, .z,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .r, .z, .a,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .z, .a, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .z, .r, .a,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .b, .z,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .a, .z, .b,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .b, .a, .z,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .b, .z, .a,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .z, .a, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .z, .b, .a,bf, bf, bt, bf, bf, bt⟩,1),(⟨.z, .a, .b, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.z, .a, .r, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.z, .b, .a, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.z, .b, .r, .a,bf, bf, bf, bf, bt, bt⟩,1),(⟨.z, .r, .a, .b,bf, bf, bf, bt, bf, bt⟩,1),(⟨.z, .r, .b, .a,bf, bf, bf, bf, bt, bt⟩,1)],
[(⟨.a, .b, .r, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .b, .z, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .b, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .z, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.a, .z, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.a, .z, .r, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .z, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .r, .a, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .z, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .z, .a, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .z, .r, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .b, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .z, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .a, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .z, .a,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .z, .a, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .z, .b, .a,bf, bt, bf, bf, bf, bf⟩,1),(⟨.z, .a, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .a, .r, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .b, .a, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .b, .r, .a,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .r, .a, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .r, .b, .a,bf, bf, bf, bt, bf, bf⟩,1)],
[(⟨.a, .b, .r, .z,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .b, .z, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .b, .z,bf, bt, bf, bt, bf, bf⟩,1),(⟨.a, .r, .z, .b,bf, bf, bt, bf, bt, bf⟩,1),(⟨.a, .z, .b, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.a, .z, .r, .b,bf, bf, bt, bf, bf, bt⟩,1),(⟨.b, .a, .r, .z,bt, bt, bf, bf, bf, bf⟩,1),(⟨.b, .a, .z, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.b, .r, .a, .z,bt, bt, bf, bf, bf, bf⟩,1),(⟨.b, .r, .z, .a,bt, bf, bt, bf, bf, bf⟩,1),(⟨.b, .z, .a, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.b, .z, .r, .a,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .a, .b, .z,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .a, .z, .b,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .b, .a, .z,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .b, .z, .a,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .z, .a, .b,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .z, .b, .a,bf, bt, bf, bf, bf, bt⟩,1),(⟨.z, .a, .b, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.z, .a, .r, .b,bf, bf, bf, bf, bt, bt⟩,1),(⟨.z, .b, .a, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.z, .b, .r, .a,bf, bf, bf, bt, bt, bf⟩,1),(⟨.z, .r, .a, .b,bf, bf, bf, bf, bt, bt⟩,1),(⟨.z, .r, .b, .a,bf, bf, bf, bt, bf, bt⟩,1)],
[(⟨.a, .b, .r, .z,bf, bt, bf, bt, bf, bf⟩,1),(⟨.a, .b, .z, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.a, .r, .b, .z,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .z, .b,bt, bf, bf, bf, bt, bf⟩,1),(⟨.a, .z, .b, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.a, .z, .r, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .a, .r, .z,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .a, .z, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .r, .a, .z,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .z, .a,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .z, .a, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.b, .z, .r, .a,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .a, .b, .z,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .z, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .a, .z,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .z, .a,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .z, .a, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .z, .b, .a,bf, bt, bt, bf, bf, bf⟩,1),(⟨.z, .a, .b, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.z, .a, .r, .b,bf, bf, bf, bt, bf, bt⟩,1),(⟨.z, .b, .a, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.z, .b, .r, .a,bf, bf, bf, bt, bf, bt⟩,1),(⟨.z, .r, .a, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.z, .r, .b, .a,bf, bf, bf, bt, bt, bf⟩,1)],
[(⟨.a, .b, .z, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .b, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .z, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .a, .z, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .a, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .z, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .a, .b, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .a, .z, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .b, .a, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .b, .z, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .z, .a, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .z, .b, .a,bf, bf, bf, bf, bf, bf⟩,2)]
]
private def allCanonOrbitsZ_c7 : List (List (R4z × ℕ)) := [
[(⟨.a, .b, .z, .z,bt, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .b, .z,bf, bt, bf, bf, bf, bf⟩,2),(⟨.a, .z, .z, .b,bf, bf, bt, bf, bf, bf⟩,2),(⟨.b, .a, .z, .z,bt, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .a, .z,bf, bt, bf, bf, bf, bf⟩,2),(⟨.b, .z, .z, .a,bf, bf, bt, bf, bf, bf⟩,2),(⟨.z, .a, .b, .z,bf, bf, bf, bt, bf, bf⟩,2),(⟨.z, .a, .z, .b,bf, bf, bf, bf, bt, bf⟩,2),(⟨.z, .b, .a, .z,bf, bf, bf, bt, bf, bf⟩,2),(⟨.z, .b, .z, .a,bf, bf, bf, bf, bt, bf⟩,2),(⟨.z, .z, .a, .b,bf, bf, bf, bf, bf, bt⟩,2),(⟨.z, .z, .b, .a,bf, bf, bf, bf, bf, bt⟩,2)],
[(⟨.a, .r, .r, .r,bf, bf, bf, bf, bf, bf⟩,6),(⟨.r, .a, .r, .r,bf, bf, bf, bf, bf, bf⟩,6),(⟨.r, .r, .a, .r,bf, bf, bf, bf, bf, bf⟩,6),(⟨.r, .r, .r, .a,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.a, .r, .r, .r,bt, bf, bf, bf, bf, bf⟩,2),(⟨.a, .r, .r, .r,bf, bt, bf, bf, bf, bf⟩,2),(⟨.a, .r, .r, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .a, .r, .r,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .r, .r,bf, bf, bf, bt, bf, bf⟩,2),(⟨.r, .a, .r, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .a, .r,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .r, .a, .r,bf, bf, bf, bt, bf, bf⟩,2),(⟨.r, .r, .a, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .r, .a,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .r, .r, .a,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .r, .a,bf, bf, bf, bf, bf, bt⟩,2)],
[(⟨.a, .r, .r, .r,bt, bt, bf, bf, bf, bf⟩,2),(⟨.a, .r, .r, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.a, .r, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .a, .r, .r,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .a, .r, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .a, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.r, .r, .a, .r,bf, bt, bf, bt, bf, bf⟩,2),(⟨.r, .r, .a, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .r, .a, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.r, .r, .r, .a,bf, bf, bt, bf, bt, bf⟩,2),(⟨.r, .r, .r, .a,bf, bf, bt, bf, bf, bt⟩,2),(⟨.r, .r, .r, .a,bf, bf, bf, bf, bt, bt⟩,2)],
[(⟨.a, .r, .r, .r,bt, bt, bt, bf, bf, bf⟩,6),(⟨.r, .a, .r, .r,bt, bf, bf, bt, bt, bf⟩,6),(⟨.r, .r, .a, .r,bf, bt, bf, bt, bf, bt⟩,6),(⟨.r, .r, .r, .a,bf, bf, bt, bf, bt, bt⟩,6)],
[(⟨.a, .r, .r, .r,bf, bf, bf, bt, bf, bf⟩,2),(⟨.a, .r, .r, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.a, .r, .r, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.r, .a, .r, .r,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .a, .r, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .a, .r, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .a, .r,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .a, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .r, .a, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .r, .a,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .r, .a,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .r, .r, .a,bf, bf, bf, bt, bf, bf⟩,2)],
[(⟨.a, .r, .r, .r,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .r, .r,bf, bt, bf, bt, bf, bf⟩,1),(⟨.a, .r, .r, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .r, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.a, .r, .r, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.a, .r, .r, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .r, .r,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .r, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .r, .r,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .a, .r, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .a, .r, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.r, .a, .r, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .a, .r,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .a, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .r, .a, .r,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .a, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.r, .r, .a, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .r, .a, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .r, .a,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .r, .a,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .r, .r, .a,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .r, .r, .a,bf, bf, bf, bt, bt, bf⟩,1),(⟨.r, .r, .r, .a,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .r, .a,bf, bf, bf, bt, bf, bt⟩,1)],
[(⟨.a, .r, .r, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.a, .r, .r, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.a, .r, .r, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .a, .r, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .a, .r, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.r, .a, .r, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .a, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .r, .a, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.r, .r, .a, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .r, .a,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .r, .r, .a,bf, bt, bf, bf, bt, bf⟩,2),(⟨.r, .r, .r, .a,bt, bf, bf, bf, bf, bt⟩,2)],
[(⟨.a, .r, .r, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.a, .r, .r, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.a, .r, .r, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.a, .r, .r, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.a, .r, .r, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.a, .r, .r, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .r, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .a, .r, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .a, .r, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .a, .r, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .a, .r, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .a, .r, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .a, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .r, .a, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .r, .a, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .a, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .r, .a, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .r, .a, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .r, .r, .a,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .r, .r, .a,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .r, .r, .a,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .r, .r, .a,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .r, .r, .a,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .r, .a,bf, bt, bf, bf, bt, bt⟩,1)],
[(⟨.a, .r, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.a, .r, .r, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.a, .r, .r, .r,bf, bf, bf, bf, bt, bt⟩,2),(⟨.r, .a, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .a, .r, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .a, .r, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.r, .r, .a, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .r, .a, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .a, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.r, .r, .r, .a,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .r, .r, .a,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .r, .r, .a,bf, bt, bf, bt, bf, bf⟩,2)],
[(⟨.a, .r, .r, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.a, .r, .r, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.a, .r, .r, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .a, .r, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .a, .r, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.r, .a, .r, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .r, .a, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .r, .a, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.r, .r, .a, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .r, .r, .a,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .r, .r, .a,bt, bf, bf, bt, bt, bf⟩,2),(⟨.r, .r, .r, .a,bf, bt, bf, bt, bf, bt⟩,2)],
[(⟨.a, .r, .r, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.a, .r, .r, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.a, .r, .r, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.a, .r, .r, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.a, .r, .r, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.a, .r, .r, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .a, .r, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .a, .r, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .a, .r, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .a, .r, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .r, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .a, .r, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .r, .a, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .r, .a, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .r, .a, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .r, .a, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .r, .a, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .r, .a, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .r, .a,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .r, .r, .a,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .r, .r, .a,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .r, .r, .a,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .r, .r, .a,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .r, .a,bt, bf, bf, bt, bf, bt⟩,1)],
[(⟨.a, .r, .r, .r,bf, bt, bt, bt, bt, bf⟩,2),(⟨.a, .r, .r, .r,bt, bf, bt, bt, bf, bt⟩,2),(⟨.a, .r, .r, .r,bt, bt, bf, bf, bt, bt⟩,2),(⟨.r, .a, .r, .r,bf, bt, bt, bt, bt, bf⟩,2),(⟨.r, .a, .r, .r,bt, bf, bt, bt, bf, bt⟩,2),(⟨.r, .a, .r, .r,bt, bt, bf, bf, bt, bt⟩,2),(⟨.r, .r, .a, .r,bf, bt, bt, bt, bt, bf⟩,2),(⟨.r, .r, .a, .r,bt, bf, bt, bt, bf, bt⟩,2),(⟨.r, .r, .a, .r,bt, bt, bf, bf, bt, bt⟩,2),(⟨.r, .r, .r, .a,bf, bt, bt, bt, bt, bf⟩,2),(⟨.r, .r, .r, .a,bt, bf, bt, bt, bf, bt⟩,2),(⟨.r, .r, .r, .a,bt, bt, bf, bf, bt, bt⟩,2)],
[(⟨.a, .r, .r, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .r, .z, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .r, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .r, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .z, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .a, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .z, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .a, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .r, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .a, .r, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .r, .a, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .r, .r, .a,bf, bf, bf, bf, bf, bf⟩,2)],
[(⟨.a, .r, .r, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .r, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .r, .z, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.a, .r, .z, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.a, .z, .r, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.a, .z, .r, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .r, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .r, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .a, .z, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .a, .z, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .r, .a, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .a, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .z, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .z, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .z, .a, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .z, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .z, .r, .a,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .z, .r, .a,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .a, .r, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .a, .r, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .r, .a, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .r, .a, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .r, .r, .a,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .r, .r, .a,bf, bf, bf, bf, bf, bt⟩,1)]
]
private def allCanonOrbitsZ_c8 : List (List (R4z × ℕ)) := [
[(⟨.a, .r, .r, .z,bt, bt, bf, bf, bf, bf⟩,2),(⟨.a, .r, .z, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.a, .z, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .a, .r, .z,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .a, .z, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .a, .z,bf, bt, bf, bt, bf, bf⟩,2),(⟨.r, .r, .z, .a,bf, bf, bt, bf, bt, bf⟩,2),(⟨.r, .z, .a, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .z, .r, .a,bf, bf, bt, bf, bf, bt⟩,2),(⟨.z, .a, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.z, .r, .a, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.z, .r, .r, .a,bf, bf, bf, bf, bt, bt⟩,2)],
[(⟨.a, .r, .r, .z,bf, bf, bf, bt, bf, bf⟩,2),(⟨.a, .r, .z, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.a, .z, .r, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.r, .a, .r, .z,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .a, .z, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .r, .a, .z,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .z, .a,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .a, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .z, .r, .a,bf, bt, bf, bf, bf, bf⟩,2),(⟨.z, .a, .r, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.z, .r, .a, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.z, .r, .r, .a,bf, bf, bf, bt, bf, bf⟩,2)],
[(⟨.a, .r, .r, .z,bt, bf, bf, bt, bf, bf⟩,1),(⟨.a, .r, .r, .z,bf, bt, bf, bt, bf, bf⟩,1),(⟨.a, .r, .z, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.a, .r, .z, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.a, .z, .r, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.a, .z, .r, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .a, .r, .z,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .a, .r, .z,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .a, .z, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .a, .z, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .r, .a, .z,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .a, .z,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .z, .a,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .z, .a,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .z, .a, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .z, .a, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .z, .r, .a,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .z, .r, .a,bf, bt, bf, bf, bf, bt⟩,1),(⟨.z, .a, .r, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.z, .a, .r, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.z, .r, .a, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.z, .r, .a, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.z, .r, .r, .a,bf, bf, bf, bt, bt, bf⟩,1),(⟨.z, .r, .r, .a,bf, bf, bf, bt, bf, bt⟩,1)],
[(⟨.a, .r, .z, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .r, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .z, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .a, .z, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .a, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .z, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .a, .r, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .a, .z, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .r, .a, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .r, .z, .a,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .z, .a, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .z, .r, .a,bf, bf, bf, bf, bf, bf⟩,2)],
[(⟨.a, .r, .z, .z,bt, bf, bf, bf, bf, bf⟩,2),(⟨.a, .z, .r, .z,bf, bt, bf, bf, bf, bf⟩,2),(⟨.a, .z, .z, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .a, .z, .z,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .a, .z,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .z, .z, .a,bf, bf, bt, bf, bf, bf⟩,2),(⟨.z, .a, .r, .z,bf, bf, bf, bt, bf, bf⟩,2),(⟨.z, .a, .z, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.z, .r, .a, .z,bf, bf, bf, bt, bf, bf⟩,2),(⟨.z, .r, .z, .a,bf, bf, bf, bf, bt, bf⟩,2),(⟨.z, .z, .a, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.z, .z, .r, .a,bf, bf, bf, bf, bf, bt⟩,2)],
[(⟨.a, .z, .z, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .a, .z, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .z, .a, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .z, .z, .a,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.b, .b, .b, .b,bf, bf, bf, bf, bf, bf⟩,24)],
[(⟨.b, .b, .b, .r,bf, bf, bf, bf, bf, bf⟩,6),(⟨.b, .b, .r, .b,bf, bf, bf, bf, bf, bf⟩,6),(⟨.b, .r, .b, .b,bf, bf, bf, bf, bf, bf⟩,6),(⟨.r, .b, .b, .b,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.b, .b, .b, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.b, .b, .b, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.b, .b, .b, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.b, .b, .r, .b,bf, bt, bf, bf, bf, bf⟩,2),(⟨.b, .b, .r, .b,bf, bf, bf, bt, bf, bf⟩,2),(⟨.b, .b, .r, .b,bf, bf, bf, bf, bf, bt⟩,2),(⟨.b, .r, .b, .b,bt, bf, bf, bf, bf, bf⟩,2),(⟨.b, .r, .b, .b,bf, bf, bf, bt, bf, bf⟩,2),(⟨.b, .r, .b, .b,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .b, .b, .b,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .b, .b,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .b, .b, .b,bf, bf, bt, bf, bf, bf⟩,2)],
[(⟨.b, .b, .b, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.b, .b, .b, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.b, .b, .b, .r,bf, bf, bf, bf, bt, bt⟩,2),(⟨.b, .b, .r, .b,bf, bt, bf, bt, bf, bf⟩,2),(⟨.b, .b, .r, .b,bf, bt, bf, bf, bf, bt⟩,2),(⟨.b, .b, .r, .b,bf, bf, bf, bt, bf, bt⟩,2),(⟨.b, .r, .b, .b,bt, bf, bf, bt, bf, bf⟩,2),(⟨.b, .r, .b, .b,bt, bf, bf, bf, bt, bf⟩,2),(⟨.b, .r, .b, .b,bf, bf, bf, bt, bt, bf⟩,2),(⟨.r, .b, .b, .b,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .b, .b, .b,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .b, .b, .b,bf, bt, bt, bf, bf, bf⟩,2)],
[(⟨.b, .b, .b, .r,bf, bf, bt, bf, bt, bt⟩,6),(⟨.b, .b, .r, .b,bf, bt, bf, bt, bf, bt⟩,6),(⟨.b, .r, .b, .b,bt, bf, bf, bt, bt, bf⟩,6),(⟨.r, .b, .b, .b,bt, bt, bt, bf, bf, bf⟩,6)],
[(⟨.b, .b, .b, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.b, .b, .z, .b,bf, bf, bf, bf, bf, bf⟩,6),(⟨.b, .z, .b, .b,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .b, .b, .b,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.b, .b, .r, .r,bf, bf, bf, bf, bf, bf⟩,4),(⟨.b, .r, .b, .r,bf, bf, bf, bf, bf, bf⟩,4),(⟨.b, .r, .r, .b,bf, bf, bf, bf, bf, bf⟩,4),(⟨.r, .b, .b, .r,bf, bf, bf, bf, bf, bf⟩,4),(⟨.r, .b, .r, .b,bf, bf, bf, bf, bf, bf⟩,4),(⟨.r, .r, .b, .b,bf, bf, bf, bf, bf, bf⟩,4)],
[(⟨.b, .b, .r, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .b, .r, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .b, .r, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .b, .r, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .b, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .b, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .r, .b, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .r, .r, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .r, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .r, .r, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .r, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .b, .b, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .b, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .b, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .b, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .b, .r, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .r, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .r, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .b, .r, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .r, .b, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .b, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .b, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .b, .b,bf, bf, bf, bf, bt, bf⟩,1)],
[(⟨.b, .b, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.b, .b, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.b, .r, .b, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.b, .r, .b, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.b, .r, .r, .b,bt, bt, bf, bf, bf, bf⟩,2),(⟨.b, .r, .r, .b,bf, bf, bf, bf, bt, bt⟩,2),(⟨.r, .b, .b, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .b, .b, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .b, .r, .b,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .b, .r, .b,bf, bf, bt, bf, bf, bt⟩,2),(⟨.r, .r, .b, .b,bf, bt, bf, bt, bf, bf⟩,2),(⟨.r, .r, .b, .b,bf, bf, bt, bf, bt, bf⟩,2)],
[(⟨.b, .b, .r, .r,bf, bt, bf, bt, bf, bf⟩,2),(⟨.b, .b, .r, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.b, .r, .b, .r,bt, bf, bf, bt, bf, bf⟩,2),(⟨.b, .r, .b, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.b, .r, .r, .b,bt, bf, bf, bf, bt, bf⟩,2),(⟨.b, .r, .r, .b,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .b, .b, .r,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .b, .b, .r,bf, bf, bf, bf, bt, bt⟩,2),(⟨.r, .b, .r, .b,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .b, .r, .b,bf, bf, bf, bt, bf, bt⟩,2),(⟨.r, .r, .b, .b,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .r, .b, .b,bf, bf, bf, bt, bt, bf⟩,2)]
]
private def allCanonOrbitsZ_c9 : List (List (R4z × ℕ)) := [
[(⟨.b, .b, .r, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.b, .b, .r, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.b, .r, .b, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.b, .r, .b, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.b, .r, .r, .b,bf, bt, bf, bf, bt, bf⟩,2),(⟨.b, .r, .r, .b,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .b, .b, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.r, .b, .b, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .b, .r, .b,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .b, .r, .b,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .b, .b,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .r, .b, .b,bf, bt, bf, bf, bt, bf⟩,2)],
[(⟨.b, .b, .r, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.b, .b, .r, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.b, .b, .r, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.b, .b, .r, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.b, .r, .b, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.b, .r, .b, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.b, .r, .b, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.b, .r, .b, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.b, .r, .r, .b,bt, bt, bf, bf, bt, bf⟩,1),(⟨.b, .r, .r, .b,bt, bt, bf, bf, bf, bt⟩,1),(⟨.b, .r, .r, .b,bt, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .r, .b,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .b, .b, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .b, .b, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .b, .b, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .b, .b, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .b, .r, .b,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .b, .r, .b,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .r, .b,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .b, .r, .b,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .r, .b, .b,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .r, .b, .b,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .r, .b, .b,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .r, .b, .b,bf, bf, bt, bt, bt, bf⟩,1)],
[(⟨.b, .b, .r, .r,bf, bt, bt, bt, bt, bf⟩,4),(⟨.b, .r, .b, .r,bt, bf, bt, bt, bf, bt⟩,4),(⟨.b, .r, .r, .b,bt, bt, bf, bf, bt, bt⟩,4),(⟨.r, .b, .b, .r,bt, bt, bf, bf, bt, bt⟩,4),(⟨.r, .b, .r, .b,bt, bf, bt, bt, bf, bt⟩,4),(⟨.r, .r, .b, .b,bf, bt, bt, bt, bt, bf⟩,4)],
[(⟨.b, .b, .r, .r,bf, bf, bf, bf, bf, bt⟩,4),(⟨.b, .r, .b, .r,bf, bf, bf, bf, bt, bf⟩,4),(⟨.b, .r, .r, .b,bf, bf, bf, bt, bf, bf⟩,4),(⟨.r, .b, .b, .r,bf, bf, bt, bf, bf, bf⟩,4),(⟨.r, .b, .r, .b,bf, bt, bf, bf, bf, bf⟩,4),(⟨.r, .r, .b, .b,bt, bf, bf, bf, bf, bf⟩,4)],
[(⟨.b, .b, .r, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .b, .r, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.b, .b, .r, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.b, .b, .r, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .b, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .b, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .r, .b, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.b, .r, .b, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .r, .b,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .r, .b,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .r, .r, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.b, .r, .r, .b,bf, bf, bf, bt, bf, bt⟩,1),(⟨.r, .b, .b, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .b, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .b, .b, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .b, .b, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .r, .b,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .r, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .b, .r, .b,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .b, .r, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .b, .b,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .b, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .b, .b,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .b, .b,bt, bf, bf, bf, bt, bf⟩,1)],
[(⟨.b, .b, .r, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.b, .b, .r, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.b, .r, .b, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.b, .r, .b, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.b, .r, .r, .b,bt, bf, bf, bt, bt, bf⟩,2),(⟨.b, .r, .r, .b,bf, bt, bf, bt, bf, bt⟩,2),(⟨.r, .b, .b, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .b, .b, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .b, .r, .b,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .b, .r, .b,bf, bt, bf, bt, bf, bt⟩,2),(⟨.r, .r, .b, .b,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .r, .b, .b,bt, bf, bf, bt, bt, bf⟩,2)],
[(⟨.b, .b, .r, .r,bf, bf, bt, bt, bf, bt⟩,2),(⟨.b, .b, .r, .r,bf, bt, bf, bf, bt, bt⟩,2),(⟨.b, .r, .b, .r,bf, bf, bt, bt, bt, bf⟩,2),(⟨.b, .r, .b, .r,bt, bf, bf, bf, bt, bt⟩,2),(⟨.b, .r, .r, .b,bf, bt, bf, bt, bt, bf⟩,2),(⟨.b, .r, .r, .b,bt, bf, bf, bt, bf, bt⟩,2),(⟨.r, .b, .b, .r,bf, bt, bt, bf, bt, bf⟩,2),(⟨.r, .b, .b, .r,bt, bf, bt, bf, bf, bt⟩,2),(⟨.r, .b, .r, .b,bf, bt, bt, bt, bf, bf⟩,2),(⟨.r, .b, .r, .b,bt, bt, bf, bf, bf, bt⟩,2),(⟨.r, .r, .b, .b,bt, bf, bt, bt, bf, bf⟩,2),(⟨.r, .r, .b, .b,bt, bt, bf, bf, bt, bf⟩,2)],
[(⟨.b, .b, .r, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .b, .z, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .r, .b, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .r, .z, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .b, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .r, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .b, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .z, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .b, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .b, .b, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .b, .r, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .r, .b, .b,bf, bf, bf, bf, bf, bf⟩,2)],
[(⟨.b, .b, .r, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .b, .r, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .b, .z, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .b, .z, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .b, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .b, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .z, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .z, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.b, .z, .b, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .z, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.b, .z, .r, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .z, .r, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .b, .b, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .b, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .z, .b,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .z, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .z, .b, .b,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .z, .b, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.z, .b, .b, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .b, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .b, .r, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .b, .r, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .r, .b, .b,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .r, .b, .b,bf, bf, bf, bf, bt, bf⟩,1)],
[(⟨.b, .b, .r, .z,bf, bt, bf, bt, bf, bf⟩,2),(⟨.b, .b, .z, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.b, .r, .b, .z,bt, bf, bf, bt, bf, bf⟩,2),(⟨.b, .r, .z, .b,bt, bf, bf, bf, bt, bf⟩,2),(⟨.b, .z, .b, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.b, .z, .r, .b,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .b, .b, .z,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .b, .z, .b,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .z, .b, .b,bf, bt, bt, bf, bf, bf⟩,2),(⟨.z, .b, .b, .r,bf, bf, bf, bf, bt, bt⟩,2),(⟨.z, .b, .r, .b,bf, bf, bf, bt, bf, bt⟩,2),(⟨.z, .r, .b, .b,bf, bf, bf, bt, bt, bf⟩,2)],
[(⟨.b, .b, .z, .z,bf, bf, bf, bf, bf, bf⟩,4),(⟨.b, .z, .b, .z,bf, bf, bf, bf, bf, bf⟩,4),(⟨.b, .z, .z, .b,bf, bf, bf, bf, bf, bf⟩,4),(⟨.z, .b, .b, .z,bf, bf, bf, bf, bf, bf⟩,4),(⟨.z, .b, .z, .b,bf, bf, bf, bf, bf, bf⟩,4),(⟨.z, .z, .b, .b,bf, bf, bf, bf, bf, bf⟩,4)],
[(⟨.b, .r, .r, .r,bf, bf, bf, bf, bf, bf⟩,6),(⟨.r, .b, .r, .r,bf, bf, bf, bf, bf, bf⟩,6),(⟨.r, .r, .b, .r,bf, bf, bf, bf, bf, bf⟩,6),(⟨.r, .r, .r, .b,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.b, .r, .r, .r,bt, bf, bf, bf, bf, bf⟩,2),(⟨.b, .r, .r, .r,bf, bt, bf, bf, bf, bf⟩,2),(⟨.b, .r, .r, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .b, .r, .r,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .r, .r,bf, bf, bf, bt, bf, bf⟩,2),(⟨.r, .b, .r, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .b, .r,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .r, .b, .r,bf, bf, bf, bt, bf, bf⟩,2),(⟨.r, .r, .b, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .r, .b,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .r, .r, .b,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .r, .b,bf, bf, bf, bf, bf, bt⟩,2)],
[(⟨.b, .r, .r, .r,bt, bt, bf, bf, bf, bf⟩,2),(⟨.b, .r, .r, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.b, .r, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .b, .r, .r,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .b, .r, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .b, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.r, .r, .b, .r,bf, bt, bf, bt, bf, bf⟩,2),(⟨.r, .r, .b, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .r, .b, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.r, .r, .r, .b,bf, bf, bt, bf, bt, bf⟩,2),(⟨.r, .r, .r, .b,bf, bf, bt, bf, bf, bt⟩,2),(⟨.r, .r, .r, .b,bf, bf, bf, bf, bt, bt⟩,2)],
[(⟨.b, .r, .r, .r,bt, bt, bt, bf, bf, bf⟩,6),(⟨.r, .b, .r, .r,bt, bf, bf, bt, bt, bf⟩,6),(⟨.r, .r, .b, .r,bf, bt, bf, bt, bf, bt⟩,6),(⟨.r, .r, .r, .b,bf, bf, bt, bf, bt, bt⟩,6)]
]
private def allCanonOrbitsZ_c10 : List (List (R4z × ℕ)) := [
[(⟨.b, .r, .r, .r,bf, bf, bf, bt, bf, bf⟩,2),(⟨.b, .r, .r, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.b, .r, .r, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.r, .b, .r, .r,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .b, .r, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .b, .r, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .b, .r,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .b, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .r, .b, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .r, .b,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .r, .b,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .r, .r, .b,bf, bf, bf, bt, bf, bf⟩,2)],
[(⟨.b, .r, .r, .r,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .r, .r,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .r, .r, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .r, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .r, .r, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .r, .r, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .r, .r,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .r, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .r, .r,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .b, .r, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .b, .r, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.r, .b, .r, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .b, .r,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .b, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .r, .b, .r,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .b, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.r, .r, .b, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .r, .b, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .r, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .r, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .r, .r, .b,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .r, .r, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.r, .r, .r, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .r, .b,bf, bf, bf, bt, bf, bt⟩,1)],
[(⟨.b, .r, .r, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.b, .r, .r, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.b, .r, .r, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .b, .r, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .b, .r, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.r, .b, .r, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .b, .r,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .r, .b, .r,bf, bt, bf, bf, bt, bf⟩,2),(⟨.r, .r, .b, .r,bt, bf, bf, bf, bf, bt⟩,2),(⟨.r, .r, .r, .b,bf, bf, bt, bt, bf, bf⟩,2),(⟨.r, .r, .r, .b,bf, bt, bf, bf, bt, bf⟩,2),(⟨.r, .r, .r, .b,bt, bf, bf, bf, bf, bt⟩,2)],
[(⟨.b, .r, .r, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.b, .r, .r, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.b, .r, .r, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.b, .r, .r, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.b, .r, .r, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.b, .r, .r, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .r, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .b, .r, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .b, .r, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .b, .r, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .b, .r, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .b, .r, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .b, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .r, .b, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .r, .b, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .b, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.r, .r, .b, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .r, .b, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .r, .r, .b,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .r, .r, .b,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .r, .r, .b,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .r, .r, .b,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .r, .r, .b,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .r, .b,bf, bt, bf, bf, bt, bt⟩,1)],
[(⟨.b, .r, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.b, .r, .r, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.b, .r, .r, .r,bf, bf, bf, bf, bt, bt⟩,2),(⟨.r, .b, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .b, .r, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .b, .r, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.r, .r, .b, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .r, .b, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .b, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.r, .r, .r, .b,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .r, .r, .b,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .r, .r, .b,bf, bt, bf, bt, bf, bf⟩,2)],
[(⟨.b, .r, .r, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.b, .r, .r, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.b, .r, .r, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .b, .r, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .b, .r, .r,bf, bt, bf, bt, bf, bt⟩,2),(⟨.r, .b, .r, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .r, .b, .r,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .r, .b, .r,bt, bf, bf, bt, bt, bf⟩,2),(⟨.r, .r, .b, .r,bf, bf, bt, bf, bt, bt⟩,2),(⟨.r, .r, .r, .b,bt, bt, bt, bf, bf, bf⟩,2),(⟨.r, .r, .r, .b,bt, bf, bf, bt, bt, bf⟩,2),(⟨.r, .r, .r, .b,bf, bt, bf, bt, bf, bt⟩,2)],
[(⟨.b, .r, .r, .r,bf, bt, bf, bt, bt, bf⟩,1),(⟨.b, .r, .r, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.b, .r, .r, .r,bt, bf, bf, bt, bf, bt⟩,1),(⟨.b, .r, .r, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.b, .r, .r, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.b, .r, .r, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .b, .r, .r,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .b, .r, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .b, .r, .r,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .b, .r, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .r, .r,bf, bf, bt, bt, bf, bt⟩,1),(⟨.r, .b, .r, .r,bf, bt, bf, bf, bt, bt⟩,1),(⟨.r, .r, .b, .r,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .r, .b, .r,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .r, .b, .r,bf, bt, bt, bf, bt, bf⟩,1),(⟨.r, .r, .b, .r,bf, bf, bt, bt, bt, bf⟩,1),(⟨.r, .r, .b, .r,bt, bf, bt, bf, bf, bt⟩,1),(⟨.r, .r, .b, .r,bt, bf, bf, bf, bt, bt⟩,1),(⟨.r, .r, .r, .b,bt, bf, bt, bt, bf, bf⟩,1),(⟨.r, .r, .r, .b,bf, bt, bt, bt, bf, bf⟩,1),(⟨.r, .r, .r, .b,bt, bt, bf, bf, bt, bf⟩,1),(⟨.r, .r, .r, .b,bf, bt, bf, bt, bt, bf⟩,1),(⟨.r, .r, .r, .b,bt, bt, bf, bf, bf, bt⟩,1),(⟨.r, .r, .r, .b,bt, bf, bf, bt, bf, bt⟩,1)],
[(⟨.b, .r, .r, .r,bf, bt, bt, bt, bt, bf⟩,2),(⟨.b, .r, .r, .r,bt, bf, bt, bt, bf, bt⟩,2),(⟨.b, .r, .r, .r,bt, bt, bf, bf, bt, bt⟩,2),(⟨.r, .b, .r, .r,bf, bt, bt, bt, bt, bf⟩,2),(⟨.r, .b, .r, .r,bt, bf, bt, bt, bf, bt⟩,2),(⟨.r, .b, .r, .r,bt, bt, bf, bf, bt, bt⟩,2),(⟨.r, .r, .b, .r,bf, bt, bt, bt, bt, bf⟩,2),(⟨.r, .r, .b, .r,bt, bf, bt, bt, bf, bt⟩,2),(⟨.r, .r, .b, .r,bt, bt, bf, bf, bt, bt⟩,2),(⟨.r, .r, .r, .b,bf, bt, bt, bt, bt, bf⟩,2),(⟨.r, .r, .r, .b,bt, bf, bt, bt, bf, bt⟩,2),(⟨.r, .r, .r, .b,bt, bt, bf, bf, bt, bt⟩,2)],
[(⟨.b, .r, .r, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .r, .z, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .r, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .r, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .z, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .b, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .z, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .b, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .r, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .b, .r, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .r, .b, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .r, .r, .b,bf, bf, bf, bf, bf, bf⟩,2)],
[(⟨.b, .r, .r, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .r, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .r, .z, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.b, .r, .z, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.b, .z, .r, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.b, .z, .r, .r,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .r, .z,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .r, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .b, .z, .r,bt, bf, bf, bf, bf, bf⟩,1),(⟨.r, .b, .z, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .r, .b, .z,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .b, .z,bf, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .z, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .z, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.r, .z, .b, .r,bf, bt, bf, bf, bf, bf⟩,1),(⟨.r, .z, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.r, .z, .r, .b,bf, bf, bt, bf, bf, bf⟩,1),(⟨.r, .z, .r, .b,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .b, .r, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .b, .r, .r,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .r, .b, .r,bf, bf, bf, bt, bf, bf⟩,1),(⟨.z, .r, .b, .r,bf, bf, bf, bf, bf, bt⟩,1),(⟨.z, .r, .r, .b,bf, bf, bf, bf, bt, bf⟩,1),(⟨.z, .r, .r, .b,bf, bf, bf, bf, bf, bt⟩,1)],
[(⟨.b, .r, .r, .z,bt, bt, bf, bf, bf, bf⟩,2),(⟨.b, .r, .z, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.b, .z, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .b, .r, .z,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .b, .z, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .b, .z,bf, bt, bf, bt, bf, bf⟩,2),(⟨.r, .r, .z, .b,bf, bf, bt, bf, bt, bf⟩,2),(⟨.r, .z, .b, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .z, .r, .b,bf, bf, bt, bf, bf, bt⟩,2),(⟨.z, .b, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.z, .r, .b, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.z, .r, .r, .b,bf, bf, bf, bf, bt, bt⟩,2)],
[(⟨.b, .r, .r, .z,bf, bf, bf, bt, bf, bf⟩,2),(⟨.b, .r, .z, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.b, .z, .r, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.r, .b, .r, .z,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .b, .z, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .r, .b, .z,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .z, .b,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .b, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .z, .r, .b,bf, bt, bf, bf, bf, bf⟩,2),(⟨.z, .b, .r, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.z, .r, .b, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.z, .r, .r, .b,bf, bf, bf, bt, bf, bf⟩,2)],
[(⟨.b, .r, .r, .z,bt, bf, bf, bt, bf, bf⟩,1),(⟨.b, .r, .r, .z,bf, bt, bf, bt, bf, bf⟩,1),(⟨.b, .r, .z, .r,bt, bf, bf, bf, bt, bf⟩,1),(⟨.b, .r, .z, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.b, .z, .r, .r,bf, bt, bf, bf, bf, bt⟩,1),(⟨.b, .z, .r, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .b, .r, .z,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .b, .r, .z,bf, bt, bf, bt, bf, bf⟩,1),(⟨.r, .b, .z, .r,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .b, .z, .r,bf, bf, bt, bf, bt, bf⟩,1),(⟨.r, .r, .b, .z,bt, bt, bf, bf, bf, bf⟩,1),(⟨.r, .r, .b, .z,bt, bf, bf, bt, bf, bf⟩,1),(⟨.r, .r, .z, .b,bt, bf, bt, bf, bf, bf⟩,1),(⟨.r, .r, .z, .b,bt, bf, bf, bf, bt, bf⟩,1),(⟨.r, .z, .b, .r,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .z, .b, .r,bf, bf, bt, bf, bf, bt⟩,1),(⟨.r, .z, .r, .b,bf, bt, bt, bf, bf, bf⟩,1),(⟨.r, .z, .r, .b,bf, bt, bf, bf, bf, bt⟩,1),(⟨.z, .b, .r, .r,bf, bf, bf, bt, bf, bt⟩,1),(⟨.z, .b, .r, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.z, .r, .b, .r,bf, bf, bf, bt, bt, bf⟩,1),(⟨.z, .r, .b, .r,bf, bf, bf, bf, bt, bt⟩,1),(⟨.z, .r, .r, .b,bf, bf, bf, bt, bt, bf⟩,1),(⟨.z, .r, .r, .b,bf, bf, bf, bt, bf, bt⟩,1)],
[(⟨.b, .r, .z, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .r, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .z, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .b, .z, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .b, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .z, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .b, .r, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .b, .z, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .r, .b, .z,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .r, .z, .b,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .z, .b, .r,bf, bf, bf, bf, bf, bf⟩,2),(⟨.z, .z, .r, .b,bf, bf, bf, bf, bf, bf⟩,2)],
[(⟨.b, .r, .z, .z,bt, bf, bf, bf, bf, bf⟩,2),(⟨.b, .z, .r, .z,bf, bt, bf, bf, bf, bf⟩,2),(⟨.b, .z, .z, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .b, .z, .z,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .z, .b, .z,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .z, .z, .b,bf, bf, bt, bf, bf, bf⟩,2),(⟨.z, .b, .r, .z,bf, bf, bf, bt, bf, bf⟩,2),(⟨.z, .b, .z, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.z, .r, .b, .z,bf, bf, bf, bt, bf, bf⟩,2),(⟨.z, .r, .z, .b,bf, bf, bf, bf, bt, bf⟩,2),(⟨.z, .z, .b, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.z, .z, .r, .b,bf, bf, bf, bf, bf, bt⟩,2)]
]
private def allCanonOrbitsZ_c11 : List (List (R4z × ℕ)) := [
[(⟨.b, .z, .z, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .b, .z, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .z, .b, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .z, .z, .b,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.r, .r, .r, .r,bf, bf, bf, bf, bf, bf⟩,24)],
[(⟨.r, .r, .r, .r,bt, bf, bf, bf, bf, bf⟩,4),(⟨.r, .r, .r, .r,bf, bt, bf, bf, bf, bf⟩,4),(⟨.r, .r, .r, .r,bf, bf, bt, bf, bf, bf⟩,4),(⟨.r, .r, .r, .r,bf, bf, bf, bt, bf, bf⟩,4),(⟨.r, .r, .r, .r,bf, bf, bf, bf, bt, bf⟩,4),(⟨.r, .r, .r, .r,bf, bf, bf, bf, bf, bt⟩,4)],
[(⟨.r, .r, .r, .r,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .r, .r, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .r, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .r, .r, .r,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .r, .r, .r,bf, bt, bf, bt, bf, bf⟩,2),(⟨.r, .r, .r, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .r, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.r, .r, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.r, .r, .r, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .r, .r, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.r, .r, .r, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.r, .r, .r, .r,bf, bf, bf, bf, bt, bt⟩,2)],
[(⟨.r, .r, .r, .r,bt, bt, bt, bf, bf, bf⟩,6),(⟨.r, .r, .r, .r,bt, bf, bf, bt, bt, bf⟩,6),(⟨.r, .r, .r, .r,bf, bt, bf, bt, bf, bt⟩,6),(⟨.r, .r, .r, .r,bf, bf, bt, bf, bt, bt⟩,6)],
[(⟨.r, .r, .r, .r,bf, bf, bt, bt, bf, bf⟩,8),(⟨.r, .r, .r, .r,bf, bt, bf, bf, bt, bf⟩,8),(⟨.r, .r, .r, .r,bt, bf, bf, bf, bf, bt⟩,8)],
[(⟨.r, .r, .r, .r,bt, bf, bt, bt, bf, bf⟩,2),(⟨.r, .r, .r, .r,bf, bt, bt, bt, bf, bf⟩,2),(⟨.r, .r, .r, .r,bt, bt, bf, bf, bt, bf⟩,2),(⟨.r, .r, .r, .r,bf, bt, bt, bf, bt, bf⟩,2),(⟨.r, .r, .r, .r,bf, bt, bf, bt, bt, bf⟩,2),(⟨.r, .r, .r, .r,bf, bf, bt, bt, bt, bf⟩,2),(⟨.r, .r, .r, .r,bt, bt, bf, bf, bf, bt⟩,2),(⟨.r, .r, .r, .r,bt, bf, bt, bf, bf, bt⟩,2),(⟨.r, .r, .r, .r,bt, bf, bf, bt, bf, bt⟩,2),(⟨.r, .r, .r, .r,bf, bf, bt, bt, bf, bt⟩,2),(⟨.r, .r, .r, .r,bt, bf, bf, bf, bt, bt⟩,2),(⟨.r, .r, .r, .r,bf, bt, bf, bf, bt, bt⟩,2)],
[(⟨.r, .r, .r, .r,bf, bt, bt, bt, bt, bf⟩,8),(⟨.r, .r, .r, .r,bt, bf, bt, bt, bf, bt⟩,8),(⟨.r, .r, .r, .r,bt, bt, bf, bf, bt, bt⟩,8)],
[(⟨.r, .r, .r, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.r, .r, .z, .r,bf, bf, bf, bf, bf, bf⟩,6),(⟨.r, .z, .r, .r,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .r, .r, .r,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.r, .r, .r, .z,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .r, .z,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .r, .r, .z,bf, bf, bf, bt, bf, bf⟩,2),(⟨.r, .r, .z, .r,bt, bf, bf, bf, bf, bf⟩,2),(⟨.r, .r, .z, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .r, .z, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.r, .z, .r, .r,bf, bt, bf, bf, bf, bf⟩,2),(⟨.r, .z, .r, .r,bf, bf, bt, bf, bf, bf⟩,2),(⟨.r, .z, .r, .r,bf, bf, bf, bf, bf, bt⟩,2),(⟨.z, .r, .r, .r,bf, bf, bf, bt, bf, bf⟩,2),(⟨.z, .r, .r, .r,bf, bf, bf, bf, bt, bf⟩,2),(⟨.z, .r, .r, .r,bf, bf, bf, bf, bf, bt⟩,2)],
[(⟨.r, .r, .r, .z,bt, bt, bf, bf, bf, bf⟩,2),(⟨.r, .r, .r, .z,bt, bf, bf, bt, bf, bf⟩,2),(⟨.r, .r, .r, .z,bf, bt, bf, bt, bf, bf⟩,2),(⟨.r, .r, .z, .r,bt, bf, bt, bf, bf, bf⟩,2),(⟨.r, .r, .z, .r,bt, bf, bf, bf, bt, bf⟩,2),(⟨.r, .r, .z, .r,bf, bf, bt, bf, bt, bf⟩,2),(⟨.r, .z, .r, .r,bf, bt, bt, bf, bf, bf⟩,2),(⟨.r, .z, .r, .r,bf, bt, bf, bf, bf, bt⟩,2),(⟨.r, .z, .r, .r,bf, bf, bt, bf, bf, bt⟩,2),(⟨.z, .r, .r, .r,bf, bf, bf, bt, bt, bf⟩,2),(⟨.z, .r, .r, .r,bf, bf, bf, bt, bf, bt⟩,2),(⟨.z, .r, .r, .r,bf, bf, bf, bf, bt, bt⟩,2)],
[(⟨.r, .r, .z, .z,bf, bf, bf, bf, bf, bf⟩,4),(⟨.r, .z, .r, .z,bf, bf, bf, bf, bf, bf⟩,4),(⟨.r, .z, .z, .r,bf, bf, bf, bf, bf, bf⟩,4),(⟨.z, .r, .r, .z,bf, bf, bf, bf, bf, bf⟩,4),(⟨.z, .r, .z, .r,bf, bf, bf, bf, bf, bf⟩,4),(⟨.z, .z, .r, .r,bf, bf, bf, bf, bf, bf⟩,4)],
[(⟨.r, .r, .z, .z,bt, bf, bf, bf, bf, bf⟩,4),(⟨.r, .z, .r, .z,bf, bt, bf, bf, bf, bf⟩,4),(⟨.r, .z, .z, .r,bf, bf, bt, bf, bf, bf⟩,4),(⟨.z, .r, .r, .z,bf, bf, bf, bt, bf, bf⟩,4),(⟨.z, .r, .z, .r,bf, bf, bf, bf, bt, bf⟩,4),(⟨.z, .z, .r, .r,bf, bf, bf, bf, bf, bt⟩,4)],
[(⟨.r, .z, .z, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .r, .z, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .z, .r, .z,bf, bf, bf, bf, bf, bf⟩,6),(⟨.z, .z, .z, .r,bf, bf, bf, bf, bf, bf⟩,6)],
[(⟨.z, .z, .z, .z,bf, bf, bf, bf, bf, bf⟩,24)]
]
private def allCanonOrbitsZ_0 : List (List (R4z × ℕ)) := allCanonOrbitsZ_c0 ++ allCanonOrbitsZ_c1 ++ allCanonOrbitsZ_c2 ++ allCanonOrbitsZ_c3
private def allCanonOrbitsZ_1 : List (List (R4z × ℕ)) := allCanonOrbitsZ_c4 ++ allCanonOrbitsZ_c5 ++ allCanonOrbitsZ_c6 ++ allCanonOrbitsZ_c7
private def allCanonOrbitsZ_2 : List (List (R4z × ℕ)) := allCanonOrbitsZ_c8 ++ allCanonOrbitsZ_c9 ++ allCanonOrbitsZ_c10 ++ allCanonOrbitsZ_c11
private def allCanonOrbitsZ : List (List (R4z × ℕ)) := allCanonOrbitsZ_0 ++ allCanonOrbitsZ_1 ++ allCanonOrbitsZ_2

private lemma allCanonOrbitsZ_eq_map : allCanonOrbitsZ = allCanonsZ.map canonOrbitOf := by
  decide +kernel

private lemma allCanonOrbitsZ_all_of_3 (p : List (R4z × Nat) → Bool)
    (h0 : allCanonOrbitsZ_0.all p = true)
    (h1 : allCanonOrbitsZ_1.all p = true)
    (h2 : allCanonOrbitsZ_2.all p = true) :
    allCanonOrbitsZ.all p = true := by
  rw [show allCanonOrbitsZ = allCanonOrbitsZ_0 ++ allCanonOrbitsZ_1 ++ allCanonOrbitsZ_2 from rfl,
    List.all_append, List.all_append, h0, h1, h2]; rfl

set_option maxHeartbeats 3200000 in
private lemma allCanonsZ_neg_of_buckets (b : CertBucketsZ) (hok : b.ok = true)
    (horb : allCanonOrbitsZ.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ b) orb)) = true) :
    allCanonsZ.all (fun g => isNegInt (symEvalZ (evalCertZ b.allLin b.allSos) g)) = true := by
  rw [List.all_eq_true]
  intro g hg
  have horb_g : isNegInt (symEvalOrbitZ (evalBucketsFastZ b) (canonOrbitOf g)) = true := by
    apply (List.all_eq_true.mp horb) (canonOrbitOf g)
    rw [allCanonOrbitsZ_eq_map]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  have heq1 : symEvalOrbitZ (evalBucketsFastZ b) (canonOrbitOf g) = symEvalZ (evalBucketsFastZ b) g :=
    (symEvalZ_eq_canonOrbitOf (evalBucketsFastZ b) g).symm
  have heq2 : symEvalZ (evalBucketsFastZ b) g = symEvalZ (evalCertZ b.allLin b.allSos) g := by
    exact congrFun (congrArg symEvalZ (funext (evalBucketsFastZ_eq b hok))) g
  simpa only [heq1, heq2] using horb_g

end CertEngineZ

/- ## Section 4: Integer Certificates C1..C4 -/

section CertificatesZ

private abbrev cert_C1_cfg : CertCfgZ := ⟨57, 500, 29, 250, 1, 10, 0, 1, 1, 1, 0, 1, 363, 500, 1, 2⟩
private def cert_C1_b : CertBucketsZ := {
  linAny := [
    .fcut_10R_Bz 6650]
  linC0 := ⟨[
    .hcut_uv_z 13537 .a,
    .hcut_vu_z 12744 .a], [
    .hcut_vu_z 3302 .b], [
    .hcut_vu_z 1135 .r,
    .fcut_xR1_Bz 3429 .r,
    .fcut_ARx_z 1790 .r,
    .fcut_BRx_z 5340 .r], [
    .hcut_uv_z 7117 .z,
    .hcut_vu_z 5283 .z]⟩
  linPair := ⟨[
    .e_ub 4727 .a .a false 29 250,
    .ab_lb_uv 266501 .a .a .b false true true 1 2,
    .mindeg0 277257 .a .a .a false false false,
    .mindeg0 665737 .a .a .z false false false], [
    .e_ub 2132 .a .b false 29 250,
    .R01 179 .a .b false,
    .deg0_ub_z 32799 .a .b .z false false false,
    .maxnbr 27408 .a .b .b false false false,
    .maxnbr 327605 .a .b .z false false false], [
    .e_ub 2070 .a .b true 29 250,
    .ab_lb_uv 41087 .a .b .b true true false 1 2,
    .he_01 252199 .a .b .a true false false 1 2,
    .he_01 246329 .a .b .a true false true 1 2,
    .he_01 150692 .a .b .r true false false 1 2,
    .maxnbr 342547 .a .b .r true false true], [
    .e_ub 4599 .a .r false 29 250,
    .R01 7016 .a .r false,
    .ab_lb_uv 47991 .a .r .r false false true 1 2,
    .mindeg0 362629 .a .r .r false false true,
    .mindeg0 149758 .a .r .z false false false,
    .maxnbr 359089 .a .r .r false false true,
    .maxnbr 539629 .a .r .z false false false], [
    .e_ub 2736 .a .r true 29 250,
    .eqAB_01_z 7815 .a .r true,
    .he_01 812891 .a .r .a true false false 1 2,
    .he_01 379441 .a .r .a true false true 1 2,
    .he_01 224608 .a .r .b true false false 1 2,
    .he_01 78699 .a .r .b true true false 1 2,
    .he_01 437847 .a .r .r true false false 1 2,
    .he_01 127507 .a .r .r true true false 1 2,
    .mindeg0 126384 .a .r .z true false false], [
    .Rv0 22904 .a .z false,
    .deg0_ub_z 17443 .a .z .z false false false], [
    .deg0_ub_z 3970 .b .a .z false false false,
    .mindeg0 875423 .b .a .a false false false,
    .mindeg0 1221453 .b .a .a false true false,
    .mindeg0 279517 .b .a .b false false false,
    .mindeg0 2616 .b .a .r false false false,
    .mindeg0 81575 .b .a .r false true false,
    .mindeg0 1025663 .b .a .z false false false], [
    .Ru0 19564 .b .a true,
    .mindeg0 159929 .b .a .a true true false,
    .mindeg0 13287 .b .a .r true false false,
    .mindeg0 330469 .b .a .z true false false], [
    .e_ub 569 .b .b false 29 250,
    .R01 5466 .b .b false,
    .Ru0 2973 .b .b false,
    .ab_lb_uv 2029 .b .b .r false false false 1 2,
    .mindeg0 4547 .b .b .z false false false], [
    .e_ub 845 .b .r false 29 250,
    .R01 6261 .b .r false,
    .Ru0 6034 .b .r false,
    .ab_lb_uv 299913 .b .r .r false true true 1 2,
    .mindeg0 498213 .b .r .z false false false], [
    .e_ub 471 .b .r true 29 250,
    .Ru0 18050 .b .r true,
    .eqAB_01_z 8497 .b .r true,
    .ab_lb_uv 482577 .b .r .r true true false 1 2,
    .he_01 306403 .b .r .a true false false 1 2,
    .he_01 21484 .b .r .a true false true 1 2,
    .he_01 482078 .b .r .a true true false 1 2,
    .he_01 242354 .b .r .b true false false 1 2,
    .he_01 427484 .b .r .r true false false 1 2,
    .he_01 371677 .b .r .r true false true 1 2,
    .he_01 72208 .b .r .r true true false 1 2,
    .mindeg0 2082382 .b .r .z true false false], [
    .e_ub 407 .b .z false 29 250,
    .Ru0 4691 .b .z false], [
    .mindeg0 710066 .r .a .a false false false,
    .mindeg0 174820 .r .a .a false true false,
    .mindeg0 661008 .r .a .b false false false,
    .mindeg0 238005 .r .a .b false true false,
    .mindeg0 465310 .r .a .r false false false,
    .mindeg0 177272 .r .a .r false true true,
    .mindeg0 380650 .r .a .z false false false], [
    .mindeg0 11934 .r .a .r true false true,
    .mindeg0 808661 .r .a .z true false false], [
    .Ru0 12693 .r .b false], [
    .Ru0 4167 .r .b true,
    .deg0_ub_z 2594 .r .b .z true false false,
    .mindeg0 529940 .r .b .r true false true,
    .mindeg0 12083 .r .b .z true false false], [
    .e_ub 2302 .r .r false 29 250,
    .R01 4763 .r .r false,
    .Rv0 1757 .r .r false,
    .deg0_ub_z 23711 .r .r .z false false false,
    .mindeg0 148315 .r .r .z false false false], [
    .e_ub 2003 .r .r true 29 250,
    .Rv0 5316 .r .r true,
    .eqAB_uv_z 2340 .r .r true,
    .eqAB_01_z 9684 .r .r true,
    .he_01 382426 .r .r .a true false false 1 2,
    .he_01 360318 .r .r .a true false true 1 2,
    .he_01 412660 .r .r .b true false false 1 2,
    .he_01 345626 .r .r .b true false true 1 2,
    .he_01 169802 .r .r .r true false false 1 2,
    .he_01 558704 .r .r .z true false false 1 2,
    .mindeg0 66448 .r .r .r true true false,
    .mindeg0 160075 .r .r .z true false false], [
    .e_ub 2079 .r .z false 29 250,
    .Ru0 23117 .r .z false,
    .Rv0 11727 .r .z false], [], [], [], [
    .e_ub 1949 .z .z false 29 250,
    .Ru0 12585 .z .z false,
    .Rv0 8066 .z .z false,
    .eqAB_uv_z 55035 .z .z false]⟩
  sosAny := []
  sosC0 := ⟨[
    .q1w_heuv 77 .a (v8 25 0 (-19) (-12) (-6) 0 1 0),
    .q1w_cbv0 194 .a (v8 (-12) 0 (-6) (-3) 6 25 (-10) 0),
    .q1w_heu0 491 .a (v8 (-16) 0 (-16) (-4) (-25) (-9) (-6) 0),
    .q1w_heu0 536 .a (v8 16 0 9 (-6) (-5) (-25) (-2) 0),
    .q1w_mindeg0 106 .a (v8 (-7) 0 10 14 (-25) 5 7 0),
    .q1w_maxnbr 145 .a (v8 (-6) 0 8 (-6) 4 3 (-25) 0),
    .q1w_heuv 27 .a (v8 6 0 16 12 (-25) (-7) 8 0),
    .q1w_heuv 3 .a (v8 (-9) 0 (-17) 25 (-1) 18 12 0),
    .q1w_d0 69 .a (v8 (-7) 0 25 (-11) 9 (-20) 1 0),
    .q1w_heu0 268 .a (v8 14 0 (-4) 11 17 25 (-1) 0),
    .q1w_heu0 209 .a (v8 (-2) 0 12 25 (-5) (-4) 10 0),
    .q1w_mindeg0 608 .a (v8 25 0 (-11) (-7) 4 (-5) (-12) 0),
    .q1w_maxnbr 2 .a (v8 (-19) 0 (-25) 4 15 14 14 0)], [
    .q1w_hev0 4 .b (v8 (-21) 25 8 0 3 (-20) 10 0),
    .q1w_mindeg0 119 .b (v8 25 (-5) (-16) 0 (-24) 21 (-21) 0),
    .q1w_mindeg0 94 .b (v8 (-4) (-25) 17 0 (-15) 21 3 0),
    .q1w_mindeg0 67 .b (v8 (-20) 16 (-25) 0 (-16) 24 (-3) 0)], [
    .q1w_heuv 75 .r (v8 2 (-9) (-11) 17 3 (-25) 19 0),
    .q1w_heuv 624 .r (v8 (-6) (-25) 10 (-12) 2 (-2) 3 0),
    .q1w_d0 7 .r (v8 (-3) (-25) 14 18 (-7) 8 (-11) 0),
    .q1w_mindeg0 102 .r (v8 25 (-12) 13 (-25) (-1) (-5) (-5) 0),
    .q1w_heuv 4 .r (v8 25 (-15) (-20) 15 7 4 (-8) 0),
    .q1w_heuv 139 .r (v8 10 18 (-8) (-1) (-25) 7 (-4) 0),
    .q1w_cbu0 89 .r (v8 (-14) (-2) 3 21 3 (-25) 8 0),
    .q1w_cbu0 27 .r (v8 2 (-25) (-17) 8 6 12 16 0),
    .q1w_cbv0 44 .r (v8 (-15) 19 (-25) (-6) 22 (-23) (-14) 0),
    .q1w_cbv0 178 .r (v8 25 5 (-2) (-6) (-6) (-8) (-12) 0),
    .q1w_mindeg0 336 .r (v8 14 (-19) 14 (-2) 13 (-25) 4 0),
    .q1w_mindeg0 41 .r (v8 9 25 14 (-10) (-12) (-12) 2 0)], [
    .q1w_heuv 136 .z (v8 (-11) 0 7 0 0 0 (-25) 0),
    .q1w_heuv 115 .z (v8 (-14) 0 (-6) 0 25 0 (-13) 0),
    .q1w_heuv 94 .z (v8 (-25) 0 10 0 1 0 25 0),
    .q1w_cbv0 39 .z (v8 10 0 (-25) 0 9 0 17 0)]⟩
  sosPair := ⟨[
    .q2v 4 .a .a false (v16 1 0 0 0 25 (-17) (-17) 2 (-12) 12 12 (-1) (-3) 0 0 0)], [
    .q2v 1 .a .b false (v16 (-25) 11 0 0 (-1) 0 5 0 12 (-20) (-9) 0 0 0 0 0),
    .q2v 328 .a .b false (v16 3 (-11) 0 0 8 0 (-25) 0 8 (-6) (-13) 15 6 0 0 0)], [
    .q2v 10 .a .b true (v16 (-12) 21 0 0 (-11) 0 (-6) 0 25 (-1) (-4) 0 5 0 0 0)], [
    .q2v 16 .a .r false (v16 11 (-25) 0 0 (-5) 16 (-9) 11 (-1) (-6) 0 0 6 0 0 0),
    .q2v 518 .a .r false (v16 9 12 0 0 8 8 1 6 (-7) (-5) (-13) (-25) 0 0 0 0),
    .q2v 59 .a .r false (v16 (-19) (-1) 0 0 12 (-5) (-10) 10 14 12 (-21) (-25) 13 0 0 0),
    .q2v 104 .a .r false (v16 (-6) 5 0 0 (-5) 6 (-2) (-25) (-1) 24 14 0 17 0 0 0)], [
    .q2v 72 .a .r true (v16 13 (-25) 0 0 (-4) 15 (-12) 0 (-9) 3 13 0 2 0 0 0),
    .q2v 39 .a .r true (v16 1 (-20) 0 0 17 6 20 0 (-3) 14 (-25) 0 (-9) 0 0 0)], [
    .q2v 67 .a .z false (v16 (-4) 0 0 0 (-19) 0 20 0 21 0 (-25) 0 (-4) 0 0 0),
    .q2v 31 .a .z false (v16 (-21) 0 0 0 9 0 (-25) 0 24 0 (-3) 0 6 0 0 0)], [], [], [
    .q2v 4 .b .b false (v16 (-25) 16 16 (-4) (-5) 0 0 0 23 (-16) (-16) 5 (-6) 0 0 0),
    .q2v 25 .b .b false (v16 0 24 (-24) 0 0 0 0 0 0 (-25) 25 0 0 0 0 0)], [
    .q2v 36 .b .r false (v16 (-10) (-7) 2 22 7 (-19) 0 0 3 25 3 (-20) (-15) 0 0 0),
    .q2v 123 .b .r false (v16 (-2) 5 25 (-8) 0 (-15) 0 0 4 12 (-14) 15 6 0 0 0)], [
    .q2v 350 .b .r true (v16 (-12) (-25) 6 0 2 13 0 0 (-2) (-2) 4 0 8 0 0 0),
    .q2v 26 .b .r true (v16 16 6 (-23) 0 15 (-8) 0 0 (-25) 8 25 0 9 0 0 0)], [
    .q2v 494 .b .z false (v16 (-25) 0 14 0 3 0 0 0 10 0 (-12) 0 (-3) 0 0 0),
    .q2v 6 .b .z false (v16 14 0 (-19) 0 (-14) 0 0 0 2 0 25 0 0 0 0 0)], [], [], [], [], [
    .q2v 217 .r .r false (v16 10 1 1 (-25) 0 7 7 24 (-5) (-6) (-6) (-1) (-10) 0 0 0),
    .q2v 19 .r .r false (v16 (-18) 24 24 (-9) 14 (-25) (-25) 10 3 3 3 4 (-16) 0 0 0),
    .q2v 54 .r .r false (v16 0 25 (-25) 0 0 (-20) 20 0 0 (-8) 8 0 0 0 0 0)], [
    .q2v 38 .r .r true (v16 0 9 (-9) 0 0 23 (-23) 0 0 (-25) 25 0 0 0 0 0),
    .q2v 34 .r .r true (v16 (-22) 5 5 0 (-11) 3 3 0 25 (-19) (-19) 0 (-11) 0 0 0),
    .q2v 98 .r .r true (v16 0 (-25) 25 0 0 25 (-25) 0 0 14 (-14) 0 0 0 0 0),
    .q2v 65 .r .r true (v16 (-25) (-14) (-14) 0 (-21) 3 3 0 6 18 18 0 14 0 0 0)], [
    .q2v 330 .r .z false (v16 (-4) 0 4 0 25 0 (-19) 0 (-8) 0 4 0 (-1) 0 0 0),
    .q2v 296 .r .z false (v16 (-24) 0 25 0 4 0 (-2) 0 4 0 (-17) 0 14 0 0 0)], [], [], [], [
    .q2v 36 .z .z false (v16 (-25) 0 0 0 5 0 0 0 13 0 0 0 (-17) 0 0 0),
    .q2v 31 .z .z false (v16 (-25) 0 0 0 11 0 0 0 12 0 0 0 (-6) 0 0 0)]⟩
}
private abbrev cert_C1_lin : List LinItemZ := cert_C1_b.allLin
private abbrev cert_C1_sos : List SosItemZ := cert_C1_b.allSos
private theorem cert_C1_bok : cert_C1_b.ok = true := by decide +kernel
private theorem cert_C1_valid : certValidZ cert_C1_cfg cert_C1_lin cert_C1_sos = true := by decide +kernel
private theorem cert_C1_n0 : allCanonOrbitsZ_0.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C1_b) orb)) = true := by decide +kernel
private theorem cert_C1_n1 : allCanonOrbitsZ_1.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C1_b) orb)) = true := by decide +kernel
private theorem cert_C1_n2 : allCanonOrbitsZ_2.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C1_b) orb)) = true := by decide +kernel
private theorem cert_C1_neg : allCanonsZ.all (fun g => isNegInt (symEvalZ (evalCertZ cert_C1_lin cert_C1_sos) g)) = true :=
  allCanonsZ_neg_of_buckets cert_C1_b cert_C1_bok (allCanonOrbitsZ_all_of_3 _ cert_C1_n0 cert_C1_n1 cert_C1_n2)

private abbrev cert_C2_cfg : CertCfgZ := ⟨29, 250, 4, 25, 1, 10, 0, 1, 23, 200, 0, 1, 363, 500, 1, 2⟩
private def cert_C2_b : CertBucketsZ := {
  linAny := [
    .fcut_10R_Bz 8253]
  linC0 := ⟨[], [], [
    .fcut_ARx_z 11271 .r], [
    .hcut_vu_z 8359 .z]⟩
  linPair := ⟨[
    .R01 96873 .a .a false,
    .Rv0 31191 .a .a false,
    .degu_ub 10912 .a .a .a false false false 23 200,
    .degu_ub 120805 .a .a .b false false true 23 200,
    .degu_ub 53170 .a .a .r false false true 23 200,
    .degu_ub 2018 .a .a .r false true true 23 200,
    .ab_lb_uv 5616414 .a .a .b false false true 1 2,
    .ab_lb_uv 1582964 .a .a .r false false true 1 2,
    .cb_01 1445700 .a .a .b false false true,
    .cb_v0 7579312 .a .a .b false false true,
    .maxnbr 7529735 .a .a .b false false true,
    .maxnbr 6605504 .a .a .r false true true], [
    .Rv0 153426 .a .b false,
    .deg0_ub_z 3738747 .a .b .r false true false,
    .deg0_ub_z 49088 .a .b .z false false false,
    .degu_ub 55154 .a .b .b false false false 23 200,
    .degu_ub 32842 .a .b .r false false false 23 200,
    .degu_ub 119438 .a .b .r false false true 23 200,
    .degu_ub 115556 .a .b .r false true false 23 200,
    .degu_ub 288022 .a .b .r false true true 23 200,
    .ab_lb_uv 3419064 .a .b .r false false true 1 2,
    .ab_lb_uv 19993479 .a .b .r false true true 1 2,
    .cb_01 523522 .a .b .a false false true,
    .cb_01 4835534 .a .b .b false false false,
    .cb_01 3717232 .a .b .r false false false,
    .cb_01 2063431 .a .b .r false false true,
    .cb_01 1718742 .a .b .r false true true,
    .cb_v0 6662891 .a .b .r false false true,
    .cb_v0 17006304 .a .b .r false true true,
    .maxnbr 13877221 .a .b .r false false true], [
    .degu_ub 31106 .a .b .r true false false 23 200,
    .degu_ub 22087 .a .b .r true true false 23 200,
    .degu_ub 27145 .a .b .z true false false 23 200,
    .ab_lb_uv 870802 .a .b .r true false false 1 2,
    .ab_lb_uv 275017 .a .b .r true false true 1 2,
    .ab_lb_uv 43441 .a .b .r true true false 1 2,
    .ab_ub_01 2574 .a .b .a true false true 363 500,
    .ab_ub_01 4053 .a .b .r true true false 363 500,
    .ab_ub_01 722 .a .b .z true false false 363 500,
    .maxnbr 1761168 .a .b .r true false true,
    .maxnbr 1190384 .a .b .r true true false], [
    .R01 68970 .a .r false,
    .deg0_ub_z 360242 .a .r .z false false false,
    .degu_ub 55 .a .r .r false false false 23 200,
    .degu_ub 44613 .a .r .r false true false 23 200,
    .degu_ub 33311 .a .r .r false true true 23 200,
    .ab_lb_uv 125326 .a .r .r false false true 1 2,
    .ab_lb_uv 1022451 .a .r .r false true true 1 2,
    .cb_01 1192926 .a .r .b false false false,
    .cb_01 1014122 .a .r .b false false true,
    .cb_01 1491119 .a .r .b false true false,
    .cb_01 661395 .a .r .r false false false,
    .cb_01 608997 .a .r .r false false true,
    .maxnbr 1083976 .a .r .r false false true], [
    .Rv0 110005 .a .r true,
    .degu_ub 25773 .a .r .r true true false 23 200,
    .degu_ub 55007 .a .r .z true false false 23 200,
    .ab_ub_01 21745 .a .r .z true false false 363 500,
    .maxnbr 6150879 .a .r .r true true false], [
    .R01 48367 .a .z false], [
    .deg0_lb 1861572 .b .a .r false false true 1 10], [
    .ab_ub_v0 7988 .b .a .a true true false 363 500], [
    .R01 12784 .b .b false,
    .degu_ub 55 .b .b .b false false false 23 200,
    .degu_ub 9735 .b .b .r false false false 23 200,
    .degu_ub 3487 .b .b .r false true true 23 200], [
    .degu_ub 9044 .b .r .r false false true 23 200,
    .degu_ub 4405 .b .r .r false true false 23 200,
    .ab_lb_uv 1396995 .b .r .r false true false 1 2,
    .ab_lb_uv 869490 .b .r .r false true true 1 2], [
    .degu_ub 3048 .b .r .r true true false 23 200,
    .degu_ub 3061 .b .r .z true false false 23 200,
    .ab_lb_uv 1295526 .b .r .r true true false 1 2,
    .he_01 10885173 .b .r .a true false true 1 2], [
    .Ru0 23442 .b .z false,
    .degu_ub 56570 .b .z .z false false false 23 200,
    .ab_ub_v0 2426 .b .z .z false false false 363 500], [
    .Rv0 100545 .r .a false,
    .cb_v0 2105658 .r .a .b false false false,
    .cb_v0 1796347 .r .a .b false true false], [
    .deg0_lb 408554 .r .a .b true false false 1 10,
    .cb_v0 10601730 .r .a .b true true false,
    .mindeg0 2336958 .r .a .b true false false], [
    .Rv0 13055 .r .b false,
    .deg0_ub_z 321127 .r .b .z false false false,
    .cb_v0 48511 .r .b .r false false false,
    .cb_v0 357727 .r .b .r false true false,
    .cb_v0 210769 .r .b .r false false true], [
    .Rv0 21313 .r .b true,
    .deg0_ub_z 40805 .r .b .z true false false,
    .cb_v0 79891 .r .b .r true true false], [
    .Rv0 3054 .r .r false,
    .deg0_ub_z 129773 .r .r .z false false false,
    .degu_ub 2630 .r .r .z false false false 23 200,
    .ab_lb_uv 180489 .r .r .r false true true 1 2,
    .cb_v0 438719 .r .r .r false true false,
    .cb_v0 1939 .r .r .r false true true], [
    .Rv0 2905 .r .r true,
    .he_01 20110 .r .r .b true false false 1 2], [
    .e_lb 6191 .r .z false 29 250,
    .Ru0 23462 .r .z false,
    .deg0_ub_z 89210 .r .z .z false false false,
    .degu_ub 11277 .r .z .z false false false 23 200], [], [], [
    .Ru0 19259 .z .r false], [
    .Rv0 67047 .z .z false,
    .eqAB_uv_z 725636 .z .z false]⟩
  sosAny := [
    .q0v 317 (v23 25 (-19) (-19) 10 2 5 (-19) (-19) 2 (-5) 1 16 10 2 (-5) 1 3 6 19 5 16 19 0)]
  sosC0 := ⟨[
    .q1w_heuv 62 .a (v8 (-15) 0 1 25 1 3 10 0),
    .q1w_cbv0 1151 .a (v8 (-25) 0 0 15 (-9) (-1) (-4) 0),
    .q1w_cbv0 5404 .a (v8 (-1) 0 (-25) (-1) 1 2 3 0),
    .q1w_heu0 87 .a (v8 (-7) 0 (-15) (-11) (-25) (-8) (-1) 0),
    .q1w_mindeg0 2526 .a (v8 (-25) 0 1 0 6 6 (-7) 0),
    .q1w_mindeg0 1763 .a (v8 7 0 (-1) (-1) (-1) 0 (-25) 0),
    .q1w_maxnbr 432 .a (v8 1 0 (-25) 14 7 6 (-1) 0),
    .q1w_heuv 335 .a (v8 (-25) 0 (-14) 19 (-6) 0 2 0),
    .q1w_heuv 5142 .a (v8 (-15) 0 25 (-2) 0 0 (-4) 0),
    .q1w_d0 1951 .a (v8 2 0 1 (-5) 3 0 (-25) 0),
    .q1w_cbv0 1910 .a (v8 (-6) 0 (-21) 3 (-1) 1 25 0),
    .q1w_heu0 8230 .a (v8 (-10) 0 (-25) 0 (-11) (-15) (-2) 0),
    .q1w_heu0 1426 .a (v8 (-25) 0 11 16 (-4) 1 3 0),
    .q1w_maxnbr 3117 .a (v8 25 0 (-2) (-8) (-2) (-7) (-5) 0)], [
    .q1w_mindeg0 43 .b (v8 5 (-6) 4 0 19 (-25) 1 0),
    .q1w_d0 10 .b (v8 1 25 21 0 (-16) (-25) (-3) 0),
    .q1w_cbu0 63 .b (v8 6 13 (-25) 0 22 11 (-1) 0)], [
    .q1w_heuv 503 .r (v8 15 (-25) (-22) 17 1 0 (-2) 0),
    .q1w_d0 105 .r (v8 (-6) 7 12 (-11) (-9) 25 (-3) 0),
    .q1w_cbu0 285 .r (v8 13 (-13) (-10) 7 8 (-25) 5 0),
    .q1w_cbv0 269 .r (v8 2 (-4) (-25) 16 (-6) 3 (-1) 0),
    .q1w_mindeg0 3405 .r (v8 21 25 (-4) (-3) (-2) (-4) 8 0),
    .q1w_heuv 276 .r (v8 (-25) 0 (-19) 4 17 23 0 0),
    .q1w_d0 30 .r (v8 (-2) (-11) 25 (-8) (-9) (-5) (-1) 0),
    .q1w_cbu0 43 .r (v8 (-9) 25 13 15 (-13) (-3) 3 0),
    .q1w_cbv0 156 .r (v8 3 0 4 14 (-25) 11 1 0),
    .q1w_cbv0 561 .r (v8 6 0 (-25) 1 1 9 2 0),
    .q1w_cbv0 6451 .r (v8 0 (-25) 1 0 0 (-1) 13 0)], [
    .q1w_cbv0 825 .z (v8 (-8) 0 25 0 (-19) 0 0 0),
    .q1w_heuv 897 .z (v8 (-13) 0 20 0 (-25) 0 0 0),
    .q1w_cbu0 898 .z (v8 (-25) 0 16 0 (-7) 0 0 0)]⟩
  sosPair := ⟨[
    .q2v 547 .a .a false (v16 2 0 0 0 25 (-18) (-18) 17 (-19) 22 22 (-17) 1 0 0 0)], [
    .q2v 23475 .a .b false (v16 (-3) 2 0 0 2 0 5 0 (-5) (-2) 2 3 (-25) 0 0 0)], [], [
    .q2v 9302 .a .r false (v16 (-11) 12 0 0 6 7 4 5 (-8) 25 (-7) 11 0 0 0 0),
    .q2v 397 .a .r false (v16 (-6) 9 0 0 18 (-25) (-21) 23 (-11) 17 14 (-20) 0 0 0 0)], [
    .q2v 664 .a .r true (v16 (-25) 20 0 0 0 (-12) (-1) 0 19 (-25) (-11) 0 (-1) 0 0 0),
    .q2v 5011 .a .r true (v16 2 (-16) 0 0 0 9 (-8) 0 13 2 (-25) 0 (-3) 0 0 0),
    .q2v 3831 .a .r true (v16 (-25) 10 0 0 0 15 15 0 (-13) 20 (-15) 0 14 0 0 0)], [
    .q2v 8271 .a .z false (v16 1 0 0 0 (-8) 0 (-1) 0 10 0 (-25) 0 0 0 0 0),
    .q2v 6146 .a .z false (v16 (-25) 0 0 0 14 0 17 0 (-7) 0 (-8) 0 0 0 0 0)], [], [], [
    .q2v 56 .b .b false (v16 0 22 (-22) 0 0 0 0 0 0 (-25) 25 0 0 0 0 0)], [
    .q2v 26 .b .r false (v16 (-16) 1 (-7) 23 (-12) 25 0 0 (-18) 2 25 (-10) 0 0 0 0),
    .q2v 93 .b .r false (v16 (-4) 2 25 (-22) (-3) 4 0 0 (-4) 21 9 (-14) (-6) 0 0 0)], [
    .q2v 905 .b .r true (v16 (-25) (-23) (-24) 0 3 3 0 0 3 2 3 0 17 0 0 0)], [
    .q2v 7 .b .z false (v16 (-9) 0 12 0 (-13) 0 0 0 (-9) 0 25 0 0 0 0 0),
    .q2v 3170 .b .z false (v16 (-25) 0 23 0 4 0 0 0 (-10) 0 10 0 0 0 0 0)], [], [], [], [], [
    .q2v 5 .r .r false (v16 (-2) 3 3 (-2) 25 (-25) (-25) 22 (-6) 3 3 (-4) 0 0 0 0)], [
    .q2v 366 .r .r true (v16 0 7 (-7) 0 0 (-1) 1 0 0 (-25) 25 0 0 0 0 0),
    .q2v 4237 .r .r true (v16 0 25 (-25) 0 0 5 (-5) 0 0 7 (-7) 0 0 0 0 0),
    .q2v 756 .r .r true (v16 0 25 (-25) 0 0 10 (-10) 0 0 (-2) 2 0 0 0 0 0)], [
    .q2v 858 .r .z false (v16 (-16) 0 20 0 (-11) 0 (-7) 0 6 0 25 0 0 0 0 0),
    .q2v 3970 .r .z false (v16 25 0 9 0 (-8) 0 (-7) 0 3 0 (-9) 0 0 0 0 0)], [], [], [], []⟩
}
private abbrev cert_C2_lin : List LinItemZ := cert_C2_b.allLin
private abbrev cert_C2_sos : List SosItemZ := cert_C2_b.allSos
private theorem cert_C2_bok : cert_C2_b.ok = true := by decide +kernel
private theorem cert_C2_valid : certValidZ cert_C2_cfg cert_C2_lin cert_C2_sos = true := by decide +kernel
private theorem cert_C2_n0 : allCanonOrbitsZ_0.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C2_b) orb)) = true := by decide +kernel
private theorem cert_C2_n1 : allCanonOrbitsZ_1.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C2_b) orb)) = true := by decide +kernel
private theorem cert_C2_n2 : allCanonOrbitsZ_2.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C2_b) orb)) = true := by decide +kernel
private theorem cert_C2_neg : allCanonsZ.all (fun g => isNegInt (symEvalZ (evalCertZ cert_C2_lin cert_C2_sos) g)) = true :=
  allCanonsZ_neg_of_buckets cert_C2_b cert_C2_bok (allCanonOrbitsZ_all_of_3 _ cert_C2_n0 cert_C2_n1 cert_C2_n2)

private abbrev cert_C3_cfg : CertCfgZ := ⟨29, 250, 4, 25, 23, 200, 0, 1, 1, 1, 1, 14, 363, 500, 1, 2⟩
private def cert_C3_b : CertBucketsZ := {
  linAny := [
    .fcut_10R_Az 72174,
    .fcut_10R_Bz 104675]
  linC0 := ⟨[], [
    .hcut_vu_z 908074 .b], [
    .hcut_vu_z 878028 .r], [
    .hcut_vu_z 861608 .z]⟩
  linPair := ⟨[
    .R01 948429 .a .a false,
    .z_lb 1532623 .a .a .a false false false 1 14,
    .z_lb 1317394 .a .a .b false false false 1 14,
    .z_lb 1747875 .a .a .b false true true 1 14,
    .z_lb 292464 .a .a .r false false false 1 14,
    .maxnbr 33122884 .a .a .b false false false,
    .maxnbr 4992565 .a .a .r false true true], [
    .R01 1574672 .a .b false,
    .z_lb 4257183 .a .b .b false false false 1 14,
    .z_lb 5473191 .a .b .r false false false 1 14,
    .maxnbr 21633059 .a .b .r false false false], [
    .z_lb 2670301 .a .b .b true true false 1 14,
    .z_lb 75006 .a .b .r true false false 1 14,
    .z_lb 2228696 .a .b .r true false true 1 14,
    .z_lb 5886473 .a .b .r true true false 1 14], [
    .R01 2112226 .a .r false,
    .z_lb 2059617 .a .r .r false false false 1 14,
    .z_lb 739439 .a .r .r false false true 1 14,
    .z_lb 2912678 .a .r .r false true true 1 14,
    .maxnbr 8173937 .a .r .r false false true], [
    .Rv0 253728 .a .r true,
    .z_lb 2843677 .a .r .r true true false 1 14], [], [
    .Ru0 302026 .b .a false], [], [
    .R01 1393262 .b .b false,
    .z_lb 1444133 .b .b .b false false false 1 14,
    .z_lb 1937694 .b .b .r false false false 1 14,
    .z_lb 1232340 .b .b .r false false true 1 14,
    .z_lb 2054003 .b .b .r false true true 1 14], [
    .R01 1610299 .b .r false,
    .z_lb 2451745 .b .r .r false false false 1 14,
    .z_lb 1299968 .b .r .r false false true 1 14,
    .z_lb 2987503 .b .r .r false true true 1 14], [
    .z_lb 1454038 .b .r .r true true false 1 14], [], [
    .Ru0 203961 .r .a false], [
    .Rv0 1844890 .r .a true], [
    .Rv0 890215 .r .b false], [
    .Ru0 403403 .r .b true,
    .Rv0 913166 .r .b true], [
    .R01 1174798 .r .r false,
    .z_lb 2740898 .r .r .r false false false 1 14,
    .z_lb 3804860 .r .r .r false false true 1 14,
    .z_lb 5937573 .r .r .r false true true 1 14], [
    .Ru0 428150 .r .r true,
    .Rv0 854680 .r .r true,
    .z_lb 1046485 .r .r .z true false false 1 14], [
    .z_lb 595746 .r .z .z false false false 1 14], [], [], [], []⟩
  sosAny := [
    .q0v 669 (v23 12 0 (-7) 25 (-12) (-8) 0 (-7) 2 (-22) 16 5 25 (-12) (-22) 16 (-3) (-8) (-8) (-8) 5 (-8) 0),
    .q0v 518 (v23 13 5 2 (-6) (-15) (-14) 5 2 (-6) 4 4 (-13) (-6) (-15) 4 4 0 1 16 (-14) (-13) 16 25),
    .q0v 2407 (v23 13 (-4) 2 (-10) (-8) 22 (-4) 2 (-3) (-1) 1 (-17) (-10) (-8) (-1) 1 10 (-7) 7 22 (-17) 7 25),
    .q0v 7587 (v23 23 (-5) 6 (-15) (-6) (-25) (-5) 6 (-11) (-3) (-9) 11 (-15) (-6) (-3) (-9) 19 6 11 (-25) 11 11 17),
    .q0v 2064 (v23 (-3) 2 7 5 12 (-25) 2 7 (-17) (-3) 4 21 5 12 (-3) 4 (-9) 0 11 (-25) 21 11 (-19)),
    .q0v 1439 (v23 (-25) 17 (-16) 17 (-2) 10 17 (-16) 2 (-1) (-7) 7 17 (-2) (-1) (-7) (-10) 4 3 10 7 3 (-7)),
    .q0v 1527 (v23 (-25) 4 7 (-12) (-5) (-3) 4 7 16 19 3 3 (-12) (-5) 19 3 (-7) (-1) 0 (-3) 3 0 (-1)),
    .q0v 11167 (v23 2 (-1) (-1) (-1) 1 1 (-1) (-1) (-2) 4 3 (-14) (-1) 1 4 3 (-3) (-3) 5 1 (-14) 5 25)]
  sosC0 := ⟨[
    .q1w_maxnbr 30940 .a (v8 25 0 (-9) (-2) 4 (-6) (-11) 0),
    .q1w_mindeg0 30978 .a (v8 (-6) 0 1 (-24) 14 (-12) 25 0),
    .q1w_maxnbr 63248 .a (v8 15 0 (-5) (-25) 15 (-9) 23 0),
    .q1w_heuv 1044 .a (v8 (-6) 0 (-6) 25 0 (-9) 1 0),
    .q1w_heu0 11053 .a (v8 (-1) 0 23 (-6) (-2) (-5) 25 0),
    .q1w_heu0 13746 .a (v8 (-23) 0 (-20) 8 13 24 25 0),
    .q1w_maxnbr 2212 .a (v8 (-10) 0 21 (-25) (-7) 2 (-1) 0),
    .q1w_heuv 6262 .a (v8 (-9) 0 (-1) 2 0 7 25 0),
    .q1w_mindeg0 11035 .a (v8 17 0 9 25 (-20) (-22) 8 0),
    .q1w_maxnbr 59258 .a (v8 (-8) 0 (-9) 14 (-1) 11 25 0),
    .q1w_mindeg0 24862 .a (v8 (-25) 0 (-5) 6 7 23 6 0),
    .q1w_mindeg0 51819 .a (v8 7 0 (-9) 2 (-1) 11 (-25) 0),
    .q1w_d0 3205 .a (v8 25 0 3 11 (-19) (-6) (-22) 0),
    .q1w_cbv0 21046 .a (v8 (-9) 0 9 25 (-11) 10 (-2) 0),
    .q1w_cbv0 1532 .a (v8 (-8) 0 0 0 1 0 25 0),
    .q1w_maxnbr 3530 .a (v8 (-14) 0 25 6 (-9) 11 3 0),
    .q1w_heuv 414 .a (v8 (-25) 0 21 (-7) 16 4 14 0),
    .q1w_heuv 3232 .a (v8 3 0 (-2) (-5) 4 (-25) 9 0),
    .q1w_d0 4575 .a (v8 19 0 (-25) 12 (-18) 21 (-4) 0),
    .q1w_heu0 20346 .a (v8 17 0 (-15) (-25) 6 (-25) 5 0),
    .q1w_maxnbr 32150 .a (v8 6 0 (-12) 11 7 (-25) 5 0),
    .q1w_heuv 12870 .a (v8 18 0 (-4) (-8) (-7) (-25) (-4) 0),
    .q1w_mindeg0 10713 .a (v8 (-24) 0 (-10) (-16) 25 8 1 0),
    .q1w_mindeg0 13879 .a (v8 (-5) 0 (-10) 13 (-4) 6 25 0),
    .q1w_maxnbr 50813 .a (v8 (-10) 0 (-11) 11 15 25 (-4) 0)], [
    .q1w_heuv 5921 .b (v8 (-13) 9 (-5) 0 0 (-8) 25 0),
    .q1w_heuv 11 .b (v8 (-12) 25 3 0 (-4) (-17) 4 0),
    .q1w_mindeg0 26711 .b (v8 0 (-1) 6 0 1 (-1) (-25) 0),
    .q1w_mindeg0 1009 .b (v8 25 12 (-3) 0 (-3) (-11) (-6) 0),
    .q1w_heuv 8004 .b (v8 (-10) 15 (-19) 0 7 25 3 0),
    .q1w_d0 1618 .b (v8 20 (-7) 18 0 (-9) (-25) (-9) 0),
    .q1w_mindeg0 10935 .b (v8 (-25) (-18) (-21) 0 17 25 21 0),
    .q1w_cbu0 1312 .b (v8 (-10) 15 11 0 (-25) 24 5 0),
    .q1w_heuv 6023 .b (v8 6 (-25) 4 0 22 (-5) 0 0),
    .q1w_mindeg0 9038 .b (v8 (-24) (-25) 6 0 11 15 (-11) 0),
    .q1w_d0 5260 .b (v8 1 (-3) (-8) 0 11 7 (-25) 0),
    .q1w_cbu0 3847 .b (v8 16 (-7) 0 0 9 (-25) 0 0)], [
    .q1w_heuv 315 .r (v8 25 (-22) 6 2 (-2) (-25) (-9) 0),
    .q1w_heuv 126 .r (v8 7 1 (-25) 5 7 9 2 0),
    .q1w_heuv 993 .r (v8 12 25 (-3) 5 (-9) (-16) 9 0),
    .q1w_heuv 11088 .r (v8 (-8) (-10) (-19) (-2) 25 (-12) 7 0),
    .q1w_cbu0 4072 .r (v8 (-25) 6 16 (-7) (-3) 12 0 0),
    .q1w_heuv 2004 .r (v8 14 14 11 10 (-25) (-22) 11 0),
    .q1w_heuv 1950 .r (v8 (-7) (-24) 14 (-19) 11 (-21) 25 0),
    .q1w_heuv 1076 .r (v8 7 (-12) (-5) 13 12 (-25) (-23) 0),
    .q1w_cbu0 2476 .r (v8 (-2) 6 (-25) 23 0 1 21 0),
    .q1w_heuv 6492 .r (v8 22 (-11) (-7) (-25) 5 (-23) 9 0),
    .q1w_cbv0 1283 .r (v8 (-2) 25 (-2) (-24) 17 (-15) (-6) 0),
    .q1w_heuv 7090 .r (v8 3 (-6) 19 (-25) (-4) (-6) 4 0),
    .q1w_d0 4311 .r (v8 2 (-8) (-16) (-22) 24 (-2) (-25) 0),
    .q1w_cbv0 5115 .r (v8 (-9) (-9) (-11) 0 2 25 0 0),
    .q1w_heuv 729 .r (v8 8 (-13) 2 (-25) 7 (-2) (-18) 0),
    .q1w_d0 51 .r (v8 10 (-22) 7 (-6) 11 (-25) 2 0),
    .q1w_cbu0 2553 .r (v8 3 (-9) 25 (-25) (-9) 1 1 0),
    .q1w_cbv0 6395 .r (v8 (-25) 21 11 0 6 (-1) 0 0),
    .q1w_cbv0 9787 .r (v8 4 (-2) 15 18 (-7) (-9) (-25) 0),
    .q1w_d0 5027 .r (v8 (-10) 18 8 8 (-15) 25 (-6) 0),
    .q1w_cbu0 3537 .r (v8 6 (-1) 5 (-25) 4 (-8) 0 0),
    .q1w_heuv 26592 .r (v8 5 1 5 (-15) 2 (-25) (-3) 0),
    .q1w_d0 7450 .r (v8 (-11) (-21) 17 (-2) 10 (-25) 18 0)], [
    .q1w_d0 9826 .z (v8 (-3) 0 8 0 1 0 (-25) 0),
    .q1w_cbv0 8079 .z (v8 (-11) 0 8 0 (-3) 0 25 0),
    .q1w_cbv0 6320 .z (v8 (-7) 0 25 0 (-10) 0 (-6) 0),
    .q1w_heuv 24354 .z (v8 22 0 3 0 (-21) 0 (-25) 0),
    .q1w_heuv 10767 .z (v8 23 0 (-20) 0 (-8) 0 25 0)]⟩
  sosPair := ⟨[
    .q2v 21722 .a .a false (v16 0 0 0 0 0 (-23) 23 0 0 (-25) 25 0 0 0 0 0),
    .q2v 1100 .a .a false (v16 0 0 0 0 0 25 (-25) 0 0 15 (-15) 0 0 0 0 0),
    .q2v 12483 .a .a false (v16 4 0 0 0 (-16) 7 7 6 (-9) 2 2 25 (-10) 0 0 0),
    .q2v 18574 .a .a false (v16 2 0 0 0 (-15) 16 16 (-19) 0 (-7) (-7) 25 1 0 0 0),
    .q2v 415 .a .a false (v16 19 0 0 0 (-9) (-16) (-16) (-25) 5 (-5) (-5) (-8) (-2) 0 0 0)], [
    .q2v 1474 .a .b false (v16 1 (-2) 0 0 (-16) 0 25 0 (-13) 14 (-10) 8 (-3) 0 0 0),
    .q2v 2489 .a .b false (v16 (-2) (-9) 0 0 10 0 (-14) 0 21 (-10) 21 (-25) (-9) 0 0 0),
    .q2v 14611 .a .b false (v16 (-18) 10 0 0 (-2) 0 23 0 (-18) 25 25 (-23) 2 0 0 0),
    .q2v 9733 .a .b false (v16 10 (-17) 0 0 11 0 (-14) 0 9 (-2) 13 (-25) 1 0 0 0),
    .q2v 14500 .a .b false (v16 1 7 0 0 (-10) 0 5 0 (-5) 25 8 (-18) 1 0 0 0),
    .q2v 20304 .a .b false (v16 15 (-22) 0 0 (-7) 0 (-20) 0 25 (-13) 23 (-23) (-3) 0 0 0),
    .q2v 37352 .a .b false (v16 9 (-4) 0 0 (-4) 0 (-6) 0 11 (-15) (-25) 15 (-1) 0 0 0),
    .q2v 14704 .a .b false (v16 12 (-5) 0 0 2 0 3 0 2 (-25) 13 (-11) (-1) 0 0 0),
    .q2v 549 .a .b false (v16 (-25) 20 0 0 3 0 15 0 (-14) 16 22 (-2) 1 0 0 0),
    .q2v 3765 .a .b false (v16 17 13 0 0 (-24) 0 (-3) 0 (-13) 25 (-12) 15 0 0 0 0)], [
    .q2v 10696 .a .b true (v16 4 (-22) 0 0 (-1) 0 22 0 (-2) (-21) 25 0 (-6) 0 0 0),
    .q2v 9319 .a .b true (v16 (-3) 16 0 0 1 0 (-8) 0 (-18) 25 (-12) 0 0 0 0 0)], [
    .q2v 8060 .a .r false (v16 (-7) 6 0 0 4 (-7) (-1) 9 (-7) 13 24 (-25) 1 0 0 0),
    .q2v 5268 .a .r false (v16 6 0 0 0 19 9 (-16) (-14) 5 6 (-25) (-10) (-4) 0 0 0),
    .q2v 516 .a .r false (v16 (-12) 15 0 0 5 (-16) (-14) 25 1 2 1 (-6) 2 0 0 0),
    .q2v 7901 .a .r false (v16 (-4) 7 0 0 0 (-5) (-23) 18 (-2) 25 5 (-15) 3 0 0 0),
    .q2v 11145 .a .r false (v16 (-2) (-4) 0 0 15 (-23) (-20) 25 9 (-24) (-12) 13 (-2) 0 0 0),
    .q2v 4396 .a .r false (v16 2 23 0 0 3 (-6) (-18) 23 (-21) 25 10 (-7) (-1) 0 0 0),
    .q2v 27421 .a .r false (v16 (-6) 13 0 0 (-3) 20 5 6 (-5) 2 (-21) 25 0 0 0 0),
    .q2v 12795 .a .r false (v16 6 (-16) 0 0 8 (-11) (-3) (-19) 13 (-11) 5 (-25) (-2) 0 0 0),
    .q2v 23999 .a .r false (v16 19 22 0 0 (-25) (-9) (-22) (-23) 2 (-1) (-3) 7 4 0 0 0),
    .q2v 7253 .a .r false (v16 2 (-5) 0 0 25 (-21) (-23) 12 1 (-16) 15 (-13) (-1) 0 0 0),
    .q2v 5713 .a .r false (v16 10 (-11) 0 0 4 (-13) 0 (-24) 16 (-25) (-25) 14 (-3) 0 0 0)], [
    .q2v 1213 .a .r true (v16 (-3) 4 0 0 2 11 (-23) 0 8 25 (-19) 0 1 0 0 0),
    .q2v 73753 .a .r true (v16 5 25 0 0 (-5) 12 (-5) 0 (-7) 12 (-24) 0 2 0 0 0),
    .q2v 41260 .a .r true (v16 20 14 0 0 (-23) (-25) (-12) 0 (-5) (-6) 14 0 2 0 0 0)], [
    .q2v 21134 .a .z false (v16 (-13) 0 0 0 1 0 25 0 (-7) 0 14 0 0 0 0 0)], [], [], [
    .q2v 27610 .b .b false (v16 0 (-17) 17 0 0 0 0 0 0 (-25) 25 0 0 0 0 0)], [
    .q2v 19465 .b .r false (v16 7 (-14) (-4) (-1) 6 (-12) 0 0 14 (-15) (-25) 2 (-2) 0 0 0),
    .q2v 1462 .b .r false (v16 (-21) 6 (-8) 5 (-14) 24 0 0 18 (-22) (-25) 25 (-1) 0 0 0),
    .q2v 59417 .b .r false (v16 1 (-25) (-8) 10 7 0 0 0 1 (-11) 1 (-3) (-1) 0 0 0),
    .q2v 943 .b .r false (v16 (-1) (-3) (-7) (-3) 25 24 0 0 (-9) (-6) (-13) (-12) (-18) 0 0 0),
    .q2v 14940 .b .r false (v16 7 18 7 (-18) 4 (-11) 0 0 0 23 0 (-25) 1 0 0 0),
    .q2v 54816 .b .r false (v16 18 (-19) (-11) 5 6 (-11) 0 0 11 (-25) (-19) 3 (-3) 0 0 0),
    .q2v 51567 .b .r false (v16 8 4 (-11) (-10) 5 (-6) 0 0 7 15 (-8) (-25) (-2) 0 0 0)], [
    .q2v 9447 .b .r true (v16 4 7 18 0 (-21) (-20) 0 0 (-3) 5 25 0 (-20) 0 0 0),
    .q2v 8246 .b .r true (v16 4 17 (-18) 0 (-4) 14 0 0 (-2) 25 (-15) 0 (-10) 0 0 0),
    .q2v 6192 .b .r true (v16 4 (-1) 16 0 (-4) (-25) 0 0 6 (-13) 19 0 (-13) 0 0 0),
    .q2v 579 .b .r true (v16 25 (-21) 4 0 3 (-24) 0 0 (-6) 9 9 0 (-2) 0 0 0),
    .q2v 38639 .b .r true (v16 13 20 (-14) 0 (-4) 8 0 0 5 16 (-25) 0 1 0 0 0)], [], [], [], [], [], [
    .q2v 19377 .r .r false (v16 (-8) 12 12 (-12) 6 (-8) (-8) 25 (-8) 5 5 7 0 0 0 0),
    .q2v 3505 .r .r false (v16 7 4 4 (-8) (-16) 2 2 (-25) 16 (-13) (-13) 9 (-2) 0 0 0),
    .q2v 19015 .r .r false (v16 (-3) (-5) (-5) (-25) 12 (-6) (-6) (-2) 8 (-2) (-2) (-16) 1 0 0 0),
    .q2v 12838 .r .r false (v16 (-2) (-5) (-5) (-4) 23 25 25 19 (-7) (-11) (-11) (-5) (-24) 0 0 0),
    .q2v 13697 .r .r false (v16 (-13) 9 9 (-13) 7 (-7) (-7) 25 (-5) 14 14 (-15) (-1) 0 0 0),
    .q2v 52164 .r .r false (v16 (-12) 4 4 4 (-12) 1 1 8 0 3 3 25 0 0 0 0),
    .q2v 18631 .r .r false (v16 0 23 (-23) 0 0 23 (-23) 0 0 25 (-25) 0 0 0 0 0)], [
    .q2v 7952 .r .r true (v16 0 6 (-6) 0 0 1 (-1) 0 0 25 (-25) 0 0 0 0 0),
    .q2v 2813 .r .r true (v16 (-9) (-18) (-18) 0 18 0 0 0 13 7 7 0 (-25) 0 0 0),
    .q2v 8357 .r .r true (v16 (-9) 11 11 0 (-6) 12 12 0 (-25) 6 6 0 0 0 0 0),
    .q2v 14525 .r .r true (v16 20 21 21 0 (-25) (-15) (-15) 0 3 (-1) (-1) 0 (-3) 0 0 0),
    .q2v 59168 .r .r true (v16 0 (-20) 20 0 0 (-19) 19 0 0 (-25) 25 0 0 0 0 0)], [
    .q2v 9302 .r .z false (v16 18 0 (-8) 0 0 0 (-25) 0 11 0 (-22) 0 (-8) 0 0 0)], [], [], [], [
    .q2v 37242 .z .z false (v16 9 0 0 0 13 0 0 0 (-9) 0 0 0 (-25) 0 0 0)]⟩
}
private abbrev cert_C3_lin : List LinItemZ := cert_C3_b.allLin
private abbrev cert_C3_sos : List SosItemZ := cert_C3_b.allSos
private theorem cert_C3_bok : cert_C3_b.ok = true := by decide +kernel
private theorem cert_C3_valid : certValidZ cert_C3_cfg cert_C3_lin cert_C3_sos = true := by decide +kernel
private theorem cert_C3_n0 : allCanonOrbitsZ_0.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C3_b) orb)) = true := by decide +kernel
private theorem cert_C3_n1 : allCanonOrbitsZ_1.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C3_b) orb)) = true := by decide +kernel
private theorem cert_C3_n2 : allCanonOrbitsZ_2.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C3_b) orb)) = true := by decide +kernel
private theorem cert_C3_neg : allCanonsZ.all (fun g => isNegInt (symEvalZ (evalCertZ cert_C3_lin cert_C3_sos) g)) = true :=
  allCanonsZ_neg_of_buckets cert_C3_b cert_C3_bok (allCanonOrbitsZ_all_of_3 _ cert_C3_n0 cert_C3_n1 cert_C3_n2)

private abbrev cert_C4_cfg : CertCfgZ := ⟨29, 250, 4, 25, 23, 200, 63, 200, 1, 1, 0, 1, 363, 500, 1, 2⟩
private def cert_C4_b : CertBucketsZ := {
  linAny := []
  linC0 := ⟨[], [], [], []⟩
  linPair := ⟨[
    .degu_lb 156 .a .a .b false false true 63 200,
    .degu_lb 735 .a .a .r false false true 63 200,
    .degu_lb 18802 .a .a .r false true true 63 200,
    .mindeg0 3029 .a .a .a false false false,
    .mindeg0 12416 .a .a .b false false false,
    .mindeg0 23234 .a .a .b false false true,
    .mindeg0 1498 .a .a .b false true false,
    .mindeg0 1992 .a .a .b false true true,
    .mindeg0 17321 .a .a .r false false false,
    .mindeg0 2737842 .a .a .r false true true,
    .mindeg0 6485 .a .a .z false false false,
    .maxnbr 2312 .a .a .b false true false,
    .maxnbr 908629 .a .a .r false false true,
    .maxnbr 1384988 .a .a .r false true true,
    .maxnbr 211074 .a .a .z false false false], [
    .degu_lb 205044 .a .b .r false false false 63 200,
    .degu_lb 5505 .a .b .r false true false 63 200,
    .degu_lb 13881 .a .b .r false true true 63 200,
    .cb_01 17859 .a .b .b false true false,
    .cb_01 3513075 .a .b .r false false false,
    .cb_01 350540 .a .b .r false true true,
    .cb_v0 13848 .a .b .b false false false,
    .cb_v0 765625 .a .b .r false true true,
    .mindeg0 16134316 .a .b .r false false false,
    .mindeg0 143162 .a .b .r false true false,
    .mindeg0 1577186 .a .b .r false true true,
    .mindeg0 209521 .a .b .z false false false,
    .maxnbr 14269 .a .b .b false false false,
    .maxnbr 8648194 .a .b .r false false false,
    .maxnbr 1508647 .a .b .r false true true,
    .maxnbr 238328 .a .b .z false false false], [
    .degu_lb 1676 .a .b .r true false false 63 200,
    .degu_lb 3483 .a .b .r true true false 63 200,
    .degu_lb 17 .a .b .z true false false 63 200,
    .mindeg0 14630 .a .b .b true true false,
    .mindeg0 40596 .a .b .r true false true,
    .mindeg0 1172061 .a .b .r true true false,
    .maxnbr 82983 .a .b .r true false false,
    .maxnbr 98878 .a .b .r true false true,
    .maxnbr 1034142 .a .b .r true true false], [
    .degu_lb 13631 .a .r .r false false true 63 200,
    .degu_lb 307746 .a .r .r false true false 63 200,
    .degu_lb 2208 .a .r .r false true true 63 200,
    .degu_lb 1545 .a .r .z false false false 63 200,
    .cb_01 1459177 .a .r .b false false false,
    .cb_01 7022330 .a .r .r false true false,
    .cb_v0 1140458 .a .r .r false true true,
    .mindeg0 376393 .a .r .r false false false,
    .mindeg0 1849774 .a .r .r false false true,
    .mindeg0 17461125 .a .r .r false true false,
    .maxnbr 659622 .a .r .r false false false,
    .maxnbr 3861544 .a .r .r false true false,
    .maxnbr 625884 .a .r .z false false false], [
    .degu_lb 25063 .a .r .z true false false 63 200,
    .mindeg0 436756 .a .r .r true true false,
    .mindeg0 287825 .a .r .z true false false,
    .maxnbr 596385 .a .r .r true true false,
    .maxnbr 483066 .a .r .z true false false], [
    .deg0_ub_z 1195 .a .z .z false false false], [
    .cb_u0 36483 .b .a .r false true false,
    .cb_u0 652046 .b .a .r false false true,
    .mindeg0 6998 .b .a .a false false false,
    .mindeg0 6555 .b .a .b false false false,
    .mindeg0 31406 .b .a .b false false true,
    .mindeg0 7005359 .b .a .r false false false,
    .mindeg0 20771 .b .a .r false true false,
    .mindeg0 1630020 .b .a .r false true true,
    .mindeg0 15862 .b .a .z false false false], [
    .mindeg0 2854 .b .a .b true false false], [
    .degu_lb 8 .b .b .b false false false 63 200,
    .degu_lb 2341 .b .b .r false false true 63 200,
    .degu_lb 1119 .b .b .r false true true 63 200,
    .degu_lb 123 .b .b .z false false false 63 200,
    .cb_01 246342 .b .b .r false false true,
    .mindeg0 1242106 .b .b .r false false true,
    .mindeg0 259831 .b .b .z false false false], [
    .R01 48513 .b .r false,
    .degu_lb 521 .b .r .r false false false 63 200,
    .degu_lb 29829 .b .r .r false false true 63 200,
    .degu_lb 102118 .b .r .r false true false 63 200,
    .degu_lb 32286 .b .r .r false true true 63 200,
    .cb_01 325877 .b .r .a false false false,
    .cb_01 228850 .b .r .a false true false,
    .cb_01 126738 .b .r .r false false false,
    .cb_01 1136392 .b .r .r false false true,
    .cb_01 4086467 .b .r .r false true false,
    .cb_01 2930903 .b .r .r false true true,
    .mindeg0 8387947 .b .r .r false true false], [
    .Ru0 2242 .b .r true,
    .degu_lb 5917 .b .r .r true true false 63 200,
    .degu_lb 15626 .b .r .z true false false 63 200,
    .mindeg0 283282 .b .r .r true true false,
    .mindeg0 643285 .b .r .z true false false], [
    .mindeg0 18633 .b .z .z false false false], [
    .cb_u0 350806 .r .a .a false true false,
    .cb_u0 3509793 .r .a .b false false false,
    .cb_u0 11638 .r .a .b false true true,
    .cb_u0 5082940 .r .a .r false false true,
    .cb_v0 4031812 .r .a .b false false false,
    .mindeg0 10516583 .r .a .b false false false,
    .mindeg0 825638 .r .a .r false true false,
    .mindeg0 18983246 .r .a .r false false true], [
    .cb_u0 522777 .r .a .b true true false,
    .cb_u0 1128759 .r .a .z true false false,
    .cb_v0 111726 .r .a .a true true false,
    .cb_v0 677854 .r .a .b true false true,
    .cb_v0 3043588 .r .a .r true false false,
    .mindeg0 209349 .r .a .a true true false,
    .mindeg0 11538849 .r .a .r true false false,
    .mindeg0 1552581 .r .a .z true false false], [
    .cb_u0 73095 .r .b .b false false false,
    .cb_u0 163323 .r .b .z false false false,
    .cb_v0 258616 .r .b .r false false false,
    .cb_v0 31230 .r .b .r false true true,
    .cb_v0 215587 .r .b .z false false false,
    .mindeg0 3780684 .r .b .r false true false,
    .mindeg0 10841572 .r .b .r false false true,
    .mindeg0 4643366 .r .b .r false true true], [
    .cb_u0 533999 .r .b .z true false false,
    .cb_v0 638296 .r .b .r true true false,
    .cb_v0 248262 .r .b .z true false false,
    .mindeg0 3745 .r .b .b true true false,
    .mindeg0 3924136 .r .b .r true false false,
    .mindeg0 1469474 .r .b .z true false false], [
    .Rv0 6888 .r .r false,
    .deg0_ub_z 92806 .r .r .r false false true,
    .degu_lb 242 .r .r .r false false false 63 200,
    .degu_lb 5276 .r .r .r false false true 63 200,
    .degu_lb 14613 .r .r .r false true true 63 200,
    .ab_lb_uv 55536 .r .r .r false true true 1 2,
    .cb_01 3998453 .r .r .a false false true,
    .cb_01 2457334 .r .r .b false false true,
    .cb_u0 69407 .r .r .r false false true,
    .cb_u0 896851 .r .r .r false true true,
    .cb_u0 203100 .r .r .z false false false,
    .mindeg0 33245 .r .r .r false false false,
    .mindeg0 51723 .r .r .r false true false,
    .mindeg0 1871469 .r .r .r false true true,
    .mindeg0 242285 .r .r .z false false false], [
    .degu_lb 680 .r .r .z true false false 63 200,
    .cb_v0 245427 .r .r .z true false false,
    .mindeg0 135979 .r .r .r true true false], [
    .Rv0 17136 .r .z false,
    .cb_u0 101957 .r .z .z false false false,
    .cb_v0 149081 .r .z .z false false false,
    .mindeg0 212142 .r .z .z false false false], [], [], [], [
    .e_ub 9 .z .z false 4 25,
    .degu_lb 78 .z .z .z false false false 63 200,
    .ab_ub_uv 11 .z .z .z false false false 363 500]⟩
  sosAny := [
    .q0v 3 (v23 23 (-11) (-13) 15 14 4 (-11) (-13) 5 5 (-25) (-24) 15 14 5 (-25) (-10) 0 19 4 (-24) 19 (-8))]
  sosC0 := ⟨[
    .q1w_d0 9 .a (v8 4 0 (-4) 25 (-16) (-9) 1 0),
    .q1w_d0 3 .a (v8 (-12) 0 9 8 2 5 (-25) 0)], [
    .q1w_mindeg0 8 .b (v8 (-2) 6 25 0 (-15) (-19) 2 0)], [
    .q1w_heuv 469 .r (v8 (-8) (-25) 14 (-3) 8 0 21 0),
    .q1w_heuv 33 .r (v8 (-25) 7 (-6) 15 5 0 3 0),
    .q1w_d0 2 .r (v8 15 (-25) (-18) 4 15 0 9 0),
    .q1w_cbu0 70 .r (v8 (-21) 17 19 (-18) (-25) 0 (-4) 0),
    .q1w_cbv0 32 .r (v8 (-25) (-6) 3 14 7 0 (-9) 0),
    .q1w_mindeg0 142 .r (v8 14 (-6) 7 (-25) (-3) 0 17 0)], [
    .q1w_d0 3 .z (v8 (-25) 0 25 0 0 0 (-2) 0),
    .q1w_cbu0 6 .z (v8 (-18) 0 25 0 (-6) 0 4 0)]⟩
  sosPair := ⟨[], [
    .q2v 44 .a .b false (v16 (-22) (-9) 0 0 6 0 6 0 25 (-5) 0 1 (-5) 0 0 0)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [
    .q2v 849 .r .r false (v16 (-24) 24 24 (-25) 24 (-24) (-24) 24 0 0 0 0 (-1) 0 0 0),
    .q2v 74 .r .r false (v16 (-25) (-3) (-3) 9 (-17) (-5) (-5) (-3) 19 0 0 0 (-14) 0 0 0)], [], [
    .q2v 429 .r .z false (v16 12 0 4 0 (-20) 0 (-25) 0 16 0 0 0 3 0 0 0)], [], [], [], []⟩
}
private abbrev cert_C4_lin : List LinItemZ := cert_C4_b.allLin
private abbrev cert_C4_sos : List SosItemZ := cert_C4_b.allSos
private theorem cert_C4_bok : cert_C4_b.ok = true := by decide +kernel
private theorem cert_C4_valid : certValidZ cert_C4_cfg cert_C4_lin cert_C4_sos = true := by decide +kernel
private theorem cert_C4_n0 : allCanonOrbitsZ_0.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C4_b) orb)) = true := by decide +kernel
private theorem cert_C4_n1 : allCanonOrbitsZ_1.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C4_b) orb)) = true := by decide +kernel
private theorem cert_C4_n2 : allCanonOrbitsZ_2.all (fun orb => isNegInt (symEvalOrbitZ (evalBucketsFastZ cert_C4_b) orb)) = true := by decide +kernel
private theorem cert_C4_neg : allCanonsZ.all (fun g => isNegInt (symEvalZ (evalCertZ cert_C4_lin cert_C4_sos) g)) = true :=
  allCanonsZ_neg_of_buckets cert_C4_b cert_C4_bok (allCanonOrbitsZ_all_of_3 _ cert_C4_n0 cert_C4_n1 cert_C4_n2)

end CertificatesZ

/- ## Section 5: Main Reduction Theorem -/

/-- Main reduction theorem proving `H4` from the three chromatic isolated-vertex leaves `H1..H3`. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1.H4 := by
  classical
  intro hH1 hH2 hH3 V _ G n e hTF hn12 he_lo he_hi hD_lo hD_hi hα hC3 hC4 _ hCaseB hquad hcub _
    hz hposdeg hsum_edge _ _
  by_contra hno
  push Not at hno
  have hn_pos : 0 < n := by omega
  have he_pos : 0 < e := by
    have : 0 < 57 * n ^ 2 := by positivity
    omega
  obtain ⟨u, v, huv, hmindeg, hmaxnbr⟩ := exists_min_pos_deg_max_nbr G he_pos
  let vcol : V → C4 := fun x =>
    if G.Adj u x then .a else if G.Adj v x then .b else if 0 < (G.neighborSet x).ncard then .r else .z
  have huv_disj : ∀ x : V, ¬ (G.Adj u x ∧ G.Adj v x) := fun x ⟨hux, hvx⟩ =>
    not_adj_of_cliqueFree_three hTF huv hvx hux
  have hvcol_a : ∀ x : V, vcol x = .a ↔ G.Adj u x := fun x => by
    dsimp [vcol]
    by_cases ha : G.Adj u x <;> by_cases hb : G.Adj v x <;> by_cases hp : 0 < (G.neighborSet x).ncard <;>
      simp [ha, hb, hp]
  have hvcol_b : ∀ x : V, vcol x = .b ↔ G.Adj v x := fun x => by
    by_cases ha : G.Adj u x
    · have hb : ¬G.Adj v x := fun hb => huv_disj x ⟨ha, hb⟩
      simp [vcol, ha, hb]
    · by_cases hb : G.Adj v x
      · simp [vcol, ha, hb]
      · by_cases hp : 0 < (G.neighborSet x).ncard <;> simp [vcol, ha, hb, hp]
  have hvcol_r : ∀ x : V, vcol x = .r ↔ ¬ G.Adj u x ∧ ¬ G.Adj v x ∧ 0 < (G.neighborSet x).ncard := fun x => by
    dsimp [vcol]
    by_cases ha : G.Adj u x <;> by_cases hb : G.Adj v x <;> by_cases hp : 0 < (G.neighborSet x).ncard <;>
      simp [ha, hb, hp]
  have hvcol_z : ∀ x : V, vcol x = .z ↔ (G.neighborSet x).ncard = 0 := fun x => by
    dsimp [vcol]
    by_cases ha : G.Adj u x
    · have hp : 0 < (G.neighborSet x).ncard := by
        rw [ncard_neighborSet_eq_card_filter]
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm⟩⟩
      simp [ha]; omega
    · by_cases hb : G.Adj v x
      · have hp : 0 < (G.neighborSet x).ncard := by
          rw [ncard_neighborSet_eq_card_filter]
          exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.symm⟩⟩
        simp [ha, hb]; omega
      · by_cases hp : 0 < (G.neighborSet x).ncard <;> simp [ha, hb, hp] <;> omega
  have hdu_card : (G.neighborSet u).ncard ≤ Fintype.card V := by
    rw [ncard_neighborSet_eq_card_filter]
    simpa only [Finset.card_univ] using (Finset.card_filter_le (Finset.univ : Finset V) (G.Adj u))
  -- Step 1: C1 raises edge floor from 57/500 to 29/250
  have he29 : 29 * n ^ 2 < 250 * e := by
    by_contra hle; push Not at hle
    exact certZ_refute G u v vcol cert_C1_cfg cert_C1_lin cert_C1_sos
      ⟨hTF, hn_pos, hno, hα, hCaseB, fun x y h => (hsum_edge x y h).1, huv, hmindeg, hmaxnbr,
       hvcol_a, hvcol_b, hvcol_r, hvcol_z,
       by dsimp only [cert_C1_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast he_lo.le,
       by dsimp only [cert_C1_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast hle,
       fun x hx => by dsimp only [cert_C1_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hposdeg x hx).le,
       by dsimp only [cert_C1_cfg]; simp only [zero_mul, one_mul]; positivity,
       by dsimp only [cert_C1_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast hdu_card,
       by dsimp only [cert_C1_cfg]; simp only [zero_mul, one_mul]; positivity,
       fun x y h => by dsimp only [cert_C1_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hsum_edge x y h).1,
       fun x y h => by dsimp only [cert_C1_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hsum_edge x y h).2.le⟩
      cert_C1_valid cert_C1_neg
  -- Step 2: C2 raises positive degree floor from 1/10 to 23/200
  have hpos23 : ∀ x : V, 0 < (G.neighborSet x).ncard → 23 * n < 200 * (G.neighborSet x).ncard := by
    intro x hx
    by_contra hle; push Not at hle
    have hdu : 200 * (G.neighborSet u).ncard ≤ 23 * n := by
      have := hmindeg x hx; nlinarith
    exact certZ_refute G u v vcol cert_C2_cfg cert_C2_lin cert_C2_sos
      ⟨hTF, hn_pos, hno, hα, hCaseB, fun a b h => (hsum_edge a b h).1, huv, hmindeg, hmaxnbr,
       hvcol_a, hvcol_b, hvcol_r, hvcol_z,
       by dsimp only [cert_C2_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast he29.le,
       by dsimp only [cert_C2_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast he_hi.le,
       fun y hy => by dsimp only [cert_C2_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hposdeg y hy).le,
       by dsimp only [cert_C2_cfg]; simp only [zero_mul, one_mul]; positivity,
       by dsimp only [cert_C2_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast hdu,
       by dsimp only [cert_C2_cfg]; simp only [zero_mul, one_mul]; positivity,
       fun a b h => by dsimp only [cert_C2_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hsum_edge a b h).1,
       fun a b h => by dsimp only [cert_C2_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hsum_edge a b h).2.le⟩
      cert_C2_valid cert_C2_neg
  -- Step 3: C3 caps |I_0| at 14 * |I_0| < n, forcing 15 ≤ n
  have hz14 : 14 * ({x : V | (G.neighborSet x).ncard = 0} : Set V).ncard < n := by
    by_contra hle; push Not at hle
    exact certZ_refute G u v vcol cert_C3_cfg cert_C3_lin cert_C3_sos
      ⟨hTF, hn_pos, hno, hα, hCaseB, fun a b h => (hsum_edge a b h).1, huv, hmindeg, hmaxnbr,
       hvcol_a, hvcol_b, hvcol_r, hvcol_z,
       by dsimp only [cert_C3_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast he29.le,
       by dsimp only [cert_C3_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast he_hi.le,
       fun y hy => by dsimp only [cert_C3_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hpos23 y hy).le,
       by dsimp only [cert_C3_cfg]; simp only [zero_mul, one_mul]; positivity,
       by dsimp only [cert_C3_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast hdu_card,
       by dsimp only [cert_C3_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast hle,
       fun a b h => by dsimp only [cert_C3_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hsum_edge a b h).1,
       fun a b h => by dsimp only [cert_C3_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hsum_edge a b h).2.le⟩
      cert_C3_valid cert_C3_neg
  have hn15 : 15 ≤ n := by
    obtain ⟨z, hz0⟩ := hz
    have hI0_pos : 1 ≤ ({x : V | (G.neighborSet x).ncard = 0} : Set V).ncard := by
      let I0f : Finset V := Finset.univ.filter (fun x : V => (G.neighborSet x).ncard = 0)
      have hz_in : z ∈ I0f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩
      have hcard : #I0f = ({x : V | (G.neighborSet x).ncard = 0} : Set V).ncard := by
        rw [← Set.ncard_coe_finset I0f]; congr 1; ext x; simp [I0f]
      have := Finset.card_pos.mpr ⟨z, hz_in⟩
      omega
    omega
  -- Step 4: C4 proves ∃ x, 0 < d(x) ∧ 200 * d(x) < 63 * n
  have hdu63 : ∃ x : V, 0 < (G.neighborSet x).ncard ∧ 200 * (G.neighborSet x).ncard < 63 * n := by
    have hu_pos : 0 < (G.neighborSet u).ncard := by
      rw [ncard_neighborSet_eq_card_filter]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
    by_contra hle; push Not at hle
    have hdu : 63 * n ≤ 200 * (G.neighborSet u).ncard := hle u hu_pos
    exact certZ_refute G u v vcol cert_C4_cfg cert_C4_lin cert_C4_sos
      ⟨hTF, hn_pos, hno, hα, hCaseB, fun a b h => (hsum_edge a b h).1, huv, hmindeg, hmaxnbr,
       hvcol_a, hvcol_b, hvcol_r, hvcol_z,
       by dsimp only [cert_C4_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast he29.le,
       by dsimp only [cert_C4_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast he_hi.le,
       fun y hy => by dsimp only [cert_C4_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hpos23 y hy).le,
       by dsimp only [cert_C4_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast hdu,
       by dsimp only [cert_C4_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast hdu_card,
       by dsimp only [cert_C4_cfg]; simp only [zero_mul, one_mul]; positivity,
       fun a b h => by dsimp only [cert_C4_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hsum_edge a b h).1,
       fun a b h => by dsimp only [cert_C4_cfg]; simp -failIfUnchanged only [one_mul]; exact_mod_cast (hsum_edge a b h).2.le⟩
      cert_C4_valid cert_C4_neg
  -- Step 5: Unconditional C_4 from 15 ≤ n, ∃ z, 29 * n^2 < 250 * e, and n * e ≤ 2 * D
  have hC4_sub : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a :=
    exists_C4_of_ge_15_isolated G hTF hn15 hz he29 hD_lo
  -- Step 6: Chromatic trichotomy into H1..H3
  by_cases hc3 : G.Colorable 3
  · obtain ⟨col, h21, h10, h52, h31⟩ := exists_sorted_three_coloring G hc3 hα
    exact absurd (hH1 V G hTF hn15 he29 he_hi hD_lo hD_hi hα (hC3 hc3) ⟨col, h21, h10, h52, h31⟩
      ‹_› hCaseB hquad hcub ‹_› hz hz14 hpos23 hdu63 hsum_edge ‹_› ‹_› hC4_sub)
      (fun ⟨V', hV1, hV2⟩ => absurd hV2 (not_le_of_gt (hno V' hV1)))
  · by_cases hc4 : G.Colorable 4
    · exact absurd (hH2 V G hTF hn15 he29 he_hi hD_lo hD_hi hα hc3 hc4
        ‹_› hCaseB hquad hcub ‹_› hz hz14 hpos23 hdu63 hsum_edge ‹_› ‹_› hC4_sub)
        (fun ⟨V', hV1, hV2⟩ => absurd hV2 (not_le_of_gt (hno V' hV1)))
    · exact absurd (hH3 V G hTF hn15 he29 he_hi hD_lo hD_hi hα hc4
        ‹_› hCaseB hquad hcub ‹_› hz hz14 hpos23 hdu63 hsum_edge ‹_› ‹_› hC4_sub)
        (fun ⟨V', hV1, hV2⟩ => absurd hV2 (not_le_of_gt (hno V' hV1)))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1
