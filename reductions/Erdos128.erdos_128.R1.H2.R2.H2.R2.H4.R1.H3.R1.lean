import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3

/-!
# Reduction of `Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3`
# (All-edges-heavy + triple-covering Case B)

Using a unified exact finite-`n` 135-state asymmetric 2-rooted 4-free-vertex with-replacement
flag algebra engine (`R4`) bootstrapped between a maximum-weight edge `u ~ v` and a minimum-degree
vertex `u` paired with its maximum-degree neighbor `v`, together with fractional-cut duality, we
close major density, degree, and edge-weight bands directly inside this reduction:
1. Raises the global edge-density floor from `57 / 500 = 0.114` to **`3 / 25 = 0.120`**
   (`3 * n^2 < 25 * e`), eliminating the band `0.114 < e / n^2 ≤ 0.120`.
2. Lowers the global edge-density ceiling from `83 / 500 = 0.166` to **`4 / 25 = 0.160`**
   (`25 * e < 4 * n^2`), eliminating the band `0.160 ≤ e / n^2 < 0.166`.
3. Establishes a universal minimum-degree floor **`23 * n < 200 * d(v)`** (`δ > 0.115 n`) and
   tightens the minimum-degree ceiling from `63 / 200 = 0.315` to **`313 / 1000 = 0.313`**.
4. Lowers the universal edge degree-sum ceiling from `4 / 5 = 0.800` to **`361 / 500 = 0.722`**
   (`∀ u ~ v, 500 * (d(u) + d(v)) < 361 * n`).
5. Proves `n * e ≤ 2 * D`, `1000 * e(G[R]) < 43 * n^2` for a max-weight edge, and
   `16 ≤ n → ∃ C_4` directly from `3 * n^2 < 25 * e` and `n * e ≤ 2 * D`.
6. Splits the tightened core into four disjoint structural leaves:
   * `H1`: Low-density sliver (`3 * n^2 < 25 * e ≤ (25 / 8) * n^2`, i.e. `0.120 < e / n^2 ≤ 0.125`),
     where we additionally prove `8 * α(G) < 3 * n`, `87 * n < 500 * d(v)`, `4 * δ ≤ n`,
     and `100 * (d(u) + d(v)) < 71 * n`.
   * `H2`: 3-colorable dense core (`n^2 < 8 * e`, `25 * e < 4 * n^2`, sorted 3-coloring with
     `n < 5 * |C_2|` and `3 * n < 10 * |C_1|`; houses Petersen blow-ups on the boundary).
   * `H3`: Non-3-colorable dense core (`n^2 < 8 * e`, `25 * e < 4 * n^2`, `¬ G.Colorable 3`;
     houses `Cay(D_15, d=8)` and `Cay(D_25, d=13)`).
   * `H4`: Isolated-vertex branch (`∃ z, d(z) = 0`, `25 * e < 4 * n^2`, `500*(d(u)+d(v)) < 363*n`).
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1

/- ## Section 0: Disjoint tightened child leaves H1..H4 -/

/-- `H1`: Low-density all-edges-heavy sliver (`0.120 < e/n^2 ≤ 0.125`, `α < 3n/8`, `0.174n < δ ≤ 0.25n`, `d(u)+d(v) < 0.71n`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n →
    3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 →
    n * e ≤ 2 * (∑ v, (G.neighborSet v).ncard ^ 2) →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, (G.neighborSet v).ncard ^ 2) + n ^ 3 →
    3 * n * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * e ^ 2 <
      2 * n ^ 2 * e + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - (G.neighborSet v).ncard) * (n - 2 * (G.neighborSet v).ncard)) →
    (∀ v : V, 87 * n < 500 * (G.neighborSet v).ncard) →
    (∃ v : V, 4 * (G.neighborSet v).ncard ≤ n) →
    (∀ u v : V, G.Adj u v →
      n ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      100 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 71 * n) →
    (∃ u v : V, G.Adj u v ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (16 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H2`: 3-colorable dense core (`0.125 < e/n^2 < 0.160`, sorted 3-coloring with `|C_2| > n/5`, `|C_1| > 3n/10`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n →
    n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
    n * e ≤ 2 * (∑ v, (G.neighborSet v).ncard ^ 2) →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∃ col : G.Coloring (Fin 3),
      let C : Fin 3 → Set V := fun i => {w : V | col w = i}
      (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      n < 5 * (C 2).ncard ∧ 3 * n < 10 * (C 1).ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, (G.neighborSet v).ncard ^ 2) + n ^ 3 →
    3 * n * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * e ^ 2 <
      2 * n ^ 2 * e + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - (G.neighborSet v).ncard) * (n - 2 * (G.neighborSet v).ncard)) →
    (∀ v : V, 23 * n < 200 * (G.neighborSet v).ncard) →
    (∃ v : V, 1000 * (G.neighborSet v).ncard < 313 * n) →
    (∀ u v : V, G.Adj u v →
      n ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 361 * n) →
    (∃ u v : V, G.Adj u v ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (16 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H3`: Non-3-colorable dense core (`0.125 < e/n^2 < 0.160`, `¬ G.Colorable 3`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n →
    n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
    n * e ≤ 2 * (∑ v, (G.neighborSet v).ncard ^ 2) →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    ¬ G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, (G.neighborSet v).ncard ^ 2) + n ^ 3 →
    3 * n * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * e ^ 2 <
      2 * n ^ 2 * e + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - (G.neighborSet v).ncard) * (n - 2 * (G.neighborSet v).ncard)) →
    (∀ v : V, 23 * n < 200 * (G.neighborSet v).ncard) →
    (∃ v : V, 1000 * (G.neighborSet v).ncard < 313 * n) →
    (∀ u v : V, G.Adj u v →
      n ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 361 * n) →
    (∃ u v : V, G.Adj u v ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (16 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H4`: Isolated-vertex branch (`∃ z, d(z) = 0`, `25 * e < 4 * n^2`, `500*(d(u)+d(v)) < 363*n`,
    `1000*e(G[R]) < 43*n^2`, `∀ x, 0 < d(x) → n < 10 * d(x)`). -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n →
    57 * n ^ 2 < 500 * e → 25 * e < 4 * n ^ 2 →
    n * e ≤ 2 * (∑ v, (G.neighborSet v).ncard ^ 2) →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (G.Colorable 3 → 3 * n ^ 2 < 25 * e) →
    (G.Colorable 4 → n ^ 2 < 9 * e) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, (G.neighborSet v).ncard ^ 2) + n ^ 3 →
    3 * n * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * e ^ 2 <
      2 * n ^ 2 * e + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - (G.neighborSet v).ncard) * (n - 2 * (G.neighborSet v).ncard)) →
    (∃ z : V, (G.neighborSet z).ncard = 0) →
    (∀ x : V, 0 < (G.neighborSet x).ncard → n < 10 * (G.neighborSet x).ncard) →
    (∀ u v : V, G.Adj u v →
      n ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 363 * n) →
    (∃ u v : V, G.Adj u v ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/- ## Section 1: Elementary graph and fractional-cut helpers -/

section Helpers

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
    (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    crossEdges G S S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
  (two_mul_induce_edgeSet_ncard G S).symm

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

/-- Asymmetric bipartite cut bound for any heavy edge `u ~ v` (`n ≤ 2 * (d(u) + d(v))`). -/
private lemma heavy_edge_bipartite_cut_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    Fintype.card V ^ 2 * (G.neighborSet v).ncard <
      25 * crossEdges G (Finset.univ.filter (G.Adj u)) (Finset.univ.filter (G.Adj v)) *
        (Fintype.card V - 2 * (G.neighborSet u).ncard) := by
  set n := Fintype.card V
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nv : Finset V := Finset.univ.filter (G.Adj v)
  have hNu : (G.neighborSet u).ncard = #Nu := ncard_neighborSet_eq_card_filter G u
  have hNv : (G.neighborSet v).ncard = #Nv := ncard_neighborSet_eq_card_filter G v
  have hdisj : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]; intro z hzu hzv
    exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hzv).2 (Finset.mem_filter.mp hzu).2
  have hdu_lt : 5 * #Nu < 2 * n := by rw [← hNu]; exact deg_lt_two_fifths_of_alpha G hTF hα u
  have hdv_pos : 0 < #Nv := by omega
  let c : ℚ := ((n : ℚ) / 2 - (#Nu : ℚ)) / (#Nv : ℚ)
  have hNv_qpos : (0 : ℚ) < (#Nv : ℚ) := by exact_mod_cast hdv_pos
  have hc_pos : 0 < c := by
    dsimp only [c]; apply div_pos _ hNv_qpos
    have : 2 * (#Nu : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #Nu < n by omega)
    linarith
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]; rw [div_le_one hNv_qpos]
    have : (n : ℚ) ≤ 2 * ((#Nu : ℚ) + (#Nv : ℚ)) := by exact_mod_cast (show n ≤ 2 * (#Nu + #Nv) by omega)
    linarith
  let x : V → ℚ := fun z => if z ∈ Nu then 1 else if z ∈ Nv then c else 0
  have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := by
    intro z; dsimp only [x]; split_ifs <;> constructor <;> linarith
  have hsum : (n : ℚ) / 2 ≤ ∑ z : V, x z := by
    have hzero : ∀ z ∈ (Finset.univ : Finset V), z ∉ Nu ∪ Nv → x z = 0 := by
      intro z _ hz; simp only [Finset.mem_union, not_or] at hz; simp [x, hz.1, hz.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_union hdisj]
    have h1 : ∑ z ∈ Nu, x z = (#Nu : ℚ) := by
      trans ∑ _z ∈ Nu, (1 : ℚ)
      · exact Finset.sum_congr rfl fun z hz => by simp [x, hz]
      · simp
    have h2 : ∑ z ∈ Nv, x z = (#Nv : ℚ) * c := by
      trans ∑ _z ∈ Nv, c
      · exact Finset.sum_congr rfl fun z hz => by
          have hzu : z ∉ Nu := Finset.disjoint_right.mp hdisj hz
          simp [x, hz, hzu]
      · simp
    rw [h1, h2]; dsimp only [c]; field_simp [ne_of_gt hNv_qpos]; linarith
  have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hquad : (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
      2 * c * (crossEdges G Nu Nv : ℚ) := by
    have houter : (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
        ∑ a ∈ Nu ∪ Nv, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then x a * x b else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        intro b _ hb; simp only [Finset.mem_union, not_or] at hb; simp [x, hb.1, hb.2]
      · intro a _ ha; simp only [Finset.mem_union, not_or] at ha
        exact Finset.sum_eq_zero fun b _ => by simp [x, ha.1, ha.2]
    rw [houter, Finset.sum_union hdisj]
    have hNu_ind : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ G.Adj a b := fun a ha b hb =>
      not_adj_of_common_nbr hTF (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hNv_ind : ∀ a ∈ Nv, ∀ b ∈ Nv, ¬ G.Adj a b := fun a ha b hb =>
      not_adj_of_common_nbr hTF (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hAB : (∑ a ∈ Nu, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then x a * x b else 0) =
        c * (crossEdges G Nu Nv : ℚ) := by
      trans ∑ a ∈ Nu, ∑ b ∈ Nv, if G.Adj a b then c else 0
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_union hdisj]
        have hz : (∑ b ∈ Nu, if G.Adj a b then x a * x b else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [hNu_ind a ha b hb]
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbu : b ∉ Nu := Finset.disjoint_right.mp hdisj hb
        simp [x, ha, hb, hbu]
      · rw [crossEdges_eq_sum_ite]; push_cast
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
    have hBA : (∑ a ∈ Nv, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then x a * x b else 0) =
        c * (crossEdges G Nv Nu : ℚ) := by
      trans ∑ a ∈ Nv, ∑ b ∈ Nu, if G.Adj a b then c else 0
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_union hdisj]
        have hz : (∑ b ∈ Nv, if G.Adj a b then x a * x b else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [hNv_ind a ha b hb]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hau : a ∉ Nu := Finset.disjoint_right.mp hdisj ha
        simp [x, ha, hb, hau]
      · rw [crossEdges_eq_sum_ite]; push_cast
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
    rw [hAB, hBA, crossEdges_comm G Nv Nu]; ring
  rw [hquad] at hedge_gt
  have hmul : (n : ℚ) ^ 2 * (#Nv : ℚ) <
      25 * (crossEdges G Nu Nv : ℚ) * ((n : ℚ) - 2 * (#Nu : ℚ)) := by
    have h1 := mul_lt_mul_of_pos_right hedge_gt hNv_qpos
    dsimp only [c] at h1
    have h2 : 25 * (2 * (((n : ℚ) / 2 - (#Nu : ℚ)) / (#Nv : ℚ)) * (crossEdges G Nu Nv : ℚ)) * (#Nv : ℚ) =
        25 * (crossEdges G Nu Nv : ℚ) * ((n : ℚ) - 2 * (#Nu : ℚ)) := by
      field_simp [ne_of_gt hNv_qpos]
    linarith
  have hcast : ((n ^ 2 * #Nv : ℕ) : ℚ) < ((25 * crossEdges G Nu Nv * (n - 2 * #Nu) : ℕ) : ℚ) := by
    have hsub : ((n - 2 * #Nu : ℕ) : ℚ) = (n : ℚ) - 2 * (#Nu : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsub]
    exact hmul
  rw [hNu, hNv]
  exact_mod_cast hcast

/-- Equal-weight heavy-edge bipartite cut: `2 * (d(u) + d(v))^2 < 25 * crossEdges G Nu Nv`. -/
private lemma heavy_edge_eqAB_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ^ 2 <
      25 * crossEdges G (Finset.univ.filter (G.Adj u)) (Finset.univ.filter (G.Adj v)) := by
  set n := Fintype.card V
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nv : Finset V := Finset.univ.filter (G.Adj v)
  have hNu : (G.neighborSet u).ncard = #Nu := ncard_neighborSet_eq_card_filter G u
  have hNv : (G.neighborSet v).ncard = #Nv := ncard_neighborSet_eq_card_filter G v
  have hdisj : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]; intro z hzu hzv
    exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hzv).2 (Finset.mem_filter.mp hzu).2
  have hs_pos : 0 < #Nu + #Nv := by omega
  have hsq_pos : (0 : ℚ) < ((#Nu : ℚ) + (#Nv : ℚ)) := by exact_mod_cast hs_pos
  let w : ℚ := (n : ℚ) / (2 * ((#Nu : ℚ) + (#Nv : ℚ)))
  have hw0 : 0 ≤ w := div_nonneg (by exact_mod_cast hn.le) (by linarith)
  have hw1 : w ≤ 1 := by
    dsimp only [w]; rw [div_le_one (by linarith)]
    exact_mod_cast (show n ≤ 2 * (#Nu + #Nv) by omega)
  let x : V → ℚ := fun z => if z ∈ Nu ∪ Nv then w else 0
  have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := by
    intro z; dsimp only [x]; split_ifs <;> constructor <;> linarith
  have hsum : (n : ℚ) / 2 ≤ ∑ z : V, x z := by
    have hzero : ∀ z ∈ (Finset.univ : Finset V), z ∉ Nu ∪ Nv → x z = 0 := by
      intro z _ hz; dsimp only [x]; rw [if_neg hz]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero]
    have h1 : ∑ z ∈ Nu ∪ Nv, x z = (#(Nu ∪ Nv) : ℚ) * w := by
      trans ∑ _z ∈ Nu ∪ Nv, w
      · exact Finset.sum_congr rfl fun z hz => by dsimp only [x]; rw [if_pos hz]
      · simp
    rw [h1, Finset.card_union_of_disjoint hdisj]; push_cast
    dsimp only [w]; field_simp [ne_of_gt hsq_pos]; linarith
  have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hquad : (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
      2 * w ^ 2 * (crossEdges G Nu Nv : ℚ) := by
    have houter : (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
        ∑ a ∈ Nu ∪ Nv, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then w ^ 2 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun b hb => by dsimp only [x]; rw [if_pos ha, if_pos hb, sq]
        · intro b _ hb; dsimp only [x]; rw [if_neg hb]; simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by dsimp only [x]; rw [if_neg ha]; simp
    rw [houter]
    have hNu_ind : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ G.Adj a b := fun a ha b hb =>
      not_adj_of_common_nbr hTF (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hNv_ind : ∀ a ∈ Nv, ∀ b ∈ Nv, ¬ G.Adj a b := fun a ha b hb =>
      not_adj_of_common_nbr hTF (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hcs := crossEdges_self_eq_two_mul_induce G (Nu ∪ Nv)
    have hbip := crossEdges_bipartite_eq_induce G hdisj hNu_ind hNv_ind
    have h2 : crossEdges G (Nu ∪ Nv) (Nu ∪ Nv) = 2 * crossEdges G Nu Nv := by omega
    rw [crossEdges_eq_sum_ite] at h2
    have h3 : (∑ a ∈ Nu ∪ Nv, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then w ^ 2 else 0) =
        w ^ 2 * ((∑ a ∈ Nu ∪ Nv, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then (1 : ℕ) else 0 : ℕ) : ℚ) := by
      push_cast; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [h3, h2]; push_cast; ring
  rw [hquad] at hedge_gt
  have hnq_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    positivity
  have hmul : 2 * ((#Nu : ℚ) + (#Nv : ℚ)) ^ 2 < 25 * (crossEdges G Nu Nv : ℚ) := by
    have h1 := mul_lt_mul_of_pos_right hedge_gt (show (0 : ℚ) < 2 * ((#Nu : ℚ) + (#Nv : ℚ)) ^ 2 by positivity)
    dsimp only [w] at h1
    have h2 : 25 * (2 * ((n : ℚ) / (2 * ((#Nu : ℚ) + (#Nv : ℚ)))) ^ 2 * (crossEdges G Nu Nv : ℚ)) *
        (2 * ((#Nu : ℚ) + (#Nv : ℚ)) ^ 2) = (n : ℚ) ^ 2 * (25 * (crossEdges G Nu Nv : ℚ)) := by
      field_simp [ne_of_gt hsq_pos]
    nlinarith
  rw [hNu, hNv]
  exact_mod_cast hmul

/-- Fractional cut `fcut_10R`: weight `1` on indep `A` and `(n - 2|A|)/(2|R|)` on disjoint `R`. -/
private lemma fcut_10R_ineq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (A R : Finset V) (hdisj : Disjoint A R)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hA_lt : 2 * #A < Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#A + #R)) :
    8 * (#R : ℤ) ^ 2 * (Fintype.card V : ℤ) ^ 2 ≤
      200 * (crossEdges G A R : ℤ) * (#R : ℤ) * ((Fintype.card V : ℤ) - 2 * (#A : ℤ)) +
      50 * (crossEdges G R R : ℤ) * ((Fintype.card V : ℤ) - 2 * (#A : ℤ)) ^ 2 := by
  set n := Fintype.card V
  by_cases hR0 : #R = 0
  · have hRe : R = ∅ := Finset.card_eq_zero.mp hR0; subst hRe; simp [crossEdges]
  · have hR_pos : 0 < #R := Nat.pos_of_ne_zero hR0
    have hRq_pos : (0 : ℚ) < (#R : ℚ) := by exact_mod_cast hR_pos
    have hA_lt_q : 2 * (#A : ℚ) < (n : ℚ) := by exact_mod_cast hA_lt
    have hcov_q : (n : ℚ) ≤ 2 * ((#A : ℚ) + (#R : ℚ)) := by exact_mod_cast hcov
    let w : ℚ := ((n : ℚ) - 2 * (#A : ℚ)) / (2 * (#R : ℚ))
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
    have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let x : V → ℚ := fun v => if v ∈ A then 1 else if v ∈ R then w else 0
    have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by intro v; dsimp only [x]; split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
      have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ A ∪ R → x v = 0 := by
        intro v _ hv; simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2]
      rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_union hdisj]
      have h1 : ∑ v ∈ A, x v = (#A : ℚ) := by
        trans ∑ _v ∈ A, (1 : ℚ); · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
        · simp
      have h2 : ∑ v ∈ R, x v = (#R : ℚ) * w := by
        trans ∑ _v ∈ R, w
        · exact Finset.sum_congr rfl fun v hv => by
            have hvA : v ∉ A := Finset.disjoint_right.mp hdisj hv; simp [x, hv, hvA]
        · simp
      rw [h1, h2]; dsimp only [w]; field_simp [ne_of_gt hRq_pos]; linarith
    have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
      by_contra hle; push Not at hle
      obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        2 * w * (crossEdges G A R : ℚ) + w ^ 2 * (crossEdges G R R : ℚ) := by
      have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
          ∑ u ∈ A ∪ R, ∑ v ∈ A ∪ R, if G.Adj u v then x u * x v else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          intro v _ hv; simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2]
        · intro u _ hu; simp only [Finset.mem_union, not_or] at hu
          exact Finset.sum_eq_zero fun v _ => by simp [x, hu.1, hu.2]
      rw [houter, Finset.sum_union hdisj]
      have h1 : (∑ u ∈ A, ∑ v ∈ A ∪ R, if G.Adj u v then x u * x v else 0) =
          w * (crossEdges G A R : ℚ) := by
        trans ∑ u ∈ A, ∑ v ∈ R, if G.Adj u v then w else 0
        · refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.sum_union hdisj]
          have hz : (∑ v ∈ A, if G.Adj u v then x u * x v else 0) = 0 :=
            Finset.sum_eq_zero fun v hv => by simp [hA u hu v hv]
          rw [hz, zero_add]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvA : v ∉ A := Finset.disjoint_right.mp hdisj hv
          simp [x, hu, hv, hvA]
        · rw [crossEdges_eq_sum_ite]; push_cast; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      have h2 : (∑ u ∈ R, ∑ v ∈ A ∪ R, if G.Adj u v then x u * x v else 0) =
          w * (crossEdges G R A : ℚ) + w ^ 2 * (crossEdges G R R : ℚ) := by
        have hsplit : ∀ u ∈ R, (∑ v ∈ A ∪ R, if G.Adj u v then x u * x v else 0) =
            (∑ v ∈ A, if G.Adj u v then w else 0) + (∑ v ∈ R, if G.Adj u v then w ^ 2 else 0) := by
          intro u hu; rw [Finset.sum_union hdisj]
          have huA : u ∉ A := Finset.disjoint_right.mp hdisj hu
          congr 1
          · refine Finset.sum_congr rfl fun v hv => by simp [x, hu, huA, hv]
          · refine Finset.sum_congr rfl fun v hv => ?_
            have hvA : v ∉ A := Finset.disjoint_right.mp hdisj hv
            simp [x, hu, huA, hv, hvA, sq]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        congr 1
        · rw [crossEdges_eq_sum_ite]; push_cast; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        · rw [crossEdges_eq_sum_ite]; push_cast; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [h1, h2, crossEdges_comm G R A]; ring
    rw [hquad] at hedge_gt
    have hmul : 8 * (#R : ℚ) ^ 2 * (n : ℚ) ^ 2 <
        200 * (crossEdges G A R : ℚ) * (#R : ℚ) * ((n : ℚ) - 2 * (#A : ℚ)) +
        50 * (crossEdges G R R : ℚ) * ((n : ℚ) - 2 * (#A : ℚ)) ^ 2 := by
      have h1 := mul_lt_mul_of_pos_right hedge_gt (show (0 : ℚ) < 8 * (#R : ℚ) ^ 2 by positivity)
      dsimp only [w] at h1
      have h2 : 25 * (2 * (((n : ℚ) - 2 * (#A : ℚ)) / (2 * (#R : ℚ))) * (crossEdges G A R : ℚ) +
          (((n : ℚ) - 2 * (#A : ℚ)) / (2 * (#R : ℚ))) ^ 2 * (crossEdges G R R : ℚ)) *
          (8 * (#R : ℚ) ^ 2) =
          200 * (crossEdges G A R : ℚ) * (#R : ℚ) * ((n : ℚ) - 2 * (#A : ℚ)) +
          50 * (crossEdges G R R : ℚ) * ((n : ℚ) - 2 * (#A : ℚ)) ^ 2 := by
        field_simp [ne_of_gt hRq_pos]; ring
      linarith
    exact_mod_cast le_of_lt hmul

/-- Fractional cut `fcut_xR1`: weight `1` on `R` and `(n - 2|R|)/(2|A|)` on disjoint indep `A`. -/
private lemma fcut_xR1_ineq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (A R : Finset V) (hdisj : Disjoint A R)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hR_le : 2 * #R ≤ Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#A + #R)) :
    2 * (#A : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤
      50 * (crossEdges G A R : ℤ) * ((Fintype.card V : ℤ) - 2 * (#R : ℤ)) +
      50 * (crossEdges G R R : ℤ) * (#A : ℤ) := by
  set n := Fintype.card V
  by_cases hA0 : #A = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0; subst hAe; simp [crossEdges]
  · have hA_pos : 0 < #A := Nat.pos_of_ne_zero hA0
    by_cases hRge : n ≤ 2 * #R
    · -- Even weight `n / (2|R|)` on `R` suffices when `2 * |R| ≥ n`!
      have hn_pos : 0 < n := by
        have hle : #A ≤ n := by simpa [n] using Finset.card_le_univ A
        omega
      have hR_pos : 0 < #R := by omega
      have hRq_pos : (0 : ℚ) < (#R : ℚ) := by exact_mod_cast hR_pos
      let w : ℚ := (n : ℚ) / (2 * (#R : ℚ))
      have hw0 : 0 ≤ w := div_nonneg (by exact_mod_cast hn_pos.le) (by linarith)
      have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by exact_mod_cast hRge)
      let x : V → ℚ := fun v => if v ∈ R then w else 0
      have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by intro v; dsimp only [x]; split_ifs <;> constructor <;> linarith
      have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
        rw [← Finset.sum_subset (Finset.subset_univ R) (fun v _ hv => by simp [x, hv])]
        have h1 : ∑ v ∈ R, x v = (#R : ℚ) * w := by
          trans ∑ _v ∈ R, w; · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
          · simp
        rw [h1]; dsimp only [w]; field_simp [ne_of_gt hRq_pos]; linarith
      have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
        by_contra hle; push Not at hle
        obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
        exact absurd hV2 (not_le.mpr (hH V' hV1))
      have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
          w ^ 2 * (crossEdges G R R : ℚ) := by
        have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
            ∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then w ^ 2 else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ R)]
          · refine Finset.sum_congr rfl fun u hu => ?_
            rw [← Finset.sum_subset (Finset.subset_univ R)]
            · exact Finset.sum_congr rfl fun v hv => by simp [x, hu, hv, sq]
            · intro v _ hv; simp [x, hv]
          · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [x, hu]
        rw [houter, crossEdges_eq_sum_ite]; push_cast; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hquad] at hedge_gt
      have hReq : 2 * #R = n := by omega
      have h25 : 2 * (n : ℚ) ^ 2 < 50 * (crossEdges G R R : ℚ) := by
        have hw2 : w ^ 2 ≤ 1 := by nlinarith
        have hcr0 : (0 : ℚ) ≤ (crossEdges G R R : ℚ) := Nat.cast_nonneg _
        nlinarith
      have hAq_pos : (0 : ℚ) < (#A : ℚ) := by exact_mod_cast hA_pos
      have hzero_term : ((n : ℚ) - 2 * (#R : ℚ)) = 0 := by
        have : 2 * (#R : ℚ) = (n : ℚ) := by exact_mod_cast hReq
        linarith
      have hmul : 2 * (#A : ℚ) * (n : ℚ) ^ 2 ≤
          50 * (crossEdges G A R : ℚ) * ((n : ℚ) - 2 * (#R : ℚ)) +
          50 * (crossEdges G R R : ℚ) * (#A : ℚ) := by
        rw [hzero_term]; nlinarith
      exact_mod_cast hmul
    · push Not at hRge
      have hAq_pos : (0 : ℚ) < (#A : ℚ) := by exact_mod_cast hA_pos
      have hR_lt_q : 2 * (#R : ℚ) < (n : ℚ) := by exact_mod_cast hRge
      have hcov_q : (n : ℚ) ≤ 2 * ((#A : ℚ) + (#R : ℚ)) := by exact_mod_cast hcov
      let w : ℚ := ((n : ℚ) - 2 * (#R : ℚ)) / (2 * (#A : ℚ))
      have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
      have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      let x : V → ℚ := fun v => if v ∈ R then 1 else if v ∈ A then w else 0
      have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by intro v; dsimp only [x]; split_ifs <;> constructor <;> linarith
      have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
        have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ R ∪ A → x v = 0 := by
          intro v _ hv; simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2]
        rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_union hdisj.symm]
        have h1 : ∑ v ∈ R, x v = (#R : ℚ) := by
          trans ∑ _v ∈ R, (1 : ℚ); · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
          · simp
        have h2 : ∑ v ∈ A, x v = (#A : ℚ) * w := by
          trans ∑ _v ∈ A, w
          · exact Finset.sum_congr rfl fun v hv => by
              have hvR : v ∉ R := Finset.disjoint_left.mp hdisj hv; simp [x, hv, hvR]
          · simp
        rw [h1, h2]; dsimp only [w]; field_simp [ne_of_gt hAq_pos]; linarith
      have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
        by_contra hle; push Not at hle
        obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
        exact absurd hV2 (not_le.mpr (hH V' hV1))
      have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
          2 * w * (crossEdges G A R : ℚ) + (crossEdges G R R : ℚ) := by
        have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
            ∑ u ∈ R ∪ A, ∑ v ∈ R ∪ A, if G.Adj u v then x u * x v else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            intro v _ hv; simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2]
          · intro u _ hu; simp only [Finset.mem_union, not_or] at hu
            exact Finset.sum_eq_zero fun v _ => by simp [x, hu.1, hu.2]
        rw [houter, Finset.sum_union hdisj.symm]
        have h1 : (∑ u ∈ R, ∑ v ∈ R ∪ A, if G.Adj u v then x u * x v else 0) =
            (crossEdges G R R : ℚ) + w * (crossEdges G R A : ℚ) := by
          have hsplit : ∀ u ∈ R, (∑ v ∈ R ∪ A, if G.Adj u v then x u * x v else 0) =
              (∑ v ∈ R, if G.Adj u v then (1 : ℚ) else 0) + (∑ v ∈ A, if G.Adj u v then w else 0) := by
            intro u hu; rw [Finset.sum_union hdisj.symm]
            congr 1
            · refine Finset.sum_congr rfl fun v hv => by simp [x, hu, hv]
            · refine Finset.sum_congr rfl fun v hv => ?_
              have hvR : v ∉ R := Finset.disjoint_left.mp hdisj hv
              simp [x, hu, hv, hvR]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
          congr 1
          · rw [crossEdges_eq_sum_ite]; push_cast; rfl
          · rw [crossEdges_eq_sum_ite]; push_cast; simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        have h2 : (∑ u ∈ A, ∑ v ∈ R ∪ A, if G.Adj u v then x u * x v else 0) =
            w * (crossEdges G A R : ℚ) := by
          trans ∑ u ∈ A, ∑ v ∈ R, if G.Adj u v then w else 0
          · refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.sum_union hdisj.symm]
            have hz : (∑ v ∈ A, if G.Adj u v then x u * x v else 0) = 0 :=
              Finset.sum_eq_zero fun v hv => by simp [hA u hu v hv]
            rw [hz, add_zero]
            refine Finset.sum_congr rfl fun v hv => ?_
            have huR : u ∉ R := Finset.disjoint_left.mp hdisj hu
            simp [x, hu, huR, hv]
          · rw [crossEdges_eq_sum_ite]; push_cast; simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        rw [h1, h2, crossEdges_comm G R A]; ring
      rw [hquad] at hedge_gt
      have hmul : 2 * (#A : ℚ) * (n : ℚ) ^ 2 <
          50 * (crossEdges G A R : ℚ) * ((n : ℚ) - 2 * (#R : ℚ)) +
          50 * (crossEdges G R R : ℚ) * (#A : ℚ) := by
        have h1 := mul_lt_mul_of_pos_right hedge_gt (show (0 : ℚ) < 2 * (#A : ℚ) by positivity)
        dsimp only [w] at h1
        have h2 : 25 * (2 * (((n : ℚ) - 2 * (#R : ℚ)) / (2 * (#A : ℚ))) * (crossEdges G A R : ℚ) +
            (crossEdges G R R : ℚ)) * (2 * (#A : ℚ)) =
            50 * (crossEdges G A R : ℚ) * ((n : ℚ) - 2 * (#R : ℚ)) +
            50 * (crossEdges G R R : ℚ) * (#A : ℚ) := by
          field_simp [ne_of_gt hAq_pos]; ring
        linarith
      exact_mod_cast le_of_lt hmul

private lemma indep_density_coupling {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (I : Set V) (hI : G.IsIndepSet I) :
    2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
      25 * (Fintype.card V - 2 * I.ncard) * G.edgeSet.ncard := by
  classical
  set n := Fintype.card V
  let If : Finset V := I.toFinset
  let Wf : Finset V := Finset.univ \ If
  have hIf_eq : I = (If : Set V) := by ext v; simp [If]
  have hWf_eq : Set.univ \ I = (Wf : Set V) := by ext v; simp [Wf, If]
  have hi : I.ncard = #If := by rw [hIf_eq, Set.ncard_coe_finset]
  have hw : #Wf = n - #If := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ If)
    rw [Finset.card_univ] at h; change #Wf + #If = n at h; omega
  have h5i : 5 * #If < 2 * n := by rw [← hi]; exact hα I hI
  have hw_pos : 0 < #Wf := by omega
  have hIf_indep : ∀ u ∈ If, ∀ v ∈ If, ¬ G.Adj u v := fun u hu v hv huv =>
    hI (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hv) (G.ne_of_adj huv) huv
  have he_part : 2 * G.edgeSet.ncard = 2 * crossEdges G If Wf + crossEdges G Wf Wf := by
    have hdisj : Disjoint If Wf := Finset.disjoint_sdiff
    have hunion : If ∪ Wf = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ If)
    have h1 := crossEdges_univ_eq_two_mul G
    rw [← hunion, crossEdges_union_left G hdisj, crossEdges_union_right G hdisj,
      crossEdges_union_right G hdisj, crossEdges_indep_self G hIf_indep,
      crossEdges_comm G Wf If] at h1
    omega
  have hcomp := complement_edge_lower_bound G hn hH I (by omega)
  rw [hi, hWf_eq] at hcomp
  have hcomp2 : 4 * #Wf ^ 2 < 25 * crossEdges G Wf Wf := by
    have hcomp' : 2 * (n - #If) ^ 2 < 25 * (G.induce (Wf : Set V)).edgeSet.ncard := hcomp
    rw [hw, crossEdges_self_eq_two_mul_induce G Wf]; omega
  have hcut := fcut_10R_ineq G hH If Wf Finset.disjoint_sdiff hIf_indep (by omega) (by omega)
  have hI_q : (#If : ℚ) + (#Wf : ℚ) = (n : ℚ) := by exact_mod_cast (show #If + #Wf = n by omega)
  have hWf_q : (#Wf : ℚ) = (n : ℚ) - (#If : ℚ) := by linarith
  have hcut_q : 8 * (#Wf : ℚ) ^ 2 * (n : ℚ) ^ 2 ≤
      200 * (crossEdges G If Wf : ℚ) * (#Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) +
      50 * (crossEdges G Wf Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) ^ 2 := by exact_mod_cast hcut
  have he_q : (crossEdges G If Wf : ℚ) =
      (G.edgeSet.ncard : ℚ) - (crossEdges G Wf Wf : ℚ) / 2 := by
    have hq : 2 * (G.edgeSet.ncard : ℚ) =
        2 * (crossEdges G If Wf : ℚ) + (crossEdges G Wf Wf : ℚ) := by exact_mod_cast he_part
    linarith
  have hcomp_q : 4 * (#Wf : ℚ) ^ 2 < 25 * (crossEdges G Wf Wf : ℚ) := by exact_mod_cast hcomp2
  have h2i_q : 0 < (n : ℚ) - 2 * (#If : ℚ) := by
    have hq : 2 * (#If : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #If < n by omega)
    linarith
  have hwq_pos : (0 : ℚ) < (#Wf : ℚ) := by exact_mod_cast hw_pos
  have hnq_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have halg : 8 * (#Wf : ℚ) ^ 2 * (n : ℚ) ^ 2 ≤
      200 * (G.edgeSet.ncard : ℚ) * (#Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) -
      50 * (crossEdges G Wf Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) := by
    have hid : 200 * (crossEdges G If Wf : ℚ) * (#Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) +
        50 * (crossEdges G Wf Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) ^ 2 =
        200 * (G.edgeSet.ncard : ℚ) * (#Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) -
        50 * (crossEdges G Wf Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) := by
      rw [he_q, hWf_q]; ring
    linarith
  have h25 : 8 * (#Wf : ℚ) ^ 2 * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) <
      50 * (crossEdges G Wf Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right hcomp_q (show (0 : ℚ) < 2 * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) by positivity)
    linarith
  have hfin_q : 8 * (#Wf : ℚ) * (2 * (n : ℚ) * (#Wf : ℚ) ^ 2) <
      8 * (#Wf : ℚ) * (25 * ((n : ℚ) - 2 * (#If : ℚ)) * (G.edgeSet.ncard : ℚ)) := by
    have hid : 8 * (#Wf : ℚ) * (2 * (n : ℚ) * (#Wf : ℚ) ^ 2) =
        8 * (#Wf : ℚ) ^ 2 * (n : ℚ) ^ 2 +
        8 * (#Wf : ℚ) ^ 2 * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) := by
      rw [hWf_q]; ring
    linarith
  have hfin2 : 2 * (n : ℚ) * (#Wf : ℚ) ^ 2 <
      25 * ((n : ℚ) - 2 * (#If : ℚ)) * (G.edgeSet.ncard : ℚ) :=
    lt_of_mul_lt_mul_left hfin_q (mul_nonneg (by norm_num) (le_of_lt hwq_pos))
  have hcast : ((2 * n * (n - I.ncard) ^ 2 : ℕ) : ℚ) <
      ((25 * (n - 2 * I.ncard) * G.edgeSet.ncard : ℕ) : ℚ) := by
    rw [hi]
    have h1 : ((n - #If : ℕ) : ℚ) = (#Wf : ℚ) := by exact_mod_cast hw.symm
    have h2 : ((n - 2 * #If : ℕ) : ℚ) = (n : ℚ) - 2 * (#If : ℚ) := by
      rw [Nat.cast_sub (show 2 * #If ≤ n by omega)]; push_cast; rfl
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h1, h2]; exact hfin2
  exact_mod_cast hcast

/-- When `8 * e ≤ n^2`, `indep_density_coupling` implies `8 * |I| < 3 * n` for every independent set `I`. -/
private lemma alpha_lt_3_8_of_le_eighth {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (he8 : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (I : Set V) (hI : G.IsIndepSet I) :
    8 * I.ncard < 3 * Fintype.card V := by
  set n := Fintype.card V
  have h5i : 5 * I.ncard < 2 * n := hα I hI
  have hc := indep_density_coupling G hn hH hα I hI
  have h1 : 16 * (n - I.ncard) ^ 2 < 25 * n * (n - 2 * I.ncard) := by
    have hmul : 16 * n * (n - I.ncard) ^ 2 < 25 * n ^ 2 * (n - 2 * I.ncard) := by
      have hpos : 0 < n - 2 * I.ncard := by omega
      nlinarith
    nlinarith
  by_contra hge; push Not at hge
  have h1z : 16 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 < 25 * (n : ℤ) * ((n : ℤ) - 2 * (I.ncard : ℤ)) := by
    have hcast : ((16 * (n - I.ncard) ^ 2 : ℕ) : ℤ) < ((25 * n * (n - 2 * I.ncard) : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show I.ncard ≤ n by omega),
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 2 * I.ncard ≤ n by omega),
        Nat.cast_mul] at hcast
    push_cast at hcast; linarith
  have hgez : 3 * (n : ℤ) ≤ 8 * (I.ncard : ℤ) := by exact_mod_cast hge
  have hnz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hfac : (8 * (I.ncard : ℤ) - 3 * (n : ℤ)) * (2 * (I.ncard : ℤ) + 3 * (n : ℤ)) =
      16 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 - 25 * (n : ℤ) * ((n : ℤ) - 2 * (I.ncard : ℤ)) := by ring
  nlinarith

/-- Summing `n ≤ 2 * (d(u) + d(v))` over all edges yields `n * e ≤ 2 * D`. -/
private lemma allHeavy_moment {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hAllHeavy : ∀ u v : V, G.Adj u v →
      Fintype.card V ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    Fintype.card V * G.edgeSet.ncard ≤ 2 * ∑ v : V, (G.neighborSet v).ncard ^ 2 := by
  set n := Fintype.card V
  have hsum : ∑ u : V, ∑ v : V, (if G.Adj u v then n else 0) ≤
      ∑ u : V, ∑ v : V, (if G.Adj u v then 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) else 0) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      split_ifs with h
      · exact hAllHeavy u v h
      · exact le_refl 0
  have hlhs : (∑ u : V, ∑ v : V, (if G.Adj u v then n else 0)) = 2 * G.edgeSet.ncard * n := by
    have h1 : ∀ u v : V, (if G.Adj u v then n else 0) = (if G.Adj u v then 1 else 0) * n := by
      intro u v; split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_mul, ← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
  have hrhs : (∑ u : V, ∑ v : V, (if G.Adj u v then 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) else 0)) =
      4 * ∑ v : V, (G.neighborSet v).ncard ^ 2 := by
    have h1 : ∀ u v : V, (if G.Adj u v then 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) else 0) =
        2 * (if G.Adj u v then (G.neighborSet u).ncard else 0) +
        2 * (if G.Adj u v then (G.neighborSet v).ncard else 0) := by
      intro u v; split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA : (∑ u : V, ∑ v : V, if G.Adj u v then (G.neighborSet u).ncard else 0) =
        ∑ u : V, (G.neighborSet u).ncard ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← ncard_neighborSet_eq_card_filter, sq]
    have hB : (∑ u : V, ∑ v : V, if G.Adj u v then (G.neighborSet v).ncard else 0) =
        ∑ v : V, (G.neighborSet v).ncard ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hsym : ∀ u : V, (if G.Adj u v then (G.neighborSet v).ncard else 0) =
          (if G.Adj v u then (G.neighborSet v).ncard else 0) := fun u => by simp [G.adj_comm]
      simp_rw [hsym]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← ncard_neighborSet_eq_card_filter, sq]
    rw [hA, hB]; ring
  rw [hlhs, hrhs] at hsum
  have hcomm : 2 * (n * G.edgeSet.ncard) ≤ 4 * ∑ v : V, (G.neighborSet v).ncard ^ 2 := by
    linarith [Nat.mul_comm G.edgeSet.ncard n]
  omega

/-- From `16 ≤ n`, `3 * n^2 < 25 * e`, and `n * e ≤ 2 * D`, `G` must contain a `C_4`. -/
private lemma exists_C4_of_ge_16 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hn16 : 16 ≤ Fintype.card V)
    (he3 : 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard)
    (hmom_he : Fintype.card V * G.edgeSet.ncard ≤ 2 * ∑ v : V, (G.neighborSet v).ncard ^ 2) :
    ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  set n := Fintype.card V
  by_contra hnoC4
  push Not at hnoC4
  -- Every pair of distinct vertices has at most 1 common neighbor, and 0 if adjacent.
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
  -- Double count ordered triples (v, u, w) with u ≠ w and v ~ u, v ~ w.
  have hcount_lhs : (∑ v : V, (G.neighborSet v).ncard * ((G.neighborSet v).ncard - 1)) =
      ∑ u : V, ∑ w : V, if u ≠ w then #((Finset.univ : Finset V).filter (fun v => G.Adj u v ∧ G.Adj w v)) else 0 := by
    have h1 : ∀ v : V, (G.neighborSet v).ncard * ((G.neighborSet v).ncard - 1) =
        ∑ u : V, ∑ w : V, if u ≠ w ∧ G.Adj u v ∧ G.Adj w v then 1 else 0 := by
      intro v
      let Nv := (Finset.univ : Finset V).filter (G.Adj v)
      have hNv : (G.neighborSet v).ncard = #Nv := ncard_neighborSet_eq_card_filter G v
      rw [hNv]
      have h2 : (∑ u : V, ∑ w : V, if u ≠ w ∧ G.Adj u v ∧ G.Adj w v then 1 else 0) =
          ∑ u ∈ Nv, ∑ w ∈ Nv, if u ≠ w then 1 else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ Nv)]
        · refine Finset.sum_congr rfl fun u hu => ?_
          rw [← Finset.sum_subset (Finset.subset_univ Nv)]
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
  have hcount_rhs : (∑ u : V, ∑ w : V, if u ≠ w then #((Finset.univ : Finset V).filter (fun v => G.Adj u v ∧ G.Adj w v)) else 0) ≤
      n * (n - 1) - 2 * G.edgeSet.ncard := by
    have hle1 : (∑ u : V, ∑ w : V, if u ≠ w then #((Finset.univ : Finset V).filter (fun v => G.Adj u v ∧ G.Adj w v)) else 0) ≤
        ∑ u : V, ∑ w : V, if u ≠ w then (if G.Adj u w then 0 else 1) else 0 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => by
        by_cases huw : u ≠ w
        · rw [if_pos huw, if_pos huw]; exact hcn u w huw
        · rw [if_neg huw, if_neg huw]
    have hsum_eq : (∑ u : V, ∑ w : V, if u ≠ w then (if G.Adj u w then 0 else 1) else 0) +
        (∑ u : V, ∑ w : V, if G.Adj u w then 1 else 0) = n * (n - 1) := by
      have hcomb : ∀ u w : V, (if u ≠ w then (if G.Adj u w then 0 else 1) else 0) +
          (if G.Adj u w then 1 else 0) = (if u ≠ w then 1 else 0) := by
        intro u w; by_cases huw : u = w
        · subst huw; simp
        · by_cases hadj : G.Adj u w <;> simp [huw, hadj]
      rw [← Finset.sum_add_distrib]
      trans ∑ u : V, ∑ w : V, if u ≠ w then 1 else 0
      · refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ => hcomb u w
      · have h3 : ∀ u : V, (∑ w : V, if u ≠ w then 1 else 0) = n - 1 := by
          intro u
          have : (∑ w : V, if u ≠ w then 1 else 0) = #((Finset.univ : Finset V).erase u) := by
            rw [← Finset.card_filter]; congr 1; ext w; simp [Finset.mem_erase, ne_comm]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        simp_rw [h3, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
    have hed : (∑ u : V, ∑ w : V, if G.Adj u w then 1 else 0) = 2 * G.edgeSet.ncard := by
      rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
    omega
  have hD_eq : (∑ v : V, (G.neighborSet v).ncard ^ 2) =
      (∑ v : V, (G.neighborSet v).ncard * ((G.neighborSet v).ncard - 1)) + 2 * G.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard G, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases h : (G.neighborSet v).ncard with
    | zero => simp
    | succ k => simp [sq]; ring
  have hD_le : (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤ n * (n - 1) := by
    have h2e_le : 2 * G.edgeSet.ncard ≤ n * (n - 1) := by
      have h1 : (∑ u : V, ∑ w : V, if G.Adj u w then 1 else 0) ≤
          ∑ u : V, ∑ w : V, if u ≠ w then 1 else 0 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => by
          by_cases h : G.Adj u w
          · simp [h, G.ne_of_adj h]
          · simp [h]
      have h2 : (∑ u : V, ∑ w : V, if G.Adj u w then 1 else 0) = 2 * G.edgeSet.ncard := by
        rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
      have h3 : (∑ u : V, ∑ w : V, if u ≠ w then 1 else 0) = n * (n - 1) := by
        have h4 : ∀ u : V, (∑ w : V, if u ≠ w then 1 else 0) = n - 1 := by
          intro u
          have : (∑ w : V, if u ≠ w then 1 else 0) = #((Finset.univ : Finset V).erase u) := by
            rw [← Finset.card_filter]; congr 1; ext w; simp [Finset.mem_erase, ne_comm]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        simp_rw [h4, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
      omega
    omega
  have he_le : G.edgeSet.ncard ≤ 2 * (n - 1) := by
    have h1 : n * G.edgeSet.ncard ≤ n * (2 * (n - 1)) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have he_le2 : G.edgeSet.ncard + 2 ≤ 2 * n := by omega
  nlinarith

/-- Pick an edge `(u, v)` maximizing `d(u) + d(v)` over all edges of `G`. -/
private lemma exists_max_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (he_pos : 0 < G.edgeSet.ncard) :
    ∃ u v : V, G.Adj u v ∧
      ∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
  let S : Finset (V × V) := (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  have hS : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : crossEdges G Finset.univ Finset.univ = 0 := by
      rw [crossEdges_eq_sum_ite]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have hxy : ¬ G.Adj x y := fun h => by
        have hm : (x, y) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hemp] at hm; simp at hm
      simp [hxy]
    rw [crossEdges_univ_eq_two_mul] at h0; omega
  obtain ⟨⟨u, v⟩, huv_mem, hmax⟩ := Finset.exists_max_image S
    (fun p => (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard) hS
  exact ⟨u, v, (Finset.mem_filter.mp huv_mem).2, fun x y hxy =>
    hmax (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)⟩

/-- Pick a minimum-degree vertex `u` and a maximum-degree neighbor `v` of `u`. -/
private lemma exists_min_deg_max_nbr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hmin_pos : ∀ x : V, 0 < (G.neighborSet x).ncard) :
    ∃ u v : V, G.Adj u v ∧
      (∀ x : V, (G.neighborSet u).ncard ≤ (G.neighborSet x).ncard) ∧
      (∀ x : V, G.Adj u x → (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) := by
  have huniv : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by simpa using hn)
  obtain ⟨u, _, humin⟩ := Finset.exists_min_image Finset.univ (fun x => (G.neighborSet x).ncard) huniv
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  have hNu : Nu.Nonempty := by
    rw [← Finset.card_pos, ← ncard_neighborSet_eq_card_filter]; exact hmin_pos u
  obtain ⟨v, hv_mem, hvmax⟩ := Finset.exists_max_image Nu (fun x => (G.neighborSet x).ncard) hNu
  exact ⟨u, v, (Finset.mem_filter.mp hv_mem).2, fun x => humin x (Finset.mem_univ _),
    fun x hux => hvmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩)⟩

/-- From `G.Colorable 3` and `α < 2n/5`, obtain a sorted 3-coloring with `|C_2| ≤ |C_1| ≤ |C_0|`,
    `n < 5 * |C_2|`, and `3 * n < 10 * |C_1|`. -/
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
    have hcard : ∀ i : Fin 3, ({w : V | col w = i} : Set V).ncard =
        #(Finset.univ.filter (fun w : V => col w = i)) := by
      intro i
      have : ({w : V | col w = i} : Set V) = ((Finset.univ.filter (fun w : V => col w = i) : Finset V) : Set V) := by
        ext w; simp
      rw [this, Set.ncard_coe_finset]
    rw [hcard 0, hcard 1, hcard 2]
    have hpart : (Finset.univ.filter (fun w : V => col w = 0)) ∪
        ((Finset.univ.filter (fun w : V => col w = 1)) ∪
         (Finset.univ.filter (fun w : V => col w = 2))) = Finset.univ := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hcw : col w with ⟨k, hk⟩; interval_cases k <;> simp
    have hd01 : Disjoint (Finset.univ.filter (fun w : V => col w = 0)) (Finset.univ.filter (fun w : V => col w = 1)) := by
      rw [Finset.disjoint_left]; intro w h0 h1; simp_all
    have hd02 : Disjoint (Finset.univ.filter (fun w : V => col w = 0)) (Finset.univ.filter (fun w : V => col w = 2)) := by
      rw [Finset.disjoint_left]; intro w h0 h2; simp_all
    have hd12 : Disjoint (Finset.univ.filter (fun w : V => col w = 1)) (Finset.univ.filter (fun w : V => col w = 2)) := by
      rw [Finset.disjoint_left]; intro w h1 h2; simp_all
    have hc := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩),
        Finset.card_union_of_disjoint hd12, Finset.card_univ] at hc
    omega
  have hind : ∀ i : Fin 3, G.IsIndepSet {w : V | col w = i} := by
    intro i x hx y hy _ hadj
    exact col.valid hadj (hx.trans hy.symm)
  have h0_lt := hα _ (hind 0)
  have h1_lt := hα _ (hind 1)
  have h21' : ({w : V | col w = 2} : Set V).ncard ≤ ({w : V | col w = 1} : Set V).ncard := by
    rw [hCeq 2, hCeq 1]; exact h21
  have h10' : ({w : V | col w = 1} : Set V).ncard ≤ ({w : V | col w = 0} : Set V).ncard := by
    rw [hCeq 1, hCeq 0]; exact h10
  have h2_gt : Fintype.card V < 5 * ({w : V | col w = 2} : Set V).ncard := by omega
  have h1_gt : 3 * Fintype.card V < 10 * ({w : V | col w = 1} : Set V).ncard := by omega
  exact ⟨col, h21', h10', h2_gt, h1_gt⟩

/- ## Section 2: Unified exact finite-`n` 135-state asymmetric `R4` flag algebra engine -/

private inductive C3 where | a | b | r
private def C3.beq : C3 → C3 → Bool
  | .a, .a | .b, .b | .r, .r => true
  | _, _ => false
private lemma C3.beq_eq_true (x y : C3) : C3.beq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [C3.beq]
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

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def R4.key (g : R4) : Nat :=
  let cc := ((g.c0.toNat * 3 + g.c1.toNat) * 3 + g.c2.toNat) * 3 + g.c3.toNat
  let em := b2n g.e01 + 2 * b2n g.e02 + 4 * b2n g.e03 + 8 * b2n g.e12 + 16 * b2n g.e13 + 32 * b2n g.e23
  cc * 64 + em

private def sortColors : C3 → C3 → C3 → C3 → Perm4
  | .a, .a, .a, .a => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .a, .b => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .a, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .b, .a => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .a, .b, .b => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .b, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .a, .r, .a => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .a, .r, .b => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .a, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .b, .a, .a => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .b, .a, .b => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .b, .a, .r => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .b, .b, .a => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .b, .b, .b => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .b, .b, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .b, .r, .a => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .b, .r, .b => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .a, .b, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .a, .r, .a, .a => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .r, .a, .b => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .r, .a, .r => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .r, .b, .a => ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩
  | .a, .r, .b, .b => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .a, .r, .b, .r => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .a, .r, .r, .a => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .r, .r, .b => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .a, .r, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .a, .a, .a => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .b, .a, .a, .b => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .b, .a, .a, .r => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .b, .a, .b, .a => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .b, .a, .b, .b => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .b, .a, .b, .r => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .b, .a, .r, .a => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .b, .a, .r, .b => ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩
  | .b, .a, .r, .r => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .b, .b, .a, .a => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .b, .b, .a, .b => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .b, .b, .a, .r => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .b, .b, .b, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .b, .b, .b, .b => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .b, .b, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .b, .r, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .b, .b, .r, .b => ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩
  | .b, .b, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .b, .r, .a, .a => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .b, .r, .a, .b => ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩
  | .b, .r, .a, .r => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .b, .r, .b, .a => ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩
  | .b, .r, .b, .b => ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩
  | .b, .r, .b, .r => ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩
  | .b, .r, .r, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .b, .r, .r, .b => ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩
  | .b, .r, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩
  | .r, .a, .a, .a => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .r, .a, .a, .b => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .r, .a, .a, .r => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .r, .a, .b, .a => ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩
  | .r, .a, .b, .b => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .r, .a, .b, .r => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .r, .a, .r, .a => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .r, .a, .r, .b => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .r, .a, .r, .r => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .r, .b, .a, .a => ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩
  | .r, .b, .a, .b => ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩
  | .r, .b, .a, .r => ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩
  | .r, .b, .b, .a => ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩
  | .r, .b, .b, .b => ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩
  | .r, .b, .b, .r => ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩
  | .r, .b, .r, .a => ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩
  | .r, .b, .r, .b => ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩
  | .r, .b, .r, .r => ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩
  | .r, .r, .a, .a => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .r, .r, .a, .b => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .r, .r, .a, .r => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .r, .r, .b, .a => ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩
  | .r, .r, .b, .b => ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩
  | .r, .r, .b, .r => ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩
  | .r, .r, .r, .a => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .r, .r, .r, .b => ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩
  | .r, .r, .r, .r => ⟨I4.i0, I4.i1, I4.i2, I4.i3⟩

private def isProfile (c0 c1 c2 c3 : C3) : Bool :=
  decide (c0.toNat ≤ c1.toNat ∧ c1.toNat ≤ c2.toNat ∧ c2.toNat ≤ c3.toNat)

private def allC3 : List C3 := [.a, .b, .r]
private def allBool : List Bool := [false, true]

private def checkSortColors : Bool :=
  allC3.all fun c0 => allC3.all fun c1 => allC3.all fun c2 => allC3.all fun c3 =>
    let p := sortColors c0 c1 c2 c3
    let g := permR4 p ⟨c0,c1,c2,c3,false,false,false,false,false,false⟩
    p.isBij && isProfile g.c0 g.c1 g.c2 g.c3

private theorem checkSortColors_ok : checkSortColors = true := by decide +kernel

private def profilePerms : C3 → C3 → C3 → C3 → List Perm4
  | .a, .a, .a, .a => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, ⟨I4.i3, I4.i2, I4.i1, I4.i0⟩]
  | .a, .a, .a, .b => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩]
  | .a, .a, .a, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩]
  | .a, .a, .b, .b => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩]
  | .a, .a, .b, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩]
  | .a, .a, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩]
  | .a, .b, .b, .b => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩]
  | .a, .b, .b, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩]
  | .a, .b, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩]
  | .a, .r, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩]
  | .b, .b, .b, .b => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, ⟨I4.i3, I4.i2, I4.i1, I4.i0⟩]
  | .b, .b, .b, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩]
  | .b, .b, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩]
  | .b, .r, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩]
  | .r, .r, .r, .r => [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, ⟨I4.i3, I4.i2, I4.i1, I4.i0⟩]
  | _, _, _, _ => []

private def canonR4 (k : Nat) : R4 := (if k <= 67 then (if k <= 33 then (if k <= 16 then (if k <= 8 then (if k <= 4 then (if k <= 2 then (if k <= 1 then (if k <= 0 then ⟨C3.a, C3.a, C3.a, C3.a, false, false, false, false, false, false⟩ else ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, false, false⟩) else ⟨C3.a, C3.a, C3.a, C3.b, false, false, true, false, false, false⟩) else (if k <= 3 then ⟨C3.a, C3.a, C3.a, C3.b, false, false, true, false, true, false⟩ else ⟨C3.a, C3.a, C3.a, C3.b, false, false, true, false, true, true⟩)) else (if k <= 6 then (if k <= 5 then ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, false, false⟩ else ⟨C3.a, C3.a, C3.a, C3.r, false, false, true, false, false, false⟩) else (if k <= 7 then ⟨C3.a, C3.a, C3.a, C3.r, false, false, true, false, true, false⟩ else ⟨C3.a, C3.a, C3.a, C3.r, false, false, true, false, true, true⟩))) else (if k <= 12 then (if k <= 10 then (if k <= 9 then ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, false, false, false⟩ else ⟨C3.a, C3.a, C3.b, C3.b, false, true, false, false, false, false⟩) else (if k <= 11 then ⟨C3.a, C3.a, C3.b, C3.b, false, true, true, false, false, false⟩ else ⟨C3.a, C3.a, C3.b, C3.b, false, true, false, true, false, false⟩)) else (if k <= 14 then (if k <= 13 then ⟨C3.a, C3.a, C3.b, C3.b, false, false, true, true, false, false⟩ else ⟨C3.a, C3.a, C3.b, C3.b, false, true, true, true, false, false⟩) else (if k <= 15 then ⟨C3.a, C3.a, C3.b, C3.b, false, true, true, true, true, false⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, false⟩)))) else (if k <= 25 then (if k <= 21 then (if k <= 19 then (if k <= 18 then (if k <= 17 then ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, false, false, false⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, false, false⟩) else ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, false, false, false⟩) else (if k <= 20 then ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, false⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, false⟩)) else (if k <= 23 then (if k <= 22 then ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, true, false, false⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, false⟩) else (if k <= 24 then ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, false, true, false⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, true, true, false⟩))) else (if k <= 29 then (if k <= 27 then (if k <= 26 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, false, false, true⟩) else (if k <= 28 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, false, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, true⟩)) else (if k <= 31 then (if k <= 30 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, true⟩) else (if k <= 32 then ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, true, false, false, false, false⟩))))) else (if k <= 50 then (if k <= 42 then (if k <= 38 then (if k <= 36 then (if k <= 35 then (if k <= 34 then ⟨C3.a, C3.a, C3.r, C3.r, false, true, true, false, false, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, true, false, true, false, false⟩) else ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, false⟩) else (if k <= 37 then ⟨C3.a, C3.a, C3.r, C3.r, false, true, true, true, false, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, true, true, true, true, false⟩)) else (if k <= 40 then (if k <= 39 then ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, true⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, true, false, false, false, true⟩) else (if k <= 41 then ⟨C3.a, C3.a, C3.r, C3.r, false, true, false, true, false, true⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, true⟩))) else (if k <= 46 then (if k <= 44 then (if k <= 43 then ⟨C3.a, C3.b, C3.b, C3.b, false, false, false, false, false, false⟩ else ⟨C3.a, C3.b, C3.b, C3.b, true, false, false, false, false, false⟩) else (if k <= 45 then ⟨C3.a, C3.b, C3.b, C3.b, true, true, false, false, false, false⟩ else ⟨C3.a, C3.b, C3.b, C3.b, true, true, true, false, false, false⟩)) else (if k <= 48 then (if k <= 47 then ⟨C3.a, C3.b, C3.b, C3.r, false, false, false, false, false, false⟩ else ⟨C3.a, C3.b, C3.b, C3.r, true, false, false, false, false, false⟩) else (if k <= 49 then ⟨C3.a, C3.b, C3.b, C3.r, true, true, false, false, false, false⟩ else ⟨C3.a, C3.b, C3.b, C3.r, false, false, true, false, false, false⟩)))) else (if k <= 59 then (if k <= 55 then (if k <= 53 then (if k <= 52 then (if k <= 51 then ⟨C3.a, C3.b, C3.b, C3.r, true, false, true, false, false, false⟩ else ⟨C3.a, C3.b, C3.b, C3.r, true, true, true, false, false, false⟩) else ⟨C3.a, C3.b, C3.b, C3.r, false, false, false, false, true, false⟩) else (if k <= 54 then ⟨C3.a, C3.b, C3.b, C3.r, true, false, false, false, true, false⟩ else ⟨C3.a, C3.b, C3.b, C3.r, false, true, false, false, true, false⟩)) else (if k <= 57 then (if k <= 56 then ⟨C3.a, C3.b, C3.b, C3.r, true, true, false, false, true, false⟩ else ⟨C3.a, C3.b, C3.b, C3.r, false, false, true, false, true, false⟩) else (if k <= 58 then ⟨C3.a, C3.b, C3.b, C3.r, false, true, true, false, true, false⟩ else ⟨C3.a, C3.b, C3.b, C3.r, false, false, false, false, true, true⟩))) else (if k <= 63 then (if k <= 61 then (if k <= 60 then ⟨C3.a, C3.b, C3.b, C3.r, true, false, false, false, true, true⟩ else ⟨C3.a, C3.b, C3.b, C3.r, true, true, false, false, true, true⟩) else (if k <= 62 then ⟨C3.a, C3.b, C3.b, C3.r, false, false, true, false, true, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, false⟩)) else (if k <= 65 then (if k <= 64 then ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, true, false, false, false, false⟩) else (if k <= 66 then ⟨C3.a, C3.b, C3.r, C3.r, true, true, false, false, false, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, true, true, false, false, false⟩)))))) else (if k <= 101 then (if k <= 84 then (if k <= 76 then (if k <= 72 then (if k <= 70 then (if k <= 69 then (if k <= 68 then ⟨C3.a, C3.b, C3.r, C3.r, true, true, true, false, false, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, true, false, false⟩) else ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, true, false, false⟩) else (if k <= 71 then ⟨C3.a, C3.b, C3.r, C3.r, false, true, false, true, false, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, false⟩)) else (if k <= 74 then (if k <= 73 then ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, true, true, true, false, false⟩) else (if k <= 75 then ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, true, true, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, true, true, false⟩))) else (if k <= 80 then (if k <= 78 then (if k <= 77 then ⟨C3.a, C3.b, C3.r, C3.r, false, true, false, true, true, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, true, true, true, true, false⟩) else (if k <= 79 then ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, true⟩)) else (if k <= 82 then (if k <= 81 then ⟨C3.a, C3.b, C3.r, C3.r, false, true, false, false, false, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, true, true, false, false, false, true⟩) else (if k <= 83 then ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, true, false, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, true, false, true⟩)))) else (if k <= 93 then (if k <= 89 then (if k <= 87 then (if k <= 86 then (if k <= 85 then ⟨C3.a, C3.b, C3.r, C3.r, false, true, false, true, false, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, true⟩) else ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, true⟩) else (if k <= 88 then ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, true, false, false, false, false, false⟩)) else (if k <= 91 then (if k <= 90 then ⟨C3.a, C3.r, C3.r, C3.r, true, true, false, false, false, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, true, true, true, false, false, false⟩) else (if k <= 92 then ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, true, false, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, true, false, false, true, false, false⟩))) else (if k <= 97 then (if k <= 95 then (if k <= 94 then ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, true, false, true, true, false, false⟩) else (if k <= 96 then ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, true, true, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, true, false, false, true, true, false⟩)) else (if k <= 99 then (if k <= 98 then ⟨C3.a, C3.r, C3.r, C3.r, false, true, false, true, true, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩) else (if k <= 100 then ⟨C3.b, C3.b, C3.b, C3.b, false, false, false, false, false, false⟩ else ⟨C3.b, C3.b, C3.b, C3.r, false, false, false, false, false, false⟩))))) else (if k <= 118 then (if k <= 110 then (if k <= 106 then (if k <= 104 then (if k <= 103 then (if k <= 102 then ⟨C3.b, C3.b, C3.b, C3.r, false, false, true, false, false, false⟩ else ⟨C3.b, C3.b, C3.b, C3.r, false, false, true, false, true, false⟩) else ⟨C3.b, C3.b, C3.b, C3.r, false, false, true, false, true, true⟩) else (if k <= 105 then ⟨C3.b, C3.b, C3.r, C3.r, false, false, false, false, false, false⟩ else ⟨C3.b, C3.b, C3.r, C3.r, false, true, false, false, false, false⟩)) else (if k <= 108 then (if k <= 107 then ⟨C3.b, C3.b, C3.r, C3.r, false, true, true, false, false, false⟩ else ⟨C3.b, C3.b, C3.r, C3.r, false, true, false, true, false, false⟩) else (if k <= 109 then ⟨C3.b, C3.b, C3.r, C3.r, false, false, true, true, false, false⟩ else ⟨C3.b, C3.b, C3.r, C3.r, false, true, true, true, false, false⟩))) else (if k <= 114 then (if k <= 112 then (if k <= 111 then ⟨C3.b, C3.b, C3.r, C3.r, false, true, true, true, true, false⟩ else ⟨C3.b, C3.b, C3.r, C3.r, false, false, false, false, false, true⟩) else (if k <= 113 then ⟨C3.b, C3.b, C3.r, C3.r, false, true, false, false, false, true⟩ else ⟨C3.b, C3.b, C3.r, C3.r, false, true, false, true, false, true⟩)) else (if k <= 116 then (if k <= 115 then ⟨C3.b, C3.b, C3.r, C3.r, false, false, true, true, false, true⟩ else ⟨C3.b, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩) else (if k <= 117 then ⟨C3.b, C3.r, C3.r, C3.r, true, false, false, false, false, false⟩ else ⟨C3.b, C3.r, C3.r, C3.r, true, true, false, false, false, false⟩)))) else (if k <= 126 then (if k <= 122 then (if k <= 120 then (if k <= 119 then ⟨C3.b, C3.r, C3.r, C3.r, true, true, true, false, false, false⟩ else ⟨C3.b, C3.r, C3.r, C3.r, false, false, false, true, false, false⟩) else (if k <= 121 then ⟨C3.b, C3.r, C3.r, C3.r, true, false, false, true, false, false⟩ else ⟨C3.b, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩)) else (if k <= 124 then (if k <= 123 then ⟨C3.b, C3.r, C3.r, C3.r, true, false, true, true, false, false⟩ else ⟨C3.b, C3.r, C3.r, C3.r, false, false, false, true, true, false⟩) else (if k <= 125 then ⟨C3.b, C3.r, C3.r, C3.r, true, false, false, true, true, false⟩ else ⟨C3.b, C3.r, C3.r, C3.r, false, true, false, true, true, false⟩))) else (if k <= 130 then (if k <= 128 then (if k <= 127 then ⟨C3.b, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩ else ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩) else (if k <= 129 then ⟨C3.r, C3.r, C3.r, C3.r, true, false, false, false, false, false⟩ else ⟨C3.r, C3.r, C3.r, C3.r, true, true, false, false, false, false⟩)) else (if k <= 132 then (if k <= 131 then ⟨C3.r, C3.r, C3.r, C3.r, true, true, true, false, false, false⟩ else ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩) else (if k <= 133 then ⟨C3.r, C3.r, C3.r, C3.r, true, false, true, true, false, false⟩ else ⟨C3.r, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩)))))))

private def allCanons : List R4 := [
  ⟨C3.a, C3.a, C3.a, C3.a, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, true, false, false, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, true, false, true, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, true, false, false, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, true, false, true, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, true, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, true, true, false, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, true, false, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, true, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, false, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, false, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, true, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, true, true, false, false, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, true, false, true, false, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, true, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, true, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, true, false, true, false, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.a, C3.b, C3.b, C3.b, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.b, true, false, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.b, true, true, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.b, true, true, true, false, false, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, true, false, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, true, true, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, false, false, true, false, false, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, true, false, true, false, false, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, true, true, true, false, false, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, false, false, false, false, true, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, true, false, false, false, true, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, false, true, false, false, true, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, true, true, false, false, true, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, false, false, true, false, true, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, false, true, true, false, true, false⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, true, false, false, false, true, true⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, true, true, false, false, true, true⟩,
  ⟨C3.a, C3.b, C3.b, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, true, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, true, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, true, true, false, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, true, true, false, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, true, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, true, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, true, false, true, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, true, true, true, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, true, false, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, true, false, false, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, true, false, false, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, true, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, true, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, true, false, true, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, true, false, false, false, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, true, true, false, false, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, true, true, true, false, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, true, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, true, false, false, true, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, true, false, true, true, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, true, true, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, true, false, false, true, true, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, true, false, true, true, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.b, C3.b, C3.b, C3.b, false, false, false, false, false, false⟩,
  ⟨C3.b, C3.b, C3.b, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.b, C3.b, C3.b, C3.r, false, false, true, false, false, false⟩,
  ⟨C3.b, C3.b, C3.b, C3.r, false, false, true, false, true, false⟩,
  ⟨C3.b, C3.b, C3.b, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.b, C3.b, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.b, C3.b, C3.r, C3.r, false, true, false, false, false, false⟩,
  ⟨C3.b, C3.b, C3.r, C3.r, false, true, true, false, false, false⟩,
  ⟨C3.b, C3.b, C3.r, C3.r, false, true, false, true, false, false⟩,
  ⟨C3.b, C3.b, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.b, C3.b, C3.r, C3.r, false, true, true, true, false, false⟩,
  ⟨C3.b, C3.b, C3.r, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.b, C3.b, C3.r, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.b, C3.b, C3.r, C3.r, false, true, false, false, false, true⟩,
  ⟨C3.b, C3.b, C3.r, C3.r, false, true, false, true, false, true⟩,
  ⟨C3.b, C3.b, C3.r, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, true, false, false, false, false, false⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, true, true, false, false, false, false⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, true, true, true, false, false, false⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, false, false, false, true, false, false⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, true, false, false, true, false, false⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, true, false, true, true, false, false⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, false, false, false, true, true, false⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, true, false, false, true, true, false⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, false, true, false, true, true, false⟩,
  ⟨C3.b, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, true, false, false, false, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, true, true, false, false, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, true, true, true, false, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, true, false, true, true, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩
]

private def keyToCanonIdx (x : Nat) : Nat := (if x == 1094 then 67 else if x < 1094 then (if x == 514 then 33 else if x < 514 then (if x == 320 then 16 else if x < 320 then (if x == 148 then 7 else if x < 148 then (if x == 84 then 3 else if x < 84 then (if x == 64 then 1 else if x < 64 then (if x == 0 then 0 else 135) else (if x == 68 then 2 else 135)) else (if x == 128 then 5 else if x < 128 then (if x == 116 then 4 else 135) else (if x == 132 then 6 else 135))) else (if x == 262 then 11 else if x < 262 then (if x == 256 then 9 else if x < 256 then (if x == 180 then 8 else 135) else (if x == 258 then 10 else 135)) else (if x == 268 then 13 else if x < 268 then (if x == 266 then 12 else 135) else (if x == 270 then 14 else if x < 270 then 135 else (if x == 286 then 15 else 135))))) else (if x == 342 then 24 else if x < 342 then (if x == 330 then 20 else if x < 330 then (if x == 324 then 18 else if x < 324 then (if x == 322 then 17 else 135) else (if x == 326 then 19 else 135)) else (if x == 334 then 22 else if x < 334 then (if x == 332 then 21 else 135) else (if x == 340 then 23 else 135))) else (if x == 356 then 28 else if x < 356 then (if x == 352 then 26 else if x < 352 then (if x == 350 then 25 else 135) else (if x == 354 then 27 else 135)) else (if x == 364 then 30 else if x < 364 then (if x == 362 then 29 else 135) else (if x == 372 then 31 else if x < 372 then 135 else (if x == 512 then 32 else 135)))))) else (if x == 900 then 50 else if x < 900 then (if x == 554 then 41 else if x < 554 then (if x == 526 then 37 else if x < 526 then (if x == 522 then 35 else if x < 522 then (if x == 518 then 34 else 135) else (if x == 524 then 36 else 135)) else (if x == 544 then 39 else if x < 544 then (if x == 542 then 38 else 135) else (if x == 546 then 40 else 135))) else (if x == 835 then 45 else if x < 835 then (if x == 832 then 43 else if x < 832 then (if x == 556 then 42 else 135) else (if x == 833 then 44 else 135)) else (if x == 896 then 47 else if x < 896 then (if x == 839 then 46 else 135) else (if x == 897 then 48 else if x < 897 then 135 else (if x == 899 then 49 else 135))))) else (if x == 918 then 58 else if x < 918 then (if x == 913 then 54 else if x < 913 then (if x == 903 then 52 else if x < 903 then (if x == 901 then 51 else 135) else (if x == 912 then 53 else 135)) else (if x == 915 then 56 else if x < 915 then (if x == 914 then 55 else 135) else (if x == 916 then 57 else 135))) else (if x == 948 then 62 else if x < 948 then (if x == 945 then 60 else if x < 945 then (if x == 944 then 59 else 135) else (if x == 947 then 61 else 135)) else (if x == 1089 then 64 else if x < 1089 then (if x == 1088 then 63 else 135) else (if x == 1090 then 65 else if x < 1090 then 135 else (if x == 1091 then 66 else 135))))))) else (if x == 2624 then 101 else if x < 2624 then (if x == 1129 then 84 else if x < 1129 then (if x == 1112 then 75 else if x < 1112 then (if x == 1098 then 71 else if x < 1098 then (if x == 1096 then 69 else if x < 1096 then (if x == 1095 then 68 else 135) else (if x == 1097 then 70 else 135)) else (if x == 1101 then 73 else if x < 1101 then (if x == 1100 then 72 else 135) else (if x == 1102 then 74 else 135))) else (if x == 1120 then 79 else if x < 1120 then (if x == 1114 then 77 else if x < 1114 then (if x == 1113 then 76 else 135) else (if x == 1118 then 78 else 135)) else (if x == 1122 then 81 else if x < 1122 then (if x == 1121 then 80 else 135) else (if x == 1123 then 82 else if x < 1123 then 135 else (if x == 1128 then 83 else 135))))) else (if x == 1672 then 92 else if x < 1672 then (if x == 1664 then 88 else if x < 1664 then (if x == 1132 then 86 else if x < 1132 then (if x == 1130 then 85 else 135) else (if x == 1133 then 87 else 135)) else (if x == 1667 then 90 else if x < 1667 then (if x == 1665 then 89 else 135) else (if x == 1671 then 91 else 135))) else (if x == 1688 then 96 else if x < 1688 then (if x == 1676 then 94 else if x < 1676 then (if x == 1673 then 93 else 135) else (if x == 1677 then 95 else 135)) else (if x == 1690 then 98 else if x < 1690 then (if x == 1689 then 97 else 135) else (if x == 1694 then 99 else if x < 1694 then 135 else (if x == 2560 then 100 else 135)))))) else (if x == 3395 then 118 else if x < 3395 then (if x == 2828 then 109 else if x < 2828 then (if x == 2816 then 105 else if x < 2816 then (if x == 2644 then 103 else if x < 2644 then (if x == 2628 then 102 else 135) else (if x == 2676 then 104 else 135)) else (if x == 2822 then 107 else if x < 2822 then (if x == 2818 then 106 else 135) else (if x == 2826 then 108 else 135))) else (if x == 2850 then 113 else if x < 2850 then (if x == 2846 then 111 else if x < 2846 then (if x == 2830 then 110 else 135) else (if x == 2848 then 112 else 135)) else (if x == 2860 then 115 else if x < 2860 then (if x == 2858 then 114 else 135) else (if x == 3392 then 116 else if x < 3392 then 135 else (if x == 3393 then 117 else 135))))) else (if x == 3418 then 126 else if x < 3418 then (if x == 3404 then 122 else if x < 3404 then (if x == 3400 then 120 else if x < 3400 then (if x == 3399 then 119 else 135) else (if x == 3401 then 121 else 135)) else (if x == 3416 then 124 else if x < 3416 then (if x == 3405 then 123 else 135) else (if x == 3417 then 125 else 135))) else (if x == 5123 then 130 else if x < 5123 then (if x == 5120 then 128 else if x < 5120 then (if x == 3422 then 127 else 135) else (if x == 5121 then 129 else 135)) else (if x == 5132 then 132 else if x < 5132 then (if x == 5127 then 131 else 135) else (if x == 5133 then 133 else if x < 5133 then 135 else (if x == 5150 then 134 else 135))))))))

private def findProfPerm (g : R4) : Perm4 :=
  let step := fun (best : Nat × Perm4) (p : Perm4) =>
    let k1 := (permR4 p g).key
    if k1 < best.1 then (k1, p) else best
  ((profilePerms g.c0 g.c1 g.c2 g.c3).foldl step (100000, ⟨.i0, .i1, .i2, .i3⟩)).2

private def canonProfiles : List (C3 × C3 × C3 × C3) := [(.a,.a,.a,.a), (.a,.a,.a,.b), (.a,.a,.a,.r), (.a,.a,.b,.b), (.a,.a,.b,.r), (.a,.a,.r,.r), (.a,.b,.b,.b), (.a,.b,.b,.r), (.a,.b,.r,.r), (.a,.r,.r,.r), (.b,.b,.b,.b), (.b,.b,.b,.r), (.b,.b,.r,.r), (.b,.r,.r,.r), (.r,.r,.r,.r)]

private def checkOneProf (g : R4) : Bool :=
  !isTF4 g ||
    let p := findProfPerm g
    let g' := permR4 p g
    let k := keyToCanonIdx g'.key
    p.isBij && k < 135 && R4.beq g' (canonR4 k)

private def checkAllProf : Bool :=
  canonProfiles.all fun c =>
    allBool.all fun e01 => allBool.all fun e02 => allBool.all fun e03 =>
    allBool.all fun e12 => allBool.all fun e13 => allBool.all fun e23 =>
      checkOneProf ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, e01, e02, e03, e12, e13, e23⟩

set_option maxHeartbeats 1600000 in
private theorem checkAllProf_ok : checkAllProf = true := by decide +kernel

private def allPerms4 : List Perm4 := [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, ⟨I4.i3, I4.i2, I4.i1, I4.i0⟩]

private def symEval (F : R4 → ℤ) (g : R4) : ℤ :=
  (allPerms4.map (fun p => F (permR4 p g))).sum

private def isNegInt : ℤ → Bool
  | Int.negSucc _ => true
  | Int.ofNat _ => false

private lemma lt_zero_of_isNegInt {x : ℤ} (h : isNegInt x = true) : x < 0 := by
  cases x with
  | ofNat n => simp [isNegInt] at h
  | negSucc n => exact Int.negSucc_lt_zero n

private def vcol {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) : C3 :=
  if G.Adj u x then .a else if G.Adj v x then .b else .r

private abbrev mkR4 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x0 x1 x2 x3 : V) : R4 :=
  ⟨vcol G u v x0, vcol G u v x1, vcol G u v x2, vcol G u v x3,
   decide (G.Adj x0 x1), decide (G.Adj x0 x2), decide (G.Adj x0 x3),
   decide (G.Adj x1 x2), decide (G.Adj x1 x3), decide (G.Adj x2 x3)⟩

private abbrev ofVerts {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (f : Fin 4 → V) : R4 :=
  mkR4 G u v (f 0) (f 1) (f 2) (f 3)

private lemma ofVerts_isTF4 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (_huv : G.Adj u v) (f : Fin 4 → V) :
    isTF4 (ofVerts G u v f) = true := by
  have hpair : ∀ x y : V,
      Bool.not (decide (G.Adj x y) &&
        ((C3.beq (vcol G u v x) .a && C3.beq (vcol G u v y) .a) ||
         (C3.beq (vcol G u v x) .b && C3.beq (vcol G u v y) .b))) = true := by
    intro x y
    by_cases hxy : G.Adj x y
    · by_cases hux : G.Adj u x <;> by_cases huy : G.Adj u y
      · exact absurd hxy (not_adj_of_common_nbr hTF hux huy)
      · by_cases hvy : G.Adj v y <;> simp [vcol, hux, huy, hvy, C3.beq]
      · by_cases hvx : G.Adj v x <;> simp [vcol, hux, huy, hvx, C3.beq]
      · by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
        · exact absurd hxy (not_adj_of_common_nbr hTF hvx hvy)
        · simp [vcol, hux, huy, hvx, hvy, C3.beq]
        · simp [vcol, hux, huy, hvx, hvy, C3.beq]
        · simp [vcol, hux, huy, hvx, hvy, C3.beq]
    · simp [hxy]
  have htri : ∀ x y z : V, Bool.not (decide (G.Adj x y) && decide (G.Adj x z) && decide (G.Adj y z)) = true := by
    intro x y z
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x z <;> by_cases h3 : G.Adj y z
    · exact absurd h3 (not_adj_of_common_nbr hTF h1 h2)
    all_goals simp [h1, h2, h3]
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
  intro σ τ h; apply Equiv.ext; intro i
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
      apply perm4_ext; intro i; simp [Perm4.ofEquiv_applyFin]
    · rw [Finset.card_image_of_injective _ Perm4.ofEquiv_inj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, List.toFinset_card_of_nodup hnodup, hlen]; decide
  rw [← List.sum_toFinset _ hnodup, hset, Finset.sum_image (fun a _ b _ h => Perm4.ofEquiv_inj h)]

private lemma symEval_eq_sum_equiv (F : R4 → ℤ) (g : R4) :
    symEval F g = ∑ σ : Equiv.Perm (Fin 4), F (permR4 (Perm4.ofEquiv σ) g) := by
  dsimp only [symEval]; rw [allPerms4_map_sum]

private lemma symEval_perm_ofVerts {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (F : R4 → ℤ) (f : Fin 4 → V) (q : Perm4) (hq : q.isBij = true) :
    symEval F (permR4 q (ofVerts G u v f)) = symEval F (ofVerts G u v f) := by
  rw [symEval_eq_sum_equiv, symEval_eq_sum_equiv]
  let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective q.applyFin (perm4_applyFin_bij q hq)
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
  rw [permR4_ofVerts, permR4_ofVerts, permR4_ofVerts]
  exact congrArg (fun h => F (ofVerts G u v h)) (funext fun i => by
    simp only [Function.comp_apply, Perm4.ofEquiv_applyFin]; rfl)

private lemma sum_symEval {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (F : R4 → ℤ) :
    (∑ f : Fin 4 → V, symEval F (ofVerts G u v f)) =
      24 * (∑ f : Fin 4 → V, F (ofVerts G u v f)) := by
  simp_rw [symEval_eq_sum_equiv]
  rw [Finset.sum_comm]
  have h2 : ∀ σ : Equiv.Perm (Fin 4),
      (∑ f : Fin 4 → V, F (permR4 (Perm4.ofEquiv σ) (ofVerts G u v f))) =
      ∑ f : Fin 4 → V, F (ofVerts G u v f) := by
    intro σ
    let eFun : (Fin 4 → V) ≃ (Fin 4 → V) := Equiv.arrowCongr σ.symm (Equiv.refl V)
    refine Fintype.sum_equiv eFun _ _ (fun f => ?_)
    rw [permR4_ofVerts]
    exact congrArg (fun h => F (ofVerts G u v h)) (funext fun i => by
      simp only [Function.comp_apply, Perm4.ofEquiv_applyFin, eFun, Equiv.arrowCongr_apply,
        Equiv.refl_apply, Equiv.symm_symm])
  simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
  norm_num

private lemma sortColors_spec (c0 c1 c2 c3 : C3) :
    let p := sortColors c0 c1 c2 c3
    p.isBij = true ∧
    ∀ e01 e02 e03 e12 e13 e23 : Bool,
      let g1 := permR4 p ⟨c0,c1,c2,c3,e01,e02,e03,e12,e13,e23⟩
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
  have hcol : ∀ (p : Perm4) (g g' : R4),
      g.c0 = g'.c0 → g.c1 = g'.c1 → g.c2 = g'.c2 → g.c3 = g'.c3 →
      (permR4 p g).c0 = (permR4 p g').c0 ∧ (permR4 p g).c1 = (permR4 p g').c1 ∧
      (permR4 p g).c2 = (permR4 p g').c2 ∧ (permR4 p g).c3 = (permR4 p g').c3 := by
    intro p g g' h0 h1' h2 h3
    have hci : ∀ i : I4, col4 g i = col4 g' i := by intro i; cases i <;> simp [col4, h0, h1', h2, h3]
    exact ⟨hci p.p0, hci p.p1, hci p.p2, hci p.p3⟩
  have hceq := hcol (sortColors c0 c1 c2 c3)
    ⟨c0,c1,c2,c3,e01,e02,e03,e12,e13,e23⟩ ⟨c0,c1,c2,c3,false,false,false,false,false,false⟩ rfl rfl rfl rfl
  dsimp only; rw [hceq.1, hceq.2.1, hceq.2.2.1, hceq.2.2.2]; exact h1.2

private lemma checkProf_spec (g : R4) (hprof : isProfile g.c0 g.c1 g.c2 g.c3 = true)
    (htf : isTF4 g = true) :
    let p := findProfPerm g
    let g' := permR4 p g
    let k := keyToCanonIdx g'.key
    p.isBij = true ∧ k < 135 ∧ g' = canonR4 k := by
  rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  have hmem : (c0, c1, c2, c3) ∈ canonProfiles := by
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp [isProfile, C3.toNat] at hprof <;> simp [canonProfiles]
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

private lemma canonR4_mem_allCanons (k : Nat) (hk : k < 135) : canonR4 k ∈ allCanons := by
  have hall : (List.range 135).all (fun i => allCanons.any (fun c => R4.beq c (canonR4 i))) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
  obtain ⟨c, hc, hbeq⟩ := List.any_eq_true.mp h1
  rwa [← R4.eq_of_beq hbeq]

/-- Master finite-`n` 135-state asymmetric `R4` refutation theorem. -/
private theorem flagR4_refute {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (u v : V) (huv : G.Adj u v) (F : R4 → ℤ)
    (hsum : 0 ≤ ∑ f : Fin 4 → V, F (ofVerts G u v f))
    (hcanons : allCanons.all (fun g => isNegInt (symEval F g)) = true) : False := by
  have hne : (Finset.univ : Finset (Fin 4 → V)).Nonempty := by
    obtain ⟨v0, _⟩ := Finset.card_pos.mp (show 0 < #(Finset.univ : Finset V) by simpa using hn)
    exact ⟨fun _ => v0, Finset.mem_univ _⟩
  have hlt : (∑ f : Fin 4 → V, symEval F (ofVerts G u v f)) < ∑ _f : Fin 4 → V, (0 : ℤ) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro f _
    set g := ofVerts G u v f
    have hsort := sortColors_spec g.c0 g.c1 g.c2 g.c3
    set p1 := sortColors g.c0 g.c1 g.c2 g.c3
    have hg1_eq : permR4 p1 g = ofVerts G u v (f ∘ p1.applyFin) := permR4_ofVerts G u v f p1
    have hsym1 : symEval F (ofVerts G u v (f ∘ p1.applyFin)) = symEval F g := by
      rw [← hg1_eq]; exact symEval_perm_ofVerts G u v F f p1 hsort.1
    set g1 := ofVerts G u v (f ∘ p1.applyFin)
    have hprof1 : isProfile g1.c0 g1.c1 g1.c2 g1.c3 = true := by
      have h2 := hsort.2 g.e01 g.e02 g.e03 g.e12 g.e13 g.e23
      rw [← hg1_eq]; exact h2
    have htf1 : isTF4 g1 = true := ofVerts_isTF4 G hTF u v huv (f ∘ p1.applyFin)
    have hprof := checkProf_spec g1 hprof1 htf1
    set p2 := findProfPerm g1
    have hsym2 : symEval F (permR4 p2 g1) = symEval F g1 :=
      symEval_perm_ofVerts G u v F (f ∘ p1.applyFin) p2 hprof.1
    rw [← hsym1, ← hsym2, hprof.2.2]
    exact lt_zero_of_isNegInt (List.all_eq_true.mp hcanons _ (canonR4_mem_allCanons _ hprof.2.1))
  simp only [Finset.sum_const_zero] at hlt
  rw [sum_symEval G u v F] at hlt
  linarith

private lemma sum_fin4_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (F : R4 → ℤ) :
    (∑ f : Fin 4 → V, F (ofVerts G u v f)) =
      ∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, F (mkR4 G u v x0 x1 x2 x3) := by
  let e4 : (Fin 4 → V) ≃ V × V × V × V :=
    { toFun := fun f => (f 0, f 1, f 2, f 3),
      invFun := fun t i => match i.val with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2,
      left_inv := fun f => by funext i; fin_cases i <;> rfl,
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [Fintype.sum_equiv e4 (fun f => F (ofVerts G u v f))
    (fun t => F (mkR4 G u v t.1 t.2.1 t.2.2.1 t.2.2.2)) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

private lemma sum_foldl_nonneg {V : Type} [Fintype V] {α : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (eval : α → R4 → ℤ) :
    ∀ (xs : List α) (init : R4 → ℤ),
      (0 ≤ ∑ f : Fin 4 → V, init (ofVerts G u v f)) →
      (∀ x ∈ xs, 0 ≤ ∑ f : Fin 4 → V, eval x (ofVerts G u v f)) →
      0 ≤ ∑ f : Fin 4 → V, xs.foldl (fun acc x => acc + eval x (ofVerts G u v f)) (init (ofVerts G u v f)) := by
  intro xs
  induction xs with
  | nil => intro init hi _; exact hi
  | cons a tl ih =>
    intro init hi hall
    have ha := hall a (List.mem_cons_self ..)
    have hinit' : 0 ≤ ∑ f : Fin 4 → V, (init (ofVerts G u v f) + eval a (ofVerts G u v f)) := by
      rw [Finset.sum_add_distrib]; linarith
    exact ih (fun g => init g + eval a g) hinit' (fun x hx => hall x (List.mem_cons_of_mem a hx))

/- ## Section 3: Certificate DSL, validators, and nonnegativity proofs -/

private def b2i (b : Bool) : ℤ := if b then 1 else 0

private def isNonnegInt : ℤ → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

private lemma zero_le_of_isNonnegInt {x : ℤ} (h : isNonnegInt x = true) : 0 ≤ x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => simp [isNonnegInt] at h

private structure V6 where
  a0 : ℤ
  a1 : ℤ
  b0 : ℤ
  b1 : ℤ
  r0 : ℤ
  r1 : ℤ

private def v6 (a0 a1 b0 b1 r0 r1 : ℤ) : V6 := ⟨a0, a1, b0, b1, r0, r1⟩

private def evalV6 (w : V6) (c : C3) (e : Bool) : ℤ :=
  match c, e with
  | .a, false => w.a0 | .a, true => w.a1
  | .b, false => w.b0 | .b, true => w.b1
  | .r, false => w.r0 | .r, true => w.r1

private structure V12 where
  a00 : ℤ
  a01 : ℤ
  a10 : ℤ
  a11 : ℤ
  b00 : ℤ
  b01 : ℤ
  b10 : ℤ
  b11 : ℤ
  r00 : ℤ
  r01 : ℤ
  r10 : ℤ
  r11 : ℤ

private def v12 (a00 a01 a10 a11 b00 b01 b10 b11 r00 r01 r10 r11 : ℤ) : V12 :=
  ⟨a00, a01, a10, a11, b00, b01, b10, b11, r00, r01, r10, r11⟩

private def evalV12 (w : V12) (c : C3) (e0 e1 : Bool) : ℤ :=
  match c, e0, e1 with
  | .a, false, false => w.a00 | .a, false, true => w.a01
  | .a, true, false  => w.a10 | .a, true, true  => w.a11
  | .b, false, false => w.b00 | .b, false, true => w.b01
  | .b, true, false  => w.b10 | .b, true, true  => w.b11
  | .r, false, false => w.r00 | .r, false, true => w.r01
  | .r, true, false  => w.r10 | .r, true, true  => w.r11

private structure V16 where
  aa0 : ℤ
  ab0 : ℤ
  ab1 : ℤ
  ar0 : ℤ
  ar1 : ℤ
  ba0 : ℤ
  ba1 : ℤ
  bb0 : ℤ
  br0 : ℤ
  br1 : ℤ
  ra0 : ℤ
  ra1 : ℤ
  rb0 : ℤ
  rb1 : ℤ
  rr0 : ℤ
  rr1 : ℤ

private def v16 (aa0 ab0 ab1 ar0 ar1 ba0 ba1 bb0 br0 br1 ra0 ra1 rb0 rb1 rr0 rr1 : ℤ) : V16 :=
  ⟨aa0, ab0, ab1, ar0, ar1, ba0, ba1, bb0, br0, br1, ra0, ra1, rb0, rb1, rr0, rr1⟩

private def evalV16 (w : V16) (c0 c1 : C3) (e : Bool) : ℤ :=
  match c0, c1, e with
  | .a, .a, false => w.aa0 | .a, .a, true => 0
  | .a, .b, false => w.ab0 | .a, .b, true => w.ab1
  | .a, .r, false => w.ar0 | .a, .r, true => w.ar1
  | .b, .a, false => w.ba0 | .b, .a, true => w.ba1
  | .b, .b, false => w.bb0 | .b, .b, true => 0
  | .b, .r, false => w.br0 | .b, .r, true => w.br1
  | .r, .a, false => w.ra0 | .r, .a, true => w.ra1
  | .r, .b, false => w.rb0 | .r, .b, true => w.rb1
  | .r, .r, false => w.rr0 | .r, .r, true => w.rr1

private def boolEq : Bool → Bool → Bool
  | false, false => true
  | true, true => true
  | _, _ => false

private lemma boolEq_eq_true (a b : Bool) : boolEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private def matchTri (g : R4) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) : Bool :=
  g.c0.beq t0 && g.c1.beq t1 && g.c2.beq t2 &&
    boolEq g.e01 x01 && boolEq g.e02 x02 && boolEq g.e12 x12

private def matchPair (g : R4) (t0 t1 : C3) (x01 : Bool) : Bool :=
  g.c0.beq t0 && g.c1.beq t1 && boolEq g.e01 x01

private inductive LinItem where
  | deg0_ub (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | deg0_lb (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | degu_ub (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | degu_lb (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | degv_ub (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | ab_ub_uv (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | ab_ub_01 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | ab_ub_u0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | ab_ub_v0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | ab_lb_uv (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | mindeg0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | mindegv (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxnbr (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxe_01 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxe_u0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxe_v0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | cb_u0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | cb_v0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | cb_01 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | he_uv (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | he_u0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | he_v0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | he_01 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | e_ub (c : ℤ) (t0 t1 : C3) (x01 : Bool) (num den : ℤ)
  | e_lb (c : ℤ) (t0 t1 : C3) (x01 : Bool) (num den : ℤ)
  | eR_lb (c : ℤ) (t0 t1 : C3) (x01 : Bool) (num den : ℤ)
  | R01 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | Ru0 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | Rv0 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | VNa_0 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | comp_A (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | eqAB_uv (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | eqAB_01 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | hcut_uv (c : ℤ) (t0 : C3)
  | hcut_vu (c : ℤ) (t0 : C3)
  | fcut_xR1_A (c : ℤ) (t0 : C3)
  | fcut_xR1_B (c : ℤ) (t0 : C3)
  | fcut_ARx (c : ℤ) (t0 : C3)
  | fcut_BRx (c : ℤ) (t0 : C3)
  | hcut_vx0_1 (c : ℤ)
  | fcut_10R_A (c : ℤ)
  | fcut_10R_B (c : ℤ)

private def evalLinItem (l : LinItem) (g : R4) : ℤ :=
  match l with
  | .deg0_ub c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (num - den * b2i g.e03) else 0
  | .deg0_lb c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (den * b2i g.e03 - num) else 0
  | .degu_ub c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (num - den * b2i (g.c3.beq .a)) else 0
  | .degu_lb c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (den * b2i (g.c3.beq .a) - num) else 0
  | .degv_ub c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (num - den * b2i (g.c3.beq .b)) else 0
  | .ab_ub_uv c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (num - den * b2i (!(g.c3.beq .r))) else 0
  | .ab_ub_01 c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (num - den * b2i (g.e03 || g.e13)) else 0
  | .ab_ub_u0 c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (num - den * b2i (g.c3.beq .a || g.e03)) else 0
  | .ab_ub_v0 c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (num - den * b2i (g.c3.beq .b || g.e03)) else 0
  | .ab_lb_uv c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (den * b2i (!(g.c3.beq .r)) - num) else 0
  | .mindeg0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i g.e03 - b2i (g.c3.beq .a)) else 0
  | .mindegv c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .b) - b2i (g.c3.beq .a)) else 0
  | .maxnbr c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .b) - b2i g.e03) else 0
  | .maxe_01 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (!(g.c3.beq .r)) - b2i (g.e03 || g.e13)) else 0
  | .maxe_u0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .b) - b2i g.e03) else 0
  | .maxe_v0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .a) - b2i g.e03) else 0
  | .cb_u0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.c3.beq .a || g.e03)) else 0
  | .cb_v0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.c3.beq .b || g.e03)) else 0
  | .cb_01 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.e03 || g.e13)) else 0
  | .he_uv c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (if !(g.c3.beq .r) then 1 else -1) else 0
  | .he_u0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (if g.c3.beq .a || g.e03 then 1 else -1) else 0
  | .he_v0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (if g.c3.beq .b || g.e03 then 1 else -1) else 0
  | .he_01 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (if g.e03 || g.e13 then 1 else -1) else 0
  | .e_ub c t0 t1 x01 num den =>
    if matchPair g t0 t1 x01 then c * (2 * num - den * b2i g.e23) else 0
  | .e_lb c t0 t1 x01 num den =>
    if matchPair g t0 t1 x01 then c * (den * b2i g.e23 - 2 * num) else 0
  | .eR_lb c t0 t1 x01 num den =>
    if matchPair g t0 t1 x01 then c * (den * b2i (g.c2.beq .r && g.c3.beq .r && g.e23) - 2 * num) else 0
  | .R01 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      if !g.e02 && !g.e12 && !g.e03 && !g.e13 then c * (25 * b2i g.e23 - 4) else 0
    else 0
  | .Ru0 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      if !(g.c2.beq .a) && !g.e02 && !(g.c3.beq .a) && !g.e03 then c * (25 * b2i g.e23 - 4) else 0
    else 0
  | .Rv0 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      if !(g.c2.beq .b) && !g.e02 && !(g.c3.beq .b) && !g.e03 then c * (25 * b2i g.e23 - 4) else 0
    else 0
  | .VNa_0 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      c * (b2i (!g.e02) * (1 - 2 * b2i g.e03) - 2 * b2i (!g.e02 && !g.e03 && g.e23))
    else 0
  | .comp_A c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      if !(g.c2.beq .a) && !(g.c3.beq .a) then c * (25 * b2i g.e23 - 4) else 0
    else 0
  | .eqAB_uv c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      c * (25 * b2i (g.c2.beq .a && g.c3.beq .b && g.e23) - 2 * b2i (!(g.c2.beq .r) && !(g.c3.beq .r)))
    else 0
  | .eqAB_01 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      c * (25 * b2i (g.e02 && g.e13 && g.e23) - 2 * b2i ((g.e02 || g.e12) && (g.e03 || g.e13)))
    else 0
  | .hcut_uv c t0 =>
    if g.c0.beq t0 then
      c * (25 * b2i (g.c2.beq .a && g.c3.beq .b && g.e23) * (1 - 2 * b2i (g.c1.beq .a)) - b2i (g.c3.beq .b))
    else 0
  | .hcut_vu c t0 =>
    if g.c0.beq t0 then
      c * (25 * b2i (g.c2.beq .b && g.c3.beq .a && g.e23) * (1 - 2 * b2i (g.c1.beq .b)) - b2i (g.c3.beq .a))
    else 0
  | .fcut_xR1_A c t0 =>
    if g.c0.beq t0 then
      c * (50 * b2i (g.c2.beq .a && g.c3.beq .r && g.e23) * (if !(g.c1.beq .r) then 1 else -1) +
           50 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23 && g.c1.beq .a) -
           2 * b2i (g.c1.beq .a))
    else 0
  | .fcut_xR1_B c t0 =>
    if g.c0.beq t0 then
      c * (50 * b2i (g.c2.beq .b && g.c3.beq .r && g.e23) * (if !(g.c1.beq .r) then 1 else -1) +
           50 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23 && g.c1.beq .b) -
           2 * b2i (g.c1.beq .b))
    else 0
  | .fcut_ARx c t0 =>
    if g.c0.beq t0 then
      c * (50 * b2i (g.c2.beq .a && !g.e02 && g.c3.beq .r && !g.e03 && g.e23) *
              (if g.c1.beq .r && !g.e01 then -1 else 1) +
           50 * b2i (g.c2.beq .r && !g.e02 && g.c3.beq .r && !g.e03 && g.e23 && g.c1.beq .a && !g.e01) -
           2 * b2i (g.c1.beq .a && !g.e01))
    else 0
  | .fcut_BRx c t0 =>
    if g.c0.beq t0 then
      c * (50 * b2i (g.c2.beq .b && !g.e02 && g.c3.beq .r && !g.e03 && g.e23) *
              (if g.c1.beq .r && !g.e01 then -1 else 1) +
           50 * b2i (g.c2.beq .r && !g.e02 && g.c3.beq .r && !g.e03 && g.e23 && g.c1.beq .b && !g.e01) -
           2 * b2i (g.c1.beq .b && !g.e01))
    else 0
  | .hcut_vx0_1 c =>
    if g.c0.beq .b then
      c * (25 * b2i (g.c2.beq .b && g.e03 && g.e23) * (1 - 2 * b2i (g.c1.beq .b)) - b2i g.e03)
    else 0
  | .fcut_10R_A c =>
    c * (200 * b2i (g.c2.beq .a && g.c3.beq .r && g.e23 && g.c0.beq .r) * (1 - 2 * b2i (g.c1.beq .a)) +
         50 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23) * (1 - 2 * b2i (g.c0.beq .a)) * (1 - 2 * b2i (g.c1.beq .a)) -
         8 * b2i (g.c0.beq .r && g.c1.beq .r))
  | .fcut_10R_B c =>
    c * (200 * b2i (g.c2.beq .b && g.c3.beq .r && g.e23 && g.c0.beq .r) * (1 - 2 * b2i (g.c1.beq .b)) +
         50 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23) * (1 - 2 * b2i (g.c0.beq .b)) * (1 - 2 * b2i (g.c1.beq .b)) -
         8 * b2i (g.c0.beq .r && g.c1.beq .r))

private inductive SosItem where
  | q0v (c : ℤ) (w : V16)
  | q2v (c : ℤ) (t0 t1 : C3) (x01 : Bool) (w : V12)
  | q1w_heuv (c : ℤ) (t0 : C3) (w : V6)
  | q1w_d0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_cbu0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_cbv0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_heu0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_hev0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_maxeu0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_maxev0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_mindeg0 (c : ℤ) (t0 : C3) (w : V6)

private def evalSosItem (s : SosItem) (g : R4) : ℤ :=
  match s with
  | .q0v c w =>
    c * evalV16 w g.c0 g.c1 g.e01 * evalV16 w g.c2 g.c3 g.e23
  | .q2v c t0 t1 x01 w =>
    if matchPair g t0 t1 x01 then
      c * evalV12 w g.c2 g.e02 g.e12 * evalV12 w g.c3 g.e03 g.e13
    else 0
  | .q1w_heuv c t0 w =>
    if g.c0.beq t0 then
      c * (if !(g.c3.beq .r) then 1 else -1) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02
    else 0
  | .q1w_d0 c t0 w =>
    if g.c0.beq t0 then
      c * (2 - 5 * b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02
    else 0
  | .q1w_cbu0 c t0 w =>
    if g.c0.beq t0 then
      c * (1 - 2 * b2i (g.c3.beq .a || g.e03)) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02
    else 0
  | .q1w_cbv0 c t0 w =>
    if g.c0.beq t0 then
      c * (1 - 2 * b2i (g.c3.beq .b || g.e03)) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02
    else 0
  | .q1w_heu0 c t0 w =>
    if g.c0.beq t0 then
      c * (if g.c3.beq .a || g.e03 then 1 else -1) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02
    else 0
  | .q1w_hev0 c t0 w =>
    if g.c0.beq t0 then
      c * (if g.c3.beq .b || g.e03 then 1 else -1) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02
    else 0
  | .q1w_maxeu0 c t0 w =>
    if g.c0.beq t0 then
      c * (b2i (g.c3.beq .b) - b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02
    else 0
  | .q1w_maxev0 c t0 w =>
    if g.c0.beq t0 then
      c * (b2i (g.c3.beq .a) - b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02
    else 0
  | .q1w_mindeg0 c t0 w =>
    if g.c0.beq t0 then
      c * (b2i g.e03 - b2i (g.c3.beq .a)) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02
    else 0

private def evalCert (lin : List LinItem) (sos : List SosItem) (g : R4) : ℤ :=
  sos.foldl (fun acc s => acc + evalSosItem s g)
    (lin.foldl (fun acc l => acc + evalLinItem l g) 0)

private structure CertCfg where
  isMinDeg : Bool
  eLoNum : ℤ
  eLoDen : ℤ
  eHiNum : ℤ
  eHiDen : ℤ
  eRLoNum : ℤ
  eRLoDen : ℤ
  degLoNum : ℤ
  degLoDen : ℤ
  degHiNum : ℤ
  degHiDen : ℤ
  duLoNum : ℤ
  duLoDen : ℤ
  duHiNum : ℤ
  duHiDen : ℤ
  abHiNum : ℤ
  abHiDen : ℤ
  abLoUvNum : ℤ
  abLoUvDen : ℤ

private def linValid (cfg : CertCfg) (l : LinItem) : Bool :=
  match l with
  | .deg0_ub c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.degHiNum) && (den == cfg.degHiDen)
  | .deg0_lb c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.degLoNum) && (den == cfg.degLoDen)
  | .degu_ub c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.duHiNum) && (den == cfg.duHiDen)
  | .degu_lb c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.duLoNum) && (den == cfg.duLoDen)
  | .degv_ub c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.degHiNum) && (den == cfg.degHiDen)
  | .ab_ub_uv c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.abHiNum) && (den == cfg.abHiDen)
  | .ab_ub_01 c _ _ _ x01 _ _ num den => isNonnegInt c && x01 && (num == cfg.abHiNum) && (den == cfg.abHiDen)
  | .ab_ub_u0 c t0 _ _ _ _ _ num den => isNonnegInt c && t0.beq .a && (num == cfg.abHiNum) && (den == cfg.abHiDen)
  | .ab_ub_v0 c t0 _ _ _ _ _ num den => isNonnegInt c && t0.beq .b && (num == cfg.abHiNum) && (den == cfg.abHiDen)
  | .ab_lb_uv c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.abLoUvNum) && (den == cfg.abLoUvDen)
  | .mindeg0 c _ _ _ _ _ _ => isNonnegInt c && cfg.isMinDeg
  | .mindegv c _ _ _ _ _ _ => isNonnegInt c && cfg.isMinDeg
  | .maxnbr c t0 _ _ _ _ _ => isNonnegInt c && cfg.isMinDeg && t0.beq .a
  | .maxe_01 c _ _ _ x01 _ _ => isNonnegInt c && !cfg.isMinDeg && x01
  | .maxe_u0 c t0 _ _ _ _ _ => isNonnegInt c && !cfg.isMinDeg && t0.beq .a
  | .maxe_v0 c t0 _ _ _ _ _ => isNonnegInt c && !cfg.isMinDeg && t0.beq .b
  | .cb_u0 c t0 _ _ _ _ _ => isNonnegInt c && !(t0.beq .a)
  | .cb_v0 c t0 _ _ _ _ _ => isNonnegInt c && !(t0.beq .b)
  | .cb_01 c _ _ _ x01 _ _ => isNonnegInt c && !x01
  | .he_uv c _ _ _ _ _ _ => isNonnegInt c
  | .he_u0 c t0 _ _ _ _ _ => isNonnegInt c && t0.beq .a
  | .he_v0 c t0 _ _ _ _ _ => isNonnegInt c && t0.beq .b
  | .he_01 c _ _ _ x01 _ _ => isNonnegInt c && x01
  | .e_ub c _ _ _ num den => isNonnegInt c && (num == cfg.eHiNum) && (den == cfg.eHiDen)
  | .e_lb c _ _ _ num den => isNonnegInt c && (num == cfg.eLoNum) && (den == cfg.eLoDen)
  | .eR_lb c _ _ _ num den => isNonnegInt c && (num == cfg.eRLoNum) && (den == cfg.eRLoDen)
  | .R01 c _ _ x01 => isNonnegInt c && !x01
  | .Ru0 c t0 _ _ => isNonnegInt c && !(t0.beq .a)
  | .Rv0 c t0 _ _ => isNonnegInt c && !(t0.beq .b)
  | .VNa_0 c _ _ _ => isNonnegInt c
  | .comp_A c _ _ _ => isNonnegInt c
  | .eqAB_uv c _ _ _ => isNonnegInt c
  | .eqAB_01 c _ _ x01 => isNonnegInt c && x01
  | .hcut_uv c _ => isNonnegInt c
  | .hcut_vu c _ => isNonnegInt c
  | .fcut_xR1_A c _ => isNonnegInt c
  | .fcut_xR1_B c _ => isNonnegInt c
  | .fcut_ARx c t0 => isNonnegInt c && !(t0.beq .b)
  | .fcut_BRx c t0 => isNonnegInt c && !(t0.beq .a)
  | .hcut_vx0_1 c => isNonnegInt c
  | .fcut_10R_A c => isNonnegInt c
  | .fcut_10R_B c => isNonnegInt c

private def sosValid (cfg : CertCfg) (s : SosItem) : Bool :=
  match s with
  | .q0v c _ => isNonnegInt c
  | .q2v c _ _ _ _ => isNonnegInt c
  | .q1w_heuv c _ _ => isNonnegInt c
  | .q1w_d0 c _ _ => isNonnegInt c
  | .q1w_cbu0 c t0 _ => isNonnegInt c && !(t0.beq .a)
  | .q1w_cbv0 c t0 _ => isNonnegInt c && !(t0.beq .b)
  | .q1w_heu0 c t0 _ => isNonnegInt c && t0.beq .a
  | .q1w_hev0 c t0 _ => isNonnegInt c && t0.beq .b
  | .q1w_maxeu0 c t0 _ => isNonnegInt c && !cfg.isMinDeg && t0.beq .a
  | .q1w_maxev0 c t0 _ => isNonnegInt c && !cfg.isMinDeg && t0.beq .b
  | .q1w_mindeg0 c _ _ => isNonnegInt c && cfg.isMinDeg

private def certValid (cfg : CertCfg) (lin : List LinItem) (sos : List SosItem) : Bool :=
  lin.all (linValid cfg) && sos.all (sosValid cfg)

private structure CertHyp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (cfg : CertCfg) : Prop where
  hn : 0 < Fintype.card V
  hTF : G.CliqueFree 3
  hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2
  hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V
  hCaseB : ∀ x y : V, ¬ G.Adj x y →
    2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V
  hAllHeavy : ∀ x y : V, G.Adj x y →
    Fintype.card V ≤ 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard)
  hVNa : ∀ x : V, 4 * (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard <
    (Fintype.card V - 1 - (G.neighborSet x).ncard) * (Fintype.card V - 2 * (G.neighborSet x).ncard)
  huv : G.Adj u v
  hmode : if cfg.isMinDeg then
      (∀ x : V, (G.neighborSet u).ncard ≤ (G.neighborSet x).ncard) ∧
      (∀ w : V, G.Adj u w → (G.neighborSet w).ncard ≤ (G.neighborSet v).ncard)
    else
      ∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard
  heLo : cfg.eLoNum * (Fintype.card V : ℤ) ^ 2 ≤ cfg.eLoDen * (G.edgeSet.ncard : ℤ)
  heHi : cfg.eHiDen * (G.edgeSet.ncard : ℤ) ≤ cfg.eHiNum * (Fintype.card V : ℤ) ^ 2
  heRLo : cfg.eRLoNum * (Fintype.card V : ℤ) ^ 2 ≤
    cfg.eRLoDen * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ)
  hdegLo : ∀ x : V, cfg.degLoNum * (Fintype.card V : ℤ) ≤ cfg.degLoDen * ((G.neighborSet x).ncard : ℤ)
  hdegHi : ∀ x : V, cfg.degHiDen * ((G.neighborSet x).ncard : ℤ) ≤ cfg.degHiNum * (Fintype.card V : ℤ)
  hduLo : cfg.duLoNum * (Fintype.card V : ℤ) ≤ cfg.duLoDen * ((G.neighborSet u).ncard : ℤ)
  hduHi : cfg.duHiDen * ((G.neighborSet u).ncard : ℤ) ≤ cfg.duHiNum * (Fintype.card V : ℤ)
  habHi : ∀ x y : V, G.Adj x y →
    cfg.abHiDen * (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ≤
      cfg.abHiNum * (Fintype.card V : ℤ)
  habLoUv : cfg.abLoUvNum * (Fintype.card V : ℤ) ≤
    cfg.abLoUvDen * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ))

private lemma vcol_eq_a_iff {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v x : V) : (vcol G u v x).beq .a = true ↔ G.Adj u x := by
  unfold vcol
  by_cases h1 : G.Adj u x
  · simp [h1, C3.beq]
  · by_cases h2 : G.Adj v x <;> simp [h1, h2, C3.beq]

private lemma vcol_eq_b_iff {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) (x : V) :
    (vcol G u v x).beq .b = true ↔ G.Adj v x := by
  unfold vcol
  by_cases h1 : G.Adj u x
  · have h2 : ¬ G.Adj v x := fun h => not_adj_of_cliqueFree_three hTF huv h h1
    simp [h1, h2, C3.beq]
  · by_cases h2 : G.Adj v x <;> simp [h1, h2, C3.beq]

private lemma vcol_eq_r_iff {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v x : V) : (vcol G u v x).beq .r = true ↔ ¬ G.Adj u x ∧ ¬ G.Adj v x := by
  unfold vcol
  by_cases h1 : G.Adj u x
  · simp [h1, C3.beq]
  · by_cases h2 : G.Adj v x <;> simp [h1, h2, C3.beq]

private lemma vcol_ne_r_iff {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v x : V) : (!(vcol G u v x).beq .r) = true ↔ G.Adj u x ∨ G.Adj v x := by
  unfold vcol
  by_cases h1 : G.Adj u x
  · simp [h1, C3.beq]
  · by_cases h2 : G.Adj v x <;> simp [h1, h2, C3.beq]

private lemma sum_b2i_eq_card {V : Type} [Fintype V] (p : V → Bool) :
    (∑ x : V, b2i (p x)) = (#(Finset.univ.filter (fun x => p x = true)) : ℤ) := by
  rw [← sum_ite_int_eq_card (fun x => p x = true)]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases p x <;> simp [b2i]

private lemma sum_b2i_adj {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (∑ z : V, b2i (decide (G.Adj x z))) = ((G.neighborSet x).ncard : ℤ) := by
  rw [ncard_neighborSet_eq_card_filter, sum_b2i_eq_card]
  congr 2; ext z; simp

private lemma sum_b2i_vcol_a {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (∑ z : V, b2i ((vcol G u v z).beq .a)) = ((G.neighborSet u).ncard : ℤ) := by
  rw [ncard_neighborSet_eq_card_filter, sum_b2i_eq_card]
  congr 2; ext z; simp [vcol_eq_a_iff]

private lemma sum_b2i_vcol_b {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    (∑ z : V, b2i ((vcol G u v z).beq .b)) = ((G.neighborSet v).ncard : ℤ) := by
  rw [ncard_neighborSet_eq_card_filter, sum_b2i_eq_card]
  congr 2; ext z; simp [vcol_eq_b_iff hTF huv]

private lemma sum_b2i_or_adj_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (∑ z : V, b2i (decide (G.Adj x z) || decide (G.Adj y z))) =
      ((G.neighborSet x ∪ G.neighborSet y).ncard : ℤ) := by
  rw [sum_b2i_eq_card]
  have hEq : (G.neighborSet x ∪ G.neighborSet y) =
      ((Finset.univ.filter (fun z : V => (decide (G.Adj x z) || decide (G.Adj y z)) = true) : Finset V) : Set V) := by
    ext z; simp [SimpleGraph.mem_neighborSet]
  rw [hEq, Set.ncard_coe_finset]

private lemma sum_b2i_or_adj_of_adj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) {x y : V} (hxy : G.Adj x y) :
    (∑ z : V, b2i (decide (G.Adj x z) || decide (G.Adj y z))) =
      ((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ) := by
  rw [sum_b2i_or_adj_ncard]
  have hdisj : Disjoint (G.neighborSet x) (G.neighborSet y) := by
    rw [Set.disjoint_left]; intro z hzx hzy
    exact not_adj_of_cliqueFree_three hTF hxy hzy hzx
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  push_cast; rfl

private lemma sum_b2i_vcol_ne_r {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    (∑ z : V, b2i (!((vcol G u v z).beq .r))) =
      ((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ) := by
  rw [← sum_b2i_or_adj_of_adj G hTF huv]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : (!((vcol G u v z).beq .r)) = (decide (G.Adj u z) || decide (G.Adj v z)) := by
    apply Bool.eq_iff_iff.mpr
    rw [vcol_ne_r_iff]; simp
  rw [h1]

private lemma dense_subset_edge_lower {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (S : Finset V) (hS : Fintype.card V ≤ 2 * #S) :
    4 * (#S : ℤ) ^ 2 ≤ 25 * (crossEdges G S S : ℤ) := by
  set n := Fintype.card V
  have hS_pos : 0 < #S := by omega
  have hSq_pos : (0 : ℚ) < (#S : ℚ) := by exact_mod_cast hS_pos
  have hnq_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  let w : ℚ := (n : ℚ) / (2 * (#S : ℚ))
  have hw0 : 0 ≤ w := div_nonneg (le_of_lt hnq_pos) (by linarith)
  have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by exact_mod_cast hS)
  let x : V → ℚ := fun v => if v ∈ S then w else 0
  have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by intro v; dsimp only [x]; split_ifs <;> constructor <;> linarith
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => by simp [x, hv])]
    have h1 : ∑ v ∈ S, x v = (#S : ℚ) * w := by
      trans ∑ _v ∈ S, w; · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
      · simp
    rw [h1]; dsimp only [w]; field_simp [ne_of_gt hSq_pos]; linarith
  have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hquad : (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
      w ^ 2 * (crossEdges G S S : ℚ) := by
    have houter : (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
        ∑ a ∈ S, ∑ b ∈ S, if G.Adj a b then w ^ 2 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · exact Finset.sum_congr rfl fun b hb => by simp [x, ha, hb, sq]
        · intro b _ hb; simp [x, hb]
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [x, ha]
    rw [houter, crossEdges_eq_sum_ite]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [hquad] at hedge_gt
  have hclear : (n : ℚ) ^ 2 * (4 * (#S : ℚ) ^ 2) < (n : ℚ) ^ 2 * (25 * (crossEdges G S S : ℚ)) := by
    have hmul : (n : ℚ) ^ 2 * (4 * (#S : ℚ) ^ 2) <
        25 * (w ^ 2 * (crossEdges G S S : ℚ)) * (4 * (#S : ℚ) ^ 2) :=
      mul_lt_mul_of_pos_right hedge_gt (by positivity)
    have hrhs : 25 * (w ^ 2 * (crossEdges G S S : ℚ)) * (4 * (#S : ℚ) ^ 2) =
        (n : ℚ) ^ 2 * (25 * (crossEdges G S S : ℚ)) := by
      dsimp only [w]; field_simp [ne_of_gt hSq_pos]; ring
    linarith
  have hfinal : 4 * (#S : ℚ) ^ 2 ≤ 25 * (crossEdges G S S : ℚ) := by nlinarith
  exact_mod_cast hfinal

private lemma sum_dense_subset_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (p : V → Bool)
    (hS : Fintype.card V ≤ 2 * #(Finset.univ.filter (fun z => p z = true))) :
    0 ≤ ∑ x2 : V, ∑ x3 : V, if p x2 && p x3 then 25 * b2i (decide (G.Adj x2 x3)) - 4 else 0 := by
  let S : Finset V := Finset.univ.filter (fun z => p z = true)
  have hlb := dense_subset_edge_lower G hn hH S hS
  have h1 : (∑ x2 : V, ∑ x3 : V, if p x2 && p x3 then 25 * b2i (decide (G.Adj x2 x3)) - 4 else 0) =
      25 * (crossEdges G S S : ℤ) - 4 * (#S : ℤ) ^ 2 := by
    have hsplit : (∑ x2 : V, ∑ x3 : V, if p x2 && p x3 then 25 * b2i (decide (G.Adj x2 x3)) - 4 else 0) =
        ∑ x2 ∈ S, ∑ x3 ∈ S, (25 * b2i (decide (G.Adj x2 x3)) - 4) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun x2 hx2 => ?_
        have hp2 : p x2 = true := (Finset.mem_filter.mp hx2).2
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · exact Finset.sum_congr rfl fun x3 hx3 => by
            have hp3 : p x3 = true := (Finset.mem_filter.mp hx3).2
            simp [hp2, hp3]
        · intro x3 _ hx3
          have hp3 : p x3 = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hp2, hp3]
      · intro x2 _ hx2
        have hp2 : p x2 = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Finset.sum_eq_zero fun x3 _ => by simp [hp2]
    rw [hsplit]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcr : (∑ x2 ∈ S, ∑ x3 ∈ S, b2i (decide (G.Adj x2 x3))) = (crossEdges G S S : ℤ) := by
      rw [crossEdges_eq_sum_ite]; push_cast
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => ?_
      by_cases h : G.Adj x2 x3 <;> simp [h, b2i]
    rw [hcr]
    simp [Finset.sum_const]; ring
  linarith

private lemma sum_fin4_raw {V : Type} [Fintype V] (h : V → V → V → V → ℤ) :
    (∑ f : Fin 4 → V, h (f 0) (f 1) (f 2) (f 3)) =
      ∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, h x0 x1 x2 x3 := by
  let e4 : (Fin 4 → V) ≃ V × V × V × V :=
    { toFun := fun f => (f 0, f 1, f 2, f 3),
      invFun := fun t i => match i.val with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2,
      left_inv := fun f => by funext i; fin_cases i <;> rfl,
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [Fintype.sum_equiv e4 (fun f => h (f 0) (f 1) (f 2) (f 3))
    (fun t => h t.1 t.2.1 t.2.2.1 t.2.2.2) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

private lemma sum_tri_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : ℤ) (hc : 0 ≤ c) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
    (body : V → V → V → V → ℤ)
    (hbody : ∀ a b d : V,
      matchTri (mkR4 G u v a b d a) t0 t1 t2 x01 x02 x12 = true →
      0 ≤ ∑ x3 : V, body a b d x3) :
    0 ≤ ∑ f : Fin 4 → V,
      if matchTri (ofVerts G u v f) t0 t1 t2 x01 x02 x12 then
        c * body (f 0) (f 1) (f 2) (f 3)
      else 0 := by
  rw [sum_fin4_raw (fun a b d x3 => if matchTri (mkR4 G u v a b d x3) t0 t1 t2 x01 x02 x12 then c * body a b d x3 else 0)]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => ?_
  by_cases hm : matchTri (mkR4 G u v a b d a) t0 t1 t2 x01 x02 x12 = true
  · have hm' : ∀ x3 : V, matchTri (mkR4 G u v a b d x3) t0 t1 t2 x01 x02 x12 = true := fun _ => hm
    simp only [hm', ↓reduceIte]
    rw [← Finset.mul_sum]
    exact mul_nonneg hc (hbody a b d hm)
  · have hm' : ∀ x3 : V, matchTri (mkR4 G u v a b d x3) t0 t1 t2 x01 x02 x12 = false := fun _ =>
      Bool.eq_false_iff.mpr hm
    simp [hm']

private lemma sum_pair_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : ℤ) (hc : 0 ≤ c) (t0 t1 : C3) (x01 : Bool)
    (body : V → V → V → V → ℤ)
    (hbody : ∀ a b : V,
      matchPair (mkR4 G u v a b a a) t0 t1 x01 = true →
      0 ≤ ∑ x2 : V, ∑ x3 : V, body a b x2 x3) :
    0 ≤ ∑ f : Fin 4 → V,
      if matchPair (ofVerts G u v f) t0 t1 x01 then
        c * body (f 0) (f 1) (f 2) (f 3)
      else 0 := by
  rw [sum_fin4_raw (fun a b x2 x3 => if matchPair (mkR4 G u v a b x2 x3) t0 t1 x01 then c * body a b x2 x3 else 0)]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  by_cases hm : matchPair (mkR4 G u v a b a a) t0 t1 x01 = true
  · have hm' : ∀ x2 x3 : V, matchPair (mkR4 G u v a b x2 x3) t0 t1 x01 = true := fun _ _ => hm
    simp only [hm', ↓reduceIte]
    simp_rw [← Finset.mul_sum]
    exact mul_nonneg hc (hbody a b hm)
  · have hm' : ∀ x2 x3 : V, matchPair (mkR4 G u v a b x2 x3) t0 t1 x01 = false := fun _ _ =>
      Bool.eq_false_iff.mpr hm
    simp [hm']

private lemma sum_c0_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : ℤ) (hc : 0 ≤ c) (t0 : C3)
    (body : V → V → V → V → ℤ)
    (hbody : ∀ a : V, (vcol G u v a).beq t0 = true →
      0 ≤ ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, body a x1 x2 x3) :
    0 ≤ ∑ f : Fin 4 → V,
      if (ofVerts G u v f).c0.beq t0 then
        c * body (f 0) (f 1) (f 2) (f 3)
      else 0 := by
  rw [sum_fin4_raw (fun a x1 x2 x3 => if (mkR4 G u v a x1 x2 x3).c0.beq t0 then c * body a x1 x2 x3 else 0)]
  refine Finset.sum_nonneg fun a _ => ?_
  by_cases hm : (vcol G u v a).beq t0 = true
  · simp only [mkR4, hm, ↓reduceIte]
    simp_rw [← Finset.mul_sum]
    exact mul_nonneg hc (hbody a hm)
  · have hmf : (vcol G u v a).beq t0 = false := Bool.eq_false_iff.mpr hm
    simp [mkR4, hmf]

private lemma sum_q1w_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : ℤ) (hc : 0 ≤ c) (t0 : C3) (w : V6)
    (wt : V → V → ℤ)
    (hwt : ∀ a : V, (vcol G u v a).beq t0 = true → 0 ≤ ∑ x3 : V, wt a x3) :
    0 ≤ ∑ f : Fin 4 → V,
      if (ofVerts G u v f).c0.beq t0 then
        c * wt (f 0) (f 3) *
          evalV6 w (vcol G u v (f 1)) (decide (G.Adj (f 0) (f 1))) *
          evalV6 w (vcol G u v (f 2)) (decide (G.Adj (f 0) (f 2)))
      else 0 := by
  rw [sum_fin4_raw (fun a x1 x2 x3 => if (mkR4 G u v a x1 x2 x3).c0.beq t0 then c * wt a x3 * evalV6 w (vcol G u v x1) (decide (G.Adj a x1)) * evalV6 w (vcol G u v x2) (decide (G.Adj a x2)) else 0)]
  refine Finset.sum_nonneg fun a _ => ?_
  by_cases hm : (vcol G u v a).beq t0 = true
  · simp only [mkR4, hm, ↓reduceIte]
    let g : V → ℤ := fun z => evalV6 w (vcol G u v z) (decide (G.Adj a z))
    have hfac : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, c * wt a x3 * g x1 * g x2) =
        c * (∑ x3 : V, wt a x3) * ((∑ x1 : V, g x1) * (∑ x2 : V, g x2)) := by
      have h1 : ∀ x1 x2 : V, (∑ x3 : V, c * wt a x3 * g x1 * g x2) =
          c * (∑ x3 : V, wt a x3) * g x1 * g x2 := fun x1 x2 => by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      simp_rw [h1, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    change 0 ≤ ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, c * wt a x3 * g x1 * g x2
    rw [hfac]
    exact mul_nonneg (mul_nonneg hc (hwt a hm)) (mul_self_nonneg _)
  · have hmf : (vcol G u v a).beq t0 = false := Bool.eq_false_iff.mpr hm
    simp [mkR4, hmf]

private lemma sum_fcut_xR1_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (pA pR : V → Bool)
    (hdisj : ∀ z : V, !(pA z && pR z) = true)
    (hA : ∀ x y : V, pA x = true → pA y = true → ¬ G.Adj x y)
    (hR_le : 2 * #(Finset.univ.filter (fun z => pR z = true)) ≤ Fintype.card V)
    (hcov : Fintype.card V ≤
      2 * (#(Finset.univ.filter (fun z => pA z = true)) +
           #(Finset.univ.filter (fun z => pR z = true)))) :
    0 ≤ ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
      (50 * b2i (pA x2 && pR x3 && decide (G.Adj x2 x3)) * (if pR x1 then (-1 : ℤ) else 1) +
       50 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3) && pA x1) -
       2 * b2i (pA x1)) := by
  set n := Fintype.card V
  let A : Finset V := Finset.univ.filter (fun z => pA z = true)
  let R : Finset V := Finset.univ.filter (fun z => pR z = true)
  have hdisjAR : Disjoint A R := by
    rw [Finset.disjoint_left]; intro z hzA hzR
    have h1 := (Finset.mem_filter.mp hzA).2
    have h2 := (Finset.mem_filter.mp hzR).2
    have h3 := hdisj z; simp [h1, h2] at h3
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy =>
    hA x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hineq := fcut_xR1_ineq G hH A R hdisjAR hAind hR_le hcov
  have hsum1 : (∑ x1 : V, (if pR x1 then (-1 : ℤ) else 1)) = (n : ℤ) - 2 * (#R : ℤ) := by
    have h : (∑ x1 : V, (if pR x1 then (-1 : ℤ) else 1)) =
        (∑ _x1 : V, (1 : ℤ)) - 2 * (∑ x1 : V, b2i (pR x1)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      cases pR z <;> simp [b2i]
    rw [h, sum_b2i_eq_card]; simp [n, R]
  have hsumA : (∑ x1 : V, b2i (pA x1)) = (#A : ℤ) := sum_b2i_eq_card pA
  have hcrAR : (∑ x2 : V, ∑ x3 : V, b2i (pA x2 && pR x3 && decide (G.Adj x2 x3))) =
      (crossEdges G A R : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : pA x2 = true := (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : pR x3 = true := (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : pR x3 = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : pA x2 = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  have hcrRR : (∑ x2 : V, ∑ x3 : V, b2i (pR x2 && pR x3 && decide (G.Adj x2 x3))) =
      (crossEdges G R R : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ R)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : pR x2 = true := (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : pR x3 = true := (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : pR x3 = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : pR x2 = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  have htot : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
        (50 * b2i (pA x2 && pR x3 && decide (G.Adj x2 x3)) * (if pR x1 then (-1 : ℤ) else 1) +
         50 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3) && pA x1) -
         2 * b2i (pA x1))) =
      50 * (crossEdges G A R : ℤ) * ((n : ℤ) - 2 * (#R : ℤ)) +
      50 * (crossEdges G R R : ℤ) * (#A : ℤ) -
      2 * (#A : ℤ) * (n : ℤ) ^ 2 := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ht1 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          50 * b2i (pA x2 && pR x3 && decide (G.Adj x2 x3)) * (if pR x1 then (-1 : ℤ) else 1)) =
        50 * (crossEdges G A R : ℤ) * ((n : ℤ) - 2 * (#R : ℤ)) := by
      have h1 : ∀ x1 : V, (∑ x2 : V, ∑ x3 : V,
            50 * b2i (pA x2 && pR x3 && decide (G.Adj x2 x3)) * (if pR x1 then (-1 : ℤ) else 1)) =
          (50 * (crossEdges G A R : ℤ)) * (if pR x1 then (-1 : ℤ) else 1) := fun x1 => by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [hcrAR]
      simp_rw [h1]; rw [← Finset.mul_sum, hsum1]
    have ht2 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          50 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3) && pA x1)) =
        50 * (crossEdges G R R : ℤ) * (#A : ℤ) := by
      have hmul : ∀ x1 x2 x3 : V,
          50 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3) && pA x1) =
          (50 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3))) * b2i (pA x1) := fun x1 x2 x3 => by
        cases pR x2 <;> cases pR x3 <;> cases decide (G.Adj x2 x3) <;> cases pA x1 <;> simp [b2i]
      have h1 : ∀ x1 : V, (∑ x2 : V, ∑ x3 : V,
            50 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3) && pA x1)) =
          (50 * (crossEdges G R R : ℤ)) * b2i (pA x1) := fun x1 => by
        simp_rw [hmul, ← Finset.sum_mul, ← Finset.mul_sum]; rw [hcrRR]
      simp_rw [h1]; rw [← Finset.mul_sum, hsumA]
    have ht3 : (∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V, 2 * b2i (pA x1)) = 2 * (#A : ℤ) * (n : ℤ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsumA]; ring
    rw [ht1, ht2, ht3]
  linarith

private lemma sum_fcut_10R_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (pA pR : V → Bool)
    (hdisj : ∀ z : V, !(pA z && pR z) = true)
    (hA : ∀ x y : V, pA x = true → pA y = true → ¬ G.Adj x y)
    (hA_lt : 2 * #(Finset.univ.filter (fun z => pA z = true)) < Fintype.card V)
    (hcov : Fintype.card V ≤
      2 * (#(Finset.univ.filter (fun z => pA z = true)) +
           #(Finset.univ.filter (fun z => pR z = true)))) :
    0 ≤ ∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
      (200 * b2i (pA x2 && pR x3 && decide (G.Adj x2 x3) && pR x0) * (1 - 2 * b2i (pA x1)) +
       50 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (pA x0)) * (1 - 2 * b2i (pA x1)) -
       8 * b2i (pR x0 && pR x1)) := by
  set n := Fintype.card V
  let A : Finset V := Finset.univ.filter (fun z => pA z = true)
  let R : Finset V := Finset.univ.filter (fun z => pR z = true)
  have hdisjAR : Disjoint A R := by
    rw [Finset.disjoint_left]; intro z hzA hzR
    have h1 := (Finset.mem_filter.mp hzA).2
    have h2 := (Finset.mem_filter.mp hzR).2
    have h3 := hdisj z; simp [h1, h2] at h3
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy =>
    hA x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hineq := fcut_10R_ineq G hH A R hdisjAR hAind hA_lt hcov
  have hsum1A : (∑ z : V, (1 - 2 * b2i (pA z))) = (n : ℤ) - 2 * (#A : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_eq_card]; simp [n, A]
  have hsumR : (∑ z : V, b2i (pR z)) = (#R : ℤ) := sum_b2i_eq_card pR
  have hcrAR : (∑ x2 : V, ∑ x3 : V, b2i (pA x2 && pR x3 && decide (G.Adj x2 x3))) =
      (crossEdges G A R : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : pA x2 = true := (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : pR x3 = true := (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : pR x3 = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : pA x2 = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  have hcrRR : (∑ x2 : V, ∑ x3 : V, b2i (pR x2 && pR x3 && decide (G.Adj x2 x3))) =
      (crossEdges G R R : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ R)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : pR x2 = true := (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : pR x3 = true := (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : pR x3 = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : pR x2 = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have ht1 : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
        200 * b2i (pA x2 && pR x3 && decide (G.Adj x2 x3) && pR x0) * (1 - 2 * b2i (pA x1))) =
      200 * (crossEdges G A R : ℤ) * (#R : ℤ) * ((n : ℤ) - 2 * (#A : ℤ)) := by
    have hm : ∀ x0 x1 x2 x3 : V,
        200 * b2i (pA x2 && pR x3 && decide (G.Adj x2 x3) && pR x0) * (1 - 2 * b2i (pA x1)) =
        b2i (pR x0) * ((1 - 2 * b2i (pA x1)) * (200 * b2i (pA x2 && pR x3 && decide (G.Adj x2 x3)))) :=
      fun x0 x1 x2 x3 => by
        cases pA x2 <;> cases pR x3 <;> cases decide (G.Adj x2 x3) <;> cases pR x0 <;> (simp [b2i]; try ring)
    have h1 : ∀ x0 x1 : V, (∑ x2 : V, ∑ x3 : V,
          200 * b2i (pA x2 && pR x3 && decide (G.Adj x2 x3) && pR x0) * (1 - 2 * b2i (pA x1))) =
        b2i (pR x0) * ((1 - 2 * b2i (pA x1)) * (200 * (crossEdges G A R : ℤ))) := fun x0 x1 => by
      simp_rw [hm, ← Finset.mul_sum]; rw [hcrAR]
    have h2 : ∀ x0 : V, (∑ x1 : V, b2i (pR x0) * ((1 - 2 * b2i (pA x1)) * (200 * (crossEdges G A R : ℤ)))) =
        b2i (pR x0) * (((n : ℤ) - 2 * (#A : ℤ)) * (200 * (crossEdges G A R : ℤ))) := fun x0 => by
      rw [← Finset.mul_sum, ← Finset.sum_mul, hsum1A]
    simp_rw [h1, h2]; rw [← Finset.sum_mul, hsumR]; ring
  have ht2 : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
        50 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (pA x0)) * (1 - 2 * b2i (pA x1))) =
      50 * (crossEdges G R R : ℤ) * ((n : ℤ) - 2 * (#A : ℤ)) ^ 2 := by
    have hm : ∀ x0 x1 x2 x3 : V,
        50 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (pA x0)) * (1 - 2 * b2i (pA x1)) =
        (1 - 2 * b2i (pA x0)) * ((1 - 2 * b2i (pA x1)) * (50 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3)))) :=
      fun _ _ _ _ => by ring
    have h1 : ∀ x0 x1 : V, (∑ x2 : V, ∑ x3 : V,
          50 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (pA x0)) * (1 - 2 * b2i (pA x1))) =
        (1 - 2 * b2i (pA x0)) * ((1 - 2 * b2i (pA x1)) * (50 * (crossEdges G R R : ℤ))) := fun x0 x1 => by
      simp_rw [hm, ← Finset.mul_sum]; rw [hcrRR]
    have h2 : ∀ x0 : V, (∑ x1 : V, (1 - 2 * b2i (pA x0)) * ((1 - 2 * b2i (pA x1)) * (50 * (crossEdges G R R : ℤ)))) =
        (1 - 2 * b2i (pA x0)) * (((n : ℤ) - 2 * (#A : ℤ)) * (50 * (crossEdges G R R : ℤ))) := fun x0 => by
      rw [← Finset.mul_sum, ← Finset.sum_mul, hsum1A]
    simp_rw [h1, h2]; rw [← Finset.sum_mul, hsum1A]; ring
  have ht3 : (∑ x0 : V, ∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V, 8 * b2i (pR x0 && pR x1)) =
      8 * (#R : ℤ) ^ 2 * (n : ℤ) ^ 2 := by
    have hm : ∀ x0 x1 : V, 8 * b2i (pR x0 && pR x1) = 8 * b2i (pR x0) * b2i (pR x1) := fun x0 x1 => by
      cases pR x0 <;> cases pR x1 <;> simp [b2i]
    have h3 : (∑ x0 : V, ∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V, 8 * b2i (pR x0 && pR x1)) =
        ∑ x0 : V, ∑ x1 : V, (n : ℤ) * ((n : ℤ) * (8 * b2i (pR x0) * b2i (pR x1))) := by
      refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm, n]
    rw [h3]
    have h4 : ∀ x0 : V, (∑ x1 : V, (n : ℤ) * ((n : ℤ) * (8 * b2i (pR x0) * b2i (pR x1)))) =
        (n : ℤ) * ((n : ℤ) * (8 * b2i (pR x0) * (#R : ℤ))) := fun x0 => by
      simp_rw [← Finset.mul_sum]; rw [hsumR]
    simp_rw [h4]
    have h5 : (∑ x0 : V, (n : ℤ) * ((n : ℤ) * (8 * b2i (pR x0) * (#R : ℤ)))) =
        8 * (#R : ℤ) * (n : ℤ) ^ 2 * (∑ x0 : V, b2i (pR x0)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x0 _ => by ring
    rw [h5, hsumR]; ring
  rw [ht1, ht2, ht3]; linarith

private lemma sum_hcut_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (x y : V) (hxy : G.Adj x y)
    (hcov : Fintype.card V ≤ 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard))
    (px py : V → Bool)
    (hpx : ∀ z, px z = true ↔ G.Adj x z)
    (hpy : ∀ z, py z = true ↔ G.Adj y z) :
    0 ≤ ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
      (25 * b2i (px x2 && py x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (px x1)) - b2i (py x3)) := by
  set n := Fintype.card V
  have hcut := heavy_edge_bipartite_cut_le G hTF hH hα x y hxy hcov
  have hdx : (∑ z : V, b2i (px z)) = ((G.neighborSet x).ncard : ℤ) := by
    rw [← sum_b2i_adj G x]; refine Finset.sum_congr rfl fun z _ => ?_
    have : px z = decide (G.Adj x z) := Bool.eq_iff_iff.mpr (by simp [hpx])
    rw [this]
  have hdy : (∑ z : V, b2i (py z)) = ((G.neighborSet y).ncard : ℤ) := by
    rw [← sum_b2i_adj G y]; refine Finset.sum_congr rfl fun z _ => ?_
    have : py z = decide (G.Adj y z) := Bool.eq_iff_iff.mpr (by simp [hpy])
    rw [this]
  have hsum1 : (∑ x1 : V, (1 - 2 * b2i (px x1))) = (n : ℤ) - 2 * ((G.neighborSet x).ncard : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdx]; simp [n]
  let Nx : Finset V := Finset.univ.filter (G.Adj x)
  let Ny : Finset V := Finset.univ.filter (G.Adj y)
  have hcr : (∑ x2 : V, ∑ x3 : V, b2i (px x2 && py x3 && decide (G.Adj x2 x3))) =
      (crossEdges G Nx Ny : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ Nx)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : px x2 = true := (hpx x2).mpr (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.subset_univ Ny)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : py x3 = true := (hpy x3).mpr (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : py x3 = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpy x3).mp h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : px x2 = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpx x2).mp h⟩)
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  simp_rw [Finset.sum_sub_distrib]
  have ht1 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
        25 * b2i (px x2 && py x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (px x1))) =
      25 * (crossEdges G Nx Ny : ℤ) * ((n : ℤ) - 2 * ((G.neighborSet x).ncard : ℤ)) := by
    have h1 : ∀ x1 : V, (∑ x2 : V, ∑ x3 : V,
          25 * b2i (px x2 && py x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (px x1))) =
        (25 * (crossEdges G Nx Ny : ℤ)) * (1 - 2 * b2i (px x1)) := fun x1 => by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [hcr]
    simp_rw [h1]; rw [← Finset.mul_sum, hsum1]
  have ht2 : (∑ _x1 : V, ∑ _x2 : V, ∑ x3 : V, b2i (py x3)) =
      (n : ℤ) ^ 2 * ((G.neighborSet y).ncard : ℤ) := by
    simp only [hdy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [ht1, ht2]
  have hdx_lt : 2 * (G.neighborSet x).ncard ≤ n := by
    have := deg_lt_two_fifths_of_alpha G hTF hα x; omega
  have hcut_z : (n : ℤ) ^ 2 * ((G.neighborSet y).ncard : ℤ) <
      25 * (crossEdges G Nx Ny : ℤ) * ((n : ℤ) - 2 * ((G.neighborSet x).ncard : ℤ)) := by
    have hsub : ((n - 2 * (G.neighborSet x).ncard : ℕ) : ℤ) = (n : ℤ) - 2 * ((G.neighborSet x).ncard : ℤ) := by
      omega
    rw [← hsub]
    exact_mod_cast hcut
  linarith

private lemma sum_eqAB_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (x y : V) (hxy : G.Adj x y)
    (hcov : Fintype.card V ≤ 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard))
    (px py pxy : V → Bool)
    (hpx : ∀ z, px z = true ↔ G.Adj x z)
    (hpy : ∀ z, py z = true ↔ G.Adj y z)
    (hpxy : ∀ z, pxy z = true ↔ G.Adj x z ∨ G.Adj y z) :
    0 ≤ ∑ x2 : V, ∑ x3 : V,
      (25 * b2i (px x2 && py x3 && decide (G.Adj x2 x3)) - 2 * b2i (pxy x2 && pxy x3)) := by
  have heq := heavy_edge_eqAB_cut G hTF hn hH x y hxy hcov
  let Nx : Finset V := Finset.univ.filter (G.Adj x)
  let Ny : Finset V := Finset.univ.filter (G.Adj y)
  have hcr : (∑ x2 : V, ∑ x3 : V, b2i (px x2 && py x3 && decide (G.Adj x2 x3))) =
      (crossEdges G Nx Ny : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ Nx)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : px x2 = true := (hpx x2).mpr (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.subset_univ Ny)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : py x3 = true := (hpy x3).mpr (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : py x3 = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpy x3).mp h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : px x2 = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpx x2).mp h⟩)
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  have hsum_xy : (∑ z : V, b2i (pxy z)) = ((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ) := by
    rw [← sum_b2i_or_adj_of_adj G hTF hxy]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : pxy z = (decide (G.Adj x z) || decide (G.Adj y z)) := Bool.eq_iff_iff.mpr (by simp [hpxy])
    rw [this]
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcr]
  have ht2 : (∑ x2 : V, ∑ x3 : V, b2i (pxy x2 && pxy x3)) =
      (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ^ 2 := by
    have hm : ∀ x2 x3 : V, b2i (pxy x2 && pxy x3) = b2i (pxy x2) * b2i (pxy x3) := fun x2 x3 => by
      cases pxy x2 <;> cases pxy x3 <;> simp [b2i]
    simp_rw [hm, ← Finset.mul_sum, hsum_xy, ← Finset.sum_mul, hsum_xy]; ring
  rw [ht2]
  have heq_z : 2 * (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ^ 2 <
      25 * (crossEdges G Nx Ny : ℤ) := by exact_mod_cast heq
  linarith

set_option maxHeartbeats 1600000 in
private lemma sum_linItem_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (cfg : CertCfg) (H : CertHyp G u v cfg)
    (l : LinItem) (hv : linValid cfg l = true) :
    0 ≤ ∑ f : Fin 4 → V, evalLinItem l (ofVerts G u v f) := by
  set n := Fintype.card V
  have hdu_lt : 5 * (G.neighborSet u).ncard < 2 * n := deg_lt_two_fifths_of_alpha G H.hTF H.hα u
  have hdv_lt : 5 * (G.neighborSet v).ncard < 2 * n := deg_lt_two_fifths_of_alpha G H.hTF H.hα v
  have hR_card : #(Finset.univ.filter (fun z : V => (vcol G u v z).beq .r = true)) =
      n - ((G.neighborSet u).ncard + (G.neighborSet v).ncard) := by
    have hsum : (∑ z : V, b2i ((vcol G u v z).beq .r)) + (∑ z : V, b2i (!((vcol G u v z).beq .r))) = (n : ℤ) := by
      rw [← Finset.sum_add_distrib]
      trans ∑ _z : V, (1 : ℤ)
      · refine Finset.sum_congr rfl fun z _ => ?_; cases (vcol G u v z).beq .r <;> simp [b2i]
      · simp [n]
    rw [sum_b2i_eq_card, sum_b2i_vcol_ne_r G H.hTF H.huv] at hsum
    omega
  have hR_le : 2 * #(Finset.univ.filter (fun z : V => (vcol G u v z).beq .r = true)) ≤ n := by
    have := H.hAllHeavy u v H.huv; omega
  have hNu_card : #(Finset.univ.filter (fun z : V => (vcol G u v z).beq .a = true)) = (G.neighborSet u).ncard := by
    have h := sum_b2i_vcol_a G u v; rw [sum_b2i_eq_card] at h; omega
  have hNv_card : #(Finset.univ.filter (fun z : V => (vcol G u v z).beq .b = true)) = (G.neighborSet v).ncard := by
    have h := sum_b2i_vcol_b G H.hTF H.huv; rw [sum_b2i_eq_card] at h; omega
  cases l with
  | deg0_ub c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => cfg.degHiNum - cfg.degHiDen * b2i (decide (G.Adj x0 x3))) ?_
    · intro a _ _ _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_adj]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.hdegHi a; linarith
  | deg0_lb c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => cfg.degLoDen * b2i (decide (G.Adj x0 x3)) - cfg.degLoNum) ?_
    · intro a _ _ _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_adj]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.hdegLo a; linarith
  | degu_ub c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ x3 => cfg.duHiNum - cfg.duHiDen * b2i ((vcol G u v x3).beq .a)) ?_
    · intro _ _ _ _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_a]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.hduHi; linarith
  | degu_lb c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ x3 => cfg.duLoDen * b2i ((vcol G u v x3).beq .a) - cfg.duLoNum) ?_
    · intro _ _ _ _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_a]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.hduLo; linarith
  | degv_ub c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ x3 => cfg.degHiNum - cfg.degHiDen * b2i ((vcol G u v x3).beq .b)) ?_
    · intro _ _ _ _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_b G H.hTF H.huv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.hdegHi v; linarith
  | ab_ub_uv c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ x3 => cfg.abHiNum - cfg.abHiDen * b2i (!((vcol G u v x3).beq .r))) ?_
    · intro _ _ _ _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_ne_r G H.hTF H.huv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.habHi u v H.huv; linarith
  | ab_ub_01 c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨hc, rfl⟩, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 true x02 x12
      (fun x0 x1 _ x3 => cfg.abHiNum - cfg.abHiDen * b2i ((decide (G.Adj x0 x3)) || (decide (G.Adj x1 x3)))) ?_
    · intro a b _ hm
      simp only [matchTri, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_true_eq] at hm
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_of_adj G H.hTF hm.1.1.2]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.habHi a b hm.1.1.2; linarith
  | ab_ub_u0 c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq, C3.beq_eq_true] at hv
    obtain ⟨⟨⟨hc, rfl⟩, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) .a t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => cfg.abHiNum - cfg.abHiDen * b2i ((vcol G u v x3).beq .a || (decide (G.Adj x0 x3)))) ?_
    · intro a _ _ hm
      simp only [matchTri, mkR4, Bool.and_eq_true] at hm
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp hm.1.1.1.1.1
      have hconv : (∑ z : V, b2i ((vcol G u v z).beq .a || decide (G.Adj a z))) =
          ((G.neighborSet u).ncard : ℤ) + ((G.neighborSet a).ncard : ℤ) := by
        rw [← sum_b2i_or_adj_of_adj G H.hTF hua]
        refine Finset.sum_congr rfl fun z _ => ?_
        have : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
        rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hconv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.habHi u a hua; linarith
  | ab_ub_v0 c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq, C3.beq_eq_true] at hv
    obtain ⟨⟨⟨hc, rfl⟩, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) .b t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => cfg.abHiNum - cfg.abHiDen * b2i ((vcol G u v x3).beq .b || (decide (G.Adj x0 x3)))) ?_
    · intro a _ _ hm
      simp only [matchTri, mkR4, Bool.and_eq_true] at hm
      have hva : G.Adj v a := (vcol_eq_b_iff H.hTF H.huv a).mp hm.1.1.1.1.1
      have hconv : (∑ z : V, b2i ((vcol G u v z).beq .b || decide (G.Adj a z))) =
          ((G.neighborSet v).ncard : ℤ) + ((G.neighborSet a).ncard : ℤ) := by
        rw [← sum_b2i_or_adj_of_adj G H.hTF hva]
        refine Finset.sum_congr rfl fun z _ => ?_
        have : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
        rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hconv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.habHi v a hva; linarith
  | ab_lb_uv c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ x3 => cfg.abLoUvDen * b2i (!((vcol G u v x3).beq .r)) - cfg.abLoUvNum) ?_
    · intro _ _ _ _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_ne_r G H.hTF H.huv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.habLoUv; linarith
  | mindeg0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => b2i (decide (G.Adj x0 x3)) - b2i ((vcol G u v x3).beq .a)) ?_
    · intro a _ _ _
      rw [Finset.sum_sub_distrib, sum_b2i_adj, sum_b2i_vcol_a]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.1 a)
  | mindegv c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ x3 => b2i ((vcol G u v x3).beq .b) - b2i ((vcol G u v x3).beq .a)) ?_
    · intro _ _ _ _
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_vcol_a]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.1 v)
  | maxnbr c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, C3.beq_eq_true] at hv
    obtain ⟨⟨hc, hmd⟩, rfl⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) .a t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => b2i ((vcol G u v x3).beq .b) - b2i (decide (G.Adj x0 x3))) ?_
    · intro a _ _ ha
      simp only [matchTri, mkR4, Bool.and_eq_true] at ha
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp ha.1.1.1.1.1
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_adj]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.2 a hua)
  | maxe_01 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, rfl⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 true x02 x12
      (fun x0 x1 _ x3 => b2i (!((vcol G u v x3).beq .r)) - b2i ((decide (G.Adj x0 x3)) || (decide (G.Adj x1 x3)))) ?_
    · intro a b _ hab
      simp only [matchTri, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_true_eq] at hab
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_ne_r G H.hTF H.huv, sum_b2i_or_adj_of_adj G H.hTF hab.1.1.2]
      have := hm a b hab.1.1.2
      omega
  | maxe_u0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true', C3.beq_eq_true] at hv
    obtain ⟨⟨hc, hmd⟩, rfl⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) .a t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => b2i ((vcol G u v x3).beq .b) - b2i (decide (G.Adj x0 x3))) ?_
    · intro a _ _ ha
      simp only [matchTri, mkR4, Bool.and_eq_true] at ha
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp ha.1.1.1.1.1
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_adj]
      have := hm u a hua; omega
  | maxe_v0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true', C3.beq_eq_true] at hv
    obtain ⟨⟨hc, hmd⟩, rfl⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) .b t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => b2i ((vcol G u v x3).beq .a) - b2i (decide (G.Adj x0 x3))) ?_
    · intro a _ _ ha
      simp only [matchTri, mkR4, Bool.and_eq_true] at ha
      have hva : G.Adj v a := (vcol_eq_b_iff H.hTF H.huv a).mp ha.1.1.1.1.1
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_a, sum_b2i_adj]
      have := hm v a hva; omega
  | cb_u0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => 1 - 2 * b2i ((vcol G u v x3).beq .a || (decide (G.Adj x0 x3)))) ?_
    · intro a _ _ ha
      simp only [matchTri, mkR4, Bool.and_eq_true, C3.beq_eq_true] at ha
      have hnua : ¬ G.Adj u a := fun h => by
        have h1 : (vcol G u v a).beq .a = true := (vcol_eq_a_iff u v a).mpr h
        rw [ha.1.1.1.1.1] at h1; rw [ht0] at h1; exact Bool.false_ne_true h1
      have hconv : (∑ z : V, b2i ((vcol G u v z).beq .a || decide (G.Adj a z))) =
          ((G.neighborSet u ∪ G.neighborSet a).ncard : ℤ) := by
        rw [← sum_b2i_or_adj_ncard G u a]
        refine Finset.sum_congr rfl fun z _ => ?_
        have : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
        rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hconv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.hCaseB u a hnua; omega
  | cb_v0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => 1 - 2 * b2i ((vcol G u v x3).beq .b || (decide (G.Adj x0 x3)))) ?_
    · intro a _ _ ha
      simp only [matchTri, mkR4, Bool.and_eq_true, C3.beq_eq_true] at ha
      have hnva : ¬ G.Adj v a := fun h => by
        have h1 : (vcol G u v a).beq .b = true := (vcol_eq_b_iff H.hTF H.huv a).mpr h
        rw [ha.1.1.1.1.1] at h1; rw [ht0] at h1; exact Bool.false_ne_true h1
      have hconv : (∑ z : V, b2i ((vcol G u v z).beq .b || decide (G.Adj a z))) =
          ((G.neighborSet v ∪ G.neighborSet a).ncard : ℤ) := by
        rw [← sum_b2i_or_adj_ncard G v a]
        refine Finset.sum_congr rfl fun z _ => ?_
        have : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
        rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hconv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.hCaseB v a hnva; omega
  | cb_01 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 false x02 x12
      (fun x0 x1 _ x3 => 1 - 2 * b2i ((decide (G.Adj x0 x3)) || (decide (G.Adj x1 x3)))) ?_
    · intro a b _ hab
      simp only [matchTri, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_false_iff_not] at hab
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_ncard]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.hCaseB a b hab.1.1.2; omega
  | he_uv c t0 t1 t2 x01 x02 x12 =>
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 t2 x01 x02 x12
      (fun _ _ _ x3 => if !((vcol G u v x3).beq .r) then 1 else -1) ?_
    · intro _ _ _ _
      have hrew : (∑ z : V, (if !((vcol G u v z).beq .r) then (1 : ℤ) else -1)) =
          2 * (∑ z : V, b2i (!((vcol G u v z).beq .r))) - (n : ℤ) := by
        have h1 : ∀ z : V, (if !((vcol G u v z).beq .r) then (1 : ℤ) else -1) =
            2 * b2i (!((vcol G u v z).beq .r)) - 1 := fun z => by cases (vcol G u v z).beq .r <;> simp [b2i]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [n]
      rw [hrew, sum_b2i_vcol_ne_r G H.hTF H.huv]
      have := H.hAllHeavy u v H.huv; omega
  | he_u0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, C3.beq_eq_true] at hv
    obtain ⟨hc, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) .a t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => if (vcol G u v x3).beq .a || (decide (G.Adj x0 x3)) then 1 else -1) ?_
    · intro a _ _ ha
      simp only [matchTri, mkR4, Bool.and_eq_true] at ha
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp ha.1.1.1.1.1
      have hrew : (∑ z : V, (if (vcol G u v z).beq .a || decide (G.Adj a z) then (1 : ℤ) else -1)) =
          2 * (∑ z : V, b2i (decide (G.Adj u z) || decide (G.Adj a z))) - (n : ℤ) := by
        have h1 : ∀ z : V, (if (vcol G u v z).beq .a || decide (G.Adj a z) then (1 : ℤ) else -1) =
            2 * b2i (decide (G.Adj u z) || decide (G.Adj a z)) - 1 := fun z => by
          have : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
          rw [this]; cases decide (G.Adj u z) <;> cases decide (G.Adj a z) <;> simp [b2i]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [n]
      rw [hrew, sum_b2i_or_adj_of_adj G H.hTF hua]
      have := H.hAllHeavy u a hua; omega
  | he_v0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, C3.beq_eq_true] at hv
    obtain ⟨hc, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) .b t1 t2 x01 x02 x12
      (fun x0 _ _ x3 => if (vcol G u v x3).beq .b || (decide (G.Adj x0 x3)) then 1 else -1) ?_
    · intro a _ _ ha
      simp only [matchTri, mkR4, Bool.and_eq_true] at ha
      have hva : G.Adj v a := (vcol_eq_b_iff H.hTF H.huv a).mp ha.1.1.1.1.1
      have hrew : (∑ z : V, (if (vcol G u v z).beq .b || decide (G.Adj a z) then (1 : ℤ) else -1)) =
          2 * (∑ z : V, b2i (decide (G.Adj v z) || decide (G.Adj a z))) - (n : ℤ) := by
        have h1 : ∀ z : V, (if (vcol G u v z).beq .b || decide (G.Adj a z) then (1 : ℤ) else -1) =
            2 * b2i (decide (G.Adj v z) || decide (G.Adj a z)) - 1 := fun z => by
          have : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
          rw [this]; cases decide (G.Adj v z) <;> cases decide (G.Adj a z) <;> simp [b2i]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [n]
      rw [hrew, sum_b2i_or_adj_of_adj G H.hTF hva]
      have := H.hAllHeavy v a hva; omega
  | he_01 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 true x02 x12
      (fun x0 x1 _ x3 => if (decide (G.Adj x0 x3)) || (decide (G.Adj x1 x3)) then 1 else -1) ?_
    · intro a b _ hab
      simp only [matchTri, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_true_eq] at hab
      have hrew : (∑ z : V, (if decide (G.Adj a z) || decide (G.Adj b z) then (1 : ℤ) else -1)) =
          2 * (∑ z : V, b2i (decide (G.Adj a z) || decide (G.Adj b z))) - (n : ℤ) := by
        have h1 : ∀ z : V, (if decide (G.Adj a z) || decide (G.Adj b z) then (1 : ℤ) else -1) =
            2 * b2i (decide (G.Adj a z) || decide (G.Adj b z)) - 1 := fun z => by
          cases decide (G.Adj a z) <;> cases decide (G.Adj b z) <;> simp [b2i]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [n]
      rw [hrew, sum_b2i_or_adj_of_adj G H.hTF hab.1.1.2]
      have := H.hAllHeavy a b hab.1.1.2; omega
  | e_ub c t0 t1 x01 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x2 x3 => 2 * cfg.eHiNum - cfg.eHiDen * b2i (decide (G.Adj x2 x3))) ?_
    · intro _ _ _
      have hcr : (∑ x2 : V, ∑ x3 : V, b2i (decide (G.Adj x2 x3))) = 2 * (G.edgeSet.ncard : ℤ) := by
        have h1 : (∑ x2 : V, ∑ x3 : V, b2i (decide (G.Adj x2 x3))) = (crossEdges G Finset.univ Finset.univ : ℤ) := by
          rw [crossEdges_eq_sum_ite]; push_cast
          refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => ?_
          by_cases h : G.Adj x2 x3 <;> simp [h, b2i]
        rw [h1, crossEdges_univ_eq_two_mul]; push_cast; rfl
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcr]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.heHi; nlinarith
  | e_lb c t0 t1 x01 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x2 x3 => cfg.eLoDen * b2i (decide (G.Adj x2 x3)) - 2 * cfg.eLoNum) ?_
    · intro _ _ _
      have hcr : (∑ x2 : V, ∑ x3 : V, b2i (decide (G.Adj x2 x3))) = 2 * (G.edgeSet.ncard : ℤ) := by
        have h1 : (∑ x2 : V, ∑ x3 : V, b2i (decide (G.Adj x2 x3))) = (crossEdges G Finset.univ Finset.univ : ℤ) := by
          rw [crossEdges_eq_sum_ite]; push_cast
          refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => ?_
          by_cases h : G.Adj x2 x3 <;> simp [h, b2i]
        rw [h1, crossEdges_univ_eq_two_mul]; push_cast; rfl
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcr]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.heLo; nlinarith
  | eR_lb c t0 t1 x01 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x2 x3 => cfg.eRLoDen * b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && (decide (G.Adj x2 x3))) - 2 * cfg.eRLoNum) ?_
    · intro _ _ _
      let R : Finset V := Finset.univ.filter (fun z => (vcol G u v z).beq .r = true)
      have hRset : (R : Set V) = Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by
        ext z; simp [R, vcol_eq_r_iff, SimpleGraph.mem_neighborSet]
      have hcr : (∑ x2 : V, ∑ x3 : V, b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3))) =
          2 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) := by
        have h1 : (∑ x2 : V, ∑ x3 : V, b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3))) =
            (crossEdges G R R : ℤ) := by
          rw [crossEdges_eq_sum_ite]; push_cast
          rw [← Finset.sum_subset (Finset.subset_univ R)]
          · refine Finset.sum_congr rfl fun x2 hx2 => ?_
            have hp2 := (Finset.mem_filter.mp hx2).2
            rw [← Finset.sum_subset (Finset.subset_univ R)]
            · exact Finset.sum_congr rfl fun x3 hx3 => by
                have hp3 := (Finset.mem_filter.mp hx3).2
                by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
            · intro x3 _ hx3
              have hp3 : (vcol G u v x3).beq .r = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [hp2, hp3, b2i]
          · intro x2 _ hx2
            have hp2 : (vcol G u v x2).beq .r = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
        rw [h1, crossEdges_self_eq_two_mul_induce, hRset]; push_cast; rfl
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcr]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.heRLo; nlinarith
  | R01 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, rfl⟩ := hv
    have hbody : ∀ a b : V, matchPair (mkR4 G u v a b a a) t0 t1 false = true →
        0 ≤ ∑ x2 : V, ∑ x3 : V,
          if (!decide (G.Adj a x2) && !decide (G.Adj b x2)) && (!decide (G.Adj a x3) && !decide (G.Adj b x3)) then
            25 * b2i (decide (G.Adj x2 x3)) - 4
          else 0 := fun a b hm => by
      simp only [matchPair, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_false_iff_not] at hm
      apply sum_dense_subset_nonneg G H.hn H.hH (fun z => !decide (G.Adj a z) && !decide (G.Adj b z))
      have hcb := H.hCaseB a b hm.2
      have hcomp : #(Finset.univ.filter (fun z : V => (!decide (G.Adj a z) && !decide (G.Adj b z)) = true)) +
          (G.neighborSet a ∪ G.neighborSet b).ncard = n := by
        have h1 : (∑ z : V, b2i (!decide (G.Adj a z) && !decide (G.Adj b z))) +
            (∑ z : V, b2i (decide (G.Adj a z) || decide (G.Adj b z))) = (n : ℤ) := by
          rw [← Finset.sum_add_distrib]
          trans ∑ _z : V, (1 : ℤ)
          · refine Finset.sum_congr rfl fun z _ => ?_
            cases decide (G.Adj a z) <;> cases decide (G.Adj b z) <;> simp [b2i]
          · simp [n]
        rw [sum_b2i_eq_card, sum_b2i_or_adj_ncard] at h1; omega
      omega
    have hfin := sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 false _ hbody
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : matchPair (ofVerts G u v f) t0 t1 false = true
    · rw [if_pos hm, if_pos hm]
      simp only [ofVerts, mkR4, Bool.and_assoc, mul_ite, mul_zero]
    · rw [if_neg hm, if_neg hm]
  | Ru0 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    have hbody : ∀ a b : V, matchPair (mkR4 G u v a b a a) t0 t1 x01 = true →
        0 ≤ ∑ x2 : V, ∑ x3 : V,
          if (!((vcol G u v x2).beq .a) && !decide (G.Adj a x2)) && (!((vcol G u v x3).beq .a) && !decide (G.Adj a x3)) then
            25 * b2i (decide (G.Adj x2 x3)) - 4
          else 0 := fun a b hm => by
      simp only [matchPair, mkR4, Bool.and_eq_true, C3.beq_eq_true] at hm
      have hnua : ¬ G.Adj u a := fun h => by
        have h1 : (vcol G u v a).beq .a = true := (vcol_eq_a_iff u v a).mpr h
        rw [hm.1.1] at h1; rw [ht0] at h1; exact Bool.false_ne_true h1
      apply sum_dense_subset_nonneg G H.hn H.hH (fun z => !((vcol G u v z).beq .a) && !decide (G.Adj a z))
      have hcb := H.hCaseB u a hnua
      have hcomp : #(Finset.univ.filter (fun z : V => (!((vcol G u v z).beq .a) && !decide (G.Adj a z)) = true)) +
          (G.neighborSet u ∪ G.neighborSet a).ncard = n := by
        have h1 : (∑ z : V, b2i (!((vcol G u v z).beq .a) && !decide (G.Adj a z))) +
            (∑ z : V, b2i (decide (G.Adj u z) || decide (G.Adj a z))) = (n : ℤ) := by
          rw [← Finset.sum_add_distrib]
          trans ∑ _z : V, (1 : ℤ)
          · refine Finset.sum_congr rfl fun z _ => ?_
            have : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
            rw [this]; cases decide (G.Adj u z) <;> cases decide (G.Adj a z) <;> simp [b2i]
          · simp [n]
        rw [sum_b2i_eq_card, sum_b2i_or_adj_ncard] at h1; omega
      omega
    have hfin := sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01 _ hbody
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : matchPair (ofVerts G u v f) t0 t1 x01 = true
    · rw [if_pos hm, if_pos hm]
      simp only [ofVerts, mkR4, Bool.and_assoc, mul_ite, mul_zero]
    · rw [if_neg hm, if_neg hm]
  | Rv0 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    have hbody : ∀ a b : V, matchPair (mkR4 G u v a b a a) t0 t1 x01 = true →
        0 ≤ ∑ x2 : V, ∑ x3 : V,
          if (!((vcol G u v x2).beq .b) && !decide (G.Adj a x2)) && (!((vcol G u v x3).beq .b) && !decide (G.Adj a x3)) then
            25 * b2i (decide (G.Adj x2 x3)) - 4
          else 0 := fun a b hm => by
      simp only [matchPair, mkR4, Bool.and_eq_true, C3.beq_eq_true] at hm
      have hnva : ¬ G.Adj v a := fun h => by
        have h1 : (vcol G u v a).beq .b = true := (vcol_eq_b_iff H.hTF H.huv a).mpr h
        rw [hm.1.1] at h1; rw [ht0] at h1; exact Bool.false_ne_true h1
      apply sum_dense_subset_nonneg G H.hn H.hH (fun z => !((vcol G u v z).beq .b) && !decide (G.Adj a z))
      have hcb := H.hCaseB v a hnva
      have hcomp : #(Finset.univ.filter (fun z : V => (!((vcol G u v z).beq .b) && !decide (G.Adj a z)) = true)) +
          (G.neighborSet v ∪ G.neighborSet a).ncard = n := by
        have h1 : (∑ z : V, b2i (!((vcol G u v z).beq .b) && !decide (G.Adj a z))) +
            (∑ z : V, b2i (decide (G.Adj v z) || decide (G.Adj a z))) = (n : ℤ) := by
          rw [← Finset.sum_add_distrib]
          trans ∑ _z : V, (1 : ℤ)
          · refine Finset.sum_congr rfl fun z _ => ?_
            have : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
            rw [this]; cases decide (G.Adj v z) <;> cases decide (G.Adj a z) <;> simp [b2i]
          · simp [n]
        rw [sum_b2i_eq_card, sum_b2i_or_adj_ncard] at h1; omega
      omega
    have hfin := sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01 _ hbody
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : matchPair (ofVerts G u v f) t0 t1 x01 = true
    · rw [if_pos hm, if_pos hm]
      simp only [ofVerts, mkR4, Bool.and_assoc, mul_ite, mul_zero]
    · rw [if_neg hm, if_neg hm]
  | VNa_0 c t0 t1 x01 =>
    dsimp only [evalLinItem]
    refine sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 x01
      (fun x0 _ x2 x3 => b2i (!(decide (G.Adj x0 x2))) * (1 - 2 * b2i (decide (G.Adj x0 x3))) - 2 * b2i (!(decide (G.Adj x0 x2)) && !(decide (G.Adj x0 x3)) && (decide (G.Adj x2 x3)))) ?_
    · intro a _ _
      let S : Finset V := Finset.univ.filter (fun z => ¬ G.Adj a z)
      have hSset : (S : Set V) = Set.univ \ G.neighborSet a := by
        ext z; simp [S, SimpleGraph.mem_neighborSet]
      have hS_card : (#S : ℤ) = (n : ℤ) - ((G.neighborSet a).ncard : ℤ) := by
        have h1 : (∑ z : V, b2i (!decide (G.Adj a z))) + (∑ z : V, b2i (decide (G.Adj a z))) = (n : ℤ) := by
          rw [← Finset.sum_add_distrib]
          trans ∑ _z : V, (1 : ℤ)
          · refine Finset.sum_congr rfl fun z _ => ?_; cases decide (G.Adj a z) <;> simp [b2i]
          · simp [n]
        rw [sum_b2i_eq_card, sum_b2i_adj] at h1
        have hSeq : Finset.univ.filter (fun z : V => (!decide (G.Adj a z)) = true) = S := by
          ext z; simp [S]
        rw [hSeq] at h1; omega
      have hsum_not : (∑ z : V, b2i (!decide (G.Adj a z))) = (n : ℤ) - ((G.neighborSet a).ncard : ℤ) := by
        rw [sum_b2i_eq_card]
        have hSeq : Finset.univ.filter (fun z : V => (!decide (G.Adj a z)) = true) = S := by ext z; simp [S]
        rw [hSeq, hS_card]
      have hsum_12 : (∑ z : V, (1 - 2 * b2i (decide (G.Adj a z)))) = (n : ℤ) - 2 * ((G.neighborSet a).ncard : ℤ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_adj]; simp [n]
      have hcr : (∑ x2 : V, ∑ x3 : V, b2i (!decide (G.Adj a x2) && !decide (G.Adj a x3) && decide (G.Adj x2 x3))) =
          2 * ((G.induce (Set.univ \ G.neighborSet a)).edgeSet.ncard : ℤ) := by
        have h1 : (∑ x2 : V, ∑ x3 : V, b2i (!decide (G.Adj a x2) && !decide (G.Adj a x3) && decide (G.Adj x2 x3))) =
            (crossEdges G S S : ℤ) := by
          rw [crossEdges_eq_sum_ite]; push_cast
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun x2 hx2 => ?_
            have hp2 : ¬ G.Adj a x2 := (Finset.mem_filter.mp hx2).2
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · exact Finset.sum_congr rfl fun x3 hx3 => by
                have hp3 : ¬ G.Adj a x3 := (Finset.mem_filter.mp hx3).2
                by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
            · intro x3 _ hx3
              have hp3 : G.Adj a x3 := by by_contra h; exact hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [hp2, hp3, b2i]
          · intro x2 _ hx2
            have hp2 : G.Adj a x2 := by by_contra h; exact hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
        rw [h1, crossEdges_self_eq_two_mul_induce, hSset]; push_cast; rfl
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_12, ← Finset.sum_mul, hsum_not, hcr]
      have hda_lt : 5 * (G.neighborSet a).ncard < 2 * n := deg_lt_two_fifths_of_alpha G H.hTF H.hα a
      have hvna := H.hVNa a
      have hmul_le : (n - 1 - (G.neighborSet a).ncard) * (n - 2 * (G.neighborSet a).ncard) ≤
          (n - (G.neighborSet a).ncard) * (n - 2 * (G.neighborSet a).ncard) :=
        Nat.mul_le_mul_right _ (by omega)
      have hvna2 : 4 * (G.induce (Set.univ \ G.neighborSet a)).edgeSet.ncard ≤
          (n - (G.neighborSet a).ncard) * (n - 2 * (G.neighborSet a).ncard) :=
        le_trans (Nat.le_of_lt hvna) hmul_le
      have hvna_z : 4 * ((G.induce (Set.univ \ G.neighborSet a)).edgeSet.ncard : ℤ) ≤
          ((n : ℤ) - ((G.neighborSet a).ncard : ℤ)) * ((n : ℤ) - 2 * ((G.neighborSet a).ncard : ℤ)) := by
        have hs1 : ((n - (G.neighborSet a).ncard : ℕ) : ℤ) = (n : ℤ) - ((G.neighborSet a).ncard : ℤ) := by omega
        have hs2 : ((n - 2 * (G.neighborSet a).ncard : ℕ) : ℤ) = (n : ℤ) - 2 * ((G.neighborSet a).ncard : ℤ) := by omega
        rw [← hs1, ← hs2]; exact_mod_cast hvna2
      linarith
  | comp_A c t0 t1 x01 =>
    have hbody : ∀ a b : V, matchPair (mkR4 G u v a b a a) t0 t1 x01 = true →
        0 ≤ ∑ x2 : V, ∑ x3 : V,
          if !((vcol G u v x2).beq .a) && !((vcol G u v x3).beq .a) then
            25 * b2i (decide (G.Adj x2 x3)) - 4
          else 0 := fun _ _ _ => by
      apply sum_dense_subset_nonneg G H.hn H.hH (fun z => !((vcol G u v z).beq .a))
      have hcomp : #(Finset.univ.filter (fun z : V => (!((vcol G u v z).beq .a)) = true)) +
          (G.neighborSet u).ncard = n := by
        have h1 : (∑ z : V, b2i (!((vcol G u v z).beq .a))) + (∑ z : V, b2i ((vcol G u v z).beq .a)) = (n : ℤ) := by
          rw [← Finset.sum_add_distrib]
          trans ∑ _z : V, (1 : ℤ)
          · refine Finset.sum_congr rfl fun z _ => ?_; cases (vcol G u v z).beq .a <;> simp [b2i]
          · simp [n]
        rw [sum_b2i_eq_card, sum_b2i_vcol_a] at h1; omega
      omega
    have hfin := sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 x01 _ hbody
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : matchPair (ofVerts G u v f) t0 t1 x01 = true
    · rw [if_pos hm, if_pos hm]
      simp only [ofVerts, mkR4, Bool.and_assoc, mul_ite, mul_zero]
    · rw [if_neg hm, if_neg hm]
  | eqAB_uv c t0 t1 x01 =>
    dsimp only [evalLinItem]
    refine sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 x01
      (fun _ _ x2 x3 => 25 * b2i ((vcol G u v x2).beq .a && (vcol G u v x3).beq .b && (decide (G.Adj x2 x3))) - 2 * b2i (!((vcol G u v x2).beq .r) && !((vcol G u v x3).beq .r))) ?_
    · intro _ _ _
      exact sum_eqAB_aux G H.hTF H.hn H.hH u v H.huv (H.hAllHeavy u v H.huv)
        (fun z => (vcol G u v z).beq .a) (fun z => (vcol G u v z).beq .b) (fun z => !((vcol G u v z).beq .r))
        (vcol_eq_a_iff u v) (vcol_eq_b_iff H.hTF H.huv) (vcol_ne_r_iff u v)
  | eqAB_01 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, rfl⟩ := hv
    dsimp only [evalLinItem]
    refine sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 true
      (fun x0 x1 x2 x3 => 25 * b2i ((decide (G.Adj x0 x2)) && (decide (G.Adj x1 x3)) && (decide (G.Adj x2 x3))) - 2 * b2i (((decide (G.Adj x0 x2)) || (decide (G.Adj x1 x2))) && ((decide (G.Adj x0 x3)) || (decide (G.Adj x1 x3))))) ?_
    · intro a b hab
      simp only [matchPair, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_true_eq] at hab
      exact sum_eqAB_aux G H.hTF H.hn H.hH a b hab.2 (H.hAllHeavy a b hab.2)
        (fun z => decide (G.Adj a z)) (fun z => decide (G.Adj b z))
        (fun z => decide (G.Adj a z) || decide (G.Adj b z))
        (fun z => by simp) (fun z => by simp) (fun z => by simp)
  | hcut_uv c t0 =>
    dsimp only [evalLinItem]
    refine sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hv) t0
      (fun _ x1 x2 x3 => 25 * b2i ((vcol G u v x2).beq .a && (vcol G u v x3).beq .b && (decide (G.Adj x2 x3))) * (1 - 2 * b2i ((vcol G u v x1).beq .a)) - b2i ((vcol G u v x3).beq .b)) ?_
    · intro _ _
      exact sum_hcut_aux G H.hTF H.hH H.hα u v H.huv (H.hAllHeavy u v H.huv)
        (fun z => (vcol G u v z).beq .a) (fun z => (vcol G u v z).beq .b)
        (vcol_eq_a_iff u v) (vcol_eq_b_iff H.hTF H.huv)
  | hcut_vu c t0 =>
    dsimp only [evalLinItem]
    refine sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hv) t0
      (fun _ x1 x2 x3 => 25 * b2i ((vcol G u v x2).beq .b && (vcol G u v x3).beq .a && (decide (G.Adj x2 x3))) * (1 - 2 * b2i ((vcol G u v x1).beq .b)) - b2i ((vcol G u v x3).beq .a)) ?_
    · intro _ _
      exact sum_hcut_aux G H.hTF H.hH H.hα v u H.huv.symm (by have := H.hAllHeavy u v H.huv; omega)
        (fun z => (vcol G u v z).beq .b) (fun z => (vcol G u v z).beq .a)
        (vcol_eq_b_iff H.hTF H.huv) (vcol_eq_a_iff u v)
  | fcut_xR1_A c t0 =>
    have hfin := sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 _ fun _ _ =>
      sum_fcut_xR1_aux G H.hH (fun z => (vcol G u v z).beq .a) (fun z => (vcol G u v z).beq .r)
        (fun z => by cases vcol G u v z <;> rfl)
        (fun x y hx hy hxy => not_adj_of_cliqueFree_three H.hTF ((vcol_eq_a_iff u v x).mp hx) hxy ((vcol_eq_a_iff u v y).mp hy))
        hR_le (by omega)
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : (ofVerts G u v f).c0.beq t0 = true
    · rw [if_pos hm, if_pos hm]
      cases (vcol G u v (f 1)).beq .r <;> simp
    · rw [if_neg hm, if_neg hm]
  | fcut_xR1_B c t0 =>
    have hfin := sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 _ fun _ _ =>
      sum_fcut_xR1_aux G H.hH (fun z => (vcol G u v z).beq .b) (fun z => (vcol G u v z).beq .r)
        (fun z => by cases vcol G u v z <;> rfl)
        (fun x y hx hy hxy => not_adj_of_cliqueFree_three H.hTF ((vcol_eq_b_iff H.hTF H.huv x).mp hx) hxy ((vcol_eq_b_iff H.hTF H.huv y).mp hy))
        hR_le (by omega)
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : (ofVerts G u v f).c0.beq t0 = true
    · rw [if_pos hm, if_pos hm]
      cases (vcol G u v (f 1)).beq .r <;> simp
    · rw [if_neg hm, if_neg hm]
  | fcut_ARx c t0 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    have hbody : ∀ a : V, (vcol G u v a).beq t0 = true →
        0 ≤ ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (50 * b2i (((vcol G u v x2).beq .a && !decide (G.Adj a x2)) && ((vcol G u v x3).beq .r && !decide (G.Adj a x3)) && decide (G.Adj x2 x3)) *
              (if (vcol G u v x1).beq .r && !decide (G.Adj a x1) then (-1 : ℤ) else 1) +
           50 * b2i (((vcol G u v x2).beq .r && !decide (G.Adj a x2)) && ((vcol G u v x3).beq .r && !decide (G.Adj a x3)) && decide (G.Adj x2 x3) &&
              ((vcol G u v x1).beq .a && !decide (G.Adj a x1))) -
           2 * b2i ((vcol G u v x1).beq .a && !decide (G.Adj a x1))) := fun a ha => by
      have hnva : ¬ G.Adj v a := fun h => by
        have h1 : (vcol G u v a).beq .b = true := (vcol_eq_b_iff H.hTF H.huv a).mpr h
        have haeq : vcol G u v a = t0 := (C3.beq_eq_true _ _).mp ha
        rw [haeq] at h1; rw [ht0] at h1; exact Bool.false_ne_true h1
      apply sum_fcut_xR1_aux G H.hH
        (fun z => (vcol G u v z).beq .a && !decide (G.Adj a z))
        (fun z => (vcol G u v z).beq .r && !decide (G.Adj a z))
      · intro z; cases vcol G u v z <;> cases decide (G.Adj a z) <;> rfl
      · intro x y hx hy hxy
        simp only [Bool.and_eq_true] at hx hy
        exact not_adj_of_cliqueFree_three H.hTF ((vcol_eq_a_iff u v x).mp hx.1) hxy ((vcol_eq_a_iff u v y).mp hy.1)
      · have hsub : Finset.univ.filter (fun z : V => ((vcol G u v z).beq .r && !decide (G.Adj a z)) = true) ⊆
            Finset.univ.filter (fun z : V => (vcol G u v z).beq .r = true) := by
          intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hz ⊢; exact hz.1
        have := Finset.card_le_card hsub; omega
      · have hcb := H.hCaseB v a hnva
        have hpart : #(Finset.univ.filter (fun z : V => ((vcol G u v z).beq .a && !decide (G.Adj a z)) = true)) +
            #(Finset.univ.filter (fun z : V => ((vcol G u v z).beq .r && !decide (G.Adj a z)) = true)) +
            (G.neighborSet v ∪ G.neighborSet a).ncard = n := by
          have h1 : (∑ z : V, b2i ((vcol G u v z).beq .a && !decide (G.Adj a z))) +
              (∑ z : V, b2i ((vcol G u v z).beq .r && !decide (G.Adj a z))) +
              (∑ z : V, b2i (decide (G.Adj v z) || decide (G.Adj a z))) = (n : ℤ) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            trans ∑ _z : V, (1 : ℤ)
            · refine Finset.sum_congr rfl fun z _ => ?_
              have hb : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
              cases hvz : vcol G u v z <;> simp only [hvz] at hb <;>
                cases decide (G.Adj a z) <;> simp [C3.beq, b2i, ← hb]
            · simp [n]
          rw [sum_b2i_eq_card, sum_b2i_eq_card, sum_b2i_or_adj_ncard] at h1; omega
        omega
    have hfin := sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 _ hbody
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : (ofVerts G u v f).c0.beq t0 = true
    · rw [if_pos hm, if_pos hm]
      simp only [ofVerts, mkR4, Bool.and_assoc]
    · rw [if_neg hm, if_neg hm]
  | fcut_BRx c t0 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    have hbody : ∀ a : V, (vcol G u v a).beq t0 = true →
        0 ≤ ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (50 * b2i (((vcol G u v x2).beq .b && !decide (G.Adj a x2)) && ((vcol G u v x3).beq .r && !decide (G.Adj a x3)) && decide (G.Adj x2 x3)) *
              (if (vcol G u v x1).beq .r && !decide (G.Adj a x1) then (-1 : ℤ) else 1) +
           50 * b2i (((vcol G u v x2).beq .r && !decide (G.Adj a x2)) && ((vcol G u v x3).beq .r && !decide (G.Adj a x3)) && decide (G.Adj x2 x3) &&
              ((vcol G u v x1).beq .b && !decide (G.Adj a x1))) -
           2 * b2i ((vcol G u v x1).beq .b && !decide (G.Adj a x1))) := fun a ha => by
      have hnua : ¬ G.Adj u a := fun h => by
        have h1 : (vcol G u v a).beq .a = true := (vcol_eq_a_iff u v a).mpr h
        have haeq : vcol G u v a = t0 := (C3.beq_eq_true _ _).mp ha
        rw [haeq] at h1; rw [ht0] at h1; exact Bool.false_ne_true h1
      apply sum_fcut_xR1_aux G H.hH
        (fun z => (vcol G u v z).beq .b && !decide (G.Adj a z))
        (fun z => (vcol G u v z).beq .r && !decide (G.Adj a z))
      · intro z; cases vcol G u v z <;> cases decide (G.Adj a z) <;> rfl
      · intro x y hx hy hxy
        simp only [Bool.and_eq_true] at hx hy
        exact not_adj_of_cliqueFree_three H.hTF ((vcol_eq_b_iff H.hTF H.huv x).mp hx.1) hxy ((vcol_eq_b_iff H.hTF H.huv y).mp hy.1)
      · have hsub : Finset.univ.filter (fun z : V => ((vcol G u v z).beq .r && !decide (G.Adj a z)) = true) ⊆
            Finset.univ.filter (fun z : V => (vcol G u v z).beq .r = true) := by
          intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hz ⊢; exact hz.1
        have := Finset.card_le_card hsub; omega
      · have hcb := H.hCaseB u a hnua
        have hpart : #(Finset.univ.filter (fun z : V => ((vcol G u v z).beq .b && !decide (G.Adj a z)) = true)) +
            #(Finset.univ.filter (fun z : V => ((vcol G u v z).beq .r && !decide (G.Adj a z)) = true)) +
            (G.neighborSet u ∪ G.neighborSet a).ncard = n := by
          have h1 : (∑ z : V, b2i ((vcol G u v z).beq .b && !decide (G.Adj a z))) +
              (∑ z : V, b2i ((vcol G u v z).beq .r && !decide (G.Adj a z))) +
              (∑ z : V, b2i (decide (G.Adj u z) || decide (G.Adj a z))) = (n : ℤ) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            trans ∑ _z : V, (1 : ℤ)
            · refine Finset.sum_congr rfl fun z _ => ?_
              have ha' : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
              cases hvz : vcol G u v z <;> simp only [hvz] at ha' <;>
                cases decide (G.Adj a z) <;> simp [C3.beq, b2i, ← ha']
            · simp [n]
          rw [sum_b2i_eq_card, sum_b2i_eq_card, sum_b2i_or_adj_ncard] at h1; omega
        omega
    have hfin := sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 _ hbody
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : (ofVerts G u v f).c0.beq t0 = true
    · rw [if_pos hm, if_pos hm]
      simp only [ofVerts, mkR4, Bool.and_assoc]
    · rw [if_neg hm, if_neg hm]
  | hcut_vx0_1 c =>
    dsimp only [evalLinItem]
    refine sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hv) .b
      (fun a x1 x2 x3 =>
        25 * b2i ((vcol G u v x2).beq .b && decide (G.Adj a x3) && decide (G.Adj x2 x3)) *
          (1 - 2 * b2i ((vcol G u v x1).beq .b)) - b2i (decide (G.Adj a x3))) ?_
    · intro a ha
      have hva : G.Adj v a := (vcol_eq_b_iff H.hTF H.huv a).mp ha
      exact sum_hcut_aux G H.hTF H.hH H.hα v a hva (H.hAllHeavy v a hva)
        (fun z => (vcol G u v z).beq .b) (fun z => decide (G.Adj a z))
        (vcol_eq_b_iff H.hTF H.huv) (fun z => by simp)
  | fcut_10R_A c =>
    rw [sum_fin4_eq]
    simp only [evalLinItem, mkR4]
    simp_rw [← Finset.mul_sum]
    exact mul_nonneg (zero_le_of_isNonnegInt hv)
      (sum_fcut_10R_aux G H.hH (fun z => (vcol G u v z).beq .a) (fun z => (vcol G u v z).beq .r)
        (fun z => by cases vcol G u v z <;> rfl)
        (fun x y hx hy hxy => not_adj_of_cliqueFree_three H.hTF ((vcol_eq_a_iff u v x).mp hx) hxy ((vcol_eq_a_iff u v y).mp hy))
        (by omega) (by omega))
  | fcut_10R_B c =>
    rw [sum_fin4_eq]
    simp only [evalLinItem, mkR4]
    simp_rw [← Finset.mul_sum]
    exact mul_nonneg (zero_le_of_isNonnegInt hv)
      (sum_fcut_10R_aux G H.hH (fun z => (vcol G u v z).beq .b) (fun z => (vcol G u v z).beq .r)
        (fun z => by cases vcol G u v z <;> rfl)
        (fun x y hx hy hxy => not_adj_of_cliqueFree_three H.hTF ((vcol_eq_b_iff H.hTF H.huv x).mp hx) hxy ((vcol_eq_b_iff H.hTF H.huv y).mp hy))
        (by omega) (by omega))

private lemma sum_sosItem_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (cfg : CertCfg) (H : CertHyp G u v cfg)
    (s : SosItem) (hv : sosValid cfg s = true) :
    0 ≤ ∑ f : Fin 4 → V, evalSosItem s (ofVerts G u v f) := by
  set n := Fintype.card V
  cases s with
  | q0v c w =>
    rw [sum_fin4_eq]
    let g : V → V → ℤ := fun a b => evalV16 w (vcol G u v a) (vcol G u v b) (decide (G.Adj a b))
    have hfac : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, c * g x0 x1 * g x2 x3) =
        c * ((∑ x0 : V, ∑ x1 : V, g x0 x1) * (∑ x2 : V, ∑ x3 : V, g x2 x3)) := by
      have h1 : ∀ x0 x1 : V, (∑ x2 : V, ∑ x3 : V, c * g x0 x1 * g x2 x3) =
          (c * g x0 x1) * (∑ x2 : V, ∑ x3 : V, g x2 x3) := fun x0 x1 => by
        simp_rw [← Finset.mul_sum]
      simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    change 0 ≤ ∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, c * g x0 x1 * g x2 x3
    rw [hfac]
    exact mul_nonneg (zero_le_of_isNonnegInt hv) (mul_self_nonneg _)
  | q2v c t0 t1 x01 w =>
    have hc := zero_le_of_isNonnegInt hv
    have hbody_eq : ∀ f : Fin 4 → V, evalSosItem (.q2v c t0 t1 x01 w) (ofVerts G u v f) =
        if matchPair (ofVerts G u v f) t0 t1 x01 then
          c * (evalV12 w (vcol G u v (f 2)) (decide (G.Adj (f 0) (f 2))) (decide (G.Adj (f 1) (f 2))) *
               evalV12 w (vcol G u v (f 3)) (decide (G.Adj (f 0) (f 3))) (decide (G.Adj (f 1) (f 3))))
        else 0 := fun f => by
      simp only [evalSosItem, ofVerts, mkR4, mul_assoc]
    simp_rw [hbody_eq]
    exact sum_pair_nonneg G u v c hc t0 t1 x01 _ (fun a b _ => by
      let g : V → ℤ := fun z => evalV12 w (vcol G u v z) (decide (G.Adj a z)) (decide (G.Adj b z))
      change 0 ≤ ∑ x2 : V, ∑ x3 : V, g x2 * g x3
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; exact mul_self_nonneg _)
  | q1w_heuv c t0 w =>
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 w (fun _ z => if !((vcol G u v z).beq .r) then 1 else -1) fun _ _ => by
      have hrew : (∑ z : V, (if !((vcol G u v z).beq .r) then (1 : ℤ) else -1)) =
          2 * (∑ z : V, b2i (!((vcol G u v z).beq .r))) - (n : ℤ) := by
        have h1 : ∀ z : V, (if !((vcol G u v z).beq .r) then (1 : ℤ) else -1) =
            2 * b2i (!((vcol G u v z).beq .r)) - 1 := fun z => by cases (vcol G u v z).beq .r <;> simp [b2i]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [n]
      rw [hrew, sum_b2i_vcol_ne_r G H.hTF H.huv]
      have := H.hAllHeavy u v H.huv; omega
  | q1w_d0 c t0 w =>
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 w (fun a z => 2 - 5 * b2i (decide (G.Adj a z))) fun a _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_adj]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := deg_lt_two_fifths_of_alpha G H.hTF H.hα a; omega
  | q1w_cbu0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => 1 - 2 * b2i ((vcol G u v z).beq .a || decide (G.Adj a z))) fun a ha => by
      have hnua : ¬ G.Adj u a := fun h => by
        have h1 : (vcol G u v a).beq .a = true := (vcol_eq_a_iff u v a).mpr h
        have haeq : vcol G u v a = t0 := (C3.beq_eq_true _ _).mp ha
        rw [haeq] at h1; rw [ht0] at h1; exact Bool.false_ne_true h1
      have hconv : (∑ z : V, b2i ((vcol G u v z).beq .a || decide (G.Adj a z))) =
          ((G.neighborSet u ∪ G.neighborSet a).ncard : ℤ) := by
        rw [← sum_b2i_or_adj_ncard G u a]
        refine Finset.sum_congr rfl fun z _ => ?_
        have : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
        rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hconv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.hCaseB u a hnua; omega
  | q1w_cbv0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => 1 - 2 * b2i ((vcol G u v z).beq .b || decide (G.Adj a z))) fun a ha => by
      have hnva : ¬ G.Adj v a := fun h => by
        have h1 : (vcol G u v a).beq .b = true := (vcol_eq_b_iff H.hTF H.huv a).mpr h
        have haeq : vcol G u v a = t0 := (C3.beq_eq_true _ _).mp ha
        rw [haeq] at h1; rw [ht0] at h1; exact Bool.false_ne_true h1
      have hconv : (∑ z : V, b2i ((vcol G u v z).beq .b || decide (G.Adj a z))) =
          ((G.neighborSet v ∪ G.neighborSet a).ncard : ℤ) := by
        rw [← sum_b2i_or_adj_ncard G v a]
        refine Finset.sum_congr rfl fun z _ => ?_
        have : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
        rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hconv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := H.hCaseB v a hnva; omega
  | q1w_heu0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, C3.beq_eq_true] at hv
    obtain ⟨hc, rfl⟩ := hv
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) .a w (fun a z => if (vcol G u v z).beq .a || decide (G.Adj a z) then 1 else -1) fun a ha => by
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp ha
      have hrew : (∑ z : V, (if (vcol G u v z).beq .a || decide (G.Adj a z) then (1 : ℤ) else -1)) =
          2 * (∑ z : V, b2i (decide (G.Adj u z) || decide (G.Adj a z))) - (n : ℤ) := by
        have h1 : ∀ z : V, (if (vcol G u v z).beq .a || decide (G.Adj a z) then (1 : ℤ) else -1) =
            2 * b2i (decide (G.Adj u z) || decide (G.Adj a z)) - 1 := fun z => by
          have : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
          rw [this]; cases decide (G.Adj u z) <;> cases decide (G.Adj a z) <;> simp [b2i]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [n]
      rw [hrew, sum_b2i_or_adj_of_adj G H.hTF hua]
      have := H.hAllHeavy u a hua; omega
  | q1w_hev0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, C3.beq_eq_true] at hv
    obtain ⟨hc, rfl⟩ := hv
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) .b w (fun a z => if (vcol G u v z).beq .b || decide (G.Adj a z) then 1 else -1) fun a ha => by
      have hva : G.Adj v a := (vcol_eq_b_iff H.hTF H.huv a).mp ha
      have hrew : (∑ z : V, (if (vcol G u v z).beq .b || decide (G.Adj a z) then (1 : ℤ) else -1)) =
          2 * (∑ z : V, b2i (decide (G.Adj v z) || decide (G.Adj a z))) - (n : ℤ) := by
        have h1 : ∀ z : V, (if (vcol G u v z).beq .b || decide (G.Adj a z) then (1 : ℤ) else -1) =
            2 * b2i (decide (G.Adj v z) || decide (G.Adj a z)) - 1 := fun z => by
          have : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
          rw [this]; cases decide (G.Adj v z) <;> cases decide (G.Adj a z) <;> simp [b2i]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [n]
      rw [hrew, sum_b2i_or_adj_of_adj G H.hTF hva]
      have := H.hAllHeavy v a hva; omega
  | q1w_maxeu0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true', C3.beq_eq_true] at hv
    obtain ⟨⟨hc, hmd⟩, rfl⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) .a w (fun a z => b2i ((vcol G u v z).beq .b) - b2i (decide (G.Adj a z))) fun a ha => by
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp ha
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_adj]
      have := hm u a hua; omega
  | q1w_maxev0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true', C3.beq_eq_true] at hv
    obtain ⟨⟨hc, hmd⟩, rfl⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) .b w (fun a z => b2i ((vcol G u v z).beq .a) - b2i (decide (G.Adj a z))) fun a ha => by
      have hva : G.Adj v a := (vcol_eq_b_iff H.hTF H.huv a).mp ha
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_a, sum_b2i_adj]
      have := hm v a hva; omega
  | q1w_mindeg0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => b2i (decide (G.Adj a z)) - b2i ((vcol G u v z).beq .a)) fun a _ => by
      rw [Finset.sum_sub_distrib, sum_b2i_adj, sum_b2i_vcol_a]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.1 a)

private theorem cert_refute {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (cfg : CertCfg) (H : CertHyp G u v cfg)
    (lin : List LinItem) (sos : List SosItem)
    (hvalid : certValid cfg lin sos = true)
    (hneg : allCanons.all (fun g => isNegInt (symEval (evalCert lin sos) g)) = true) : False := by
  simp only [certValid, Bool.and_eq_true, List.all_eq_true] at hvalid
  have hlin : 0 ≤ ∑ f : Fin 4 → V, lin.foldl (fun acc l => acc + evalLinItem l (ofVerts G u v f)) 0 :=
    sum_foldl_nonneg G u v evalLinItem lin (fun _ => 0) (by simp)
      (fun l hl => sum_linItem_nonneg G u v cfg H l (hvalid.1 l hl))
  have htot : 0 ≤ ∑ f : Fin 4 → V, evalCert lin sos (ofVerts G u v f) :=
    sum_foldl_nonneg G u v evalSosItem sos (fun g => lin.foldl (fun acc l => acc + evalLinItem l g) 0)
      hlin (fun s hs => sum_sosItem_nonneg G u v cfg H s (hvalid.2 s hs))
  exact flagR4_refute G H.hTF H.hn u v H.huv (evalCert lin sos) htot hneg

private structure C3Buckets (α : Type) where
  a : List α
  b : List α
  r : List α

private def C3Buckets.get {α : Type} (cb : C3Buckets α) : C3 → List α
  | .a => cb.a | .b => cb.b | .r => cb.r

private def C3Buckets.toList {α : Type} (cb : C3Buckets α) : List α :=
  cb.a ++ cb.b ++ cb.r

private def C3Buckets.ok {α : Type} (p : C3 → α → Bool) (cb : C3Buckets α) : Bool :=
  cb.a.all (p .a) && cb.b.all (p .b) && cb.r.all (p .r)

private structure PairBuckets (α : Type) where
  aa0 : List α
  ab0 : List α
  ab1 : List α
  ar0 : List α
  ar1 : List α
  ba0 : List α
  ba1 : List α
  bb0 : List α
  br0 : List α
  br1 : List α
  ra0 : List α
  ra1 : List α
  rb0 : List α
  rb1 : List α
  rr0 : List α
  rr1 : List α

private def PairBuckets.get {α : Type} (pb : PairBuckets α) (c0 c1 : C3) (e01 : Bool) : List α :=
  match c0, c1, e01 with
  | .a, .a, false => pb.aa0 | .a, .a, true => []
  | .a, .b, false => pb.ab0 | .a, .b, true => pb.ab1
  | .a, .r, false => pb.ar0 | .a, .r, true => pb.ar1
  | .b, .a, false => pb.ba0 | .b, .a, true => pb.ba1
  | .b, .b, false => pb.bb0 | .b, .b, true => []
  | .b, .r, false => pb.br0 | .b, .r, true => pb.br1
  | .r, .a, false => pb.ra0 | .r, .a, true => pb.ra1
  | .r, .b, false => pb.rb0 | .r, .b, true => pb.rb1
  | .r, .r, false => pb.rr0 | .r, .r, true => pb.rr1

private def PairBuckets.toList {α : Type} (pb : PairBuckets α) : List α :=
  pb.aa0 ++ pb.ab0 ++ pb.ab1 ++ pb.ar0 ++ pb.ar1 ++
  pb.ba0 ++ pb.ba1 ++ pb.bb0 ++ pb.br0 ++ pb.br1 ++
  pb.ra0 ++ pb.ra1 ++ pb.rb0 ++ pb.rb1 ++ pb.rr0 ++ pb.rr1

private def PairBuckets.ok {α : Type} (p : C3 → C3 → Bool → α → Bool) (pb : PairBuckets α) : Bool :=
  pb.aa0.all (p .a .a false) && pb.ab0.all (p .a .b false) && pb.ab1.all (p .a .b true) &&
  pb.ar0.all (p .a .r false) && pb.ar1.all (p .a .r true) && pb.ba0.all (p .b .a false) &&
  pb.ba1.all (p .b .a true) && pb.bb0.all (p .b .b false) && pb.br0.all (p .b .r false) &&
  pb.br1.all (p .b .r true) && pb.ra0.all (p .r .a false) && pb.ra1.all (p .r .a true) &&
  pb.rb0.all (p .r .b false) && pb.rb1.all (p .r .b true) && pb.rr0.all (p .r .r false) &&
  pb.rr1.all (p .r .r true)

private def linHasC0 (c0 : C3) : LinItem → Bool
  | .hcut_uv _ t0 => t0.beq c0
  | .hcut_vu _ t0 => t0.beq c0
  | .fcut_xR1_A _ t0 => t0.beq c0
  | .fcut_xR1_B _ t0 => t0.beq c0
  | .fcut_ARx _ t0 => t0.beq c0
  | .fcut_BRx _ t0 => t0.beq c0
  | .hcut_vx0_1 _ => C3.b.beq c0
  | _ => false

private lemma linHasC0_zero (t0 : C3) (l : LinItem) (g : R4)
    (h1 : linHasC0 t0 l = true) (h2 : g.c0.beq t0 = false) : evalLinItem l g = 0 := by
  cases l <;> dsimp only [linHasC0] at h1
  all_goals try (exact absurd h1 (by decide))
  all_goals
    have heq := (C3.beq_eq_true _ t0).mp h1
    subst t0
    simp [evalLinItem, h2]

private def linHasPair (c0 c1 : C3) (e01 : Bool) : LinItem → Bool
  | .deg0_ub _ t0 t1 _ x01 _ _ _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .deg0_lb _ t0 t1 _ x01 _ _ _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .degu_ub _ t0 t1 _ x01 _ _ _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .degu_lb _ t0 t1 _ x01 _ _ _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .degv_ub _ t0 t1 _ x01 _ _ _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .ab_ub_uv _ t0 t1 _ x01 _ _ _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .ab_ub_01 _ t0 t1 _ x01 _ _ _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .ab_ub_u0 _ t0 t1 _ x01 _ _ _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .ab_ub_v0 _ t0 t1 _ x01 _ _ _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .ab_lb_uv _ t0 t1 _ x01 _ _ _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .mindeg0 _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .mindegv _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .maxnbr _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .maxe_01 _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .maxe_u0 _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .maxe_v0 _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .cb_u0 _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .cb_v0 _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .cb_01 _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .he_uv _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .he_u0 _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .he_v0 _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .he_01 _ t0 t1 _ x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .e_ub _ t0 t1 x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .e_lb _ t0 t1 x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .eR_lb _ t0 t1 x01 _ _ => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .R01 _ t0 t1 x01 => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .Ru0 _ t0 t1 x01 => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .Rv0 _ t0 t1 x01 => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .VNa_0 _ t0 t1 x01 => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .comp_A _ t0 t1 x01 => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .eqAB_uv _ t0 t1 x01 => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | .eqAB_01 _ t0 t1 x01 => t0.beq c0 && t1.beq c1 && boolEq x01 e01
  | _ => false

private lemma matchTri_false_of_matchPair_false (g : R4) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
    (h : matchPair g t0 t1 x01 = false) : matchTri g t0 t1 t2 x01 x02 x12 = false := by
  rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  cases c0 <;> cases c1 <;> cases t0 <;> cases t1 <;> cases e01 <;> cases x01 <;>
    simp_all [matchPair, matchTri, C3.beq, boolEq]

private lemma linHasPair_zero (t0 t1 : C3) (x01 : Bool) (l : LinItem) (g : R4)
    (h1 : linHasPair t0 t1 x01 l = true) (h2 : matchPair g t0 t1 x01 = false) :
    evalLinItem l g = 0 := by
  cases l <;> dsimp only [linHasPair] at h1
  all_goals try (exact absurd h1 (by decide))
  all_goals
    simp only [Bool.and_eq_true, C3.beq_eq_true, boolEq_eq_true] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
    dsimp only [evalLinItem]
    first
    | (rw [h2]; simp)
    | (rw [matchTri_false_of_matchPair_false g _ _ _ _ _ _ h2]; simp)

private def sosHasC0 (c0 : C3) : SosItem → Bool
  | .q1w_heuv _ t0 _ => t0.beq c0
  | .q1w_d0 _ t0 _ => t0.beq c0
  | .q1w_cbu0 _ t0 _ => t0.beq c0
  | .q1w_cbv0 _ t0 _ => t0.beq c0
  | .q1w_heu0 _ t0 _ => t0.beq c0
  | .q1w_hev0 _ t0 _ => t0.beq c0
  | .q1w_maxeu0 _ t0 _ => t0.beq c0
  | .q1w_maxev0 _ t0 _ => t0.beq c0
  | .q1w_mindeg0 _ t0 _ => t0.beq c0
  | _ => false

private lemma sosHasC0_zero (t0 : C3) (s : SosItem) (g : R4)
    (h1 : sosHasC0 t0 s = true) (h2 : g.c0.beq t0 = false) : evalSosItem s g = 0 := by
  cases s <;> dsimp only [sosHasC0] at h1
  all_goals try (exact absurd h1 (by decide))
  all_goals
    have heq := (C3.beq_eq_true _ t0).mp h1
    subst heq
    simp [evalSosItem, h2]

private def sosHasPair (t0 t1 : C3) (x01 : Bool) : SosItem → Bool
  | .q2v _ a b e _ => a.beq t0 && b.beq t1 && boolEq e x01
  | _ => false

private lemma sosHasPair_zero (t0 t1 : C3) (x01 : Bool) (s : SosItem) (g : R4)
    (h1 : sosHasPair t0 t1 x01 s = true) (h2 : matchPair g t0 t1 x01 = false) :
    evalSosItem s g = 0 := by
  cases s <;> dsimp only [sosHasPair] at h1
  all_goals try (exact absurd h1 (by decide))
  simp only [Bool.and_eq_true, C3.beq_eq_true, boolEq_eq_true] at h1
  rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
  simp [evalSosItem, h2]

private lemma foldl_add_zero {α : Type} (f : α → ℤ) (xs : List α) (a : ℤ)
    (h : ∀ x ∈ xs, f x = 0) : xs.foldl (fun acc x => acc + f x) a = a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h x List.mem_cons_self, add_zero]
    exact ih a (fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma c3Buckets_foldl {α : Type} (f : α → R4 → ℤ) (p : C3 → α → Bool)
    (hz : ∀ t0 x g, p t0 x = true → g.c0.beq t0 = false → f x g = 0)
    (cb : C3Buckets α) (hok : cb.ok p = true) (g : R4) (a : ℤ) :
    cb.toList.foldl (fun acc x => acc + f x g) a =
      (cb.get g.c0).foldl (fun acc x => acc + f x g) a := by
  simp only [C3Buckets.ok, Bool.and_eq_true, List.all_eq_true] at hok
  rcases hok with ⟨⟨ha, hb⟩, hr⟩
  rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  dsimp only [C3Buckets.toList, C3Buckets.get]
  simp only [List.foldl_append]
  cases c0
  · rw [foldl_add_zero (fun x => f x _) cb.b _ (fun x hx => hz .b x _ (hb x hx) rfl),
        foldl_add_zero (fun x => f x _) cb.r _ (fun x hx => hz .r x _ (hr x hx) rfl)]
  · rw [foldl_add_zero (fun x => f x _) cb.a _ (fun x hx => hz .a x _ (ha x hx) rfl),
        foldl_add_zero (fun x => f x _) cb.r _ (fun x hx => hz .r x _ (hr x hx) rfl)]
  · rw [foldl_add_zero (fun x => f x _) cb.a _ (fun x hx => hz .a x _ (ha x hx) rfl),
        foldl_add_zero (fun x => f x _) cb.b _ (fun x hx => hz .b x _ (hb x hx) rfl)]

private lemma pairBuckets_foldl {α : Type} (f : α → R4 → ℤ) (p : C3 → C3 → Bool → α → Bool)
    (hz : ∀ t0 t1 x01 x g, p t0 t1 x01 x = true → matchPair g t0 t1 x01 = false → f x g = 0)
    (pb : PairBuckets α) (hok : pb.ok p = true) (g : R4) (a : ℤ) :
    pb.toList.foldl (fun acc x => acc + f x g) a =
      (pb.get g.c0 g.c1 g.e01).foldl (fun acc x => acc + f x g) a := by
  simp only [PairBuckets.ok, Bool.and_eq_true, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  dsimp only [PairBuckets.toList, PairBuckets.get]
  simp only [List.foldl_append]
  cases c0 <;> cases c1 <;> cases e01
  all_goals
    try rw [foldl_add_zero (fun x => f x _) pb.aa0 _ (fun x hx => hz .a .a false x _ (h0 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.ab0 _ (fun x hx => hz .a .b false x _ (h1 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.ab1 _ (fun x hx => hz .a .b true x _ (h2 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.ar0 _ (fun x hx => hz .a .r false x _ (h3 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.ar1 _ (fun x hx => hz .a .r true x _ (h4 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.ba0 _ (fun x hx => hz .b .a false x _ (h5 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.ba1 _ (fun x hx => hz .b .a true x _ (h6 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.bb0 _ (fun x hx => hz .b .b false x _ (h7 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.br0 _ (fun x hx => hz .b .r false x _ (h8 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.br1 _ (fun x hx => hz .b .r true x _ (h9 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.ra0 _ (fun x hx => hz .r .a false x _ (h10 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.ra1 _ (fun x hx => hz .r .a true x _ (h11 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.rb0 _ (fun x hx => hz .r .b false x _ (h12 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.rb1 _ (fun x hx => hz .r .b true x _ (h13 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.rr0 _ (fun x hx => hz .r .r false x _ (h14 x hx) rfl)]
    try rw [foldl_add_zero (fun x => f x _) pb.rr1 _ (fun x hx => hz .r .r true x _ (h15 x hx) rfl)]
    try rfl

private structure CertBuckets where
  linAny : List LinItem
  linC0 : C3Buckets LinItem
  linPair : PairBuckets LinItem
  sosAny : List SosItem
  sosC0 : C3Buckets SosItem
  sosPair : PairBuckets SosItem

private def CertBuckets.allLin (b : CertBuckets) : List LinItem :=
  b.linAny ++ b.linC0.toList ++ b.linPair.toList

private def CertBuckets.allSos (b : CertBuckets) : List SosItem :=
  b.sosAny ++ b.sosC0.toList ++ b.sosPair.toList

private def CertBuckets.ok (b : CertBuckets) : Bool :=
  b.linC0.ok linHasC0 && b.linPair.ok linHasPair &&
  b.sosC0.ok sosHasC0 && b.sosPair.ok sosHasPair

-- Evaluate only the certificate items whose color and edge guards can match.
private def evalBucketsFast (b : CertBuckets) (g : R4) : ℤ :=
  let a0 := b.linAny.foldl (fun acc l => Int.add acc (evalLinItem l g)) 0
  let a1 := (b.linC0.get g.c0).foldl (fun acc l => Int.add acc (evalLinItem l g)) a0
  let a2 := (b.linPair.get g.c0 g.c1 g.e01).foldl (fun acc l => Int.add acc (evalLinItem l g)) a1
  let a3 := b.sosAny.foldl (fun acc s => Int.add acc (evalSosItem s g)) a2
  let a4 := (b.sosC0.get g.c0).foldl (fun acc s => Int.add acc (evalSosItem s g)) a3
  (b.sosPair.get g.c0 g.c1 g.e01).foldl (fun acc s => Int.add acc (evalSosItem s g)) a4

private lemma evalBucketsFast_eq (b : CertBuckets) (hok : b.ok = true) (g : R4) :
    evalBucketsFast b g = evalCert b.allLin b.allSos g := by
  simp only [CertBuckets.ok, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨hlc, hlp⟩, hsc⟩, hsp⟩
  unfold evalBucketsFast evalCert CertBuckets.allLin CertBuckets.allSos
  simp only [List.foldl_append]
  rw [c3Buckets_foldl evalLinItem linHasC0 linHasC0_zero b.linC0 hlc g]
  rw [pairBuckets_foldl evalLinItem linHasPair linHasPair_zero b.linPair hlp g]
  rw [c3Buckets_foldl evalSosItem sosHasC0 sosHasC0_zero b.sosC0 hsc g]
  rw [pairBuckets_foldl evalSosItem sosHasPair sosHasPair_zero b.sosPair hsp g]
  rfl

private def removeOneR4 (x : R4) : List R4 → Option (List R4)
  | [] => none
  | y :: ys => if R4.beq x y then some ys else (removeOneR4 x ys).map (y :: ·)

private lemma removeOneR4_sum (F : R4 → ℤ) (x : R4) :
    ∀ (xs ys : List R4), removeOneR4 x xs = some ys →
      (xs.map F).sum = F x + (ys.map F).sum
  | [], _, h => by simp [removeOneR4] at h
  | y :: xs, ys, h => by
    dsimp only [removeOneR4] at h
    cases hxy : R4.beq x y with
    | true =>
      rw [hxy] at h; simp only [ite_true, Option.some.injEq] at h; subst h
      have heq : x = y := R4.eq_of_beq hxy
      subst heq; simp [List.map_cons, List.sum_cons]
    | false =>
      rw [hxy] at h; simp only [Bool.false_eq_true, ite_false] at h
      cases hr : removeOneR4 x xs with
      | none => rw [hr] at h; simp at h
      | some zs =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have ih := removeOneR4_sum F x xs zs hr
        simp only [List.map_cons, List.sum_cons, ih]; ring

private def removeManyR4 (x : R4) : ℕ → List R4 → Option (List R4)
  | 0, xs => some xs
  | k + 1, xs => match removeOneR4 x xs with | none => none | some ys => removeManyR4 x k ys

private lemma removeManyR4_sum (F : R4 → ℤ) (x : R4) :
    ∀ (k : ℕ) (xs ys : List R4), removeManyR4 x k xs = some ys →
      (xs.map F).sum = (k : ℤ) * F x + (ys.map F).sum
  | 0, xs, ys, h => by simp [removeManyR4] at h; subst h; simp
  | k + 1, xs, ys, h => by
    dsimp only [removeManyR4] at h
    cases hr : removeOneR4 x xs with
    | none => rw [hr] at h; simp at h
    | some zs =>
      rw [hr] at h
      have h1 := removeOneR4_sum F x xs zs hr
      have h2 := removeManyR4_sum F x k zs ys h
      rw [h1, h2]; push_cast; ring

private def verifyOrbit : List (R4 × ℕ) → List R4 → Bool
  | [], xs => xs.isEmpty
  | (x, k) :: rest, xs =>
    match removeManyR4 x k xs with
    | none => false
    | some ys => verifyOrbit rest ys

private def symEvalOrbit (F : R4 → ℤ) (orb : List (R4 × ℕ)) : ℤ :=
  orb.foldl (fun acc p => if p.2 == 1 then Int.add acc (F p.1) else Int.add acc (Int.mul (Int.ofNat p.2) (F p.1))) 0

private lemma verifyOrbit_sum (F : R4 → ℤ) :
    ∀ (orb : List (R4 × ℕ)) (xs : List R4) (a : ℤ),
      verifyOrbit orb xs = true →
      orb.foldl (fun acc p => if p.2 == 1 then Int.add acc (F p.1) else Int.add acc (Int.mul (Int.ofNat p.2) (F p.1))) a =
      a + (xs.map F).sum
  | [], xs, a, h => by
    cases xs with
    | nil => simp
    | cons _ _ => simp [verifyOrbit] at h
  | (x, k) :: rest, xs, a, h => by
    dsimp only [verifyOrbit] at h
    cases hr : removeManyR4 x k xs with
    | none => rw [hr] at h; simp at h
    | some ys =>
      rw [hr] at h
      rw [List.foldl_cons, verifyOrbit_sum F rest ys _ h, removeManyR4_sum F x k xs ys hr]
      by_cases hk : (k == 1) = true
      · have hk1 : k = 1 := beq_iff_eq.mp hk
        subst hk1; simp only [beq_self_eq_true, ite_true]; change a + F x + _ = _; ring
      · simp only [hk, ite_false]; change a + (k : ℤ) * F x + _ = _; ring

private lemma symEvalOrbit_eq (F : R4 → ℤ) (g : R4) (orb : List (R4 × ℕ))
    (h : verifyOrbit orb (allPerms4.map (fun q => permR4 q g)) = true) :
    symEvalOrbit F orb = symEval F g := by
  dsimp only [symEvalOrbit, symEval]
  rw [verifyOrbit_sum F orb _ 0 h, zero_add, List.map_map]
  rfl

private lemma list_all_of_zip_orbits (F : R4 → ℤ) :
    ∀ (gs : List R4) (orbs : List (List (R4 × ℕ))),
      gs.length = orbs.length →
      (List.zip gs orbs).all (fun p => verifyOrbit p.2 (allPerms4.map (fun q => permR4 q p.1))) = true →
      orbs.all (fun orb => isNegInt (symEvalOrbit F orb)) = true →
      gs.all (fun g => isNegInt (symEval F g)) = true
  | [], [], _, _, _ => rfl
  | g :: gs, orb :: orbs, hlen, hok, hall => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hok hall ⊢
    refine ⟨?_, list_all_of_zip_orbits F gs orbs hlen hok.2 hall.2⟩
    rw [← symEvalOrbit_eq F g orb hok.1]
    exact hall.1
private abbrev bf : Bool := false
private abbrev bt : Bool := true

private def allCanonOrbits : List (List (R4 × ℕ)) := [
[(⟨.a,.a,.a,.a,bf,bf,bf,bf,bf,bf⟩,24)],
[(⟨.a,.a,.a,.b,bf,bf,bf,bf,bf,bf⟩,6),(⟨.a,.a,.b,.a,bf,bf,bf,bf,bf,bf⟩,6),(⟨.a,.b,.a,.a,bf,bf,bf,bf,bf,bf⟩,6),(⟨.b,.a,.a,.a,bf,bf,bf,bf,bf,bf⟩,6)],
[(⟨.a,.a,.a,.b,bf,bf,bt,bf,bf,bf⟩,2),(⟨.a,.a,.b,.a,bf,bt,bf,bf,bf,bf⟩,2),(⟨.a,.b,.a,.a,bt,bf,bf,bf,bf,bf⟩,2),(⟨.a,.a,.a,.b,bf,bf,bf,bf,bt,bf⟩,2),(⟨.a,.a,.b,.a,bf,bf,bf,bt,bf,bf⟩,2),(⟨.a,.a,.a,.b,bf,bf,bf,bf,bf,bt⟩,2),(⟨.a,.a,.b,.a,bf,bf,bf,bf,bf,bt⟩,2),(⟨.a,.b,.a,.a,bf,bf,bf,bt,bf,bf⟩,2),(⟨.a,.b,.a,.a,bf,bf,bf,bf,bt,bf⟩,2),(⟨.b,.a,.a,.a,bt,bf,bf,bf,bf,bf⟩,2),(⟨.b,.a,.a,.a,bf,bt,bf,bf,bf,bf⟩,2),(⟨.b,.a,.a,.a,bf,bf,bt,bf,bf,bf⟩,2)],
[(⟨.a,.a,.a,.b,bf,bf,bt,bf,bt,bf⟩,2),(⟨.a,.a,.b,.a,bf,bt,bf,bt,bf,bf⟩,2),(⟨.a,.a,.a,.b,bf,bf,bt,bf,bf,bt⟩,2),(⟨.a,.a,.b,.a,bf,bt,bf,bf,bf,bt⟩,2),(⟨.a,.b,.a,.a,bt,bf,bf,bt,bf,bf⟩,2),(⟨.a,.b,.a,.a,bt,bf,bf,bf,bt,bf⟩,2),(⟨.a,.a,.a,.b,bf,bf,bf,bf,bt,bt⟩,2),(⟨.a,.a,.b,.a,bf,bf,bf,bt,bf,bt⟩,2),(⟨.a,.b,.a,.a,bf,bf,bf,bt,bt,bf⟩,2),(⟨.b,.a,.a,.a,bt,bt,bf,bf,bf,bf⟩,2),(⟨.b,.a,.a,.a,bt,bf,bt,bf,bf,bf⟩,2),(⟨.b,.a,.a,.a,bf,bt,bt,bf,bf,bf⟩,2)],
[(⟨.a,.a,.a,.b,bf,bf,bt,bf,bt,bt⟩,6),(⟨.a,.a,.b,.a,bf,bt,bf,bt,bf,bt⟩,6),(⟨.a,.b,.a,.a,bt,bf,bf,bt,bt,bf⟩,6),(⟨.b,.a,.a,.a,bt,bt,bt,bf,bf,bf⟩,6)],
[(⟨.a,.a,.a,.r,bf,bf,bf,bf,bf,bf⟩,6),(⟨.a,.a,.r,.a,bf,bf,bf,bf,bf,bf⟩,6),(⟨.a,.r,.a,.a,bf,bf,bf,bf,bf,bf⟩,6),(⟨.r,.a,.a,.a,bf,bf,bf,bf,bf,bf⟩,6)],
[(⟨.a,.a,.a,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.a,.a,.r,.a,bf,bt,bf,bf,bf,bf⟩,2),(⟨.a,.r,.a,.a,bt,bf,bf,bf,bf,bf⟩,2),(⟨.a,.a,.a,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.a,.a,.r,.a,bf,bf,bf,bt,bf,bf⟩,2),(⟨.a,.a,.a,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.a,.a,.r,.a,bf,bf,bf,bf,bf,bt⟩,2),(⟨.a,.r,.a,.a,bf,bf,bf,bt,bf,bf⟩,2),(⟨.a,.r,.a,.a,bf,bf,bf,bf,bt,bf⟩,2),(⟨.r,.a,.a,.a,bt,bf,bf,bf,bf,bf⟩,2),(⟨.r,.a,.a,.a,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.a,.a,.a,bf,bf,bt,bf,bf,bf⟩,2)],
[(⟨.a,.a,.a,.r,bf,bf,bt,bf,bt,bf⟩,2),(⟨.a,.a,.r,.a,bf,bt,bf,bt,bf,bf⟩,2),(⟨.a,.a,.a,.r,bf,bf,bt,bf,bf,bt⟩,2),(⟨.a,.a,.r,.a,bf,bt,bf,bf,bf,bt⟩,2),(⟨.a,.r,.a,.a,bt,bf,bf,bt,bf,bf⟩,2),(⟨.a,.r,.a,.a,bt,bf,bf,bf,bt,bf⟩,2),(⟨.a,.a,.a,.r,bf,bf,bf,bf,bt,bt⟩,2),(⟨.a,.a,.r,.a,bf,bf,bf,bt,bf,bt⟩,2),(⟨.a,.r,.a,.a,bf,bf,bf,bt,bt,bf⟩,2),(⟨.r,.a,.a,.a,bt,bt,bf,bf,bf,bf⟩,2),(⟨.r,.a,.a,.a,bt,bf,bt,bf,bf,bf⟩,2),(⟨.r,.a,.a,.a,bf,bt,bt,bf,bf,bf⟩,2)],
[(⟨.a,.a,.a,.r,bf,bf,bt,bf,bt,bt⟩,6),(⟨.a,.a,.r,.a,bf,bt,bf,bt,bf,bt⟩,6),(⟨.a,.r,.a,.a,bt,bf,bf,bt,bt,bf⟩,6),(⟨.r,.a,.a,.a,bt,bt,bt,bf,bf,bf⟩,6)],
[(⟨.a,.a,.b,.b,bf,bf,bf,bf,bf,bf⟩,4),(⟨.a,.b,.a,.b,bf,bf,bf,bf,bf,bf⟩,4),(⟨.a,.b,.b,.a,bf,bf,bf,bf,bf,bf⟩,4),(⟨.b,.a,.a,.b,bf,bf,bf,bf,bf,bf⟩,4),(⟨.b,.a,.b,.a,bf,bf,bf,bf,bf,bf⟩,4),(⟨.b,.b,.a,.a,bf,bf,bf,bf,bf,bf⟩,4)],
[(⟨.a,.a,.b,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.a,.a,.b,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.a,.b,.a,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.b,.b,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.b,.a,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.a,.b,.b,.a,bf,bt,bf,bf,bf,bf⟩,1),(⟨.a,.a,.b,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.a,.b,.b,bf,bf,bf,bf,bt,bf⟩,1),(⟨.a,.b,.a,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.b,.b,.a,bf,bf,bf,bf,bt,bf⟩,1),(⟨.a,.b,.a,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.a,.b,.b,.a,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.a,.a,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.a,.b,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.a,.a,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.a,.b,.a,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.b,.a,.a,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.b,.a,.a,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.a,.a,.b,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.a,.b,.a,bf,bf,bf,bt,bf,bf⟩,1),(⟨.b,.a,.a,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.a,.b,.a,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.b,.a,.a,bf,bf,bf,bt,bf,bf⟩,1),(⟨.b,.b,.a,.a,bf,bf,bf,bf,bt,bf⟩,1)],
[(⟨.a,.a,.b,.b,bf,bt,bt,bf,bf,bf⟩,2),(⟨.a,.b,.a,.b,bt,bf,bt,bf,bf,bf⟩,2),(⟨.a,.b,.b,.a,bt,bt,bf,bf,bf,bf⟩,2),(⟨.a,.a,.b,.b,bf,bf,bf,bt,bt,bf⟩,2),(⟨.a,.b,.a,.b,bf,bf,bf,bt,bf,bt⟩,2),(⟨.a,.b,.b,.a,bf,bf,bf,bf,bt,bt⟩,2),(⟨.b,.a,.a,.b,bt,bf,bf,bf,bt,bf⟩,2),(⟨.b,.a,.b,.a,bt,bf,bf,bt,bf,bf⟩,2),(⟨.b,.a,.a,.b,bf,bt,bf,bf,bf,bt⟩,2),(⟨.b,.a,.b,.a,bf,bf,bt,bf,bf,bt⟩,2),(⟨.b,.b,.a,.a,bf,bt,bf,bt,bf,bf⟩,2),(⟨.b,.b,.a,.a,bf,bf,bt,bf,bt,bf⟩,2)],
[(⟨.a,.a,.b,.b,bf,bt,bf,bt,bf,bf⟩,2),(⟨.a,.a,.b,.b,bf,bf,bt,bf,bt,bf⟩,2),(⟨.a,.b,.a,.b,bt,bf,bf,bt,bf,bf⟩,2),(⟨.a,.b,.b,.a,bt,bf,bf,bf,bt,bf⟩,2),(⟨.a,.b,.a,.b,bf,bf,bt,bf,bf,bt⟩,2),(⟨.a,.b,.b,.a,bf,bt,bf,bf,bf,bt⟩,2),(⟨.b,.a,.a,.b,bt,bt,bf,bf,bf,bf⟩,2),(⟨.b,.a,.b,.a,bt,bf,bt,bf,bf,bf⟩,2),(⟨.b,.b,.a,.a,bf,bt,bt,bf,bf,bf⟩,2),(⟨.b,.a,.a,.b,bf,bf,bf,bf,bt,bt⟩,2),(⟨.b,.a,.b,.a,bf,bf,bf,bt,bf,bt⟩,2),(⟨.b,.b,.a,.a,bf,bf,bf,bt,bt,bf⟩,2)],
[(⟨.a,.a,.b,.b,bf,bf,bt,bt,bf,bf⟩,2),(⟨.a,.a,.b,.b,bf,bt,bf,bf,bt,bf⟩,2),(⟨.a,.b,.a,.b,bf,bf,bt,bt,bf,bf⟩,2),(⟨.a,.b,.b,.a,bf,bt,bf,bf,bt,bf⟩,2),(⟨.a,.b,.a,.b,bt,bf,bf,bf,bf,bt⟩,2),(⟨.a,.b,.b,.a,bt,bf,bf,bf,bf,bt⟩,2),(⟨.b,.a,.a,.b,bf,bt,bf,bf,bt,bf⟩,2),(⟨.b,.a,.b,.a,bf,bf,bt,bt,bf,bf⟩,2),(⟨.b,.a,.a,.b,bt,bf,bf,bf,bf,bt⟩,2),(⟨.b,.a,.b,.a,bt,bf,bf,bf,bf,bt⟩,2),(⟨.b,.b,.a,.a,bf,bf,bt,bt,bf,bf⟩,2),(⟨.b,.b,.a,.a,bf,bt,bf,bf,bt,bf⟩,2)],
[(⟨.a,.a,.b,.b,bf,bt,bt,bt,bf,bf⟩,1),(⟨.a,.a,.b,.b,bf,bt,bt,bf,bt,bf⟩,1),(⟨.a,.b,.a,.b,bt,bf,bt,bt,bf,bf⟩,1),(⟨.a,.b,.b,.a,bt,bt,bf,bf,bt,bf⟩,1),(⟨.a,.b,.a,.b,bt,bf,bt,bf,bf,bt⟩,1),(⟨.a,.b,.b,.a,bt,bt,bf,bf,bf,bt⟩,1),(⟨.a,.a,.b,.b,bf,bt,bf,bt,bt,bf⟩,1),(⟨.a,.a,.b,.b,bf,bf,bt,bt,bt,bf⟩,1),(⟨.a,.b,.a,.b,bt,bf,bf,bt,bf,bt⟩,1),(⟨.a,.b,.b,.a,bt,bf,bf,bf,bt,bt⟩,1),(⟨.a,.b,.a,.b,bf,bf,bt,bt,bf,bt⟩,1),(⟨.a,.b,.b,.a,bf,bt,bf,bf,bt,bt⟩,1),(⟨.b,.a,.a,.b,bt,bt,bf,bf,bt,bf⟩,1),(⟨.b,.a,.b,.a,bt,bf,bt,bt,bf,bf⟩,1),(⟨.b,.a,.a,.b,bt,bt,bf,bf,bf,bt⟩,1),(⟨.b,.a,.b,.a,bt,bf,bt,bf,bf,bt⟩,1),(⟨.b,.b,.a,.a,bf,bt,bt,bt,bf,bf⟩,1),(⟨.b,.b,.a,.a,bf,bt,bt,bf,bt,bf⟩,1),(⟨.b,.a,.a,.b,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.a,.b,.a,bt,bf,bf,bt,bf,bt⟩,1),(⟨.b,.a,.a,.b,bf,bt,bf,bf,bt,bt⟩,1),(⟨.b,.a,.b,.a,bf,bf,bt,bt,bf,bt⟩,1),(⟨.b,.b,.a,.a,bf,bt,bf,bt,bt,bf⟩,1),(⟨.b,.b,.a,.a,bf,bf,bt,bt,bt,bf⟩,1)],
[(⟨.a,.a,.b,.b,bf,bt,bt,bt,bt,bf⟩,4),(⟨.a,.b,.a,.b,bt,bf,bt,bt,bf,bt⟩,4),(⟨.a,.b,.b,.a,bt,bt,bf,bf,bt,bt⟩,4),(⟨.b,.a,.a,.b,bt,bt,bf,bf,bt,bt⟩,4),(⟨.b,.a,.b,.a,bt,bf,bt,bt,bf,bt⟩,4),(⟨.b,.b,.a,.a,bf,bt,bt,bt,bt,bf⟩,4)],
[(⟨.a,.a,.b,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.a,.a,.r,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.a,.b,.a,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.a,.b,.r,.a,bf,bf,bf,bf,bf,bf⟩,2),(⟨.a,.r,.a,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.a,.r,.b,.a,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.a,.a,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.a,.r,.a,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.r,.a,.a,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.a,.a,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.a,.b,.a,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.b,.a,.a,bf,bf,bf,bf,bf,bf⟩,2)],
[(⟨.a,.a,.b,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.a,.a,.r,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.a,.b,.a,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.b,.r,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.r,.a,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.a,.r,.b,.a,bf,bt,bf,bf,bf,bf⟩,1),(⟨.a,.a,.b,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.a,.r,.b,bf,bf,bf,bf,bt,bf⟩,1),(⟨.a,.b,.a,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.b,.r,.a,bf,bf,bf,bf,bt,bf⟩,1),(⟨.a,.r,.a,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.a,.r,.b,.a,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.a,.a,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.a,.r,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.a,.a,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.a,.r,.a,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.r,.a,.a,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.r,.a,.a,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.a,.a,.b,bf,bf,bf,bf,bt,bf⟩,1),(⟨.r,.a,.b,.a,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.a,.a,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.a,.b,.a,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.b,.a,.a,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.b,.a,.a,bf,bf,bf,bf,bt,bf⟩,1)],
[(⟨.a,.a,.b,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.a,.a,.r,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.a,.b,.a,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.a,.b,.r,.a,bf,bt,bf,bf,bf,bf⟩,1),(⟨.a,.r,.a,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.r,.b,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.a,.b,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.a,.a,.r,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.b,.a,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.a,.b,.r,.a,bf,bf,bf,bf,bf,bt⟩,1),(⟨.a,.r,.a,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.r,.b,.a,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.a,.a,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.a,.r,.a,bf,bf,bf,bt,bf,bf⟩,1),(⟨.b,.a,.a,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.a,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.r,.a,.a,bf,bf,bf,bt,bf,bf⟩,1),(⟨.b,.r,.a,.a,bf,bf,bf,bf,bt,bf⟩,1),(⟨.r,.a,.a,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.a,.b,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.a,.a,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.b,.a,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.b,.a,.a,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.b,.a,.a,bf,bf,bt,bf,bf,bf⟩,1)],
[(⟨.a,.a,.b,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.a,.a,.r,.b,bf,bt,bt,bf,bf,bf⟩,1),(⟨.a,.b,.a,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.a,.b,.r,.a,bt,bt,bf,bf,bf,bf⟩,1),(⟨.a,.r,.a,.b,bt,bf,bt,bf,bf,bf⟩,1),(⟨.a,.r,.b,.a,bt,bt,bf,bf,bf,bf⟩,1),(⟨.a,.a,.b,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.a,.a,.r,.b,bf,bf,bf,bt,bt,bf⟩,1),(⟨.a,.b,.a,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.a,.b,.r,.a,bf,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.a,.b,bf,bf,bf,bt,bf,bt⟩,1),(⟨.a,.r,.b,.a,bf,bf,bf,bf,bt,bt⟩,1),(⟨.b,.a,.a,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.b,.a,.r,.a,bt,bf,bf,bt,bf,bf⟩,1),(⟨.b,.a,.a,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.a,bf,bf,bt,bf,bf,bt⟩,1),(⟨.b,.r,.a,.a,bf,bt,bf,bt,bf,bf⟩,1),(⟨.b,.r,.a,.a,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.a,.a,.b,bt,bf,bf,bf,bt,bf⟩,1),(⟨.r,.a,.b,.a,bt,bf,bf,bt,bf,bf⟩,1),(⟨.r,.a,.a,.b,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.b,.a,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.b,.a,.a,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.b,.a,.a,bf,bf,bt,bf,bt,bf⟩,1)],
[(⟨.a,.a,.b,.r,bf,bt,bf,bt,bf,bf⟩,2),(⟨.a,.a,.r,.b,bf,bf,bt,bf,bt,bf⟩,2),(⟨.a,.b,.a,.r,bt,bf,bf,bt,bf,bf⟩,2),(⟨.a,.b,.r,.a,bt,bf,bf,bf,bt,bf⟩,2),(⟨.a,.r,.a,.b,bf,bf,bt,bf,bf,bt⟩,2),(⟨.a,.r,.b,.a,bf,bt,bf,bf,bf,bt⟩,2),(⟨.b,.a,.a,.r,bt,bt,bf,bf,bf,bf⟩,2),(⟨.b,.a,.r,.a,bt,bf,bt,bf,bf,bf⟩,2),(⟨.b,.r,.a,.a,bf,bt,bt,bf,bf,bf⟩,2),(⟨.r,.a,.a,.b,bf,bf,bf,bf,bt,bt⟩,2),(⟨.r,.a,.b,.a,bf,bf,bf,bt,bf,bt⟩,2),(⟨.r,.b,.a,.a,bf,bf,bf,bt,bt,bf⟩,2)],
[(⟨.a,.a,.b,.r,bf,bf,bt,bt,bf,bf⟩,1),(⟨.a,.a,.r,.b,bf,bt,bf,bf,bt,bf⟩,1),(⟨.a,.b,.a,.r,bf,bf,bt,bt,bf,bf⟩,1),(⟨.a,.b,.r,.a,bf,bt,bf,bf,bt,bf⟩,1),(⟨.a,.r,.a,.b,bt,bf,bf,bf,bf,bt⟩,1),(⟨.a,.r,.b,.a,bt,bf,bf,bf,bf,bt⟩,1),(⟨.a,.a,.b,.r,bf,bt,bf,bf,bt,bf⟩,1),(⟨.a,.a,.r,.b,bf,bf,bt,bt,bf,bf⟩,1),(⟨.a,.b,.a,.r,bt,bf,bf,bf,bf,bt⟩,1),(⟨.a,.b,.r,.a,bt,bf,bf,bf,bf,bt⟩,1),(⟨.a,.r,.a,.b,bf,bf,bt,bt,bf,bf⟩,1),(⟨.a,.r,.b,.a,bf,bt,bf,bf,bt,bf⟩,1),(⟨.b,.a,.a,.r,bf,bt,bf,bf,bt,bf⟩,1),(⟨.b,.a,.r,.a,bf,bf,bt,bt,bf,bf⟩,1),(⟨.b,.a,.a,.r,bt,bf,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.a,bt,bf,bf,bf,bf,bt⟩,1),(⟨.b,.r,.a,.a,bf,bf,bt,bt,bf,bf⟩,1),(⟨.b,.r,.a,.a,bf,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.a,.b,bt,bf,bf,bf,bf,bt⟩,1),(⟨.r,.a,.b,.a,bt,bf,bf,bf,bf,bt⟩,1),(⟨.r,.a,.a,.b,bf,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.b,.a,bf,bf,bt,bt,bf,bf⟩,1),(⟨.r,.b,.a,.a,bf,bt,bf,bf,bt,bf⟩,1),(⟨.r,.b,.a,.a,bf,bf,bt,bt,bf,bf⟩,1)],
[(⟨.a,.a,.b,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.a,.a,.r,.b,bf,bt,bt,bf,bt,bf⟩,1),(⟨.a,.b,.a,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.a,.b,.r,.a,bt,bt,bf,bf,bt,bf⟩,1),(⟨.a,.r,.a,.b,bt,bf,bt,bf,bf,bt⟩,1),(⟨.a,.r,.b,.a,bt,bt,bf,bf,bf,bt⟩,1),(⟨.a,.a,.b,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.a,.a,.r,.b,bf,bf,bt,bt,bt,bf⟩,1),(⟨.a,.b,.a,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.a,.b,.r,.a,bt,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.a,.b,bf,bf,bt,bt,bf,bt⟩,1),(⟨.a,.r,.b,.a,bf,bt,bf,bf,bt,bt⟩,1),(⟨.b,.a,.a,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.b,.a,.r,.a,bt,bf,bt,bt,bf,bf⟩,1),(⟨.b,.a,.a,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.a,bt,bf,bt,bf,bf,bt⟩,1),(⟨.b,.r,.a,.a,bf,bt,bt,bt,bf,bf⟩,1),(⟨.b,.r,.a,.a,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.a,.a,.b,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.a,.b,.a,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.a,.a,.b,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.a,.b,.a,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.b,.a,.a,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.b,.a,.a,bf,bf,bt,bt,bt,bf⟩,1)],
[(⟨.a,.a,.b,.r,bf,bf,bt,bf,bt,bf⟩,2),(⟨.a,.a,.r,.b,bf,bt,bf,bt,bf,bf⟩,2),(⟨.a,.b,.a,.r,bf,bf,bt,bf,bf,bt⟩,2),(⟨.a,.b,.r,.a,bf,bt,bf,bf,bf,bt⟩,2),(⟨.a,.r,.a,.b,bt,bf,bf,bt,bf,bf⟩,2),(⟨.a,.r,.b,.a,bt,bf,bf,bf,bt,bf⟩,2),(⟨.b,.a,.a,.r,bf,bf,bf,bf,bt,bt⟩,2),(⟨.b,.a,.r,.a,bf,bf,bf,bt,bf,bt⟩,2),(⟨.b,.r,.a,.a,bf,bf,bf,bt,bt,bf⟩,2),(⟨.r,.a,.a,.b,bt,bt,bf,bf,bf,bf⟩,2),(⟨.r,.a,.b,.a,bt,bf,bt,bf,bf,bf⟩,2),(⟨.r,.b,.a,.a,bf,bt,bt,bf,bf,bf⟩,2)],
[(⟨.a,.a,.b,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.a,.a,.r,.b,bf,bt,bt,bt,bf,bf⟩,1),(⟨.a,.b,.a,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.a,.b,.r,.a,bt,bt,bf,bf,bf,bt⟩,1),(⟨.a,.r,.a,.b,bt,bf,bt,bt,bf,bf⟩,1),(⟨.a,.r,.b,.a,bt,bt,bf,bf,bt,bf⟩,1),(⟨.a,.a,.b,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.a,.a,.r,.b,bf,bt,bf,bt,bt,bf⟩,1),(⟨.a,.b,.a,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.a,.b,.r,.a,bf,bt,bf,bf,bt,bt⟩,1),(⟨.a,.r,.a,.b,bt,bf,bf,bt,bf,bt⟩,1),(⟨.a,.r,.b,.a,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.a,.a,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.a,.r,.a,bt,bf,bf,bt,bf,bt⟩,1),(⟨.b,.a,.a,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.b,.a,.r,.a,bf,bf,bt,bt,bf,bt⟩,1),(⟨.b,.r,.a,.a,bf,bt,bf,bt,bt,bf⟩,1),(⟨.b,.r,.a,.a,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.a,.a,.b,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.b,.a,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.a,.a,.b,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.b,.a,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.b,.a,.a,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.b,.a,.a,bf,bt,bt,bf,bt,bf⟩,1)],
[(⟨.a,.a,.b,.r,bf,bt,bt,bt,bt,bf⟩,2),(⟨.a,.a,.r,.b,bf,bt,bt,bt,bt,bf⟩,2),(⟨.a,.b,.a,.r,bt,bf,bt,bt,bf,bt⟩,2),(⟨.a,.b,.r,.a,bt,bt,bf,bf,bt,bt⟩,2),(⟨.a,.r,.a,.b,bt,bf,bt,bt,bf,bt⟩,2),(⟨.a,.r,.b,.a,bt,bt,bf,bf,bt,bt⟩,2),(⟨.b,.a,.a,.r,bt,bt,bf,bf,bt,bt⟩,2),(⟨.b,.a,.r,.a,bt,bf,bt,bt,bf,bt⟩,2),(⟨.b,.r,.a,.a,bf,bt,bt,bt,bt,bf⟩,2),(⟨.r,.a,.a,.b,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.a,.b,.a,bt,bf,bt,bt,bf,bt⟩,2),(⟨.r,.b,.a,.a,bf,bt,bt,bt,bt,bf⟩,2)],
[(⟨.a,.a,.b,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.a,.a,.r,.b,bf,bf,bf,bf,bf,bt⟩,2),(⟨.a,.b,.a,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.a,.b,.r,.a,bf,bf,bf,bt,bf,bf⟩,2),(⟨.a,.r,.a,.b,bf,bf,bf,bf,bt,bf⟩,2),(⟨.a,.r,.b,.a,bf,bf,bf,bt,bf,bf⟩,2),(⟨.b,.a,.a,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.b,.a,.r,.a,bf,bt,bf,bf,bf,bf⟩,2),(⟨.b,.r,.a,.a,bt,bf,bf,bf,bf,bf⟩,2),(⟨.r,.a,.a,.b,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.a,.b,.a,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.b,.a,.a,bt,bf,bf,bf,bf,bf⟩,2)],
[(⟨.a,.a,.b,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.a,.a,.r,.b,bf,bf,bt,bf,bf,bt⟩,1),(⟨.a,.b,.a,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.a,.b,.r,.a,bt,bf,bf,bt,bf,bf⟩,1),(⟨.a,.r,.a,.b,bf,bf,bt,bf,bt,bf⟩,1),(⟨.a,.r,.b,.a,bf,bt,bf,bt,bf,bf⟩,1),(⟨.a,.a,.b,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.a,.a,.r,.b,bf,bf,bf,bf,bt,bt⟩,1),(⟨.a,.b,.a,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.a,.b,.r,.a,bf,bf,bf,bt,bt,bf⟩,1),(⟨.a,.r,.a,.b,bf,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.b,.a,bf,bf,bf,bt,bf,bt⟩,1),(⟨.b,.a,.a,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.b,.a,.r,.a,bt,bt,bf,bf,bf,bf⟩,1),(⟨.b,.a,.a,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.b,.a,.r,.a,bf,bt,bt,bf,bf,bf⟩,1),(⟨.b,.r,.a,.a,bt,bt,bf,bf,bf,bf⟩,1),(⟨.b,.r,.a,.a,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.a,.a,.b,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.a,.b,.a,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.a,.a,.b,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.a,.b,.a,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.b,.a,.a,bt,bf,bf,bt,bf,bf⟩,1),(⟨.r,.b,.a,.a,bt,bf,bf,bf,bt,bf⟩,1)],
[(⟨.a,.a,.b,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.a,.a,.r,.b,bf,bt,bf,bf,bf,bt⟩,1),(⟨.a,.b,.a,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.a,.b,.r,.a,bf,bt,bf,bt,bf,bf⟩,1),(⟨.a,.r,.a,.b,bt,bf,bf,bf,bt,bf⟩,1),(⟨.a,.r,.b,.a,bt,bf,bf,bt,bf,bf⟩,1),(⟨.a,.a,.b,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.a,.a,.r,.b,bf,bf,bf,bt,bf,bt⟩,1),(⟨.a,.b,.a,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.a,.b,.r,.a,bf,bf,bf,bt,bf,bt⟩,1),(⟨.a,.r,.a,.b,bf,bf,bf,bt,bt,bf⟩,1),(⟨.a,.r,.b,.a,bf,bf,bf,bt,bt,bf⟩,1),(⟨.b,.a,.a,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.b,.a,.r,.a,bf,bt,bf,bt,bf,bf⟩,1),(⟨.b,.a,.a,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.b,.a,.r,.a,bf,bt,bf,bf,bf,bt⟩,1),(⟨.b,.r,.a,.a,bt,bf,bf,bt,bf,bf⟩,1),(⟨.b,.r,.a,.a,bt,bf,bf,bf,bt,bf⟩,1),(⟨.r,.a,.a,.b,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.a,.b,.a,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.a,.b,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.a,.b,.a,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.b,.a,.a,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.b,.a,.a,bt,bf,bt,bf,bf,bf⟩,1)],
[(⟨.a,.a,.b,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.a,.a,.r,.b,bf,bf,bt,bf,bt,bt⟩,2),(⟨.a,.b,.a,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.a,.b,.r,.a,bt,bf,bf,bt,bt,bf⟩,2),(⟨.a,.r,.a,.b,bf,bf,bt,bf,bt,bt⟩,2),(⟨.a,.r,.b,.a,bf,bt,bf,bt,bf,bt⟩,2),(⟨.b,.a,.a,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.b,.a,.r,.a,bt,bt,bt,bf,bf,bf⟩,2),(⟨.b,.r,.a,.a,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.a,.a,.b,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.a,.b,.a,bf,bt,bf,bt,bf,bt⟩,2),(⟨.r,.b,.a,.a,bt,bf,bf,bt,bt,bf⟩,2)],
[(⟨.a,.a,.b,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.a,.a,.r,.b,bf,bt,bf,bf,bt,bt⟩,1),(⟨.a,.b,.a,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.a,.b,.r,.a,bf,bt,bf,bt,bt,bf⟩,1),(⟨.a,.r,.a,.b,bt,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.b,.a,bt,bf,bf,bt,bf,bt⟩,1),(⟨.a,.a,.b,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.a,.a,.r,.b,bf,bf,bt,bt,bf,bt⟩,1),(⟨.a,.b,.a,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.a,.b,.r,.a,bt,bf,bf,bt,bf,bt⟩,1),(⟨.a,.r,.a,.b,bf,bf,bt,bt,bt,bf⟩,1),(⟨.a,.r,.b,.a,bf,bt,bf,bt,bt,bf⟩,1),(⟨.b,.a,.a,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.b,.a,.r,.a,bf,bt,bt,bt,bf,bf⟩,1),(⟨.b,.a,.a,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.b,.a,.r,.a,bt,bt,bf,bf,bf,bt⟩,1),(⟨.b,.r,.a,.a,bt,bf,bt,bt,bf,bf⟩,1),(⟨.b,.r,.a,.a,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.a,.b,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.a,.b,.a,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.a,.b,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.a,.b,.a,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.b,.a,.a,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.b,.a,.a,bt,bf,bt,bt,bf,bf⟩,1)],
[(⟨.a,.a,.b,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.a,.a,.r,.b,bf,bt,bf,bt,bf,bt⟩,2),(⟨.a,.b,.a,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.a,.b,.r,.a,bf,bt,bf,bt,bf,bt⟩,2),(⟨.a,.r,.a,.b,bt,bf,bf,bt,bt,bf⟩,2),(⟨.a,.r,.b,.a,bt,bf,bf,bt,bt,bf⟩,2),(⟨.b,.a,.a,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.b,.a,.r,.a,bf,bt,bf,bt,bf,bt⟩,2),(⟨.b,.r,.a,.a,bt,bf,bf,bt,bt,bf⟩,2),(⟨.r,.a,.a,.b,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.a,.b,.a,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.b,.a,.a,bt,bt,bt,bf,bf,bf⟩,2)],
[(⟨.a,.a,.r,.r,bf,bf,bf,bf,bf,bf⟩,4),(⟨.a,.r,.a,.r,bf,bf,bf,bf,bf,bf⟩,4),(⟨.a,.r,.r,.a,bf,bf,bf,bf,bf,bf⟩,4),(⟨.r,.a,.a,.r,bf,bf,bf,bf,bf,bf⟩,4),(⟨.r,.a,.r,.a,bf,bf,bf,bf,bf,bf⟩,4),(⟨.r,.r,.a,.a,bf,bf,bf,bf,bf,bf⟩,4)],
[(⟨.a,.a,.r,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.a,.a,.r,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.a,.r,.a,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.r,.r,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.r,.a,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.a,.r,.r,.a,bf,bt,bf,bf,bf,bf⟩,1),(⟨.a,.a,.r,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.a,.r,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.a,.r,.a,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.r,.r,.a,bf,bf,bf,bf,bt,bf⟩,1),(⟨.a,.r,.a,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.a,.r,.r,.a,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.a,.a,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.a,.r,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.a,.a,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.r,.a,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.r,.a,.a,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.r,.a,.a,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.a,.a,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.r,.a,.r,.a,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.a,.a,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.a,.r,.a,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.r,.a,.a,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.r,.a,.a,bf,bf,bf,bf,bt,bf⟩,1)],
[(⟨.a,.a,.r,.r,bf,bt,bt,bf,bf,bf⟩,2),(⟨.a,.r,.a,.r,bt,bf,bt,bf,bf,bf⟩,2),(⟨.a,.r,.r,.a,bt,bt,bf,bf,bf,bf⟩,2),(⟨.a,.a,.r,.r,bf,bf,bf,bt,bt,bf⟩,2),(⟨.a,.r,.a,.r,bf,bf,bf,bt,bf,bt⟩,2),(⟨.a,.r,.r,.a,bf,bf,bf,bf,bt,bt⟩,2),(⟨.r,.a,.a,.r,bt,bf,bf,bf,bt,bf⟩,2),(⟨.r,.a,.r,.a,bt,bf,bf,bt,bf,bf⟩,2),(⟨.r,.a,.a,.r,bf,bt,bf,bf,bf,bt⟩,2),(⟨.r,.a,.r,.a,bf,bf,bt,bf,bf,bt⟩,2),(⟨.r,.r,.a,.a,bf,bt,bf,bt,bf,bf⟩,2),(⟨.r,.r,.a,.a,bf,bf,bt,bf,bt,bf⟩,2)],
[(⟨.a,.a,.r,.r,bf,bt,bf,bt,bf,bf⟩,2),(⟨.a,.a,.r,.r,bf,bf,bt,bf,bt,bf⟩,2),(⟨.a,.r,.a,.r,bt,bf,bf,bt,bf,bf⟩,2),(⟨.a,.r,.r,.a,bt,bf,bf,bf,bt,bf⟩,2),(⟨.a,.r,.a,.r,bf,bf,bt,bf,bf,bt⟩,2),(⟨.a,.r,.r,.a,bf,bt,bf,bf,bf,bt⟩,2),(⟨.r,.a,.a,.r,bt,bt,bf,bf,bf,bf⟩,2),(⟨.r,.a,.r,.a,bt,bf,bt,bf,bf,bf⟩,2),(⟨.r,.r,.a,.a,bf,bt,bt,bf,bf,bf⟩,2),(⟨.r,.a,.a,.r,bf,bf,bf,bf,bt,bt⟩,2),(⟨.r,.a,.r,.a,bf,bf,bf,bt,bf,bt⟩,2),(⟨.r,.r,.a,.a,bf,bf,bf,bt,bt,bf⟩,2)],
[(⟨.a,.a,.r,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.a,.a,.r,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.a,.r,.a,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.a,.r,.r,.a,bf,bt,bf,bf,bt,bf⟩,2),(⟨.a,.r,.a,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.a,.r,.r,.a,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.a,.a,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.r,.a,.r,.a,bf,bf,bt,bt,bf,bf⟩,2),(⟨.r,.a,.a,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.a,.r,.a,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.a,.a,bf,bf,bt,bt,bf,bf⟩,2),(⟨.r,.r,.a,.a,bf,bt,bf,bf,bt,bf⟩,2)],
[(⟨.a,.a,.r,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.a,.a,.r,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.a,.r,.a,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.a,.r,.r,.a,bt,bt,bf,bf,bt,bf⟩,1),(⟨.a,.r,.a,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.a,.r,.r,.a,bt,bt,bf,bf,bf,bt⟩,1),(⟨.a,.a,.r,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.a,.a,.r,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.a,.r,.a,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.a,.r,.r,.a,bt,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.a,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.a,.r,.r,.a,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.a,.a,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.r,.a,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.a,.a,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.r,.a,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.a,.a,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.r,.a,.a,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.a,.a,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.a,.r,.a,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.a,.a,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.a,.r,.a,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.r,.a,.a,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.r,.a,.a,bf,bf,bt,bt,bt,bf⟩,1)],
[(⟨.a,.a,.r,.r,bf,bt,bt,bt,bt,bf⟩,4),(⟨.a,.r,.a,.r,bt,bf,bt,bt,bf,bt⟩,4),(⟨.a,.r,.r,.a,bt,bt,bf,bf,bt,bt⟩,4),(⟨.r,.a,.a,.r,bt,bt,bf,bf,bt,bt⟩,4),(⟨.r,.a,.r,.a,bt,bf,bt,bt,bf,bt⟩,4),(⟨.r,.r,.a,.a,bf,bt,bt,bt,bt,bf⟩,4)],
[(⟨.a,.a,.r,.r,bf,bf,bf,bf,bf,bt⟩,4),(⟨.a,.r,.a,.r,bf,bf,bf,bf,bt,bf⟩,4),(⟨.a,.r,.r,.a,bf,bf,bf,bt,bf,bf⟩,4),(⟨.r,.a,.a,.r,bf,bf,bt,bf,bf,bf⟩,4),(⟨.r,.a,.r,.a,bf,bt,bf,bf,bf,bf⟩,4),(⟨.r,.r,.a,.a,bt,bf,bf,bf,bf,bf⟩,4)],
[(⟨.a,.a,.r,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.a,.a,.r,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.a,.r,.a,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.a,.r,.r,.a,bt,bf,bf,bt,bf,bf⟩,1),(⟨.a,.r,.a,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.a,.r,.r,.a,bf,bt,bf,bt,bf,bf⟩,1),(⟨.a,.a,.r,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.a,.a,.r,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.a,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.a,.r,.r,.a,bf,bf,bf,bt,bt,bf⟩,1),(⟨.a,.r,.a,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.r,.a,bf,bf,bf,bt,bf,bt⟩,1),(⟨.r,.a,.a,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.a,.r,.a,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.a,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.a,.r,.a,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.r,.a,.a,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.r,.a,.a,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.a,.a,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.a,.r,.a,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.a,.a,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.a,.r,.a,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.r,.a,.a,bt,bf,bf,bt,bf,bf⟩,1),(⟨.r,.r,.a,.a,bt,bf,bf,bf,bt,bf⟩,1)],
[(⟨.a,.a,.r,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.a,.a,.r,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.a,.r,.a,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.a,.r,.r,.a,bt,bf,bf,bt,bt,bf⟩,2),(⟨.a,.r,.a,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.a,.r,.r,.a,bf,bt,bf,bt,bf,bt⟩,2),(⟨.r,.a,.a,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.a,.r,.a,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.r,.a,.a,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.a,.a,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.a,.r,.a,bf,bt,bf,bt,bf,bt⟩,2),(⟨.r,.r,.a,.a,bt,bf,bf,bt,bt,bf⟩,2)],
[(⟨.a,.a,.r,.r,bf,bf,bt,bt,bf,bt⟩,2),(⟨.a,.a,.r,.r,bf,bt,bf,bf,bt,bt⟩,2),(⟨.a,.r,.a,.r,bf,bf,bt,bt,bt,bf⟩,2),(⟨.a,.r,.r,.a,bf,bt,bf,bt,bt,bf⟩,2),(⟨.a,.r,.a,.r,bt,bf,bf,bf,bt,bt⟩,2),(⟨.a,.r,.r,.a,bt,bf,bf,bt,bf,bt⟩,2),(⟨.r,.a,.a,.r,bf,bt,bt,bf,bt,bf⟩,2),(⟨.r,.a,.r,.a,bf,bt,bt,bt,bf,bf⟩,2),(⟨.r,.a,.a,.r,bt,bf,bt,bf,bf,bt⟩,2),(⟨.r,.a,.r,.a,bt,bt,bf,bf,bf,bt⟩,2),(⟨.r,.r,.a,.a,bt,bf,bt,bt,bf,bf⟩,2),(⟨.r,.r,.a,.a,bt,bt,bf,bf,bt,bf⟩,2)],
[(⟨.a,.b,.b,.b,bf,bf,bf,bf,bf,bf⟩,6),(⟨.b,.a,.b,.b,bf,bf,bf,bf,bf,bf⟩,6),(⟨.b,.b,.a,.b,bf,bf,bf,bf,bf,bf⟩,6),(⟨.b,.b,.b,.a,bf,bf,bf,bf,bf,bf⟩,6)],
[(⟨.a,.b,.b,.b,bt,bf,bf,bf,bf,bf⟩,2),(⟨.a,.b,.b,.b,bf,bt,bf,bf,bf,bf⟩,2),(⟨.a,.b,.b,.b,bf,bf,bt,bf,bf,bf⟩,2),(⟨.b,.a,.b,.b,bt,bf,bf,bf,bf,bf⟩,2),(⟨.b,.b,.a,.b,bf,bt,bf,bf,bf,bf⟩,2),(⟨.b,.b,.b,.a,bf,bf,bt,bf,bf,bf⟩,2),(⟨.b,.a,.b,.b,bf,bf,bf,bt,bf,bf⟩,2),(⟨.b,.a,.b,.b,bf,bf,bf,bf,bt,bf⟩,2),(⟨.b,.b,.a,.b,bf,bf,bf,bt,bf,bf⟩,2),(⟨.b,.b,.b,.a,bf,bf,bf,bf,bt,bf⟩,2),(⟨.b,.b,.a,.b,bf,bf,bf,bf,bf,bt⟩,2),(⟨.b,.b,.b,.a,bf,bf,bf,bf,bf,bt⟩,2)],
[(⟨.a,.b,.b,.b,bt,bt,bf,bf,bf,bf⟩,2),(⟨.a,.b,.b,.b,bt,bf,bt,bf,bf,bf⟩,2),(⟨.a,.b,.b,.b,bf,bt,bt,bf,bf,bf⟩,2),(⟨.b,.a,.b,.b,bt,bf,bf,bt,bf,bf⟩,2),(⟨.b,.a,.b,.b,bt,bf,bf,bf,bt,bf⟩,2),(⟨.b,.b,.a,.b,bf,bt,bf,bt,bf,bf⟩,2),(⟨.b,.b,.b,.a,bf,bf,bt,bf,bt,bf⟩,2),(⟨.b,.b,.a,.b,bf,bt,bf,bf,bf,bt⟩,2),(⟨.b,.b,.b,.a,bf,bf,bt,bf,bf,bt⟩,2),(⟨.b,.a,.b,.b,bf,bf,bf,bt,bt,bf⟩,2),(⟨.b,.b,.a,.b,bf,bf,bf,bt,bf,bt⟩,2),(⟨.b,.b,.b,.a,bf,bf,bf,bf,bt,bt⟩,2)],
[(⟨.a,.b,.b,.b,bt,bt,bt,bf,bf,bf⟩,6),(⟨.b,.a,.b,.b,bt,bf,bf,bt,bt,bf⟩,6),(⟨.b,.b,.a,.b,bf,bt,bf,bt,bf,bt⟩,6),(⟨.b,.b,.b,.a,bf,bf,bt,bf,bt,bt⟩,6)],
[(⟨.a,.b,.b,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.a,.b,.r,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.a,.r,.b,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.a,.b,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.a,.r,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.b,.a,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.b,.r,.a,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.r,.a,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.r,.b,.a,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.a,.b,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.b,.a,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.b,.b,.a,bf,bf,bf,bf,bf,bf⟩,2)],
[(⟨.a,.b,.b,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.b,.r,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.b,.b,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.a,.b,.r,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.a,.r,.b,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.a,.r,.b,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.a,.b,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.a,.r,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.b,.a,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.b,.r,.a,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.r,.a,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.r,.b,.a,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.a,.b,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.b,.a,.r,.b,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.b,.a,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.b,.b,.r,.a,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.r,.a,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.r,.b,.a,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.a,.b,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.a,.b,.b,bf,bf,bf,bf,bt,bf⟩,1),(⟨.r,.b,.a,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.b,.b,.a,bf,bf,bf,bf,bt,bf⟩,1),(⟨.r,.b,.a,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.b,.b,.a,bf,bf,bf,bf,bf,bt⟩,1)],
[(⟨.a,.b,.b,.r,bt,bt,bf,bf,bf,bf⟩,2),(⟨.a,.b,.r,.b,bt,bf,bt,bf,bf,bf⟩,2),(⟨.a,.r,.b,.b,bf,bt,bt,bf,bf,bf⟩,2),(⟨.b,.a,.b,.r,bt,bf,bf,bt,bf,bf⟩,2),(⟨.b,.a,.r,.b,bt,bf,bf,bf,bt,bf⟩,2),(⟨.b,.b,.a,.r,bf,bt,bf,bt,bf,bf⟩,2),(⟨.b,.b,.r,.a,bf,bf,bt,bf,bt,bf⟩,2),(⟨.b,.r,.a,.b,bf,bt,bf,bf,bf,bt⟩,2),(⟨.b,.r,.b,.a,bf,bf,bt,bf,bf,bt⟩,2),(⟨.r,.a,.b,.b,bf,bf,bf,bt,bt,bf⟩,2),(⟨.r,.b,.a,.b,bf,bf,bf,bt,bf,bt⟩,2),(⟨.r,.b,.b,.a,bf,bf,bf,bf,bt,bt⟩,2)],
[(⟨.a,.b,.b,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.a,.b,.r,.b,bf,bt,bf,bf,bf,bf⟩,2),(⟨.a,.r,.b,.b,bt,bf,bf,bf,bf,bf⟩,2),(⟨.b,.a,.b,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.b,.a,.r,.b,bf,bf,bf,bt,bf,bf⟩,2),(⟨.b,.b,.a,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.b,.b,.r,.a,bf,bf,bf,bf,bf,bt⟩,2),(⟨.b,.r,.a,.b,bf,bf,bf,bt,bf,bf⟩,2),(⟨.b,.r,.b,.a,bf,bf,bf,bf,bt,bf⟩,2),(⟨.r,.a,.b,.b,bt,bf,bf,bf,bf,bf⟩,2),(⟨.r,.b,.a,.b,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.b,.b,.a,bf,bf,bt,bf,bf,bf⟩,2)],
[(⟨.a,.b,.b,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.a,.b,.r,.b,bt,bt,bf,bf,bf,bf⟩,1),(⟨.a,.b,.b,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.a,.b,.r,.b,bf,bt,bt,bf,bf,bf⟩,1),(⟨.a,.r,.b,.b,bt,bt,bf,bf,bf,bf⟩,1),(⟨.a,.r,.b,.b,bt,bf,bt,bf,bf,bf⟩,1),(⟨.b,.a,.b,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.b,.a,.r,.b,bt,bf,bf,bt,bf,bf⟩,1),(⟨.b,.b,.a,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.b,.b,.r,.a,bf,bf,bt,bf,bf,bt⟩,1),(⟨.b,.r,.a,.b,bf,bt,bf,bt,bf,bf⟩,1),(⟨.b,.r,.b,.a,bf,bf,bt,bf,bt,bf⟩,1),(⟨.b,.a,.b,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.b,.a,.r,.b,bf,bf,bf,bt,bt,bf⟩,1),(⟨.b,.b,.a,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.b,.b,.r,.a,bf,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.a,.b,bf,bf,bf,bt,bf,bt⟩,1),(⟨.b,.r,.b,.a,bf,bf,bf,bf,bt,bt⟩,1),(⟨.r,.a,.b,.b,bt,bf,bf,bt,bf,bf⟩,1),(⟨.r,.a,.b,.b,bt,bf,bf,bf,bt,bf⟩,1),(⟨.r,.b,.a,.b,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.b,.b,.a,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.b,.a,.b,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.b,.b,.a,bf,bf,bt,bf,bf,bt⟩,1)],
[(⟨.a,.b,.b,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.a,.b,.r,.b,bt,bt,bt,bf,bf,bf⟩,2),(⟨.a,.r,.b,.b,bt,bt,bt,bf,bf,bf⟩,2),(⟨.b,.a,.b,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.b,.a,.r,.b,bt,bf,bf,bt,bt,bf⟩,2),(⟨.b,.b,.a,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.b,.b,.r,.a,bf,bf,bt,bf,bt,bt⟩,2),(⟨.b,.r,.a,.b,bf,bt,bf,bt,bf,bt⟩,2),(⟨.b,.r,.b,.a,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.a,.b,.b,bt,bf,bf,bt,bt,bf⟩,2),(⟨.r,.b,.a,.b,bf,bt,bf,bt,bf,bt⟩,2),(⟨.r,.b,.b,.a,bf,bf,bt,bf,bt,bt⟩,2)],
[(⟨.a,.b,.b,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.a,.b,.r,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.b,.b,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.a,.b,.r,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.a,.r,.b,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.r,.b,.b,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.a,.b,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.a,.r,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.b,.a,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.b,.r,.a,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.r,.a,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.r,.b,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.a,.b,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.b,.a,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.b,.r,.a,bf,bf,bf,bt,bf,bf⟩,1),(⟨.b,.r,.a,.b,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.r,.b,.a,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.a,.b,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.b,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.b,.a,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.b,.b,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.b,.a,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.b,.b,.a,bf,bt,bf,bf,bf,bf⟩,1)],
[(⟨.a,.b,.b,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.a,.b,.r,.b,bt,bf,bf,bt,bf,bf⟩,1),(⟨.a,.b,.b,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.a,.b,.r,.b,bf,bf,bt,bf,bf,bt⟩,1),(⟨.a,.r,.b,.b,bf,bt,bf,bt,bf,bf⟩,1),(⟨.a,.r,.b,.b,bf,bf,bt,bf,bt,bf⟩,1),(⟨.b,.a,.b,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.b,.a,.r,.b,bt,bt,bf,bf,bf,bf⟩,1),(⟨.b,.b,.a,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.b,.b,.r,.a,bf,bt,bt,bf,bf,bf⟩,1),(⟨.b,.r,.a,.b,bt,bt,bf,bf,bf,bf⟩,1),(⟨.b,.r,.b,.a,bt,bf,bt,bf,bf,bf⟩,1),(⟨.b,.a,.b,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.b,.a,.r,.b,bf,bf,bf,bf,bt,bt⟩,1),(⟨.b,.b,.a,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.b,.b,.r,.a,bf,bf,bf,bt,bt,bf⟩,1),(⟨.b,.r,.a,.b,bf,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.b,.a,bf,bf,bf,bt,bf,bt⟩,1),(⟨.r,.a,.b,.b,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.a,.b,.b,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.b,.a,.b,bt,bf,bf,bt,bf,bf⟩,1),(⟨.r,.b,.b,.a,bt,bf,bf,bf,bt,bf⟩,1),(⟨.r,.b,.a,.b,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.b,.b,.a,bf,bt,bf,bf,bf,bt⟩,1)],
[(⟨.a,.b,.b,.r,bf,bt,bf,bf,bt,bf⟩,1),(⟨.a,.b,.r,.b,bf,bf,bt,bt,bf,bf⟩,1),(⟨.a,.b,.b,.r,bt,bf,bf,bf,bf,bt⟩,1),(⟨.a,.b,.r,.b,bt,bf,bf,bf,bf,bt⟩,1),(⟨.a,.r,.b,.b,bf,bf,bt,bt,bf,bf⟩,1),(⟨.a,.r,.b,.b,bf,bt,bf,bf,bt,bf⟩,1),(⟨.b,.a,.b,.r,bf,bf,bt,bt,bf,bf⟩,1),(⟨.b,.a,.r,.b,bf,bt,bf,bf,bt,bf⟩,1),(⟨.b,.b,.a,.r,bf,bf,bt,bt,bf,bf⟩,1),(⟨.b,.b,.r,.a,bf,bt,bf,bf,bt,bf⟩,1),(⟨.b,.r,.a,.b,bt,bf,bf,bf,bf,bt⟩,1),(⟨.b,.r,.b,.a,bt,bf,bf,bf,bf,bt⟩,1),(⟨.b,.a,.b,.r,bt,bf,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.b,bt,bf,bf,bf,bf,bt⟩,1),(⟨.b,.b,.a,.r,bf,bt,bf,bf,bt,bf⟩,1),(⟨.b,.b,.r,.a,bf,bf,bt,bt,bf,bf⟩,1),(⟨.b,.r,.a,.b,bf,bt,bf,bf,bt,bf⟩,1),(⟨.b,.r,.b,.a,bf,bf,bt,bt,bf,bf⟩,1),(⟨.r,.a,.b,.b,bf,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.b,.b,bf,bf,bt,bt,bf,bf⟩,1),(⟨.r,.b,.a,.b,bt,bf,bf,bf,bf,bt⟩,1),(⟨.r,.b,.b,.a,bt,bf,bf,bf,bf,bt⟩,1),(⟨.r,.b,.a,.b,bf,bf,bt,bt,bf,bf⟩,1),(⟨.r,.b,.b,.a,bf,bt,bf,bf,bt,bf⟩,1)],
[(⟨.a,.b,.b,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.a,.b,.r,.b,bt,bf,bt,bt,bf,bf⟩,1),(⟨.a,.b,.b,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.a,.b,.r,.b,bt,bf,bt,bf,bf,bt⟩,1),(⟨.a,.r,.b,.b,bf,bt,bt,bt,bf,bf⟩,1),(⟨.a,.r,.b,.b,bf,bt,bt,bf,bt,bf⟩,1),(⟨.b,.a,.b,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.b,.a,.r,.b,bt,bt,bf,bf,bt,bf⟩,1),(⟨.b,.b,.a,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.b,.b,.r,.a,bf,bt,bt,bf,bt,bf⟩,1),(⟨.b,.r,.a,.b,bt,bt,bf,bf,bf,bt⟩,1),(⟨.b,.r,.b,.a,bt,bf,bt,bf,bf,bt⟩,1),(⟨.b,.a,.b,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.b,.a,.r,.b,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.b,.a,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.b,.b,.r,.a,bf,bf,bt,bt,bt,bf⟩,1),(⟨.b,.r,.a,.b,bf,bt,bf,bf,bt,bt⟩,1),(⟨.b,.r,.b,.a,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.a,.b,.b,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.a,.b,.b,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.b,.a,.b,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.b,.b,.a,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.b,.a,.b,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.b,.b,.a,bf,bt,bf,bf,bt,bt⟩,1)],
[(⟨.a,.b,.b,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.a,.b,.r,.b,bf,bt,bf,bt,bf,bf⟩,1),(⟨.a,.b,.b,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.a,.b,.r,.b,bf,bt,bf,bf,bf,bt⟩,1),(⟨.a,.r,.b,.b,bt,bf,bf,bt,bf,bf⟩,1),(⟨.a,.r,.b,.b,bt,bf,bf,bf,bt,bf⟩,1),(⟨.b,.a,.b,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.b,.a,.r,.b,bf,bt,bf,bt,bf,bf⟩,1),(⟨.b,.b,.a,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.b,.b,.r,.a,bf,bt,bf,bf,bf,bt⟩,1),(⟨.b,.r,.a,.b,bt,bf,bf,bt,bf,bf⟩,1),(⟨.b,.r,.b,.a,bt,bf,bf,bf,bt,bf⟩,1),(⟨.b,.a,.b,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.b,.a,.r,.b,bf,bf,bf,bt,bf,bt⟩,1),(⟨.b,.b,.a,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.b,.b,.r,.a,bf,bf,bf,bt,bf,bt⟩,1),(⟨.b,.r,.a,.b,bf,bf,bf,bt,bt,bf⟩,1),(⟨.b,.r,.b,.a,bf,bf,bf,bt,bt,bf⟩,1),(⟨.r,.a,.b,.b,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.b,.b,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.b,.a,.b,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.b,.b,.a,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.b,.a,.b,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.b,.b,.a,bf,bt,bt,bf,bf,bf⟩,1)],
[(⟨.a,.b,.b,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.a,.b,.r,.b,bf,bt,bt,bt,bf,bf⟩,1),(⟨.a,.b,.b,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.a,.b,.r,.b,bt,bt,bf,bf,bf,bt⟩,1),(⟨.a,.r,.b,.b,bt,bf,bt,bt,bf,bf⟩,1),(⟨.a,.r,.b,.b,bt,bt,bf,bf,bt,bf⟩,1),(⟨.b,.a,.b,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.b,.a,.r,.b,bf,bt,bf,bt,bt,bf⟩,1),(⟨.b,.b,.a,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.b,.b,.r,.a,bf,bt,bf,bf,bt,bt⟩,1),(⟨.b,.r,.a,.b,bt,bf,bf,bt,bf,bt⟩,1),(⟨.b,.r,.b,.a,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.a,.b,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.a,.r,.b,bt,bf,bf,bt,bf,bt⟩,1),(⟨.b,.b,.a,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.b,.b,.r,.a,bf,bf,bt,bt,bf,bt⟩,1),(⟨.b,.r,.a,.b,bf,bt,bf,bt,bt,bf⟩,1),(⟨.b,.r,.b,.a,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.a,.b,.b,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.b,.b,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.b,.a,.b,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.b,.b,.a,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.b,.a,.b,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.b,.b,.a,bf,bt,bt,bf,bt,bf⟩,1)],
[(⟨.a,.b,.b,.r,bf,bf,bf,bf,bt,bt⟩,2),(⟨.a,.b,.r,.b,bf,bf,bf,bt,bf,bt⟩,2),(⟨.a,.r,.b,.b,bf,bf,bf,bt,bt,bf⟩,2),(⟨.b,.a,.b,.r,bf,bf,bt,bf,bf,bt⟩,2),(⟨.b,.a,.r,.b,bf,bt,bf,bf,bf,bt⟩,2),(⟨.b,.b,.a,.r,bf,bf,bt,bf,bt,bf⟩,2),(⟨.b,.b,.r,.a,bf,bt,bf,bt,bf,bf⟩,2),(⟨.b,.r,.a,.b,bt,bf,bf,bf,bt,bf⟩,2),(⟨.b,.r,.b,.a,bt,bf,bf,bt,bf,bf⟩,2),(⟨.r,.a,.b,.b,bf,bt,bt,bf,bf,bf⟩,2),(⟨.r,.b,.a,.b,bt,bf,bt,bf,bf,bf⟩,2),(⟨.r,.b,.b,.a,bt,bt,bf,bf,bf,bf⟩,2)],
[(⟨.a,.b,.b,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.a,.b,.r,.b,bt,bf,bf,bt,bf,bt⟩,1),(⟨.a,.b,.b,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.a,.b,.r,.b,bf,bf,bt,bt,bf,bt⟩,1),(⟨.a,.r,.b,.b,bf,bt,bf,bt,bt,bf⟩,1),(⟨.a,.r,.b,.b,bf,bf,bt,bt,bt,bf⟩,1),(⟨.b,.a,.b,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.b,.a,.r,.b,bt,bt,bf,bf,bf,bt⟩,1),(⟨.b,.b,.a,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.b,.b,.r,.a,bf,bt,bt,bt,bf,bf⟩,1),(⟨.b,.r,.a,.b,bt,bt,bf,bf,bt,bf⟩,1),(⟨.b,.r,.b,.a,bt,bf,bt,bt,bf,bf⟩,1),(⟨.b,.a,.b,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.b,.a,.r,.b,bf,bt,bf,bf,bt,bt⟩,1),(⟨.b,.b,.a,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.b,.b,.r,.a,bf,bt,bf,bt,bt,bf⟩,1),(⟨.b,.r,.a,.b,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.b,.a,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.a,.b,.b,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.a,.b,.b,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.b,.a,.b,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.b,.b,.a,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.b,.a,.b,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.b,.b,.a,bt,bt,bf,bf,bf,bt⟩,1)],
[(⟨.a,.b,.b,.r,bt,bt,bf,bf,bt,bt⟩,2),(⟨.a,.b,.r,.b,bt,bf,bt,bt,bf,bt⟩,2),(⟨.a,.r,.b,.b,bf,bt,bt,bt,bt,bf⟩,2),(⟨.b,.a,.b,.r,bt,bf,bt,bt,bf,bt⟩,2),(⟨.b,.a,.r,.b,bt,bt,bf,bf,bt,bt⟩,2),(⟨.b,.b,.a,.r,bf,bt,bt,bt,bt,bf⟩,2),(⟨.b,.b,.r,.a,bf,bt,bt,bt,bt,bf⟩,2),(⟨.b,.r,.a,.b,bt,bt,bf,bf,bt,bt⟩,2),(⟨.b,.r,.b,.a,bt,bf,bt,bt,bf,bt⟩,2),(⟨.r,.a,.b,.b,bf,bt,bt,bt,bt,bf⟩,2),(⟨.r,.b,.a,.b,bt,bf,bt,bt,bf,bt⟩,2),(⟨.r,.b,.b,.a,bt,bt,bf,bf,bt,bt⟩,2)],
[(⟨.a,.b,.b,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.a,.b,.r,.b,bf,bt,bf,bt,bf,bt⟩,2),(⟨.a,.r,.b,.b,bt,bf,bf,bt,bt,bf⟩,2),(⟨.b,.a,.b,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.b,.a,.r,.b,bf,bt,bf,bt,bf,bt⟩,2),(⟨.b,.b,.a,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.b,.b,.r,.a,bf,bt,bf,bt,bf,bt⟩,2),(⟨.b,.r,.a,.b,bt,bf,bf,bt,bt,bf⟩,2),(⟨.b,.r,.b,.a,bt,bf,bf,bt,bt,bf⟩,2),(⟨.r,.a,.b,.b,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.b,.a,.b,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.b,.b,.a,bt,bt,bt,bf,bf,bf⟩,2)],
[(⟨.a,.b,.r,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.a,.r,.b,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.a,.r,.r,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.a,.r,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.r,.a,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.b,.r,.r,.a,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.a,.b,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.a,.r,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.b,.a,.r,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.b,.r,.a,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.r,.a,.b,bf,bf,bf,bf,bf,bf⟩,2),(⟨.r,.r,.b,.a,bf,bf,bf,bf,bf,bf⟩,2)],
[(⟨.a,.b,.r,.r,bt,bf,bf,bf,bf,bf⟩,2),(⟨.a,.r,.b,.r,bf,bt,bf,bf,bf,bf⟩,2),(⟨.a,.r,.r,.b,bf,bf,bt,bf,bf,bf⟩,2),(⟨.b,.a,.r,.r,bt,bf,bf,bf,bf,bf⟩,2),(⟨.b,.r,.a,.r,bf,bt,bf,bf,bf,bf⟩,2),(⟨.b,.r,.r,.a,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.a,.b,.r,bf,bf,bf,bt,bf,bf⟩,2),(⟨.r,.a,.r,.b,bf,bf,bf,bf,bt,bf⟩,2),(⟨.r,.b,.a,.r,bf,bf,bf,bt,bf,bf⟩,2),(⟨.r,.b,.r,.a,bf,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.a,.b,bf,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.b,.a,bf,bf,bf,bf,bf,bt⟩,2)],
[(⟨.a,.b,.r,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.a,.b,.r,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.a,.r,.b,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.r,.r,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.a,.r,.b,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.a,.r,.r,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.a,.r,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.b,.a,.r,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.r,.a,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.b,.r,.r,.a,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.r,.a,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.r,.r,.a,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.a,.b,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.a,.r,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.b,.a,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.b,.r,.a,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.r,.a,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.r,.b,.a,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.a,.b,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.r,.a,.r,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.b,.a,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.b,.r,.a,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.r,.a,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.r,.b,.a,bf,bf,bf,bf,bt,bf⟩,1)],
[(⟨.a,.b,.r,.r,bt,bt,bf,bf,bf,bf⟩,1),(⟨.a,.b,.r,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.a,.r,.b,.r,bt,bt,bf,bf,bf,bf⟩,1),(⟨.a,.r,.r,.b,bt,bf,bt,bf,bf,bf⟩,1),(⟨.a,.r,.b,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.a,.r,.r,.b,bf,bt,bt,bf,bf,bf⟩,1),(⟨.b,.a,.r,.r,bt,bf,bf,bt,bf,bf⟩,1),(⟨.b,.a,.r,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.b,.r,.a,.r,bf,bt,bf,bt,bf,bf⟩,1),(⟨.b,.r,.r,.a,bf,bf,bt,bf,bt,bf⟩,1),(⟨.b,.r,.a,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.b,.r,.r,.a,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.a,.b,.r,bt,bf,bf,bt,bf,bf⟩,1),(⟨.r,.a,.r,.b,bt,bf,bf,bf,bt,bf⟩,1),(⟨.r,.b,.a,.r,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.b,.r,.a,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.r,.a,.b,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.r,.b,.a,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.a,.b,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.r,.a,.r,.b,bf,bf,bf,bt,bt,bf⟩,1),(⟨.r,.b,.a,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.r,.b,.r,.a,bf,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.a,.b,bf,bf,bf,bt,bf,bt⟩,1),(⟨.r,.r,.b,.a,bf,bf,bf,bf,bt,bt⟩,1)],
[(⟨.a,.b,.r,.r,bf,bt,bt,bf,bf,bf⟩,2),(⟨.a,.r,.b,.r,bt,bf,bt,bf,bf,bf⟩,2),(⟨.a,.r,.r,.b,bt,bt,bf,bf,bf,bf⟩,2),(⟨.b,.a,.r,.r,bf,bf,bf,bt,bt,bf⟩,2),(⟨.b,.r,.a,.r,bf,bf,bf,bt,bf,bt⟩,2),(⟨.b,.r,.r,.a,bf,bf,bf,bf,bt,bt⟩,2),(⟨.r,.a,.b,.r,bt,bf,bf,bf,bt,bf⟩,2),(⟨.r,.a,.r,.b,bt,bf,bf,bt,bf,bf⟩,2),(⟨.r,.b,.a,.r,bf,bt,bf,bf,bf,bt⟩,2),(⟨.r,.b,.r,.a,bf,bf,bt,bf,bf,bt⟩,2),(⟨.r,.r,.a,.b,bf,bt,bf,bt,bf,bf⟩,2),(⟨.r,.r,.b,.a,bf,bf,bt,bf,bt,bf⟩,2)],
[(⟨.a,.b,.r,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.a,.r,.b,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.a,.r,.r,.b,bt,bt,bt,bf,bf,bf⟩,2),(⟨.b,.a,.r,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.b,.r,.a,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.b,.r,.r,.a,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.a,.b,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.r,.a,.r,.b,bt,bf,bf,bt,bt,bf⟩,2),(⟨.r,.b,.a,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.r,.b,.r,.a,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.r,.a,.b,bf,bt,bf,bt,bf,bt⟩,2),(⟨.r,.r,.b,.a,bf,bf,bt,bf,bt,bt⟩,2)],
[(⟨.a,.b,.r,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.b,.r,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.a,.r,.r,.b,bf,bf,bf,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.a,.r,.r,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.a,.r,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.r,.a,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.r,.r,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.r,.a,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.r,.r,.a,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.b,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.r,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.b,.a,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.b,.r,.a,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.r,.a,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.r,.b,.a,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.b,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.a,.r,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.b,.a,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.r,.b,.r,.a,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.r,.a,.b,bf,bf,bf,bf,bt,bf⟩,1),(⟨.r,.r,.b,.a,bf,bf,bf,bt,bf,bf⟩,1)],
[(⟨.a,.b,.r,.r,bt,bf,bf,bt,bf,bf⟩,1),(⟨.a,.b,.r,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bf,bt,bf,bt,bf,bf⟩,1),(⟨.a,.r,.r,.b,bf,bf,bt,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.a,.r,.r,.b,bf,bf,bt,bf,bf,bt⟩,1),(⟨.b,.a,.r,.r,bt,bt,bf,bf,bf,bf⟩,1),(⟨.b,.a,.r,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.b,.r,.a,.r,bt,bt,bf,bf,bf,bf⟩,1),(⟨.b,.r,.r,.a,bt,bf,bt,bf,bf,bf⟩,1),(⟨.b,.r,.a,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.b,.r,.r,.a,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.a,.b,.r,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.a,.r,.b,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.b,.a,.r,bt,bf,bf,bt,bf,bf⟩,1),(⟨.r,.b,.r,.a,bt,bf,bf,bf,bt,bf⟩,1),(⟨.r,.r,.a,.b,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.b,.a,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.b,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.r,.a,.r,.b,bf,bf,bf,bf,bt,bt⟩,1),(⟨.r,.b,.a,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.r,.b,.r,.a,bf,bf,bf,bt,bt,bf⟩,1),(⟨.r,.r,.a,.b,bf,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.b,.a,bf,bf,bf,bt,bf,bt⟩,1)],
[(⟨.a,.b,.r,.r,bf,bt,bf,bt,bf,bf⟩,1),(⟨.a,.b,.r,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bt,bf,bf,bt,bf,bf⟩,1),(⟨.a,.r,.r,.b,bt,bf,bf,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.a,.r,.r,.b,bf,bt,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.r,bf,bt,bf,bt,bf,bf⟩,1),(⟨.b,.a,.r,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.b,.r,.a,.r,bt,bf,bf,bt,bf,bf⟩,1),(⟨.b,.r,.r,.a,bt,bf,bf,bf,bt,bf⟩,1),(⟨.b,.r,.a,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.b,.r,.r,.a,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.b,.r,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.r,.b,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.b,.a,.r,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.b,.r,.a,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.r,.a,.b,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.r,.b,.a,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.a,.b,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.r,.a,.r,.b,bf,bf,bf,bt,bf,bt⟩,1),(⟨.r,.b,.a,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.r,.b,.r,.a,bf,bf,bf,bt,bf,bt⟩,1),(⟨.r,.r,.a,.b,bf,bf,bf,bt,bt,bf⟩,1),(⟨.r,.r,.b,.a,bf,bf,bf,bt,bt,bf⟩,1)],
[(⟨.a,.b,.r,.r,bf,bf,bt,bt,bf,bf⟩,1),(⟨.a,.b,.r,.r,bf,bt,bf,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bf,bf,bt,bt,bf,bf⟩,1),(⟨.a,.r,.r,.b,bf,bt,bf,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bt,bf,bf,bf,bf,bt⟩,1),(⟨.a,.r,.r,.b,bt,bf,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.r,bf,bt,bf,bf,bt,bf⟩,1),(⟨.b,.a,.r,.r,bf,bf,bt,bt,bf,bf⟩,1),(⟨.b,.r,.a,.r,bt,bf,bf,bf,bf,bt⟩,1),(⟨.b,.r,.r,.a,bt,bf,bf,bf,bf,bt⟩,1),(⟨.b,.r,.a,.r,bf,bf,bt,bt,bf,bf⟩,1),(⟨.b,.r,.r,.a,bf,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.b,.r,bf,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.r,.b,bf,bf,bt,bt,bf,bf⟩,1),(⟨.r,.b,.a,.r,bt,bf,bf,bf,bf,bt⟩,1),(⟨.r,.b,.r,.a,bt,bf,bf,bf,bf,bt⟩,1),(⟨.r,.r,.a,.b,bf,bf,bt,bt,bf,bf⟩,1),(⟨.r,.r,.b,.a,bf,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.b,.r,bt,bf,bf,bf,bf,bt⟩,1),(⟨.r,.a,.r,.b,bt,bf,bf,bf,bf,bt⟩,1),(⟨.r,.b,.a,.r,bf,bt,bf,bf,bt,bf⟩,1),(⟨.r,.b,.r,.a,bf,bf,bt,bt,bf,bf⟩,1),(⟨.r,.r,.a,.b,bf,bt,bf,bf,bt,bf⟩,1),(⟨.r,.r,.b,.a,bf,bf,bt,bt,bf,bf⟩,1)],
[(⟨.a,.b,.r,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.a,.b,.r,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.a,.r,.r,.b,bf,bt,bt,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.a,.r,.r,.b,bt,bf,bt,bf,bf,bt⟩,1),(⟨.b,.a,.r,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.b,.a,.r,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.b,.r,.a,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.b,.r,.r,.a,bt,bf,bt,bf,bf,bt⟩,1),(⟨.b,.r,.a,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.b,.r,.r,.a,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.a,.b,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.a,.r,.b,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.b,.a,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.b,.r,.a,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.a,.b,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.r,.b,.a,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.a,.b,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.a,.r,.b,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.b,.a,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.b,.r,.a,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.r,.a,.b,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.r,.b,.a,bf,bf,bt,bt,bf,bt⟩,1)],
[(⟨.a,.b,.r,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.a,.b,.r,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.a,.r,.r,.b,bt,bt,bf,bf,bt,bf⟩,1),(⟨.a,.r,.b,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.a,.r,.r,.b,bt,bt,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.b,.a,.r,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.b,.r,.a,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.b,.r,.r,.a,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.a,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.b,.r,.r,.a,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.a,.b,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.r,.b,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.b,.a,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.b,.r,.a,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.a,.b,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.r,.b,.a,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.a,.b,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.a,.r,.b,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.b,.a,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.b,.r,.a,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.r,.a,.b,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.r,.b,.a,bf,bf,bt,bt,bt,bf⟩,1)],
[(⟨.a,.b,.r,.r,bf,bf,bf,bt,bt,bf⟩,2),(⟨.a,.r,.b,.r,bf,bf,bf,bt,bf,bt⟩,2),(⟨.a,.r,.r,.b,bf,bf,bf,bf,bt,bt⟩,2),(⟨.b,.a,.r,.r,bf,bt,bt,bf,bf,bf⟩,2),(⟨.b,.r,.a,.r,bt,bf,bt,bf,bf,bf⟩,2),(⟨.b,.r,.r,.a,bt,bt,bf,bf,bf,bf⟩,2),(⟨.r,.a,.b,.r,bf,bt,bf,bf,bf,bt⟩,2),(⟨.r,.a,.r,.b,bf,bf,bt,bf,bf,bt⟩,2),(⟨.r,.b,.a,.r,bt,bf,bf,bf,bt,bf⟩,2),(⟨.r,.b,.r,.a,bt,bf,bf,bt,bf,bf⟩,2),(⟨.r,.r,.a,.b,bf,bf,bt,bf,bt,bf⟩,2),(⟨.r,.r,.b,.a,bf,bt,bf,bt,bf,bf⟩,2)],
[(⟨.a,.b,.r,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.a,.r,.b,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.a,.r,.r,.b,bf,bf,bt,bf,bt,bt⟩,2),(⟨.b,.a,.r,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.b,.r,.a,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.b,.r,.r,.a,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.a,.b,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.r,.a,.r,.b,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.b,.a,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.r,.b,.r,.a,bt,bf,bf,bt,bt,bf⟩,2),(⟨.r,.r,.a,.b,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.r,.b,.a,bf,bt,bf,bt,bf,bt⟩,2)],
[(⟨.a,.b,.r,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.a,.b,.r,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.a,.r,.b,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.a,.r,.r,.b,bt,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.b,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.a,.r,.r,.b,bf,bt,bf,bf,bt,bt⟩,1),(⟨.b,.a,.r,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.b,.a,.r,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.b,.r,.a,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.b,.r,.r,.a,bt,bt,bf,bf,bt,bf⟩,1),(⟨.b,.r,.a,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.b,.r,.r,.a,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.b,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.r,.b,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.b,.a,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.b,.r,.a,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.r,.a,.b,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.r,.b,.a,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.a,.b,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.a,.r,.b,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.b,.a,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.b,.r,.a,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.r,.a,.b,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.r,.b,.a,bf,bt,bf,bt,bt,bf⟩,1)],
[(⟨.a,.b,.r,.r,bf,bt,bt,bt,bt,bf⟩,2),(⟨.a,.r,.b,.r,bt,bf,bt,bt,bf,bt⟩,2),(⟨.a,.r,.r,.b,bt,bt,bf,bf,bt,bt⟩,2),(⟨.b,.a,.r,.r,bf,bt,bt,bt,bt,bf⟩,2),(⟨.b,.r,.a,.r,bt,bf,bt,bt,bf,bt⟩,2),(⟨.b,.r,.r,.a,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.a,.b,.r,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.a,.r,.b,bt,bf,bt,bt,bf,bt⟩,2),(⟨.r,.b,.a,.r,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.b,.r,.a,bt,bf,bt,bt,bf,bt⟩,2),(⟨.r,.r,.a,.b,bf,bt,bt,bt,bt,bf⟩,2),(⟨.r,.r,.b,.a,bf,bt,bt,bt,bt,bf⟩,2)],
[(⟨.a,.b,.r,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.a,.r,.b,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.a,.r,.r,.b,bf,bf,bf,bt,bf,bf⟩,2),(⟨.b,.a,.r,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.b,.r,.a,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.b,.r,.r,.a,bf,bf,bf,bt,bf,bf⟩,2),(⟨.r,.a,.b,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.a,.r,.b,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.b,.a,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.b,.r,.a,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.r,.a,.b,bt,bf,bf,bf,bf,bf⟩,2),(⟨.r,.r,.b,.a,bt,bf,bf,bf,bf,bf⟩,2)],
[(⟨.a,.b,.r,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.a,.r,.b,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.a,.r,.r,.b,bf,bf,bt,bt,bf,bf⟩,2),(⟨.b,.a,.r,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.b,.r,.a,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.b,.r,.r,.a,bf,bf,bt,bt,bf,bf⟩,2),(⟨.r,.a,.b,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.r,.a,.r,.b,bf,bt,bf,bf,bt,bf⟩,2),(⟨.r,.b,.a,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.r,.b,.r,.a,bf,bt,bf,bf,bt,bf⟩,2),(⟨.r,.r,.a,.b,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.b,.a,bt,bf,bf,bf,bf,bt⟩,2)],
[(⟨.a,.b,.r,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.a,.b,.r,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.a,.r,.b,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.a,.r,.r,.b,bt,bf,bf,bt,bf,bf⟩,1),(⟨.a,.r,.b,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.a,.r,.r,.b,bf,bt,bf,bt,bf,bf⟩,1),(⟨.b,.a,.r,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.b,.a,.r,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.a,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.b,.r,.r,.a,bf,bf,bf,bt,bt,bf⟩,1),(⟨.b,.r,.a,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.r,.a,bf,bf,bf,bt,bf,bt⟩,1),(⟨.r,.a,.b,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.a,.r,.b,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.b,.a,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.b,.r,.a,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.r,.a,.b,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.r,.b,.a,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.a,.b,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.a,.r,.b,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.b,.a,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.b,.r,.a,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.r,.a,.b,bt,bf,bf,bt,bf,bf⟩,1),(⟨.r,.r,.b,.a,bt,bf,bf,bf,bt,bf⟩,1)],
[(⟨.a,.b,.r,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.a,.b,.r,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.a,.r,.b,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.a,.r,.r,.b,bt,bf,bt,bt,bf,bf⟩,1),(⟨.a,.r,.b,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.a,.r,.r,.b,bf,bt,bt,bt,bf,bf⟩,1),(⟨.b,.a,.r,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.b,.a,.r,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.a,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.b,.r,.r,.a,bf,bf,bt,bt,bt,bf⟩,1),(⟨.b,.r,.a,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.b,.r,.r,.a,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.a,.b,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.a,.r,.b,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.b,.a,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.b,.r,.a,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.r,.a,.b,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.r,.b,.a,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.a,.b,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.a,.r,.b,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.b,.a,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.b,.r,.a,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.r,.a,.b,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.r,.b,.a,bt,bf,bf,bf,bt,bt⟩,1)],
[(⟨.a,.b,.r,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.a,.b,.r,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.b,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.a,.r,.r,.b,bf,bf,bf,bt,bt,bf⟩,1),(⟨.a,.r,.b,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.r,.b,bf,bf,bf,bt,bf,bt⟩,1),(⟨.b,.a,.r,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.b,.r,.a,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.b,.r,.r,.a,bt,bf,bf,bt,bf,bf⟩,1),(⟨.b,.r,.a,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.b,.r,.r,.a,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.a,.b,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.a,.r,.b,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.b,.a,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.b,.r,.a,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.r,.a,.b,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.r,.b,.a,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.b,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.a,.r,.b,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.b,.a,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.b,.r,.a,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.r,.a,.b,bt,bf,bf,bf,bt,bf⟩,1),(⟨.r,.r,.b,.a,bt,bf,bf,bt,bf,bf⟩,1)],
[(⟨.a,.b,.r,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.a,.b,.r,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.b,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.a,.r,.r,.b,bf,bf,bt,bt,bt,bf⟩,1),(⟨.a,.r,.b,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.a,.r,.r,.b,bf,bf,bt,bt,bf,bt⟩,1),(⟨.b,.a,.r,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.b,.a,.r,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.b,.r,.a,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.b,.r,.r,.a,bt,bf,bt,bt,bf,bf⟩,1),(⟨.b,.r,.a,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.b,.r,.r,.a,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.a,.b,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.a,.r,.b,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.b,.a,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.b,.r,.a,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.r,.a,.b,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.b,.a,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.b,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.a,.r,.b,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.b,.a,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.b,.r,.a,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.r,.a,.b,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.b,.a,bt,bf,bf,bt,bf,bt⟩,1)],
[(⟨.a,.b,.r,.r,bf,bt,bf,bt,bf,bt⟩,1),(⟨.a,.b,.r,.r,bf,bf,bt,bf,bt,bt⟩,1),(⟨.a,.r,.b,.r,bt,bf,bf,bt,bt,bf⟩,1),(⟨.a,.r,.r,.b,bt,bf,bf,bt,bt,bf⟩,1),(⟨.a,.r,.b,.r,bf,bf,bt,bf,bt,bt⟩,1),(⟨.a,.r,.r,.b,bf,bt,bf,bt,bf,bt⟩,1),(⟨.b,.a,.r,.r,bf,bt,bf,bt,bf,bt⟩,1),(⟨.b,.a,.r,.r,bf,bf,bt,bf,bt,bt⟩,1),(⟨.b,.r,.a,.r,bt,bf,bf,bt,bt,bf⟩,1),(⟨.b,.r,.r,.a,bt,bf,bf,bt,bt,bf⟩,1),(⟨.b,.r,.a,.r,bf,bf,bt,bf,bt,bt⟩,1),(⟨.b,.r,.r,.a,bf,bt,bf,bt,bf,bt⟩,1),(⟨.r,.a,.b,.r,bt,bt,bt,bf,bf,bf⟩,1),(⟨.r,.a,.r,.b,bt,bt,bt,bf,bf,bf⟩,1),(⟨.r,.b,.a,.r,bt,bt,bt,bf,bf,bf⟩,1),(⟨.r,.b,.r,.a,bt,bt,bt,bf,bf,bf⟩,1),(⟨.r,.r,.a,.b,bt,bt,bt,bf,bf,bf⟩,1),(⟨.r,.r,.b,.a,bt,bt,bt,bf,bf,bf⟩,1),(⟨.r,.a,.b,.r,bf,bf,bt,bf,bt,bt⟩,1),(⟨.r,.a,.r,.b,bf,bt,bf,bt,bf,bt⟩,1),(⟨.r,.b,.a,.r,bf,bf,bt,bf,bt,bt⟩,1),(⟨.r,.b,.r,.a,bf,bt,bf,bt,bf,bt⟩,1),(⟨.r,.r,.a,.b,bt,bf,bf,bt,bt,bf⟩,1),(⟨.r,.r,.b,.a,bt,bf,bf,bt,bt,bf⟩,1)],
[(⟨.a,.b,.r,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.a,.b,.r,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.a,.r,.b,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.a,.r,.r,.b,bf,bt,bf,bt,bt,bf⟩,1),(⟨.a,.r,.b,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.r,.b,bt,bf,bf,bt,bf,bt⟩,1),(⟨.b,.a,.r,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.b,.a,.r,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.b,.r,.a,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.r,.a,bt,bf,bf,bt,bf,bt⟩,1),(⟨.b,.r,.a,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.b,.r,.r,.a,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.a,.b,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.a,.r,.b,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.b,.a,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.b,.r,.a,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.r,.a,.b,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.r,.b,.a,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.b,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.a,.r,.b,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.b,.a,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.b,.r,.a,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.r,.a,.b,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.r,.b,.a,bt,bf,bt,bt,bf,bf⟩,1)],
[(⟨.a,.b,.r,.r,bt,bf,bt,bt,bf,bt⟩,1),(⟨.a,.b,.r,.r,bt,bt,bf,bf,bt,bt⟩,1),(⟨.a,.r,.b,.r,bf,bt,bt,bt,bt,bf⟩,1),(⟨.a,.r,.r,.b,bf,bt,bt,bt,bt,bf⟩,1),(⟨.a,.r,.b,.r,bt,bt,bf,bf,bt,bt⟩,1),(⟨.a,.r,.r,.b,bt,bf,bt,bt,bf,bt⟩,1),(⟨.b,.a,.r,.r,bt,bt,bf,bf,bt,bt⟩,1),(⟨.b,.a,.r,.r,bt,bf,bt,bt,bf,bt⟩,1),(⟨.b,.r,.a,.r,bt,bt,bf,bf,bt,bt⟩,1),(⟨.b,.r,.r,.a,bt,bf,bt,bt,bf,bt⟩,1),(⟨.b,.r,.a,.r,bf,bt,bt,bt,bt,bf⟩,1),(⟨.b,.r,.r,.a,bf,bt,bt,bt,bt,bf⟩,1),(⟨.r,.a,.b,.r,bf,bt,bt,bt,bt,bf⟩,1),(⟨.r,.a,.r,.b,bf,bt,bt,bt,bt,bf⟩,1),(⟨.r,.b,.a,.r,bt,bf,bt,bt,bf,bt⟩,1),(⟨.r,.b,.r,.a,bt,bt,bf,bf,bt,bt⟩,1),(⟨.r,.r,.a,.b,bt,bf,bt,bt,bf,bt⟩,1),(⟨.r,.r,.b,.a,bt,bt,bf,bf,bt,bt⟩,1),(⟨.r,.a,.b,.r,bt,bf,bt,bt,bf,bt⟩,1),(⟨.r,.a,.r,.b,bt,bt,bf,bf,bt,bt⟩,1),(⟨.r,.b,.a,.r,bf,bt,bt,bt,bt,bf⟩,1),(⟨.r,.b,.r,.a,bf,bt,bt,bt,bt,bf⟩,1),(⟨.r,.r,.a,.b,bt,bt,bf,bf,bt,bt⟩,1),(⟨.r,.r,.b,.a,bt,bf,bt,bt,bf,bt⟩,1)],
[(⟨.a,.r,.r,.r,bf,bf,bf,bf,bf,bf⟩,6),(⟨.r,.a,.r,.r,bf,bf,bf,bf,bf,bf⟩,6),(⟨.r,.r,.a,.r,bf,bf,bf,bf,bf,bf⟩,6),(⟨.r,.r,.r,.a,bf,bf,bf,bf,bf,bf⟩,6)],
[(⟨.a,.r,.r,.r,bt,bf,bf,bf,bf,bf⟩,2),(⟨.a,.r,.r,.r,bf,bt,bf,bf,bf,bf⟩,2),(⟨.a,.r,.r,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.a,.r,.r,bt,bf,bf,bf,bf,bf⟩,2),(⟨.r,.r,.a,.r,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.r,.r,.a,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.a,.r,.r,bf,bf,bf,bt,bf,bf⟩,2),(⟨.r,.a,.r,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.a,.r,bf,bf,bf,bt,bf,bf⟩,2),(⟨.r,.r,.r,.a,bf,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.a,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.r,.a,bf,bf,bf,bf,bf,bt⟩,2)],
[(⟨.a,.r,.r,.r,bt,bt,bf,bf,bf,bf⟩,2),(⟨.a,.r,.r,.r,bt,bf,bt,bf,bf,bf⟩,2),(⟨.a,.r,.r,.r,bf,bt,bt,bf,bf,bf⟩,2),(⟨.r,.a,.r,.r,bt,bf,bf,bt,bf,bf⟩,2),(⟨.r,.a,.r,.r,bt,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.a,.r,bf,bt,bf,bt,bf,bf⟩,2),(⟨.r,.r,.r,.a,bf,bf,bt,bf,bt,bf⟩,2),(⟨.r,.r,.a,.r,bf,bt,bf,bf,bf,bt⟩,2),(⟨.r,.r,.r,.a,bf,bf,bt,bf,bf,bt⟩,2),(⟨.r,.a,.r,.r,bf,bf,bf,bt,bt,bf⟩,2),(⟨.r,.r,.a,.r,bf,bf,bf,bt,bf,bt⟩,2),(⟨.r,.r,.r,.a,bf,bf,bf,bf,bt,bt⟩,2)],
[(⟨.a,.r,.r,.r,bt,bt,bt,bf,bf,bf⟩,6),(⟨.r,.a,.r,.r,bt,bf,bf,bt,bt,bf⟩,6),(⟨.r,.r,.a,.r,bf,bt,bf,bt,bf,bt⟩,6),(⟨.r,.r,.r,.a,bf,bf,bt,bf,bt,bt⟩,6)],
[(⟨.a,.r,.r,.r,bf,bf,bf,bt,bf,bf⟩,2),(⟨.a,.r,.r,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.a,.r,.r,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.r,.a,.r,.r,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.a,.r,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.r,.a,.r,bt,bf,bf,bf,bf,bf⟩,2),(⟨.r,.r,.r,.a,bt,bf,bf,bf,bf,bf⟩,2),(⟨.r,.r,.a,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.r,.r,.a,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.a,.r,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.a,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.r,.a,bf,bf,bf,bt,bf,bf⟩,2)],
[(⟨.a,.r,.r,.r,bt,bf,bf,bt,bf,bf⟩,1),(⟨.a,.r,.r,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.a,.r,.r,.r,bf,bt,bf,bt,bf,bf⟩,1),(⟨.a,.r,.r,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.a,.r,.r,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.a,.r,.r,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.a,.r,.r,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.a,.r,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.r,.a,.r,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.r,.r,.a,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.r,.a,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.r,.r,.a,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.a,.r,.r,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.a,.r,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.r,.a,.r,bt,bf,bf,bt,bf,bf⟩,1),(⟨.r,.r,.r,.a,bt,bf,bf,bf,bt,bf⟩,1),(⟨.r,.r,.a,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.r,.a,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.r,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.r,.a,.r,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.a,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.r,.r,.r,.a,bf,bf,bf,bt,bt,bf⟩,1),(⟨.r,.r,.a,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.r,.a,bf,bf,bf,bt,bf,bt⟩,1)],
[(⟨.a,.r,.r,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.a,.r,.r,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.a,.r,.r,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.a,.r,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.r,.a,.r,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.r,.r,.a,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.r,.a,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.a,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.r,.r,.r,.a,bf,bt,bf,bf,bt,bf⟩,2),(⟨.r,.a,.r,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.a,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.r,.r,.r,.a,bf,bf,bt,bt,bf,bf⟩,2)],
[(⟨.a,.r,.r,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.a,.r,.r,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.a,.r,.r,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.a,.r,.r,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.a,.r,.r,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.a,.r,.r,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.a,.r,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.a,.r,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.r,.a,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.r,.r,.a,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.a,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.r,.r,.a,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.a,.r,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.a,.r,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.r,.a,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.r,.r,.a,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.a,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.r,.r,.a,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.a,.r,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.a,.r,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.a,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.r,.r,.a,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.r,.a,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.r,.r,.a,bf,bf,bt,bt,bf,bt⟩,1)],
[(⟨.a,.r,.r,.r,bf,bf,bf,bt,bt,bf⟩,2),(⟨.a,.r,.r,.r,bf,bf,bf,bt,bf,bt⟩,2),(⟨.a,.r,.r,.r,bf,bf,bf,bf,bt,bt⟩,2),(⟨.r,.a,.r,.r,bf,bt,bt,bf,bf,bf⟩,2),(⟨.r,.r,.a,.r,bt,bf,bt,bf,bf,bf⟩,2),(⟨.r,.r,.r,.a,bt,bt,bf,bf,bf,bf⟩,2),(⟨.r,.a,.r,.r,bf,bt,bf,bf,bf,bt⟩,2),(⟨.r,.a,.r,.r,bf,bf,bt,bf,bf,bt⟩,2),(⟨.r,.r,.a,.r,bt,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.r,.a,bt,bf,bf,bt,bf,bf⟩,2),(⟨.r,.r,.a,.r,bf,bf,bt,bf,bt,bf⟩,2),(⟨.r,.r,.r,.a,bf,bt,bf,bt,bf,bf⟩,2)],
[(⟨.a,.r,.r,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.a,.r,.r,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.a,.r,.r,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.a,.r,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.r,.a,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.r,.r,.a,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.a,.r,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.r,.a,.r,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.r,.a,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.r,.r,.r,.a,bt,bf,bf,bt,bt,bf⟩,2),(⟨.r,.r,.a,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.r,.r,.a,bf,bt,bf,bt,bf,bt⟩,2)],
[(⟨.a,.r,.r,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.a,.r,.r,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.a,.r,.r,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.a,.r,.r,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.a,.r,.r,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.a,.r,.r,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.a,.r,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.a,.r,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.r,.a,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.r,.r,.a,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.r,.a,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.r,.a,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.r,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.a,.r,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.a,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.r,.r,.a,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.r,.a,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.r,.r,.a,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.a,.r,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.a,.r,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.r,.a,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.r,.a,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.r,.a,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.r,.r,.a,bf,bt,bf,bt,bt,bf⟩,1)],
[(⟨.a,.r,.r,.r,bf,bt,bt,bt,bt,bf⟩,2),(⟨.a,.r,.r,.r,bt,bf,bt,bt,bf,bt⟩,2),(⟨.a,.r,.r,.r,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.a,.r,.r,bf,bt,bt,bt,bt,bf⟩,2),(⟨.r,.r,.a,.r,bt,bf,bt,bt,bf,bt⟩,2),(⟨.r,.r,.r,.a,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.a,.r,.r,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.a,.r,.r,bt,bf,bt,bt,bf,bt⟩,2),(⟨.r,.r,.a,.r,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.r,.r,.a,bt,bf,bt,bt,bf,bt⟩,2),(⟨.r,.r,.a,.r,bf,bt,bt,bt,bt,bf⟩,2),(⟨.r,.r,.r,.a,bf,bt,bt,bt,bt,bf⟩,2)],
[(⟨.b,.b,.b,.b,bf,bf,bf,bf,bf,bf⟩,24)],
[(⟨.b,.b,.b,.r,bf,bf,bf,bf,bf,bf⟩,6),(⟨.b,.b,.r,.b,bf,bf,bf,bf,bf,bf⟩,6),(⟨.b,.r,.b,.b,bf,bf,bf,bf,bf,bf⟩,6),(⟨.r,.b,.b,.b,bf,bf,bf,bf,bf,bf⟩,6)],
[(⟨.b,.b,.b,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.b,.b,.r,.b,bf,bt,bf,bf,bf,bf⟩,2),(⟨.b,.r,.b,.b,bt,bf,bf,bf,bf,bf⟩,2),(⟨.b,.b,.b,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.b,.b,.r,.b,bf,bf,bf,bt,bf,bf⟩,2),(⟨.b,.b,.b,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.b,.b,.r,.b,bf,bf,bf,bf,bf,bt⟩,2),(⟨.b,.r,.b,.b,bf,bf,bf,bt,bf,bf⟩,2),(⟨.b,.r,.b,.b,bf,bf,bf,bf,bt,bf⟩,2),(⟨.r,.b,.b,.b,bt,bf,bf,bf,bf,bf⟩,2),(⟨.r,.b,.b,.b,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.b,.b,.b,bf,bf,bt,bf,bf,bf⟩,2)],
[(⟨.b,.b,.b,.r,bf,bf,bt,bf,bt,bf⟩,2),(⟨.b,.b,.r,.b,bf,bt,bf,bt,bf,bf⟩,2),(⟨.b,.b,.b,.r,bf,bf,bt,bf,bf,bt⟩,2),(⟨.b,.b,.r,.b,bf,bt,bf,bf,bf,bt⟩,2),(⟨.b,.r,.b,.b,bt,bf,bf,bt,bf,bf⟩,2),(⟨.b,.r,.b,.b,bt,bf,bf,bf,bt,bf⟩,2),(⟨.b,.b,.b,.r,bf,bf,bf,bf,bt,bt⟩,2),(⟨.b,.b,.r,.b,bf,bf,bf,bt,bf,bt⟩,2),(⟨.b,.r,.b,.b,bf,bf,bf,bt,bt,bf⟩,2),(⟨.r,.b,.b,.b,bt,bt,bf,bf,bf,bf⟩,2),(⟨.r,.b,.b,.b,bt,bf,bt,bf,bf,bf⟩,2),(⟨.r,.b,.b,.b,bf,bt,bt,bf,bf,bf⟩,2)],
[(⟨.b,.b,.b,.r,bf,bf,bt,bf,bt,bt⟩,6),(⟨.b,.b,.r,.b,bf,bt,bf,bt,bf,bt⟩,6),(⟨.b,.r,.b,.b,bt,bf,bf,bt,bt,bf⟩,6),(⟨.r,.b,.b,.b,bt,bt,bt,bf,bf,bf⟩,6)],
[(⟨.b,.b,.r,.r,bf,bf,bf,bf,bf,bf⟩,4),(⟨.b,.r,.b,.r,bf,bf,bf,bf,bf,bf⟩,4),(⟨.b,.r,.r,.b,bf,bf,bf,bf,bf,bf⟩,4),(⟨.r,.b,.b,.r,bf,bf,bf,bf,bf,bf⟩,4),(⟨.r,.b,.r,.b,bf,bf,bf,bf,bf,bf⟩,4),(⟨.r,.r,.b,.b,bf,bf,bf,bf,bf,bf⟩,4)],
[(⟨.b,.b,.r,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.b,.r,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.r,.b,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.r,.r,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.b,.r,.b,.r,bf,bf,bt,bf,bf,bf⟩,1),(⟨.b,.r,.r,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.b,.b,.r,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.b,.b,.r,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.r,.b,.r,bf,bf,bf,bt,bf,bf⟩,1),(⟨.b,.r,.r,.b,bf,bf,bf,bf,bt,bf⟩,1),(⟨.b,.r,.b,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.b,.r,.r,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.b,.b,.r,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.b,.r,.b,bt,bf,bf,bf,bf,bf⟩,1),(⟨.r,.b,.b,.r,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.b,.r,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.r,.b,.b,bf,bt,bf,bf,bf,bf⟩,1),(⟨.r,.r,.b,.b,bf,bf,bt,bf,bf,bf⟩,1),(⟨.r,.b,.b,.r,bf,bf,bf,bf,bt,bf⟩,1),(⟨.r,.b,.r,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.b,.b,.r,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.b,.r,.b,bf,bf,bf,bf,bf,bt⟩,1),(⟨.r,.r,.b,.b,bf,bf,bf,bt,bf,bf⟩,1),(⟨.r,.r,.b,.b,bf,bf,bf,bf,bt,bf⟩,1)],
[(⟨.b,.b,.r,.r,bf,bt,bt,bf,bf,bf⟩,2),(⟨.b,.r,.b,.r,bt,bf,bt,bf,bf,bf⟩,2),(⟨.b,.r,.r,.b,bt,bt,bf,bf,bf,bf⟩,2),(⟨.b,.b,.r,.r,bf,bf,bf,bt,bt,bf⟩,2),(⟨.b,.r,.b,.r,bf,bf,bf,bt,bf,bt⟩,2),(⟨.b,.r,.r,.b,bf,bf,bf,bf,bt,bt⟩,2),(⟨.r,.b,.b,.r,bt,bf,bf,bf,bt,bf⟩,2),(⟨.r,.b,.r,.b,bt,bf,bf,bt,bf,bf⟩,2),(⟨.r,.b,.b,.r,bf,bt,bf,bf,bf,bt⟩,2),(⟨.r,.b,.r,.b,bf,bf,bt,bf,bf,bt⟩,2),(⟨.r,.r,.b,.b,bf,bt,bf,bt,bf,bf⟩,2),(⟨.r,.r,.b,.b,bf,bf,bt,bf,bt,bf⟩,2)],
[(⟨.b,.b,.r,.r,bf,bt,bf,bt,bf,bf⟩,2),(⟨.b,.b,.r,.r,bf,bf,bt,bf,bt,bf⟩,2),(⟨.b,.r,.b,.r,bt,bf,bf,bt,bf,bf⟩,2),(⟨.b,.r,.r,.b,bt,bf,bf,bf,bt,bf⟩,2),(⟨.b,.r,.b,.r,bf,bf,bt,bf,bf,bt⟩,2),(⟨.b,.r,.r,.b,bf,bt,bf,bf,bf,bt⟩,2),(⟨.r,.b,.b,.r,bt,bt,bf,bf,bf,bf⟩,2),(⟨.r,.b,.r,.b,bt,bf,bt,bf,bf,bf⟩,2),(⟨.r,.r,.b,.b,bf,bt,bt,bf,bf,bf⟩,2),(⟨.r,.b,.b,.r,bf,bf,bf,bf,bt,bt⟩,2),(⟨.r,.b,.r,.b,bf,bf,bf,bt,bf,bt⟩,2),(⟨.r,.r,.b,.b,bf,bf,bf,bt,bt,bf⟩,2)],
[(⟨.b,.b,.r,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.b,.b,.r,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.b,.r,.b,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.b,.r,.r,.b,bf,bt,bf,bf,bt,bf⟩,2),(⟨.b,.r,.b,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.b,.r,.r,.b,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.b,.b,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.r,.b,.r,.b,bf,bf,bt,bt,bf,bf⟩,2),(⟨.r,.b,.b,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.b,.r,.b,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.b,.b,bf,bf,bt,bt,bf,bf⟩,2),(⟨.r,.r,.b,.b,bf,bt,bf,bf,bt,bf⟩,2)],
[(⟨.b,.b,.r,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.b,.b,.r,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.b,.r,.b,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.b,.r,.r,.b,bt,bt,bf,bf,bt,bf⟩,1),(⟨.b,.r,.b,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.b,.r,.r,.b,bt,bt,bf,bf,bf,bt⟩,1),(⟨.b,.b,.r,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.b,.b,.r,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.b,.r,.b,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.b,.r,.r,.b,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.b,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.b,.r,.r,.b,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.b,.b,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.b,.r,.b,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.b,.b,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.b,.r,.b,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.b,.b,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.r,.b,.b,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.b,.b,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.b,.r,.b,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.b,.b,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.b,.r,.b,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.r,.b,.b,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.r,.b,.b,bf,bf,bt,bt,bt,bf⟩,1)],
[(⟨.b,.b,.r,.r,bf,bt,bt,bt,bt,bf⟩,4),(⟨.b,.r,.b,.r,bt,bf,bt,bt,bf,bt⟩,4),(⟨.b,.r,.r,.b,bt,bt,bf,bf,bt,bt⟩,4),(⟨.r,.b,.b,.r,bt,bt,bf,bf,bt,bt⟩,4),(⟨.r,.b,.r,.b,bt,bf,bt,bt,bf,bt⟩,4),(⟨.r,.r,.b,.b,bf,bt,bt,bt,bt,bf⟩,4)],
[(⟨.b,.b,.r,.r,bf,bf,bf,bf,bf,bt⟩,4),(⟨.b,.r,.b,.r,bf,bf,bf,bf,bt,bf⟩,4),(⟨.b,.r,.r,.b,bf,bf,bf,bt,bf,bf⟩,4),(⟨.r,.b,.b,.r,bf,bf,bt,bf,bf,bf⟩,4),(⟨.r,.b,.r,.b,bf,bt,bf,bf,bf,bf⟩,4),(⟨.r,.r,.b,.b,bt,bf,bf,bf,bf,bf⟩,4)],
[(⟨.b,.b,.r,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.b,.b,.r,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.b,.r,.b,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.b,.r,.r,.b,bt,bf,bf,bt,bf,bf⟩,1),(⟨.b,.r,.b,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.b,.r,.r,.b,bf,bt,bf,bt,bf,bf⟩,1),(⟨.b,.b,.r,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.b,.b,.r,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.b,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.b,.r,.r,.b,bf,bf,bf,bt,bt,bf⟩,1),(⟨.b,.r,.b,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.r,.b,bf,bf,bf,bt,bf,bt⟩,1),(⟨.r,.b,.b,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.b,.r,.b,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.b,.b,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.b,.r,.b,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.r,.b,.b,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.r,.b,.b,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.b,.b,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.b,.r,.b,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.b,.b,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.b,.r,.b,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.r,.b,.b,bt,bf,bf,bt,bf,bf⟩,1),(⟨.r,.r,.b,.b,bt,bf,bf,bf,bt,bf⟩,1)],
[(⟨.b,.b,.r,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.b,.b,.r,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.b,.r,.b,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.b,.r,.r,.b,bt,bf,bf,bt,bt,bf⟩,2),(⟨.b,.r,.b,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.b,.r,.r,.b,bf,bt,bf,bt,bf,bt⟩,2),(⟨.r,.b,.b,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.b,.r,.b,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.r,.b,.b,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.b,.b,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.b,.r,.b,bf,bt,bf,bt,bf,bt⟩,2),(⟨.r,.r,.b,.b,bt,bf,bf,bt,bt,bf⟩,2)],
[(⟨.b,.b,.r,.r,bf,bf,bt,bt,bf,bt⟩,2),(⟨.b,.b,.r,.r,bf,bt,bf,bf,bt,bt⟩,2),(⟨.b,.r,.b,.r,bf,bf,bt,bt,bt,bf⟩,2),(⟨.b,.r,.r,.b,bf,bt,bf,bt,bt,bf⟩,2),(⟨.b,.r,.b,.r,bt,bf,bf,bf,bt,bt⟩,2),(⟨.b,.r,.r,.b,bt,bf,bf,bt,bf,bt⟩,2),(⟨.r,.b,.b,.r,bf,bt,bt,bf,bt,bf⟩,2),(⟨.r,.b,.r,.b,bf,bt,bt,bt,bf,bf⟩,2),(⟨.r,.b,.b,.r,bt,bf,bt,bf,bf,bt⟩,2),(⟨.r,.b,.r,.b,bt,bt,bf,bf,bf,bt⟩,2),(⟨.r,.r,.b,.b,bt,bf,bt,bt,bf,bf⟩,2),(⟨.r,.r,.b,.b,bt,bt,bf,bf,bt,bf⟩,2)],
[(⟨.b,.r,.r,.r,bf,bf,bf,bf,bf,bf⟩,6),(⟨.r,.b,.r,.r,bf,bf,bf,bf,bf,bf⟩,6),(⟨.r,.r,.b,.r,bf,bf,bf,bf,bf,bf⟩,6),(⟨.r,.r,.r,.b,bf,bf,bf,bf,bf,bf⟩,6)],
[(⟨.b,.r,.r,.r,bt,bf,bf,bf,bf,bf⟩,2),(⟨.b,.r,.r,.r,bf,bt,bf,bf,bf,bf⟩,2),(⟨.b,.r,.r,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.b,.r,.r,bt,bf,bf,bf,bf,bf⟩,2),(⟨.r,.r,.b,.r,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.r,.r,.b,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.b,.r,.r,bf,bf,bf,bt,bf,bf⟩,2),(⟨.r,.b,.r,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.b,.r,bf,bf,bf,bt,bf,bf⟩,2),(⟨.r,.r,.r,.b,bf,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.b,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.r,.b,bf,bf,bf,bf,bf,bt⟩,2)],
[(⟨.b,.r,.r,.r,bt,bt,bf,bf,bf,bf⟩,2),(⟨.b,.r,.r,.r,bt,bf,bt,bf,bf,bf⟩,2),(⟨.b,.r,.r,.r,bf,bt,bt,bf,bf,bf⟩,2),(⟨.r,.b,.r,.r,bt,bf,bf,bt,bf,bf⟩,2),(⟨.r,.b,.r,.r,bt,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.b,.r,bf,bt,bf,bt,bf,bf⟩,2),(⟨.r,.r,.r,.b,bf,bf,bt,bf,bt,bf⟩,2),(⟨.r,.r,.b,.r,bf,bt,bf,bf,bf,bt⟩,2),(⟨.r,.r,.r,.b,bf,bf,bt,bf,bf,bt⟩,2),(⟨.r,.b,.r,.r,bf,bf,bf,bt,bt,bf⟩,2),(⟨.r,.r,.b,.r,bf,bf,bf,bt,bf,bt⟩,2),(⟨.r,.r,.r,.b,bf,bf,bf,bf,bt,bt⟩,2)],
[(⟨.b,.r,.r,.r,bt,bt,bt,bf,bf,bf⟩,6),(⟨.r,.b,.r,.r,bt,bf,bf,bt,bt,bf⟩,6),(⟨.r,.r,.b,.r,bf,bt,bf,bt,bf,bt⟩,6),(⟨.r,.r,.r,.b,bf,bf,bt,bf,bt,bt⟩,6)],
[(⟨.b,.r,.r,.r,bf,bf,bf,bt,bf,bf⟩,2),(⟨.b,.r,.r,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.b,.r,.r,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.r,.b,.r,.r,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.b,.r,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.r,.b,.r,bt,bf,bf,bf,bf,bf⟩,2),(⟨.r,.r,.r,.b,bt,bf,bf,bf,bf,bf⟩,2),(⟨.r,.r,.b,.r,bf,bf,bt,bf,bf,bf⟩,2),(⟨.r,.r,.r,.b,bf,bt,bf,bf,bf,bf⟩,2),(⟨.r,.b,.r,.r,bf,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.b,.r,bf,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.r,.b,bf,bf,bf,bt,bf,bf⟩,2)],
[(⟨.b,.r,.r,.r,bt,bf,bf,bt,bf,bf⟩,1),(⟨.b,.r,.r,.r,bt,bf,bf,bf,bt,bf⟩,1),(⟨.b,.r,.r,.r,bf,bt,bf,bt,bf,bf⟩,1),(⟨.b,.r,.r,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.b,.r,.r,.r,bf,bt,bf,bf,bf,bt⟩,1),(⟨.b,.r,.r,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.b,.r,.r,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.b,.r,.r,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.r,.b,.r,bt,bt,bf,bf,bf,bf⟩,1),(⟨.r,.r,.r,.b,bt,bf,bt,bf,bf,bf⟩,1),(⟨.r,.r,.b,.r,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.r,.r,.b,bf,bt,bt,bf,bf,bf⟩,1),(⟨.r,.b,.r,.r,bf,bt,bf,bt,bf,bf⟩,1),(⟨.r,.b,.r,.r,bf,bf,bt,bf,bt,bf⟩,1),(⟨.r,.r,.b,.r,bt,bf,bf,bt,bf,bf⟩,1),(⟨.r,.r,.r,.b,bt,bf,bf,bf,bt,bf⟩,1),(⟨.r,.r,.b,.r,bf,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.r,.b,bf,bt,bf,bf,bf,bt⟩,1),(⟨.r,.b,.r,.r,bf,bf,bf,bt,bf,bt⟩,1),(⟨.r,.b,.r,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.b,.r,bf,bf,bf,bt,bt,bf⟩,1),(⟨.r,.r,.r,.b,bf,bf,bf,bt,bt,bf⟩,1),(⟨.r,.r,.b,.r,bf,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.r,.b,bf,bf,bf,bt,bf,bt⟩,1)],
[(⟨.b,.r,.r,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.b,.r,.r,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.b,.r,.r,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.b,.r,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.r,.b,.r,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.r,.r,.b,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.r,.b,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.b,.r,bf,bf,bt,bt,bf,bf⟩,2),(⟨.r,.r,.r,.b,bf,bt,bf,bf,bt,bf⟩,2),(⟨.r,.b,.r,.r,bt,bf,bf,bf,bf,bt⟩,2),(⟨.r,.r,.b,.r,bf,bt,bf,bf,bt,bf⟩,2),(⟨.r,.r,.r,.b,bf,bf,bt,bt,bf,bf⟩,2)],
[(⟨.b,.r,.r,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.b,.r,.r,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.b,.r,.r,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.b,.r,.r,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.b,.r,.r,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.b,.r,.r,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.b,.r,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.b,.r,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.r,.b,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.r,.r,.b,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.b,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.r,.r,.b,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.b,.r,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.b,.r,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.r,.b,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.r,.r,.b,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.b,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.r,.r,.b,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.b,.r,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.b,.r,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.b,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.r,.r,.r,.b,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.r,.b,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.r,.r,.b,bf,bf,bt,bt,bf,bt⟩,1)],
[(⟨.b,.r,.r,.r,bf,bf,bf,bt,bt,bf⟩,2),(⟨.b,.r,.r,.r,bf,bf,bf,bt,bf,bt⟩,2),(⟨.b,.r,.r,.r,bf,bf,bf,bf,bt,bt⟩,2),(⟨.r,.b,.r,.r,bf,bt,bt,bf,bf,bf⟩,2),(⟨.r,.r,.b,.r,bt,bf,bt,bf,bf,bf⟩,2),(⟨.r,.r,.r,.b,bt,bt,bf,bf,bf,bf⟩,2),(⟨.r,.b,.r,.r,bf,bt,bf,bf,bf,bt⟩,2),(⟨.r,.b,.r,.r,bf,bf,bt,bf,bf,bt⟩,2),(⟨.r,.r,.b,.r,bt,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.r,.b,bt,bf,bf,bt,bf,bf⟩,2),(⟨.r,.r,.b,.r,bf,bf,bt,bf,bt,bf⟩,2),(⟨.r,.r,.r,.b,bf,bt,bf,bt,bf,bf⟩,2)],
[(⟨.b,.r,.r,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.b,.r,.r,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.b,.r,.r,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.b,.r,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.r,.b,.r,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.r,.r,.b,bt,bt,bt,bf,bf,bf⟩,2),(⟨.r,.b,.r,.r,bf,bt,bf,bt,bf,bt⟩,2),(⟨.r,.b,.r,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.r,.b,.r,bt,bf,bf,bt,bt,bf⟩,2),(⟨.r,.r,.r,.b,bt,bf,bf,bt,bt,bf⟩,2),(⟨.r,.r,.b,.r,bf,bf,bt,bf,bt,bt⟩,2),(⟨.r,.r,.r,.b,bf,bt,bf,bt,bf,bt⟩,2)],
[(⟨.b,.r,.r,.r,bf,bt,bf,bt,bt,bf⟩,1),(⟨.b,.r,.r,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.b,.r,.r,.r,bt,bf,bf,bt,bf,bt⟩,1),(⟨.b,.r,.r,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.b,.r,.r,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.b,.r,.r,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.b,.r,.r,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.b,.r,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.r,.b,.r,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.r,.r,.b,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.r,.b,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.r,.b,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.b,.r,.r,bt,bt,bf,bf,bf,bt⟩,1),(⟨.r,.b,.r,.r,bt,bf,bt,bf,bf,bt⟩,1),(⟨.r,.r,.b,.r,bt,bt,bf,bf,bt,bf⟩,1),(⟨.r,.r,.r,.b,bt,bf,bt,bt,bf,bf⟩,1),(⟨.r,.r,.b,.r,bf,bt,bt,bf,bt,bf⟩,1),(⟨.r,.r,.r,.b,bf,bt,bt,bt,bf,bf⟩,1),(⟨.r,.b,.r,.r,bf,bt,bf,bf,bt,bt⟩,1),(⟨.r,.b,.r,.r,bf,bf,bt,bt,bf,bt⟩,1),(⟨.r,.r,.b,.r,bt,bf,bf,bf,bt,bt⟩,1),(⟨.r,.r,.r,.b,bt,bf,bf,bt,bf,bt⟩,1),(⟨.r,.r,.b,.r,bf,bf,bt,bt,bt,bf⟩,1),(⟨.r,.r,.r,.b,bf,bt,bf,bt,bt,bf⟩,1)],
[(⟨.b,.r,.r,.r,bf,bt,bt,bt,bt,bf⟩,2),(⟨.b,.r,.r,.r,bt,bf,bt,bt,bf,bt⟩,2),(⟨.b,.r,.r,.r,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.b,.r,.r,bf,bt,bt,bt,bt,bf⟩,2),(⟨.r,.r,.b,.r,bt,bf,bt,bt,bf,bt⟩,2),(⟨.r,.r,.r,.b,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.b,.r,.r,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.b,.r,.r,bt,bf,bt,bt,bf,bt⟩,2),(⟨.r,.r,.b,.r,bt,bt,bf,bf,bt,bt⟩,2),(⟨.r,.r,.r,.b,bt,bf,bt,bt,bf,bt⟩,2),(⟨.r,.r,.b,.r,bf,bt,bt,bt,bt,bf⟩,2),(⟨.r,.r,.r,.b,bf,bt,bt,bt,bt,bf⟩,2)],
[(⟨.r,.r,.r,.r,bf,bf,bf,bf,bf,bf⟩,24)],
[(⟨.r,.r,.r,.r,bt,bf,bf,bf,bf,bf⟩,4),(⟨.r,.r,.r,.r,bf,bt,bf,bf,bf,bf⟩,4),(⟨.r,.r,.r,.r,bf,bf,bt,bf,bf,bf⟩,4),(⟨.r,.r,.r,.r,bf,bf,bf,bt,bf,bf⟩,4),(⟨.r,.r,.r,.r,bf,bf,bf,bf,bt,bf⟩,4),(⟨.r,.r,.r,.r,bf,bf,bf,bf,bf,bt⟩,4)],
[(⟨.r,.r,.r,.r,bt,bt,bf,bf,bf,bf⟩,2),(⟨.r,.r,.r,.r,bt,bf,bt,bf,bf,bf⟩,2),(⟨.r,.r,.r,.r,bf,bt,bt,bf,bf,bf⟩,2),(⟨.r,.r,.r,.r,bt,bf,bf,bt,bf,bf⟩,2),(⟨.r,.r,.r,.r,bt,bf,bf,bf,bt,bf⟩,2),(⟨.r,.r,.r,.r,bf,bt,bf,bt,bf,bf⟩,2),(⟨.r,.r,.r,.r,bf,bf,bt,bf,bt,bf⟩,2),(⟨.r,.r,.r,.r,bf,bt,bf,bf,bf,bt⟩,2),(⟨.r,.r,.r,.r,bf,bf,bt,bf,bf,bt⟩,2),(⟨.r,.r,.r,.r,bf,bf,bf,bt,bt,bf⟩,2),(⟨.r,.r,.r,.r,bf,bf,bf,bt,bf,bt⟩,2),(⟨.r,.r,.r,.r,bf,bf,bf,bf,bt,bt⟩,2)],
[(⟨.r,.r,.r,.r,bt,bt,bt,bf,bf,bf⟩,6),(⟨.r,.r,.r,.r,bt,bf,bf,bt,bt,bf⟩,6),(⟨.r,.r,.r,.r,bf,bt,bf,bt,bf,bt⟩,6),(⟨.r,.r,.r,.r,bf,bf,bt,bf,bt,bt⟩,6)],
[(⟨.r,.r,.r,.r,bf,bf,bt,bt,bf,bf⟩,8),(⟨.r,.r,.r,.r,bf,bt,bf,bf,bt,bf⟩,8),(⟨.r,.r,.r,.r,bt,bf,bf,bf,bf,bt⟩,8)],
[(⟨.r,.r,.r,.r,bt,bf,bt,bt,bf,bf⟩,2),(⟨.r,.r,.r,.r,bt,bt,bf,bf,bt,bf⟩,2),(⟨.r,.r,.r,.r,bf,bt,bt,bt,bf,bf⟩,2),(⟨.r,.r,.r,.r,bf,bt,bt,bf,bt,bf⟩,2),(⟨.r,.r,.r,.r,bt,bt,bf,bf,bf,bt⟩,2),(⟨.r,.r,.r,.r,bt,bf,bt,bf,bf,bt⟩,2),(⟨.r,.r,.r,.r,bf,bt,bf,bt,bt,bf⟩,2),(⟨.r,.r,.r,.r,bf,bf,bt,bt,bt,bf⟩,2),(⟨.r,.r,.r,.r,bt,bf,bf,bt,bf,bt⟩,2),(⟨.r,.r,.r,.r,bt,bf,bf,bf,bt,bt⟩,2),(⟨.r,.r,.r,.r,bf,bf,bt,bt,bf,bt⟩,2),(⟨.r,.r,.r,.r,bf,bt,bf,bf,bt,bt⟩,2)],
[(⟨.r,.r,.r,.r,bf,bt,bt,bt,bt,bf⟩,8),(⟨.r,.r,.r,.r,bt,bf,bt,bt,bf,bt⟩,8),(⟨.r,.r,.r,.r,bt,bt,bf,bf,bt,bt⟩,8)]
]

private theorem allCanonOrbits_len : allCanons.length = allCanonOrbits.length := by rfl

private theorem allCanonOrbits_ok :
    (List.zip allCanons allCanonOrbits).all
      (fun p => verifyOrbit p.2 (allPerms4.map (fun q => permR4 q p.1))) = true := by
  decide +kernel

private theorem allCanonOrbits_split2 :
    allCanonOrbits = (allCanonOrbits.drop 0).take 68 ++ (allCanonOrbits.drop 68).take 68 := by
  rfl

private lemma allCanonOrbits_all_of_2 (P : List (R4 × ℕ) → Bool)
    (h0 : ((allCanonOrbits.drop 0).take 68).all P = true)
    (h1 : ((allCanonOrbits.drop 68).take 68).all P = true) :
    allCanonOrbits.all P = true := by
  rw [allCanonOrbits_split2]
  simp only [List.all_append, h0, h1, Bool.and_self]

private lemma allCanons_neg_of_buckets (b : CertBuckets) (hbok : b.ok = true)
    (horb : allCanonOrbits.all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast b) orb)) = true) :
    allCanons.all (fun g => isNegInt (symEval (evalCert b.allLin b.allSos) g)) = true := by
  have h1 := list_all_of_zip_orbits (evalBucketsFast b) allCanons allCanonOrbits
    allCanonOrbits_len allCanonOrbits_ok horb
  have heq : (fun g => isNegInt (symEval (evalBucketsFast b) g)) =
      (fun g => isNegInt (symEval (evalCert b.allLin b.allSos) g)) := by
    funext g; congr 1; exact congrFun (congrArg symEval (funext (evalBucketsFast_eq b hbok))) g
  rwa [heq] at h1

/- ## Section 4: Exact rational 135-state `R4` certificates (`C1`–`C11`) -/

-- C1_e_lt_403_2500 (mode=max_edge, 101 lin, 32 sos, max_val=-39160)
private abbrev cert_C1_cfg : CertCfg := ⟨false, 403, 2500, 1, 1, 0, 1, 0, 1, 2, 5, 0, 1, 2, 5, 4, 5, 0, 1⟩

private def cert_C1_b : CertBuckets := {
  linAny := []
  linC0 := ⟨[
    .fcut_ARx 53943 .a], [], []⟩
  linPair := ⟨[
    .maxe_u0 2459661 .a .a .b false true true,
    .cb_01 14744721 .a .a .r false false true,
    .maxe_u0 18207090 .a .a .r false true true,
    .cb_v0 8610774 .a .a .r false true true,
    .Rv0 705 .a .a false,
    .R01 34131 .a .a false,
    .e_lb 100 .a .a false 403 2500], [
    .cb_01 5260729 .a .b .a false false true,
    .cb_v0 5565790 .a .b .b false false false,
    .cb_01 1958964 .a .b .b false true false,
    .cb_01 13191682 .a .b .r false false false,
    .cb_v0 10705402 .a .b .r false false true,
    .cb_v0 254845 .a .b .r false true false,
    .cb_v0 14466262 .a .b .r false true true,
    .cb_01 15751966 .a .b .r false true true,
    .R01 45722 .a .b false,
    .e_lb 869 .a .b false 403 2500], [
    .maxe_01 9980798 .a .b .a true false true,
    .maxe_01 3636090 .a .b .r true false false,
    .maxe_u0 4631476 .a .b .r true false true,
    .Rv0 670188 .a .b true,
    .e_lb 2823 .a .b true 403 2500], [
    .cb_01 9093168 .a .r .a false false true,
    .cb_01 2285866 .a .r .b false false true,
    .cb_01 8318073 .a .r .b false true false,
    .cb_01 17967173 .a .r .b false true true,
    .maxe_u0 2248588 .a .r .r false false true,
    .cb_01 2584383 .a .r .r false true false,
    .maxe_u0 1031136 .a .r .r false true true,
    .cb_v0 5643538 .a .r .r false true true,
    .cb_01 5923778 .a .r .r false true true,
    .e_lb 2679 .a .r false 403 2500], [
    .maxe_01 16117160 .a .r .r true false true,
    .maxe_01 5891973 .a .r .r true true false,
    .cb_v0 474129 .a .r .r true true false,
    .e_lb 9577 .a .r true 403 2500], [
    .cb_u0 3506714 .b .a .a false false false,
    .cb_u0 561842 .b .a .r false false false,
    .maxe_v0 2076053 .b .a .r false false true,
    .cb_u0 19434786 .b .a .r false false true,
    .cb_u0 5379623 .b .a .r false true false,
    .cb_u0 7516144 .b .a .r false true true], [
    .maxe_v0 424554 .b .a .b true false true,
    .maxe_v0 11813546 .b .a .r true false false,
    .maxe_v0 8064014 .b .a .r true false true,
    .Ru0 734096 .b .a true], [
    .cb_01 17627740 .b .b .r false false true,
    .maxe_v0 18638583 .b .b .r false true true,
    .cb_u0 407237 .b .b .r false true true,
    .e_lb 504 .b .b false 403 2500], [
    .cb_01 4027135 .b .r .a false true false,
    .cb_01 5944402 .b .r .a false true true,
    .cb_01 493636 .b .r .b false false false,
    .cb_01 3171640 .b .r .b false false true,
    .cb_01 2086618 .b .r .r false false false,
    .maxe_v0 20481962 .b .r .r false false true,
    .cb_01 7756580 .b .r .r false true false,
    .maxe_v0 9390023 .b .r .r false true true,
    .cb_u0 595289 .b .r .r false true true,
    .cb_01 4884603 .b .r .r false true true,
    .e_lb 4382 .b .r false 403 2500], [
    .maxe_01 18311033 .b .r .r true false true,
    .maxe_01 4302812 .b .r .r true true false,
    .cb_u0 7318255 .b .r .r true true false,
    .e_lb 8893 .b .r true 403 2500], [
    .cb_u0 5844018 .r .a .a false true false,
    .cb_u0 4950103 .r .a .b false false true,
    .cb_v0 5742614 .r .a .b false false true,
    .cb_v0 4891113 .r .a .b false true false,
    .cb_u0 7526049 .r .a .b false true true,
    .cb_u0 1089210 .r .a .r false false false,
    .cb_v0 712921 .r .a .r false false false,
    .cb_v0 2940129 .r .a .r false true false,
    .cb_u0 6066177 .r .a .r false true true,
    .cb_v0 1251542 .r .a .r false true true], [
    .cb_u0 249103 .r .a .a true true false,
    .cb_v0 8256348 .r .a .b true false true,
    .cb_u0 2795781 .r .a .b true true false,
    .cb_v0 5797410 .r .a .b true true false,
    .cb_v0 4625659 .r .a .r true false true,
    .cb_v0 3745986 .r .a .r true true false], [
    .cb_u0 1398598 .r .b .b false false false,
    .cb_u0 4030898 .r .b .r false false false,
    .cb_u0 5401324 .r .b .r false true false,
    .cb_v0 1818841 .r .b .r false true false,
    .cb_u0 304316 .r .b .r false true true,
    .cb_v0 7258321 .r .b .r false true true], [
    .cb_u0 4599959 .r .b .r true false false,
    .cb_v0 2859953 .r .b .r true false false,
    .cb_u0 7580151 .r .b .r true false true], [
    .cb_01 7341667 .r .r .a false false true,
    .cb_01 445487 .r .r .b false false true,
    .cb_v0 1815240 .r .r .r false false true,
    .cb_01 5661212 .r .r .r false false true,
    .cb_u0 6507334 .r .r .r false true true,
    .e_lb 1816 .r .r false 403 2500], [
    .maxe_01 2224470 .r .r .b true false true,
    .maxe_01 991915 .r .r .r true false false,
    .maxe_01 10161452 .r .r .r true false true,
    .e_lb 6925 .r .r true 403 2500]⟩
  sosAny := [
    .q0v 2393 (v16 7 13 (-10) (-11) 10 13 (-10) 13 (-10) 9 (-11) 10 (-10) 9 (-6) (-25))]
  sosC0 := ⟨[
    .q1w_maxeu0 13547 .a (v6 (-3) 0 8 (-10) (-25) 5),
    .q1w_cbv0 721 .a (v6 (-17) 0 21 (-4) 22 25)], [
    .q1w_maxev0 786 .b (v6 8 (-2) (-3) 0 (-17) 25),
    .q1w_maxev0 2612 .b (v6 (-25) 18 25 0 3 (-6))], [
    .q1w_heuv 294 .r (v6 13 (-25) (-21) 1 16 2),
    .q1w_d0 1032 .r (v6 (-17) 25 (-22) (-1) 23 (-3)),
    .q1w_heuv 1107 .r (v6 (-15) 25 18 12 (-21) 18),
    .q1w_d0 426 .r (v6 23 (-24) (-25) (-18) 23 (-23)),
    .q1w_cbu0 567 .r (v6 (-14) (-3) 0 25 12 (-23)),
    .q1w_cbu0 1933 .r (v6 7 (-4) (-25) (-8) 12 (-7)),
    .q1w_cbu0 545 .r (v6 (-21) 5 (-22) 16 (-8) 25)]⟩
  sosPair := ⟨[
    .q2v 455 .a .a false (v12 1 0 0 0 (-25) 19 19 (-10) 20 (-21) (-21) 20)], [
    .q2v 5588 .a .b false (v12 (-23) (-25) 0 0 24 0 19 0 4 2 (-8) 2),
    .q2v 9177 .a .b false (v12 (-4) 5 0 0 (-5) 0 (-1) 0 11 (-25) (-15) 10)], [
    .q2v 8984 .a .b true (v12 6 25 0 0 (-15) 0 (-23) 0 (-1) 20 (-15) 0)], [
    .q2v 4850 .a .r false (v12 11 (-8) 0 0 (-13) 4 (-12) (-6) 10 25 5 (-25)),
    .q2v 7048 .a .r false (v12 10 (-15) 0 0 (-5) (-23) (-8) (-15) 12 (-25) 13 (-2)),
    .q2v 4700 .a .r false (v12 6 (-10) 0 0 (-9) 18 15 (-25) 6 (-4) (-9) 18),
    .q2v 3393 .a .r false (v12 (-21) (-1) 0 0 17 (-25) 21 (-12) 7 (-4) 9 8)], [
    .q2v 520 .a .r true (v12 (-8) (-25) 0 0 (-14) 15 11 0 15 3 (-2) 0),
    .q2v 6618 .a .r true (v12 (-3) 12 0 0 7 (-3) (-4) 0 22 23 (-25) 0),
    .q2v 12259 .a .r true (v12 11 2 0 0 (-25) (-5) (-12) 0 (-1) 10 4 0)], [], [], [], [
    .q2v 10380 .b .r false (v12 8 (-25) (-5) (-1) 2 5 0 0 1 4 (-12) 13),
    .q2v 4332 .b .r false (v12 (-8) 20 14 (-25) 6 (-11) 0 0 7 (-5) (-9) 20)], [
    .q2v 17840 .b .r true (v12 (-9) 1 (-5) 0 3 19 0 0 4 25 (-22) 0)], [], [], [], [], [
    .q2v 3938 .r .r false (v12 (-24) 25 25 (-25) 24 (-22) (-22) 23 0 0 0 0),
    .q2v 1746 .r .r false (v12 10 (-2) (-2) 25 (-11) 5 5 (-24) (-1) (-1) (-1) (-6)),
    .q2v 3458 .r .r false (v12 0 (-16) 16 0 0 (-7) 7 0 0 (-25) 25 0)], [
    .q2v 19486 .r .r true (v12 18 8 8 0 (-25) (-8) (-8) 0 3 3 3 0),
    .q2v 1342 .r .r true (v12 (-20) 6 6 0 25 (-8) (-8) 0 0 2 2 0),
    .q2v 11401 .r .r true (v12 0 (-25) 25 0 0 1 (-1) 0 0 (-24) 24 0)]⟩
}
private abbrev cert_C1_lin : List LinItem := cert_C1_b.allLin
private abbrev cert_C1_sos : List SosItem := cert_C1_b.allSos
private theorem cert_C1_bok : cert_C1_b.ok = true := by decide +kernel

private theorem cert_C1_valid : certValid cert_C1_cfg cert_C1_lin cert_C1_sos = true := by
  decide +kernel

private theorem cert_C1_n0 :
    ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C1_b) orb)) = true := by
  decide +kernel

private theorem cert_C1_n1 :
    ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C1_b) orb)) = true := by
  decide +kernel

private theorem cert_C1_neg :
    allCanons.all (fun g => isNegInt (symEval (evalCert cert_C1_lin cert_C1_sos) g)) = true :=
  allCanons_neg_of_buckets cert_C1_b cert_C1_bok (allCanonOrbits_all_of_2 _ cert_C1_n0 cert_C1_n1)

-- C2_ab_lt_73_100 (mode=max_edge, 83 lin, 26 sos, max_val=-303192)
private abbrev cert_C2_cfg : CertCfg := ⟨false, 0, 1, 1, 1, 0, 1, 0, 1, 2, 5, 0, 1, 2, 5, 4, 5, 73, 100⟩

private def cert_C2_b : CertBuckets := {
  linAny := [
    .fcut_10R_A 134125,
    .fcut_10R_B 135480]
  linC0 := ⟨[], [
    .hcut_vx0_1 529], []⟩
  linPair := ⟨[
    .Rv0 200517 .a .a false,
    .ab_lb_uv 19593 .a .a .b false false false 73 100,
    .ab_lb_uv 39433 .a .a .b false false true 73 100,
    .ab_lb_uv 19632 .a .a .b false true true 73 100,
    .ab_lb_uv 235663 .a .a .r false false true 73 100], [
    .cb_01 2152 .a .b .a false false false,
    .cb_01 28 .a .b .b false true false,
    .cb_01 5930 .a .b .r false false false,
    .cb_v0 12795 .a .b .r false false true,
    .Rv0 107396 .a .b false,
    .R01 16 .a .b false,
    .ab_lb_uv 18973 .a .b .b false false false 73 100,
    .ab_lb_uv 38874 .a .b .b false true false 73 100,
    .ab_lb_uv 25585 .a .b .r false false false 73 100,
    .ab_lb_uv 81334 .a .b .r false false true 73 100,
    .ab_lb_uv 68083 .a .b .r false true false 73 100,
    .ab_lb_uv 329814 .a .b .r false true true 73 100], [
    .cb_v0 33 .a .b .b true true false,
    .Rv0 98154 .a .b true,
    .ab_lb_uv 19524 .a .b .b true true false 73 100,
    .ab_lb_uv 19348 .a .b .r true false false 73 100,
    .ab_lb_uv 76170 .a .b .r true false true 73 100,
    .ab_lb_uv 63634 .a .b .r true true false 73 100], [
    .ab_lb_uv 316533 .a .r .r false true false 73 100,
    .ab_lb_uv 271382 .a .r .r false true true 73 100], [
    .he_01 91418 .a .r .b true false false,
    .he_01 1541934 .a .r .r true false true,
    .Rv0 4513 .a .r true,
    .ab_lb_uv 317239 .a .r .r true true false 73 100], [
    .Ru0 98086 .b .a false], [
    .maxe_v0 10547 .b .a .a true true false,
    .Ru0 91075 .b .a true], [
    .Ru0 206191 .b .b false,
    .ab_lb_uv 229750 .b .b .r false false true 73 100], [
    .cb_01 9687 .b .r .a false false true,
    .ab_lb_uv 320214 .b .r .r false true false 73 100,
    .ab_lb_uv 273185 .b .r .r false true true 73 100], [
    .he_01 92209 .b .r .a true false false,
    .he_01 1823383 .b .r .r true false true,
    .Ru0 14784 .b .r true,
    .ab_lb_uv 318392 .b .r .r true true false 73 100], [
    .cb_u0 10059780 .r .a .a false false false,
    .cb_v0 18104 .r .a .a false false false,
    .cb_u0 5611879 .r .a .a false true false,
    .cb_v0 1038616 .r .a .a false true false,
    .cb_u0 32168 .r .a .b false false false,
    .cb_v0 95114 .r .a .b false false false,
    .cb_u0 8519097 .r .a .b false true false,
    .cb_v0 283297 .r .a .b false true false,
    .cb_u0 8532064 .r .a .b false true true,
    .cb_v0 2380526 .r .a .r false false false,
    .cb_v0 3867669 .r .a .r false false true,
    .deg0_ub 1021387 .r .a .r false true true 2 5], [
    .cb_v0 1026046 .r .a .a true true false,
    .cb_u0 212871 .r .a .b true false false,
    .cb_v0 8219276 .r .a .b true false false,
    .cb_v0 8253835 .r .a .b true false true,
    .cb_u0 3904390 .r .a .b true true false,
    .cb_v0 3688366 .r .a .b true true false,
    .cb_u0 69431 .r .a .r true false false,
    .cb_v0 6093739 .r .a .r true false false,
    .cb_v0 7247773 .r .a .r true false true,
    .cb_u0 7853117 .r .a .r true true false], [
    .cb_u0 81673 .r .b .b false false false,
    .cb_v0 10031838 .r .b .b false false false,
    .cb_u0 1108747 .r .b .b false true false,
    .cb_v0 5512601 .r .b .b false true false,
    .cb_u0 2345786 .r .b .r false false false,
    .cb_u0 3930445 .r .b .r false false true,
    .deg0_ub 1115523 .r .b .r false true true 2 5], [
    .cb_u0 1018490 .r .b .b true true false,
    .cb_u0 5728082 .r .b .r true false false,
    .cb_u0 6995152 .r .b .r true false true,
    .cb_v0 7873219 .r .b .r true true false], [
    .cb_01 51035 .r .r .a false false true,
    .cb_01 21864 .r .r .b false false true,
    .ab_lb_uv 52218 .r .r .r false false true 73 100,
    .ab_lb_uv 256667 .r .r .r false true true 73 100], [
    .maxe_01 896945 .r .r .r true false false,
    .VNa_0 1793891 .r .r true]⟩
  sosAny := [
    .q0v 12680 (v16 (-7) 0 0 12 25 0 0 7 (-12) (-25) 12 25 (-12) (-25) 0 0)]
  sosC0 := ⟨[
    .q1w_d0 62 .a (v6 8 0 (-1) (-4) (-25) 21),
    .q1w_d0 89 .a (v6 (-21) 0 8 7 13 25),
    .q1w_heu0 34 .a (v6 25 0 (-15) (-15) (-20) 12),
    .q1w_heu0 390 .a (v6 9 0 (-4) (-6) 4 (-25))], [
    .q1w_d0 74 .b (v6 (-3) (-3) 8 0 (-25) 21),
    .q1w_d0 85 .b (v6 7 8 (-21) 0 13 25),
    .q1w_cbu0 10 .b (v6 15 (-13) 10 0 (-25) (-6)),
    .q1w_hev0 83 .b (v6 (-15) (-14) 25 0 (-20) 11),
    .q1w_hev0 470 .b (v6 2 6 (-9) 0 (-3) 25)], [
    .q1w_heuv 12249 .r (v6 10 (-25) (-10) 25 0 0),
    .q1w_heuv 1241 .r (v6 (-25) 24 (-25) 24 21 0),
    .q1w_heuv 22654 .r (v6 (-25) (-10) 25 10 0 0),
    .q1w_cbu0 732 .r (v6 11 24 0 (-2) (-25) 0),
    .q1w_cbv0 704 .r (v6 0 (-2) 11 24 (-25) 0)]⟩
  sosPair := ⟨[
    .q2v 145 .a .a false (v12 (-14) 0 0 0 15 7 7 0 25 (-4) (-4) (-7)),
    .q2v 335 .a .a false (v12 0 0 0 0 0 (-4) 4 0 0 25 (-25) 0)], [], [], [
    .q2v 29 .a .r false (v12 (-3) (-7) 0 0 (-8) 4 5 8 25 0 (-20) 0),
    .q2v 5 .a .r false (v12 (-14) (-5) 0 0 20 (-25) 2 (-1) 6 0 (-1) 0)], [
    .q2v 40 .a .r true (v12 (-13) 8 0 0 (-6) (-17) 13 0 18 0 (-25) 0)], [], [], [
    .q2v 75 .b .b false (v12 (-15) (-8) (-8) 2 14 0 0 0 (-25) 3 3 8),
    .q2v 369 .b .b false (v12 0 5 (-5) 0 0 0 0 0 0 (-25) 25 0)], [
    .q2v 39 .b .r false (v12 (-19) (-2) (-10) 25 (-10) 11 0 0 1 0 14 0)], [
    .q2v 13 .b .r true (v12 (-6) (-17) 13 0 (-13) 8 0 0 18 0 (-25) 0)], [], [], [], [], [
    .q2v 5720 .r .r false (v12 0 (-25) 25 0 0 25 (-25) 0 0 0 0 0),
    .q2v 4068 .r .r false (v12 2 (-12) (-12) (-25) 2 (-11) (-11) (-25) 21 0 0 0)], []⟩
}
private abbrev cert_C2_lin : List LinItem := cert_C2_b.allLin
private abbrev cert_C2_sos : List SosItem := cert_C2_b.allSos
private theorem cert_C2_bok : cert_C2_b.ok = true := by decide +kernel

private theorem cert_C2_valid : certValid cert_C2_cfg cert_C2_lin cert_C2_sos = true := by
  decide +kernel

private theorem cert_C2_n0 :
    ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C2_b) orb)) = true := by
  decide +kernel

private theorem cert_C2_n1 :
    ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C2_b) orb)) = true := by
  decide +kernel

private theorem cert_C2_neg :
    allCanons.all (fun g => isNegInt (symEval (evalCert cert_C2_lin cert_C2_sos) g)) = true :=
  allCanons_neg_of_buckets cert_C2_b cert_C2_bok (allCanonOrbits_all_of_2 _ cert_C2_n0 cert_C2_n1)

-- C3_delta_gt_23_200 (mode=min_deg_max_nbr, 119 lin, 0 sos, max_val=-20808)
private abbrev cert_C3_cfg : CertCfg := ⟨true, 0, 1, 1, 1, 0, 1, 0, 1, 2, 5, 0, 1, 23, 200, 73, 100, 0, 1⟩

private def cert_C3_b : CertBuckets := {
  linAny := [
    .fcut_10R_A 6333,
    .fcut_10R_B 18326]
  linC0 := ⟨[], [], []⟩
  linPair := ⟨[
    .degv_ub 1066332 .a .a .b false false true 2 5,
    .he_u0 4983 .a .a .b false false true,
    .cb_v0 1104677 .a .a .b false true false,
    .he_u0 3587227 .a .a .b false true false,
    .he_uv 145909 .a .a .b false true true,
    .he_u0 349125 .a .a .r false false false,
    .he_u0 193861 .a .a .r false false true,
    .degv_ub 120488 .a .a .r false true true 2 5,
    .cb_v0 1110309 .a .a .r false true true,
    .he_u0 867533 .a .a .r false true true,
    .degu_ub 5 .a .a .a false false false 23 200,
    .degu_ub 36770 .a .a .b false false true 23 200,
    .degu_ub 10828 .a .a .r false true true 23 200], [
    .cb_01 93481 .a .b .a false false false,
    .cb_01 81823 .a .b .a false false true,
    .he_uv 1429390 .a .b .b false false false,
    .he_u0 1837641 .a .b .b false false false,
    .he_u0 1941642 .a .b .b false true false,
    .cb_01 4346559 .a .b .r false false false,
    .he_u0 1849613 .a .b .r false false false,
    .maxnbr 1693193 .a .b .r false false true,
    .cb_01 324208 .a .b .r false false true,
    .he_uv 1919554 .a .b .r false false true,
    .cb_01 5937089 .a .b .r false true false,
    .cb_v0 113139499 .a .b .r false true true,
    .cb_01 61441760 .a .b .r false true true,
    .he_uv 115754927 .a .b .r false true true,
    .he_u0 116769172 .a .b .r false true true,
    .Rv0 24284 .a .b false,
    .degu_ub 18922 .a .b .b false false false 23 200,
    .degu_ub 382 .a .b .b false true false 23 200,
    .degu_ub 31029 .a .b .r false false false 23 200,
    .degu_ub 17372 .a .b .r false false true 23 200,
    .degu_ub 18134 .a .b .r false true false 23 200,
    .degu_ub 2287242 .a .b .r false true true 23 200], [
    .he_u0 1751999 .a .b .r true false false,
    .maxnbr 4725536 .a .b .r true false true,
    .he_uv 719592 .a .b .r true false true,
    .he_u0 733232 .a .b .r true true false,
    .Rv0 37391 .a .b true,
    .degu_ub 854 .a .b .b true true false 23 200,
    .ab_ub_01 10551 .a .b .r true false false 73 100,
    .degu_ub 3326 .a .b .r true false false 23 200,
    .ab_ub_01 6600 .a .b .r true true false 73 100], [
    .cb_01 580239 .a .r .b false true false,
    .cb_01 827389 .a .r .r false false false,
    .he_u0 509692 .a .r .r false false false,
    .maxnbr 1928510 .a .r .r false false true,
    .he_uv 1813656 .a .r .r false false true,
    .maxnbr 369809 .a .r .r false true true,
    .cb_01 66191 .a .r .r false true true,
    .he_uv 4651258 .a .r .r false true true,
    .Rv0 42438 .a .r false,
    .R01 33096 .a .r false,
    .degu_ub 2346 .a .r .r false false false 23 200,
    .degu_ub 12131 .a .r .r false false true 23 200,
    .degu_ub 5863 .a .r .r false true false 23 200,
    .degu_ub 43935 .a .r .r false true true 23 200], [
    .he_01 3265357 .a .r .b true false false,
    .cb_v0 3868 .a .r .r true true false,
    .he_uv 838314 .a .r .r true true false,
    .he_u0 277720 .a .r .r true true false,
    .Rv0 53611 .a .r true], [], [
    .Ru0 6494 .b .a true,
    .ab_ub_v0 71745 .b .a .b true false false 73 100,
    .ab_ub_v0 38730 .b .a .r true false false 73 100,
    .ab_ub_v0 5328 .b .a .r true false true 73 100], [
    .he_uv 14264 .b .b .b false false false,
    .he_uv 75707 .b .b .r false false false,
    .he_uv 28295 .b .b .r false true true,
    .R01 4160 .b .b false,
    .degu_ub 65 .b .b .b false false false 23 200,
    .degu_ub 2160 .b .b .r false false false 23 200,
    .degu_ub 3809 .b .b .r false true true 23 200], [
    .cb_01 742598 .b .r .a false true false,
    .degv_ub 276654 .b .r .r false false true 2 5,
    .mindeg0 3154187 .b .r .r false false true,
    .he_uv 6777235 .b .r .r false true false,
    .he_uv 1742164 .b .r .r false true true,
    .degu_ub 15324 .b .r .r false false false 23 200,
    .degu_ub 15432 .b .r .r false false true 23 200,
    .ab_ub_v0 27 .b .r .r false true false 73 100,
    .degu_ub 41545 .b .r .r false true false 23 200], [
    .he_01 58725101 .b .r .a true false true,
    .he_uv 3605077 .b .r .r true true false,
    .Ru0 666 .b .r true,
    .degu_ub 26436 .b .r .r true true false 23 200], [
    .cb_v0 414848 .r .a .b false false true,
    .cb_v0 2091577 .r .a .b false true false,
    .cb_v0 324849 .r .a .r false false false,
    .deg0_ub 23148 .r .a .r false true true 2 5,
    .Rv0 12661 .r .a false], [
    .cb_v0 91513 .r .a .a true true false,
    .mindeg0 4741530 .r .a .b true false false,
    .cb_v0 3728118 .r .a .b true false false,
    .cb_v0 58723907 .r .a .b true true false,
    .cb_v0 242775 .r .a .r true false false], [
    .cb_v0 82874 .r .b .b false false false,
    .cb_v0 186876 .r .b .b false true false,
    .cb_v0 200678 .r .b .r false false false,
    .cb_v0 3768276 .r .b .r false false true,
    .cb_v0 492452 .r .b .r false true false], [
    .cb_u0 104002 .r .b .b true true false,
    .cb_v0 129377 .r .b .r true false false,
    .cb_v0 510839 .r .b .r true false true,
    .Rv0 158575 .r .b true], [
    .cb_01 8320 .r .r .b false true true,
    .cb_v0 179247 .r .r .r false false false,
    .cb_v0 238245 .r .r .r false false true,
    .he_uv 719549 .r .r .r false false true,
    .cb_v0 188687 .r .r .r false true false,
    .cb_v0 188687 .r .r .r false true true,
    .he_uv 1688121 .r .r .r false true true,
    .degu_ub 746 .r .r .r false false false 23 200,
    .degu_ub 1138 .r .r .r false false true 23 200], [
    .he_01 52001 .r .r .b true false false,
    .Rv0 4720 .r .r true]⟩
  sosAny := []
  sosC0 := ⟨[], [], []⟩
  sosPair := ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩
}
private abbrev cert_C3_lin : List LinItem := cert_C3_b.allLin
private abbrev cert_C3_sos : List SosItem := cert_C3_b.allSos
private theorem cert_C3_bok : cert_C3_b.ok = true := by decide +kernel

private theorem cert_C3_valid : certValid cert_C3_cfg cert_C3_lin cert_C3_sos = true := by
  decide +kernel

private theorem cert_C3_n0 :
    ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C3_b) orb)) = true := by
  decide +kernel

private theorem cert_C3_n1 :
    ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C3_b) orb)) = true := by
  decide +kernel

private theorem cert_C3_neg :
    allCanons.all (fun g => isNegInt (symEval (evalCert cert_C3_lin cert_C3_sos) g)) = true :=
  allCanons_neg_of_buckets cert_C3_b cert_C3_bok (allCanonOrbits_all_of_2 _ cert_C3_n0 cert_C3_n1)

-- C4_e_gt_3_25 (mode=min_deg_max_nbr, 68 lin, 66 sos, max_val=-9036)
private abbrev cert_C4_cfg : CertCfg := ⟨true, 0, 1, 3, 25, 0, 1, 0, 1, 2, 5, 0, 1, 2, 5, 4, 5, 0, 1⟩

private def cert_C4_b : CertBuckets := {
  linAny := [
    .fcut_10R_B 48722]
  linC0 := ⟨[], [
    .fcut_xR1_A 34067 .b,
    .fcut_xR1_B 122234 .b,
    .fcut_BRx 302 .b], [
    .fcut_xR1_B 29398 .r,
    .fcut_BRx 13918 .r]⟩
  linPair := ⟨[
    .he_u0 2216704 .a .a .a false false false,
    .he_u0 11585833 .a .a .b false false false,
    .he_u0 13421146 .a .a .b false false true,
    .he_u0 24103740 .a .a .b false true true,
    .he_u0 9823271 .a .a .r false false false,
    .cb_01 530276 .a .a .r false false true,
    .he_u0 11283469 .a .a .r false false true,
    .he_u0 25713967 .a .a .r false true false,
    .he_uv 145520 .a .a .r false true true,
    .he_u0 29808391 .a .a .r false true true,
    .e_ub 1905462 .a .a false 3 25], [
    .he_u0 4847510 .a .b .b false true false,
    .he_u0 6092946 .a .b .r false false false,
    .he_u0 2234507 .a .b .r false false true,
    .he_u0 2332612 .a .b .r false true false,
    .e_ub 229996 .a .b false 3 25], [
    .he_01 19973904 .a .b .a true false false,
    .he_01 117862 .a .b .b true false false,
    .he_u0 45651 .a .b .b true true false,
    .cb_v0 16790 .a .b .r true false false,
    .he_u0 4015650 .a .b .r true false false,
    .maxnbr 3802787 .a .b .r true true false,
    .he_uv 2141912 .a .b .r true true false,
    .e_ub 260122 .a .b true 3 25], [
    .he_u0 3323391 .a .r .r false false false,
    .he_u0 3154902 .a .r .r false false true,
    .he_u0 4212369 .a .r .r false true false,
    .he_u0 4543592 .a .r .r false true true,
    .e_ub 407817 .a .r false 3 25], [
    .he_01 464911 .a .r .a true false true,
    .he_01 2380930 .a .r .b true false false,
    .e_ub 536750 .a .r true 3 25], [
    .mindeg0 3719844 .b .a .a false true false,
    .mindeg0 4270483 .b .a .b false false true,
    .mindeg0 2460282 .b .a .r false true false,
    .Ru0 120900 .b .a false], [
    .Ru0 9746 .b .a true], [
    .he_uv 315377 .b .b .r false false true,
    .Ru0 302790 .b .b false,
    .R01 14045 .b .b false,
    .e_ub 167419 .b .b false 3 25], [
    .he_uv 407983 .b .r .r false true true,
    .Ru0 58589 .b .r false,
    .R01 94201 .b .r false,
    .e_ub 335258 .b .r false 3 25], [
    .he_01 14052335 .b .r .a true false false,
    .he_01 17289064 .b .r .a true false true,
    .he_01 15168293 .b .r .a true true false,
    .he_01 7054107 .b .r .b true false false,
    .he_01 7809250 .b .r .r true false false,
    .he_01 9228964 .b .r .r true false true,
    .Ru0 30104 .b .r true], [], [], [
    .Ru0 333881 .r .b false], [], [
    .Ru0 76766 .r .r false,
    .R01 5112 .r .r false,
    .e_ub 159479 .r .r false 3 25], [
    .he_01 9283309 .r .r .a true false false,
    .he_01 23242058 .r .r .a true false true,
    .he_01 10454993 .r .r .b true false false,
    .he_01 5375544 .r .r .b true false true,
    .he_01 2029540 .r .r .r true false false,
    .e_ub 133112 .r .r true 3 25]⟩
  sosAny := [
    .q0v 2632 (v16 (-3) 2 2 1 3 2 2 (-6) (-1) 25 1 3 (-1) 25 (-11) 11)]
  sosC0 := ⟨[
    .q1w_cbv0 1475 .a (v6 (-25) 0 11 23 3 14),
    .q1w_cbv0 1436 .a (v6 (-23) 0 23 (-25) 24 (-24)),
    .q1w_heu0 1350 .a (v6 0 0 (-4) (-25) 18 0),
    .q1w_heuv 3165 .a (v6 (-14) 0 (-25) (-3) 24 11),
    .q1w_heu0 4781 .a (v6 (-22) 0 (-25) 0 19 23),
    .q1w_cbv0 2027 .a (v6 25 0 (-10) (-14) (-3) (-24)),
    .q1w_mindeg0 210 .a (v6 (-25) 0 (-11) 1 6 18),
    .q1w_mindeg0 31081 .a (v6 (-25) 0 7 15 (-5) 12)], [
    .q1w_heuv 4770 .b (v6 3 3 4 0 2 (-25)),
    .q1w_d0 181 .b (v6 14 (-25) (-2) 0 4 (-4)),
    .q1w_mindeg0 12391 .b (v6 (-12) (-25) (-8) 0 (-6) 19),
    .q1w_mindeg0 55261 .b (v6 25 2 4 0 (-3) (-6)),
    .q1w_hev0 2035 .b (v6 (-5) 25 (-7) 0 0 3),
    .q1w_mindeg0 24543 .b (v6 3 25 (-2) 0 (-2) (-2)),
    .q1w_heuv 6331 .b (v6 18 (-9) 6 0 (-4) (-25)),
    .q1w_mindeg0 12167 .b (v6 25 16 (-3) 0 13 (-11)),
    .q1w_d0 379 .b (v6 25 (-10) 3 0 (-2) (-20)),
    .q1w_mindeg0 11163 .b (v6 17 25 3 0 (-10) (-6))], [
    .q1w_heuv 1459 .r (v6 2 25 9 (-8) (-7) (-9)),
    .q1w_cbv0 18638 .r (v6 (-8) 14 4 25 (-8) 22),
    .q1w_mindeg0 14087 .r (v6 (-22) (-16) 6 21 (-19) 25),
    .q1w_heuv 2830 .r (v6 11 (-2) 23 6 (-25) (-2)),
    .q1w_heuv 12416 .r (v6 4 (-25) 6 (-19) 5 (-4)),
    .q1w_heuv 2723 .r (v6 (-25) (-11) 15 12 6 12),
    .q1w_cbu0 344 .r (v6 15 (-24) (-4) 25 (-6) 20),
    .q1w_cbv0 2295 .r (v6 (-4) (-16) 8 7 (-4) 25),
    .q1w_mindeg0 3635 .r (v6 25 16 10 4 (-4) (-20)),
    .q1w_heuv 8194 .r (v6 (-25) 11 12 3 1 13),
    .q1w_cbv0 93 .r (v6 (-25) 1 21 0 (-3) 21),
    .q1w_mindeg0 1165 .r (v6 (-16) (-8) (-9) 25 (-4) 1),
    .q1w_mindeg0 1793 .r (v6 (-21) (-19) (-24) (-25) 25 11),
    .q1w_cbu0 289 .r (v6 (-2) 3 6 (-16) 3 (-25)),
    .q1w_cbu0 376 .r (v6 15 (-25) 12 (-1) (-7) (-2)),
    .q1w_mindeg0 25179 .r (v6 25 (-2) (-3) (-12) 6 (-8)),
    .q1w_mindeg0 14788 .r (v6 2 25 5 (-6) (-5) 5),
    .q1w_cbv0 5853 .r (v6 (-21) 8 18 25 (-8) 6),
    .q1w_mindeg0 4628 .r (v6 (-24) (-5) (-12) 21 (-7) 25)]⟩
  sosPair := ⟨[], [
    .q2v 898 .a .b false (v12 25 (-23) 0 0 8 0 8 0 (-8) (-1) (-19) 7),
    .q2v 1306 .a .b false (v12 8 0 0 0 (-6) 0 (-12) 0 17 (-24) (-25) 16),
    .q2v 2054 .a .b false (v12 14 (-25) 0 0 (-2) 0 4 0 (-1) 0 3 2)], [
    .q2v 1215 .a .b true (v12 (-12) 25 0 0 (-14) 0 (-21) 0 8 8 10 0),
    .q2v 1366 .a .b true (v12 17 (-25) 0 0 3 0 6 0 (-8) 4 1 0)], [
    .q2v 898 .a .r false (v12 14 (-17) 0 0 6 (-12) (-20) 25 (-2) 1 (-2) (-7)),
    .q2v 280 .a .r false (v12 (-4) (-2) 0 0 (-10) 11 25 (-22) (-8) 25 20 1),
    .q2v 3486 .a .r false (v12 (-11) 25 0 0 (-3) 6 (-2) 4 1 1 2 (-12))], [
    .q2v 1078 .a .r true (v12 (-14) 25 0 0 7 (-5) (-9) 0 5 (-4) 1 0),
    .q2v 1276 .a .r true (v12 (-5) (-1) 0 0 25 25 10 0 (-3) (-9) (-19) 0),
    .q2v 2508 .a .r true (v12 8 (-25) 0 0 0 1 5 0 (-2) (-5) 5 0)], [], [], [
    .q2v 4441 .b .b false (v12 0 25 (-25) 0 0 0 0 0 0 (-2) 2 0),
    .q2v 20 .b .b false (v12 (-25) 15 15 2 (-3) 0 0 0 5 (-4) (-4) 18)], [
    .q2v 289 .b .r false (v12 15 (-5) (-6) (-25) 2 13 0 0 (-4) (-13) (-3) 16),
    .q2v 383 .b .r false (v12 (-17) (-1) 19 (-3) (-4) (-8) 0 0 4 17 1 (-25)),
    .q2v 1671 .b .r false (v12 18 21 (-25) 1 (-6) 16 0 0 1 (-17) (-7) 20)], [
    .q2v 304 .b .r true (v12 25 0 (-16) 0 5 (-1) 0 0 (-15) 17 10 0)], [], [], [], [], [
    .q2v 55 .r .r false (v12 (-9) 14 14 17 2 (-25) (-25) 18 0 10 10 (-7)),
    .q2v 1607 .r .r false (v12 0 25 (-25) 0 0 (-2) 2 0 0 3 (-3) 0),
    .q2v 759 .r .r false (v12 14 (-10) (-10) (-24) 5 13 13 (-25) (-1) (-7) (-7) (-13)),
    .q2v 3690 .r .r false (v12 12 (-15) (-15) (-25) (-3) 3 3 (-19) 4 0 0 (-12))], [
    .q2v 3231 .r .r true (v12 0 (-25) 25 0 0 7 (-7) 0 0 (-5) 5 0),
    .q2v 39 .r .r true (v12 (-15) 17 17 0 (-10) 2 2 0 14 (-25) (-25) 0),
    .q2v 414 .r .r true (v12 (-25) 18 18 0 (-16) (-12) (-12) 0 23 (-15) (-15) 0),
    .q2v 858 .r .r true (v12 (-7) (-14) (-14) 0 (-21) (-19) (-19) 0 11 25 25 0),
    .q2v 35 .r .r true (v12 0 20 (-20) 0 0 16 (-16) 0 0 (-25) 25 0),
    .q2v 4010 .r .r true (v12 0 25 (-25) 0 0 (-4) 4 0 0 18 (-18) 0),
    .q2v 8370 .r .r true (v12 (-3) (-21) (-21) 0 (-7) (-25) (-25) 0 23 7 7 0)]⟩
}
private abbrev cert_C4_lin : List LinItem := cert_C4_b.allLin
private abbrev cert_C4_sos : List SosItem := cert_C4_b.allSos
private theorem cert_C4_bok : cert_C4_b.ok = true := by decide +kernel

private theorem cert_C4_valid : certValid cert_C4_cfg cert_C4_lin cert_C4_sos = true := by
  decide +kernel

private theorem cert_C4_n0 :
    ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C4_b) orb)) = true := by
  decide +kernel

private theorem cert_C4_n1 :
    ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C4_b) orb)) = true := by
  decide +kernel

private theorem cert_C4_neg :
    allCanons.all (fun g => isNegInt (symEval (evalCert cert_C4_lin cert_C4_sos) g)) = true :=
  allCanons_neg_of_buckets cert_C4_b cert_C4_bok (allCanonOrbits_all_of_2 _ cert_C4_n0 cert_C4_n1)

-- C5_ab_lt_363_500 (mode=max_edge, 97 lin, 12 sos, max_val=-3797718)
private abbrev cert_C5_cfg : CertCfg := ⟨false, 0, 1, 1, 1, 0, 1, 0, 1, 2, 5, 0, 1, 2, 5, 73, 100, 363, 500⟩

private def cert_C5_b : CertBuckets := {
  linAny := [
    .fcut_10R_A 3940428,
    .fcut_10R_B 4195303]
  linC0 := ⟨[], [
    .hcut_uv 12496 .b], []⟩
  linPair := ⟨[
    .cb_v0 2412 .a .a .b false true true,
    .cb_v0 6229041 .a .a .r false true true,
    .ab_ub_uv 13334 .a .a .a false false false 73 100,
    .ab_lb_uv 124 .a .a .b false false false 363 500,
    .ab_ub_uv 1303 .a .a .b false true true 73 100,
    .ab_ub_uv 2980250 .a .a .r false false true 73 100,
    .ab_ub_uv 18253875 .a .a .r false true true 73 100], [
    .degv_ub 1122610 .a .b .r false false true 2 5,
    .he_u0 96 .a .b .r false false true,
    .cb_v0 581275 .a .b .r false true false,
    .Rv0 14583 .a .b false,
    .ab_ub_uv 22259 .a .b .b false false false 73 100,
    .ab_ub_uv 41932 .a .b .b false true false 73 100,
    .ab_ub_uv 3278828 .a .b .r false false false 73 100,
    .ab_lb_uv 2954907 .a .b .r false false true 363 500,
    .ab_lb_uv 1914404 .a .b .r false true false 363 500,
    .ab_lb_uv 6590349 .a .b .r false true true 363 500], [
    .ab_ub_uv 20111 .a .b .b true true false 73 100,
    .ab_ub_u0 326 .a .b .b true true false 73 100,
    .ab_ub_uv 3291492 .a .b .r true false false 73 100,
    .ab_lb_uv 2936331 .a .b .r true false true 363 500,
    .ab_lb_uv 1926932 .a .b .r true true false 363 500], [
    .degu_ub 11116397 .a .r .r false false true 2 5,
    .R01 48 .a .r false,
    .ab_lb_uv 2780262 .a .r .r false true false 363 500,
    .ab_lb_uv 144354 .a .r .r false true true 363 500], [
    .he_01 1106951 .a .r .b true false false,
    .maxe_01 187997127 .a .r .r true false true,
    .Rv0 18946 .a .r true,
    .ab_lb_uv 2820820 .a .r .r true true false 363 500], [
    .cb_u0 212534 .b .a .a false true false,
    .Ru0 73491 .b .a false], [
    .Ru0 77366 .b .a true], [
    .ab_ub_uv 5404 .b .b .b false false false 73 100,
    .ab_ub_uv 5044700 .b .b .r false false true 73 100,
    .ab_ub_uv 18085461 .b .b .r false true true 73 100], [
    .cb_u0 2123059 .b .r .r false false false,
    .degv_ub 2279139 .b .r .r false false true 2 5,
    .Ru0 3181988 .b .r false,
    .ab_lb_uv 2605824 .b .r .r false true false 363 500,
    .ab_lb_uv 768924 .b .r .r false true true 363 500], [
    .he_01 199305 .b .r .a true false false,
    .he_01 236745 .b .r .b true false true,
    .Ru0 2633666 .b .r true,
    .ab_lb_uv 2592575 .b .r .r true true false 363 500], [
    .cb_u0 76637236 .r .a .a false false false,
    .cb_v0 8230584 .r .a .a false false false,
    .cb_u0 41098688 .r .a .a false true false,
    .cb_v0 9479321 .r .a .a false true false,
    .cb_u0 53389285 .r .a .b false false false,
    .cb_v0 365975 .r .a .b false false false,
    .cb_u0 53486142 .r .a .b false false true,
    .cb_u0 101090399 .r .a .b false true false,
    .cb_u0 96291136 .r .a .b false true true,
    .cb_v0 849080 .r .a .b false true true,
    .cb_u0 6819572 .r .a .r false false false,
    .cb_v0 73324760 .r .a .r false false false,
    .cb_u0 7021780 .r .a .r false false true,
    .cb_v0 73715696 .r .a .r false false true,
    .cb_u0 143499662 .r .a .r false true false,
    .cb_u0 31658173 .r .a .r false true true], [
    .cb_v0 68513465 .r .a .a true true false,
    .cb_v0 42362613 .r .a .b true false false,
    .cb_u0 607782 .r .a .b true false true,
    .cb_v0 46439112 .r .a .b true false true,
    .cb_v0 437859595 .r .a .r true false false,
    .cb_v0 450439362 .r .a .r true false true,
    .deg0_ub 66910887 .r .a .r true true false 2 5,
    .cb_u0 254602359 .r .a .r true true false], [
    .cb_u0 21571419 .r .b .b false false false,
    .cb_v0 29913947 .r .b .b false false false,
    .cb_u0 69253890 .r .b .b false true false,
    .cb_u0 110317654 .r .b .r false false false,
    .cb_v0 46337533 .r .b .r false false false,
    .cb_u0 96591495 .r .b .r false false true,
    .cb_v0 45246894 .r .b .r false false true,
    .cb_v0 224829012 .r .b .r false true false,
    .cb_v0 146457684 .r .b .r false true true], [
    .cb_u0 76940010 .r .b .b true true false,
    .cb_u0 325535768 .r .b .r true false false,
    .cb_u0 311298345 .r .b .r true false true,
    .cb_v0 4792652 .r .b .r true false true,
    .deg0_ub 58651155 .r .b .r true true false 2 5,
    .cb_v0 204562282 .r .b .r true true false], [
    .cb_01 338949 .r .r .a false false true,
    .cb_01 163033 .r .r .b false false true,
    .cb_u0 20228975 .r .r .r false false false,
    .cb_v0 46908943 .r .r .r false false false,
    .cb_01 67137919 .r .r .r false false true,
    .cb_01 67137919 .r .r .r false true true,
    .ab_lb_uv 392991 .r .r .r false false true 363 500,
    .ab_lb_uv 1519705 .r .r .r false true true 363 500], [
    .maxe_01 947304 .r .r .a true false true,
    .eqAB_uv 6981731 .r .r true]⟩
  sosAny := []
  sosC0 := ⟨[
    .q1w_heuv 631 .a (v6 (-10) 0 15 9 (-20) 25),
    .q1w_d0 5 .a (v6 9 0 3 (-18) (-25) 23),
    .q1w_cbv0 671 .a (v6 (-13) 0 11 2 25 (-25)),
    .q1w_heu0 67 .a (v6 19 0 (-7) (-25) 9 (-14))], [
    .q1w_hev0 10 .b (v6 (-25) 15 2 0 (-4) 1),
    .q1w_maxev0 852 .b (v6 (-17) (-23) 21 0 18 (-25))], [
    .q1w_heuv 806613 .r (v6 (-5) (-24) 4 25 0 0),
    .q1w_heuv 88418 .r (v6 23 (-25) 9 (-22) (-5) 0)]⟩
  sosPair := ⟨[], [], [], [], [
    .q2v 2161 .a .r true (v12 (-6) (-9) 0 0 (-22) 25 8 0 (-10) 0 9 0),
    .q2v 53804 .a .r true (v12 (-25) 25 0 0 7 4 9 0 0 0 7 0)], [], [], [], [], [
    .q2v 44785 .b .r true (v12 3 (-9) 0 0 (-11) 25 0 0 6 0 (-3) 0)], [], [], [], [], [
    .q2v 112 .r .r false (v12 (-25) 23 23 (-7) 19 (-17) (-17) 1 0 0 0 0)], []⟩
}
private abbrev cert_C5_lin : List LinItem := cert_C5_b.allLin
private abbrev cert_C5_sos : List SosItem := cert_C5_b.allSos
private theorem cert_C5_bok : cert_C5_b.ok = true := by decide +kernel

private theorem cert_C5_valid : certValid cert_C5_cfg cert_C5_lin cert_C5_sos = true := by
  decide +kernel

private theorem cert_C5_n0 :
    ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C5_b) orb)) = true := by
  decide +kernel

private theorem cert_C5_n1 :
    ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C5_b) orb)) = true := by
  decide +kernel

private theorem cert_C5_neg :
    allCanons.all (fun g => isNegInt (symEval (evalCert cert_C5_lin cert_C5_sos) g)) = true :=
  allCanons_neg_of_buckets cert_C5_b cert_C5_bok (allCanonOrbits_all_of_2 _ cert_C5_n0 cert_C5_n1)

-- C6_e_lt_4_25 (mode=max_edge, 80 lin, 55 sos, max_val=-16434)
private abbrev cert_C6_cfg : CertCfg := ⟨false, 4, 25, 1, 1, 0, 1, 0, 1, 2, 5, 0, 1, 2, 5, 363, 500, 0, 1⟩

private def cert_C6_b : CertBuckets := {
  linAny := []
  linC0 := ⟨[], [
    .fcut_BRx 19164 .b], []⟩
  linPair := ⟨[
    .cb_01 105390769 .a .a .r false false true,
    .maxe_u0 106751250 .a .a .r false true true,
    .cb_v0 35517062 .a .a .r false true true,
    .R01 383198 .a .a false,
    .ab_ub_uv 27553 .a .a .b false true true 363 500,
    .e_lb 422502 .a .a false 4 25], [
    .cb_01 32042708 .a .b .a false false true,
    .cb_01 35751941 .a .b .b false true false,
    .cb_v0 20774577 .a .b .r false false true,
    .cb_v0 60331594 .a .b .r false true true,
    .cb_01 51300433 .a .b .r false true true,
    .e_lb 181274 .a .b false 4 25], [
    .maxe_01 28145262 .a .b .r true false false,
    .maxe_u0 17917843 .a .b .r true false false,
    .maxe_u0 42466754 .a .b .r true false true,
    .Rv0 1447350 .a .b true,
    .ab_ub_uv 68485 .a .b .b true true false 363 500,
    .e_lb 150378 .a .b true 4 25], [
    .cb_01 41830423 .a .r .a false false true,
    .cb_01 2704211 .a .r .b false false true,
    .cb_01 31510609 .a .r .b false true true,
    .maxe_u0 159407468 .a .r .r false false true,
    .cb_01 17718577 .a .r .r false true false,
    .maxe_u0 317461690 .a .r .r false true true,
    .cb_01 17358587 .a .r .r false true true,
    .R01 149058 .a .r false,
    .e_lb 1462855 .a .r false 4 25], [
    .maxe_01 1456921 .a .r .r true true false,
    .e_lb 4081113 .a .r true 4 25], [
    .cb_u0 14484922 .b .a .a false false false,
    .cb_u0 3789311 .b .a .r false true true], [
    .Ru0 2078527 .b .a true], [
    .cb_01 99987708 .b .b .r false false true,
    .maxe_v0 115219829 .b .b .r false true true,
    .cb_u0 40086928 .b .b .r false true true,
    .R01 180218 .b .b false,
    .e_lb 1122027 .b .b false 4 25], [
    .cb_01 1207491 .b .r .a false true false,
    .cb_01 19741866 .b .r .a false true true,
    .cb_01 48435540 .b .r .b false false true,
    .maxe_v0 197711642 .b .r .r false false true,
    .cb_01 15286856 .b .r .r false true false,
    .maxe_v0 386362765 .b .r .r false true true,
    .R01 555900 .b .r false,
    .e_lb 1782898 .b .r false 4 25], [
    .e_lb 4135953 .b .r true 4 25], [
    .cb_u0 3025870 .r .a .a false true false,
    .cb_u0 10990093 .r .a .b false false false,
    .cb_u0 58050446 .r .a .b false false true,
    .cb_v0 49763746 .r .a .b false false true,
    .cb_v0 30432057 .r .a .b false true false,
    .cb_u0 60147310 .r .a .b false true true,
    .cb_u0 12731218 .r .a .r false false false,
    .cb_u0 8829273 .r .a .r false false true,
    .cb_u0 15855262 .r .a .r false true false,
    .cb_v0 12695721 .r .a .r false true false,
    .cb_v0 25195219 .r .a .r false true true], [
    .cb_u0 9696939 .r .a .b true false false,
    .cb_v0 51880913 .r .a .b true false true,
    .cb_u0 3528989 .r .a .b true true false,
    .cb_v0 41389531 .r .a .b true true false,
    .cb_v0 53370660 .r .a .r true false true,
    .cb_v0 97934609 .r .a .r true true false], [
    .cb_v0 810869 .r .b .b false false false,
    .cb_u0 15737259 .r .b .r false true false,
    .cb_v0 22263198 .r .b .r false true false,
    .cb_u0 8168040 .r .b .r false true true,
    .cb_v0 13182764 .r .b .r false true true,
    .Rv0 83012 .r .b false], [
    .cb_u0 34678574 .r .b .r true false true,
    .cb_v0 521322 .r .b .r true false true,
    .cb_u0 70270558 .r .b .r true true false], [
    .cb_u0 48053557 .r .r .r false false true,
    .cb_v0 9204555 .r .r .r false false true,
    .cb_01 34431032 .r .r .r false false true,
    .e_lb 610654 .r .r false 4 25], [
    .maxe_01 143479950 .r .r .r true false true,
    .cb_v0 12906040 .r .r .r true true false,
    .e_lb 8085877 .r .r true 4 25]⟩
  sosAny := [
    .q0v 6430 (v16 2 (-1) 2 (-11) 27 (-1) 2 5 (-18) 27 (-11) 27 (-18) 27 (-5) (-60)),
    .q0v 4616 (v16 (-16) 52 (-20) 19 (-10) 52 (-20) 7 18 (-33) 19 (-10) 18 (-33) (-9) (-60)),
    .q0v 206 (v16 31 (-15) (-60) 34 5 (-15) (-60) 59 (-12) (-40) 34 5 (-12) (-40) 0 (-32)),
    .q0v 4176 (v16 1 (-3) 2 (-21) 24 (-3) 2 3 6 11 (-21) 24 6 11 0 (-60))]
  sosC0 := ⟨[
    .q1w_maxeu0 6861 .a (v6 37 0 (-48) 60 19 (-30)),
    .q1w_maxeu0 1594 .a (v6 (-6) 0 28 19 (-60) (-52)),
    .q1w_cbv0 3731 .a (v6 (-30) 0 39 (-20) 60 56),
    .q1w_maxeu0 1276 .a (v6 (-55) 0 60 12 (-26) 8),
    .q1w_cbv0 9606 .a (v6 2 0 (-60) (-2) 2 16),
    .q1w_maxeu0 9494 .a (v6 (-28) 0 19 (-23) 11 60),
    .q1w_maxeu0 2494 .a (v6 (-56) 0 60 42 3 (-29)),
    .q1w_cbv0 2402 .a (v6 (-6) 0 57 (-29) 37 60)], [
    .q1w_maxev0 6057 .b (v6 18 (-47) (-25) 0 2 60),
    .q1w_cbu0 5305 .b (v6 60 27 (-10) 0 (-20) (-46)),
    .q1w_cbu0 2862 .b (v6 (-23) 32 17 0 (-60) (-40)),
    .q1w_maxev0 7774 .b (v6 (-42) 60 29 0 30 (-24)),
    .q1w_d0 1149 .b (v6 (-49) (-60) 51 0 10 (-7)),
    .q1w_cbu0 692 .b (v6 52 (-60) 25 0 38 57),
    .q1w_maxev0 2969 .b (v6 60 42 (-59) 0 (-20) 20),
    .q1w_cbu0 5726 .b (v6 (-60) 23 12 0 (-39) (-58)),
    .q1w_maxev0 5966 .b (v6 60 14 (-55) 0 (-2) (-33))], [
    .q1w_d0 127 .r (v6 (-60) 59 (-40) 33 51 (-5)),
    .q1w_cbv0 1870 .r (v6 4 19 (-39) (-26) 29 (-60)),
    .q1w_cbu0 453 .r (v6 28 44 60 (-5) (-44) (-54)),
    .q1w_cbv0 5303 .r (v6 60 (-22) (-19) 8 (-28) 10),
    .q1w_heuv 3511 .r (v6 15 38 (-6) 60 (-52) 23),
    .q1w_heuv 3498 .r (v6 (-60) 14 60 3 (-8) 6),
    .q1w_cbu0 5755 .r (v6 8 9 (-60) 34 27 (-19))]⟩
  sosPair := ⟨[
    .q2v 517 .a .a false (v12 (-6) 0 0 0 52 (-9) (-9) (-4) 16 5 5 (-60))], [
    .q2v 11083 .a .b false (v12 16 (-15) 0 0 12 0 (-22) 0 23 (-58) (-60) 19),
    .q2v 29339 .a .b false (v12 (-21) (-18) 0 0 16 0 22 0 (-1) (-60) 53 6),
    .q2v 7190 .a .b false (v12 0 (-29) 0 0 25 0 (-1) 0 17 (-11) (-60) 2),
    .q2v 7880 .a .b false (v12 (-21) (-2) 0 0 3 0 18 0 (-6) 60 (-11) (-3))], [
    .q2v 17639 .a .b true (v12 (-28) 29 0 0 20 0 (-28) 0 (-1) 60 (-52) 0)], [
    .q2v 2151 .a .r false (v12 4 9 0 0 3 (-60) 2 (-14) (-3) (-30) 0 49),
    .q2v 7447 .a .r false (v12 (-28) 22 0 0 (-10) 60 29 38 (-32) 46 6 6),
    .q2v 3028 .a .r false (v12 9 (-30) 0 0 (-15) 60 19 (-47) 16 (-39) (-10) 40),
    .q2v 4706 .a .r false (v12 1 (-37) 0 0 (-21) 60 14 (-35) 19 10 8 18)], [
    .q2v 917 .a .r true (v12 (-22) 38 0 0 26 41 25 0 (-60) 26 (-23) 0),
    .q2v 6115 .a .r true (v12 (-33) (-60) 0 0 23 2 41 0 (-9) (-39) 56 0),
    .q2v 119 .a .r true (v12 36 18 0 0 (-41) (-29) (-28) 0 (-60) (-22) 54 0)], [], [], [], [
    .q2v 9773 .b .r false (v12 (-26) 60 3 (-40) 14 (-15) 0 0 13 (-22) (-2) 9),
    .q2v 2619 .b .r false (v12 (-41) 60 (-11) 33 13 45 0 0 (-42) 58 (-9) 2),
    .q2v 6516 .b .r false (v12 (-12) 58 3 19 (-11) 5 0 0 (-8) 48 17 (-60))], [
    .q2v 3205 .b .r true (v12 17 (-16) (-1) 0 (-17) 43 0 0 60 24 (-57) 0),
    .q2v 1272 .b .r true (v12 (-18) 18 (-17) 0 19 57 0 0 (-60) 34 (-23) 0)], [], [], [], [], [
    .q2v 20 .r .r false (v12 6 (-12) (-12) (-10) 15 4 4 27 (-27) 60 60 (-31)),
    .q2v 7074 .r .r false (v12 (-60) 25 25 (-60) 54 (-33) (-33) 46 15 (-14) (-14) (-18)),
    .q2v 2022 .r .r false (v12 (-16) 27 27 (-5) 39 (-40) (-40) 9 (-22) 60 60 (-29)),
    .q2v 12743 .r .r false (v12 0 32 (-32) 0 0 21 (-21) 0 0 60 (-60) 0),
    .q2v 226 .r .r false (v12 (-18) 36 36 (-14) 2 (-6) (-6) 29 9 (-60) (-60) 15)], [
    .q2v 5935 .r .r true (v12 0 52 (-52) 0 0 (-60) 60 0 0 (-5) 5 0),
    .q2v 39693 .r .r true (v12 0 (-24) 24 0 0 (-24) 24 0 0 (-60) 60 0),
    .q2v 25405 .r .r true (v12 (-57) (-25) (-25) 0 60 40 40 0 (-16) 2 2 0),
    .q2v 3940 .r .r true (v12 60 (-59) (-59) 0 (-44) 53 53 0 7 (-11) (-11) 0)]⟩
}
private abbrev cert_C6_lin : List LinItem := cert_C6_b.allLin
private abbrev cert_C6_sos : List SosItem := cert_C6_b.allSos
private theorem cert_C6_bok : cert_C6_b.ok = true := by decide +kernel

private theorem cert_C6_valid : certValid cert_C6_cfg cert_C6_lin cert_C6_sos = true := by
  decide +kernel

private theorem cert_C6_n0 :
    ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C6_b) orb)) = true := by
  decide +kernel

private theorem cert_C6_n1 :
    ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C6_b) orb)) = true := by
  decide +kernel

private theorem cert_C6_neg :
    allCanons.all (fun g => isNegInt (symEval (evalCert cert_C6_lin cert_C6_sos) g)) = true :=
  allCanons_neg_of_buckets cert_C6_b cert_C6_bok (allCanonOrbits_all_of_2 _ cert_C6_n0 cert_C6_n1)

-- C7_ab_lt_361_500 (mode=max_edge, 100 lin, 13 sos, max_val=-575758)
private abbrev cert_C7_cfg : CertCfg := ⟨false, 3, 25, 1, 1, 0, 1, 0, 1, 2, 5, 23, 200, 2, 5, 363, 500, 361, 500⟩

private def cert_C7_b : CertBuckets := {
  linAny := [
    .fcut_10R_A 4436384,
    .fcut_10R_B 4433081]
  linC0 := ⟨[], [
    .hcut_uv 9312 .b], []⟩
  linPair := ⟨[
    .degu_ub 6845 .a .a .b false false false 2 5,
    .cb_01 1140 .a .a .b false true true,
    .cb_v0 2465220 .a .a .r false true true,
    .ab_ub_uv 1583 .a .a .a false false false 363 500,
    .ab_lb_uv 2103 .a .a .b false false false 361 500,
    .ab_lb_uv 3009 .a .a .b false false true 361 500,
    .ab_lb_uv 609 .a .a .b false true true 361 500,
    .ab_ub_uv 1293781 .a .a .r false false true 363 500,
    .ab_ub_uv 3994548 .a .a .r false true true 363 500], [
    .cb_01 1403 .a .b .b false true false,
    .cb_v0 9886 .a .b .r false false true,
    .cb_v0 2125 .a .b .r false true false,
    .R01 46 .a .b false,
    .ab_ub_uv 1069 .a .b .b false false false 363 500,
    .ab_lb_uv 5 .a .b .b false true false 361 500,
    .ab_ub_uv 7067 .a .b .r false false false 363 500,
    .ab_lb_uv 2948257 .a .b .r false false true 361 500,
    .ab_lb_uv 2612042 .a .b .r false true false 361 500,
    .ab_lb_uv 7947438 .a .b .r false true true 361 500,
    .e_lb 729 .a .b false 3 25], [
    .he_01 1870 .a .b .a true false false,
    .maxe_01 1709 .a .b .a true false true,
    .degu_ub 418 .a .b .b true true false 2 5,
    .ab_lb_uv 1073 .a .b .b true true false 361 500,
    .ab_ub_uv 6054 .a .b .r true false false 363 500,
    .ab_lb_uv 2966902 .a .b .r true false true 361 500,
    .ab_lb_uv 2612970 .a .b .r true true false 361 500], [
    .degu_ub 33644508 .a .r .r false false true 2 5,
    .ab_lb_uv 2806247 .a .r .r false true false 361 500,
    .ab_lb_uv 273500 .a .r .r false true true 361 500], [
    .he_01 12399 .a .r .b true false false,
    .maxe_01 211466981 .a .r .r true false true,
    .Rv0 359 .a .r true,
    .ab_lb_uv 2795477 .a .r .r true true false 361 500], [], [
    .maxe_v0 6411 .b .a .a true true false,
    .Ru0 51670 .b .a true], [
    .Ru0 36368 .b .b false,
    .ab_ub_uv 250 .b .b .b false false false 363 500,
    .ab_ub_uv 2319569 .b .b .r false false true 363 500,
    .ab_ub_uv 3595538 .b .b .r false true true 363 500], [
    .cb_01 3040 .b .r .a false true true,
    .Ru0 130837 .b .r false,
    .R01 354 .b .r false,
    .ab_lb_uv 2615012 .b .r .r false true false 361 500,
    .ab_lb_uv 774449 .b .r .r false true true 361 500,
    .degu_lb 3914010 .b .r .r false true true 23 200], [
    .he_01 645573 .b .r .a true false false,
    .maxe_01 8122806 .b .r .r true false true,
    .cb_u0 24274848 .b .r .r true true false,
    .Ru0 1345300 .b .r true,
    .ab_lb_uv 2721459 .b .r .r true true false 361 500], [
    .cb_u0 113474669 .r .a .a false false false,
    .cb_v0 47766713 .r .a .a false false false,
    .cb_u0 185076605 .r .a .a false true false,
    .cb_v0 121724826 .r .a .a false true false,
    .cb_u0 6999319 .r .a .b false false false,
    .cb_u0 8442914 .r .a .b false false true,
    .cb_v0 23308 .r .a .b false false true,
    .cb_v0 41877188 .r .a .b false true false,
    .cb_u0 4357035 .r .a .b false true true,
    .cb_v0 46975704 .r .a .b false true true,
    .cb_u0 59489893 .r .a .r false false false,
    .cb_v0 15376695 .r .a .r false false false,
    .cb_u0 56232089 .r .a .r false false true,
    .cb_u0 29933028 .r .a .r false true false,
    .cb_u0 77328203 .r .a .r false true true], [
    .cb_u0 1435137 .r .a .b true false true,
    .cb_v0 24078816 .r .a .b true true false,
    .cb_v0 354786476 .r .a .r true false false,
    .cb_v0 335233763 .r .a .r true false true,
    .deg0_ub 101268598 .r .a .r true true false 2 5,
    .cb_u0 86156756 .r .a .r true true false], [
    .cb_u0 3645871 .r .b .b false false false,
    .cb_v0 53445216 .r .b .b false false false,
    .cb_v0 73635928 .r .b .b false true false,
    .cb_u0 136576404 .r .b .r false false false,
    .cb_v0 73531186 .r .b .r false false false,
    .cb_u0 133064701 .r .b .r false false true,
    .cb_v0 27766004 .r .b .r false false true,
    .cb_v0 184002237 .r .b .r false true false,
    .cb_v0 148344355 .r .b .r false true true], [
    .cb_u0 16847889 .r .b .b true true false,
    .cb_u0 312898207 .r .b .r true false false,
    .cb_u0 313193166 .r .b .r true false true,
    .deg0_ub 32973893 .r .b .r true true false 2 5,
    .cb_v0 219752566 .r .b .r true true false], [
    .cb_01 1697358 .r .r .a false false true,
    .cb_01 715002 .r .r .b false false true,
    .cb_u0 937372 .r .r .r false false false,
    .cb_v0 69874899 .r .r .r false false false,
    .cb_01 70931617 .r .r .r false false true,
    .cb_01 70871944 .r .r .r false true true,
    .ab_lb_uv 442512 .r .r .r false false true 361 500,
    .ab_lb_uv 1671135 .r .r .r false true true 361 500], [
    .maxe_01 66627999 .r .r .a true false true,
    .he_01 15058800 .r .r .b true false false,
    .eqAB_uv 7791960 .r .r true]⟩
  sosAny := [
    .q0v 308 (v16 (-25) 7 (-3) (-2) (-6) 7 (-3) 20 3 6 (-2) (-6) 3 6 0 0)]
  sosC0 := ⟨[], [
    .q1w_d0 424 .b (v6 9 8 (-7) 0 (-21) 25)], [
    .q1w_heuv 934259 .r (v6 (-8) (-25) 9 23 0 0),
    .q1w_cbv0 63984 .r (v6 9 (-25) 20 (-5) 0 0)]⟩
  sosPair := ⟨[
    .q2v 13 .a .a false (v12 0 0 0 0 0 (-8) 8 0 0 (-25) 25 0)], [
    .q2v 83 .a .b false (v12 2 2 0 0 1 0 7 0 (-16) 25 (-6) 1)], [
    .q2v 82 .a .b true (v12 4 17 0 0 (-12) 0 (-12) 0 (-16) 25 (-11) 0)], [], [
    .q2v 18 .a .r true (v12 (-3) 25 0 0 22 (-25) (-6) 0 7 0 (-2) 0)], [], [], [
    .q2v 399 .b .b false (v12 0 (-10) 10 0 0 0 0 0 0 25 (-25) 0)], [], [
    .q2v 9684 .b .r true (v12 2 (-11) 1 0 (-13) 25 0 0 10 0 (-9) 0),
    .q2v 28098 .b .r true (v12 14 (-23) 8 0 7 (-24) 0 0 19 0 (-25) 0)], [], [], [], [], [
    .q2v 13261 .r .r false (v12 25 9 9 9 (-10) (-12) (-12) (-25) (-3) 0 0 0),
    .q2v 52731 .r .r false (v12 0 18 (-18) 0 0 25 (-25) 0 0 0 0 0)], []⟩
}
private abbrev cert_C7_lin : List LinItem := cert_C7_b.allLin
private abbrev cert_C7_sos : List SosItem := cert_C7_b.allSos
private theorem cert_C7_bok : cert_C7_b.ok = true := by decide +kernel

private theorem cert_C7_valid : certValid cert_C7_cfg cert_C7_lin cert_C7_sos = true := by
  decide +kernel

private theorem cert_C7_n0 :
    ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C7_b) orb)) = true := by
  decide +kernel

private theorem cert_C7_n1 :
    ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C7_b) orb)) = true := by
  decide +kernel

private theorem cert_C7_neg :
    allCanons.all (fun g => isNegInt (symEval (evalCert cert_C7_lin cert_C7_sos) g)) = true :=
  allCanons_neg_of_buckets cert_C7_b cert_C7_bok (allCanonOrbits_all_of_2 _ cert_C7_n0 cert_C7_n1)

-- C8_eR_lt_43_1000 (mode=max_edge, 73 lin, 53 sos, max_val=-4962)
private abbrev cert_C8_cfg : CertCfg := ⟨false, 0, 1, 1, 1, 43, 1000, 0, 1, 2, 5, 0, 1, 2, 5, 4, 5, 0, 1⟩

private def cert_C8_b : CertBuckets := {
  linAny := []
  linC0 := ⟨[], [], []⟩
  linPair := ⟨[
    .he_u0 1621117 .a .a .b false false false,
    .maxe_u0 6225265 .a .a .r false false false,
    .maxe_u0 5990695 .a .a .r false false true,
    .he_uv 3962093 .a .a .r false true true,
    .he_u0 6158960 .a .a .r false true true,
    .eR_lb 13655 .a .a false 43 1000], [
    .he_u0 2479301 .a .b .b false false false,
    .he_u0 5366130 .a .b .b false true false,
    .he_u0 5915730 .a .b .r false false false,
    .he_u0 8184188 .a .b .r false false true,
    .he_u0 6598587 .a .b .r false true false,
    .he_uv 17804998 .a .b .r false true true,
    .he_u0 13060737 .a .b .r false true true,
    .eR_lb 45010 .a .b false 43 1000], [
    .he_01 4557188 .a .b .a true false false,
    .he_01 904442 .a .b .a true false true,
    .he_01 1159245 .a .b .b true false false,
    .he_01 2287632 .a .b .b true true false,
    .he_01 2787274 .a .b .r true false false,
    .he_01 6135120 .a .b .r true false true,
    .he_01 7365079 .a .b .r true true false,
    .eR_lb 9251 .a .b true 43 1000], [
    .maxe_u0 5072906 .a .r .r false false false,
    .he_u0 184536 .a .r .r false false true,
    .he_u0 5735311 .a .r .r false true false,
    .he_u0 16194470 .a .r .r false true true], [
    .maxe_01 17617552 .a .r .a true false false,
    .maxe_01 19810483 .a .r .a true false true,
    .maxe_01 6514233 .a .r .b true false false,
    .maxe_01 6104448 .a .r .b true false true,
    .maxe_01 13766480 .a .r .b true true false,
    .maxe_01 21674688 .a .r .r true false false,
    .he_01 1476950 .a .r .r true false true,
    .maxe_01 2186003 .a .r .r true true false,
    .eR_lb 12407 .a .r true 43 1000], [
    .he_v0 7284758 .b .a .b false false false,
    .he_v0 3727391 .b .a .b false false true,
    .he_v0 9626337 .b .a .r false false false,
    .he_v0 5288853 .b .a .r false false true,
    .he_v0 5637997 .b .a .r false true false,
    .maxe_v0 281539 .b .a .r false true true], [], [
    .maxe_v0 256651 .b .b .b false false false,
    .maxe_v0 2904172 .b .b .r false false false,
    .he_uv 245552 .b .b .r false true true,
    .he_v0 5897145 .b .b .r false true true,
    .eR_lb 12453 .b .b false 43 1000], [
    .maxe_v0 8917023 .b .r .r false false false,
    .he_v0 4187383 .b .r .r false true false,
    .he_v0 15038474 .b .r .r false true true], [
    .maxe_01 3717676 .b .r .a true false true,
    .maxe_01 10341105 .b .r .a true true false,
    .maxe_01 2656891 .b .r .b true false false,
    .maxe_01 15138268 .b .r .b true false true,
    .maxe_01 31335888 .b .r .r true false false,
    .maxe_01 4505988 .b .r .r true false true,
    .eqAB_01 8397 .b .r true,
    .eR_lb 6497 .b .r true 43 1000], [
    .Ru0 33064 .r .a false,
    .Rv0 60264 .r .a false], [
    .Ru0 439888 .r .a true,
    .Rv0 558058 .r .a true], [], [
    .Ru0 493569 .r .b true,
    .Rv0 454614 .r .b true], [
    .Rv0 4759 .r .r false], [
    .he_01 72985 .r .r .a true false false,
    .maxe_01 4884695 .r .r .a true false true,
    .maxe_01 2756414 .r .r .b true false false,
    .maxe_01 7862756 .r .r .b true false true,
    .maxe_01 45165134 .r .r .r true false false,
    .maxe_01 14645527 .r .r .r true false true,
    .Ru0 1713575 .r .r true,
    .Rv0 1723632 .r .r true,
    .eR_lb 35700 .r .r true 43 1000]⟩
  sosAny := [
    .q0v 2987 (v16 6 (-13) 6 8 (-12) (-13) 6 6 8 (-12) 8 (-12) 8 (-12) (-25) 8),
    .q0v 814 (v16 (-4) (-3) (-6) 1 4 (-3) (-6) (-4) (-5) 2 1 4 (-5) 2 24 (-25)),
    .q0v 4440 (v16 6 20 (-2) 8 (-25) 20 (-2) (-5) 0 (-3) 8 (-25) 0 (-3) (-1) (-13))]
  sosC0 := ⟨[
    .q1w_heuv 1062 .a (v6 10 0 (-23) 2 25 (-19)),
    .q1w_d0 1054 .a (v6 7 0 (-20) 5 3 (-25)),
    .q1w_heu0 846 .a (v6 (-17) 0 (-2) 25 (-18) 5),
    .q1w_heu0 349 .a (v6 23 0 (-2) 5 (-22) (-25)),
    .q1w_maxeu0 1312 .a (v6 9 0 (-23) 15 25 (-21)),
    .q1w_maxeu0 1384 .a (v6 25 0 (-18) (-11) (-4) 18),
    .q1w_maxeu0 8704 .a (v6 (-19) 0 (-7) (-25) 22 9),
    .q1w_cbv0 1951 .a (v6 6 0 25 7 (-12) 6),
    .q1w_heu0 639 .a (v6 (-17) 0 25 6 19 0),
    .q1w_maxeu0 3069 .a (v6 25 0 0 (-3) 13 (-25))], [
    .q1w_d0 100 .b (v6 25 11 (-15) 0 (-4) 25),
    .q1w_maxev0 600 .b (v6 23 (-15) (-9) 0 (-25) 21),
    .q1w_maxev0 2703 .b (v6 (-18) (-11) 25 0 (-4) 18),
    .q1w_maxev0 3869 .b (v6 (-7) (-25) (-19) 0 22 9),
    .q1w_cbu0 1637 .b (v6 25 (-6) 8 0 (-6) (-1)),
    .q1w_cbu0 4845 .b (v6 1 6 0 0 2 (-25)),
    .q1w_hev0 1517 .b (v6 4 (-18) (-5) 0 25 0),
    .q1w_hev0 2675 .b (v6 25 20 (-15) 0 7 0),
    .q1w_maxev0 3219 .b (v6 3 (-1) 25 0 14 (-25))], [
    .q1w_heuv 19638 .r (v6 0 0 0 0 15 (-25)),
    .q1w_heuv 116 .r (v6 25 7 (-25) (-7) 0 0),
    .q1w_heuv 26101 .r (v6 3 (-2) 3 (-2) 6 (-25)),
    .q1w_cbv0 782 .r (v6 17 (-2) (-25) 8 (-4) 17)]⟩
  sosPair := ⟨[
    .q2v 17257 .a .a false (v12 0 0 0 0 0 6 (-6) 0 0 25 (-25) 0)], [], [
    .q2v 2889 .a .b true (v12 (-25) 7 0 0 25 0 (-7) 0 0 (-25) 25 0),
    .q2v 2858 .a .b true (v12 25 (-8) 0 0 25 0 (-8) 0 (-16) 25 25 0),
    .q2v 204 .a .b true (v12 (-1) (-25) 0 0 1 0 25 0 0 (-1) 1 0),
    .q2v 19171 .a .b true (v12 (-11) (-1) 0 0 11 0 1 0 0 25 (-25) 0),
    .q2v 4051 .a .b true (v12 5 5 0 0 (-25) 0 (-4) 0 7 9 (-23) 0)], [
    .q2v 535 .a .r false (v12 12 (-24) 0 0 (-25) 3 11 16 (-12) 18 (-17) (-9)),
    .q2v 8430 .a .r false (v12 11 1 0 0 23 11 8 (-2) (-5) (-14) (-19) (-25))], [
    .q2v 1430 .a .r true (v12 (-10) 11 0 0 6 15 (-9) 0 18 (-25) 20 0),
    .q2v 4532 .a .r true (v12 9 23 0 0 24 13 (-21) 0 (-24) 25 18 0),
    .q2v 2430 .a .r true (v12 25 (-12) 0 0 5 12 (-22) 0 (-24) 15 17 0),
    .q2v 4443 .a .r true (v12 2 (-16) 0 0 (-9) 7 (-12) 0 20 (-25) 18 0)], [], [], [
    .q2v 2547 .b .b false (v12 0 (-25) 25 0 0 0 0 0 0 25 (-25) 0),
    .q2v 3093 .b .b false (v12 25 5 5 (-5) (-4) 0 0 0 (-5) 13 13 21),
    .q2v 4444 .b .b false (v12 0 (-6) 6 0 0 0 0 0 0 (-25) 25 0)], [
    .q2v 31232 .b .r false (v12 (-17) (-13) 0 3 (-10) (-7) 0 0 3 8 22 25)], [
    .q2v 4121 .b .r true (v12 (-24) (-13) 21 0 (-9) (-23) 0 0 24 (-25) (-18) 0),
    .q2v 13941 .b .r true (v12 21 (-7) (-1) 0 25 (-3) 0 0 (-4) (-20) (-9) 0),
    .q2v 1794 .b .r true (v12 (-6) (-12) 21 0 (-25) 16 0 0 23 (-13) (-19) 0)], [], [], [], [], [
    .q2v 86614 .r .r false (v12 0 (-13) 13 0 0 (-13) 13 0 0 (-25) 25 0),
    .q2v 10464 .r .r false (v12 (-2) 1 1 (-4) (-3) 0 0 (-5) 17 (-5) (-5) (-25)),
    .q2v 23359 .r .r false (v12 0 5 (-5) 0 0 3 (-3) 0 0 25 (-25) 0)], [
    .q2v 10668 .r .r true (v12 0 (-1) 1 0 0 (-1) 1 0 0 25 (-25) 0),
    .q2v 1361 .r .r true (v12 0 25 25 0 0 25 25 0 (-23) 0 0 0),
    .q2v 35721 .r .r true (v12 0 (-12) 12 0 0 (-12) 12 0 0 (-25) 25 0),
    .q2v 426 .r .r true (v12 (-25) 15 15 0 25 (-15) (-15) 0 (-1) 0 0 0),
    .q2v 13116 .r .r true (v12 7 (-9) (-9) 0 7 (-7) (-7) 0 (-25) 7 7 0)]⟩
}
private abbrev cert_C8_lin : List LinItem := cert_C8_b.allLin
private abbrev cert_C8_sos : List SosItem := cert_C8_b.allSos
private theorem cert_C8_bok : cert_C8_b.ok = true := by decide +kernel

private theorem cert_C8_valid : certValid cert_C8_cfg cert_C8_lin cert_C8_sos = true := by
  decide +kernel

private theorem cert_C8_n0 :
    ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C8_b) orb)) = true := by
  decide +kernel

private theorem cert_C8_n1 :
    ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C8_b) orb)) = true := by
  decide +kernel

private theorem cert_C8_neg :
    allCanons.all (fun g => isNegInt (symEval (evalCert cert_C8_lin cert_C8_sos) g)) = true :=
  allCanons_neg_of_buckets cert_C8_b cert_C8_bok (allCanonOrbits_all_of_2 _ cert_C8_n0 cert_C8_n1)

-- C9_delta_lt_313_1000 (mode=min_deg_max_nbr, 118 lin, 9 sos, max_val=-32076)
private abbrev cert_C9_cfg : CertCfg := ⟨true, 0, 1, 1, 1, 0, 1, 0, 1, 2, 5, 313, 1000, 63, 200, 4, 5, 0, 1⟩

private def cert_C9_b : CertBuckets := {
  linAny := []
  linC0 := ⟨[], [], []⟩
  linPair := ⟨[
    .degu_ub 12 .a .a .a false false false 63 200,
    .cb_v0 13561 .a .a .b false false false,
    .mindeg0 32681 .a .a .b false false true,
    .cb_v0 5603429 .a .a .b false false true,
    .degu_ub 59 .a .a .b false true true 63 200,
    .degu_ub 17118 .a .a .r false false true 63 200,
    .maxnbr 4247198 .a .a .r false false true,
    .cb_01 2135650 .a .a .r false false true,
    .mindegv 35683 .a .a .r false true true,
    .maxnbr 371919 .a .a .r false true true,
    .degu_lb 594 .a .a .r false false false 313 1000], [
    .cb_v0 10522 .a .b .b false false false,
    .mindeg0 2357987 .a .b .b false true false,
    .cb_01 1189360 .a .b .b false true false,
    .mindeg0 61455467 .a .b .r false false false,
    .mindegv 4624459 .a .b .r false false false,
    .cb_01 27085655 .a .b .r false false false,
    .mindeg0 840542 .a .b .r false true false,
    .cb_v0 47555 .a .b .r false true false,
    .mindeg0 83137199 .a .b .r false true true,
    .mindegv 33299601 .a .b .r false true true,
    .cb_v0 32035581 .a .b .r false true true,
    .cb_01 41929774 .a .b .r false true true,
    .degu_lb 6128 .a .b .b false true false 313 1000,
    .degu_lb 135210 .a .b .r false false false 313 1000,
    .degu_lb 2722 .a .b .r false false true 313 1000,
    .degu_lb 1657 .a .b .r false true false 313 1000,
    .degu_lb 247882 .a .b .r false true true 313 1000], [
    .degu_ub 188 .a .b .b true true false 63 200,
    .maxnbr 2058973 .a .b .r true false true,
    .mindegv 246066 .a .b .r true true false,
    .maxnbr 557688 .a .b .r true true false,
    .degu_lb 2103 .a .b .r true false false 313 1000], [
    .cb_01 3576661 .a .r .b false false false,
    .cb_01 3136714 .a .r .b false false true,
    .degu_ub 33323 .a .r .r false false false 63 200,
    .maxnbr 3774857 .a .r .r false false false,
    .mindegv 1497291 .a .r .r false false true,
    .maxnbr 4897114 .a .r .r false false true,
    .cb_01 1542381 .a .r .r false false true,
    .mindeg0 54465878 .a .r .r false true false,
    .mindegv 9808956 .a .r .r false true false,
    .cb_01 28151389 .a .r .r false true false,
    .maxnbr 1814875 .a .r .r false true true,
    .cb_v0 22572738 .a .r .r false true true,
    .degu_lb 3787 .a .r .r false false true 313 1000,
    .degu_lb 254889 .a .r .r false true false 313 1000], [
    .mindeg0 1728000 .a .r .r true true false,
    .mindegv 600139 .a .r .r true true false], [
    .mindeg0 20850 .b .a .a false false false,
    .mindeg0 20850 .b .a .a false true false,
    .cb_u0 5586141 .b .a .a false true false,
    .mindeg0 7454 .b .a .b false false false,
    .mindeg0 2353493 .b .a .b false false true,
    .cb_u0 704574 .b .a .b false false true,
    .mindeg0 51341606 .b .a .r false false false,
    .mindeg0 750254 .b .a .r false false true,
    .cb_u0 311443 .b .a .r false false true,
    .cb_u0 5434680 .b .a .r false true false,
    .mindeg0 97016449 .b .a .r false true true,
    .cb_u0 29362295 .b .a .r false true true], [], [
    .cb_01 877624 .b .b .r false false true,
    .mindeg0 181644 .b .b .r false true false,
    .mindeg0 1702801 .b .b .r false true true,
    .degu_lb 5 .b .b .b false false false 313 1000,
    .degu_lb 1285 .b .b .r false false false 313 1000,
    .degu_lb 2858 .b .b .r false false true 313 1000,
    .degu_lb 16936 .b .b .r false true true 313 1000], [
    .cb_01 384758 .b .r .a false false false,
    .cb_01 6044555 .b .r .r false false true,
    .mindeg0 57214137 .b .r .r false true false,
    .mindegv 58512294 .b .r .r false true false,
    .cb_01 33961212 .b .r .r false true false,
    .cb_u0 16449051 .b .r .r false true true,
    .cb_01 462548 .b .r .r false true true,
    .degu_lb 12152 .b .r .r false false false 313 1000,
    .degu_lb 17365 .b .r .r false false true 313 1000,
    .degu_lb 361348 .b .r .r false true false 313 1000,
    .degu_lb 3466 .b .r .r false true true 313 1000], [
    .mindeg0 196921 .b .r .r true true false,
    .degu_lb 8224 .b .r .r true true false 313 1000], [
    .mindeg0 577391 .r .a .a false false false,
    .mindeg0 6556401 .r .a .b false false false,
    .cb_u0 3655629 .r .a .b false false false,
    .mindeg0 2481816 .r .a .b false false true,
    .mindeg0 83928 .r .a .b false true true,
    .mindeg0 132906120 .r .a .r false false true,
    .cb_u0 7482570 .r .a .r false false true,
    .cb_v0 22723439 .r .a .r false false true,
    .cb_u0 3902191 .r .a .r false true false,
    .mindeg0 3948795 .r .a .r false true true], [
    .cb_v0 250829 .r .a .a true true false,
    .mindeg0 2518244 .r .a .b true false true,
    .cb_v0 644570 .r .a .b true false true,
    .cb_u0 2436651 .r .a .b true true false,
    .mindeg0 26597399 .r .a .r true false false,
    .cb_v0 352022 .r .a .r true false false,
    .cb_u0 17429998 .r .a .r true true false], [
    .mindeg0 1130914 .r .b .b false true false,
    .cb_v0 1503437 .r .b .r false false false,
    .mindeg0 99673416 .r .b .r false false true,
    .cb_v0 13226413 .r .b .r false false true,
    .mindeg0 11065182 .r .b .r false true false], [
    .mindeg0 8378486 .r .b .b true true false,
    .cb_u0 3408077 .r .b .b true true false,
    .mindeg0 95937562 .r .b .r true false false,
    .cb_u0 32317711 .r .b .r true false false,
    .cb_v0 15398632 .r .b .r true true false], [
    .cb_01 28358625 .r .r .a false false true,
    .cb_01 32554231 .r .r .b false false true,
    .mindegv 2101062 .r .r .r false false false,
    .degu_ub 1203 .r .r .r false false true 63 200,
    .mindegv 6728490 .r .r .r false false true,
    .mindeg0 1052158 .r .r .r false true true,
    .mindegv 4683729 .r .r .r false true true,
    .cb_u0 463697 .r .r .r false true true,
    .degu_lb 1781 .r .r .r false true true 313 1000], [
    .mindeg0 10297 .r .r .r true true false]⟩
  sosAny := []
  sosC0 := ⟨[
    .q1w_d0 11 .a (v6 (-1) 0 (-6) (-25) 15 14)], [], [
    .q1w_heuv 541 .r (v6 (-11) 21 (-2) 25 (-14) 12),
    .q1w_d0 161 .r (v6 13 (-8) 25 5 (-18) 0)]⟩
  sosPair := ⟨[], [], [], [
    .q2v 10807 .a .r false (v12 (-2) (-1) 0 0 0 (-6) (-2) 1 3 (-25) (-2) 25)], [
    .q2v 1482 .a .r true (v12 (-7) 7 0 0 5 0 (-25) 0 21 (-6) 3 0)], [], [], [], [
    .q2v 12117 .b .r false (v12 17 (-2) (-8) (-10) 4 7 0 0 5 (-2) (-25) 5)], [], [], [], [], [], [
    .q2v 8441 .r .r false (v12 (-24) 21 21 (-19) 25 (-22) (-22) 20 0 0 0 0)], [
    .q2v 150 .r .r true (v12 0 10 (-10) 0 0 14 (-14) 0 0 (-25) 25 0),
    .q2v 492 .r .r true (v12 (-11) 10 10 0 25 (-10) (-10) 0 (-1) 7 7 0)]⟩
}
private abbrev cert_C9_lin : List LinItem := cert_C9_b.allLin
private abbrev cert_C9_sos : List SosItem := cert_C9_b.allSos
private theorem cert_C9_bok : cert_C9_b.ok = true := by decide +kernel

private theorem cert_C9_valid : certValid cert_C9_cfg cert_C9_lin cert_C9_sos = true := by
  decide +kernel

private theorem cert_C9_n0 :
    ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C9_b) orb)) = true := by
  decide +kernel

private theorem cert_C9_n1 :
    ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C9_b) orb)) = true := by
  decide +kernel

private theorem cert_C9_neg :
    allCanons.all (fun g => isNegInt (symEval (evalCert cert_C9_lin cert_C9_sos) g)) = true :=
  allCanons_neg_of_buckets cert_C9_b cert_C9_bok (allCanonOrbits_all_of_2 _ cert_C9_n0 cert_C9_n1)

-- C10_H1_delta_gt_87_500 (mode=min_deg_max_nbr, 118 lin, 0 sos, max_val=-4296)
private abbrev cert_C10_cfg : CertCfg := ⟨true, 0, 1, 1, 8, 0, 1, 0, 1, 3, 8, 0, 1, 87, 500, 4, 5, 0, 1⟩

private def cert_C10_b : CertBuckets := {
  linAny := [
    .fcut_10R_B 16255]
  linC0 := ⟨[
    .fcut_xR1_B 9498 .a], [], [
    .fcut_xR1_B 18710 .r,
    .fcut_BRx 49 .r]⟩
  linPair := ⟨[
    .he_uv 37298 .a .a .a false false false,
    .he_u0 188308 .a .a .a false false false,
    .cb_v0 12683 .a .a .b false false false,
    .cb_01 743 .a .a .b false false false,
    .cb_v0 13835 .a .a .b false false true,
    .he_u0 91 .a .a .b false false true,
    .cb_v0 1137 .a .a .b false true false,
    .he_u0 5498 .a .a .b false true false,
    .cb_01 568 .a .a .b false true true,
    .he_u0 5498 .a .a .b false true true,
    .he_uv 140598 .a .a .r false false false,
    .he_u0 1683187 .a .a .r false false false,
    .he_uv 144168 .a .a .r false false true,
    .he_u0 1687237 .a .a .r false false true,
    .he_u0 1839280 .a .a .r false true false,
    .he_u0 1845960 .a .a .r false true true,
    .degu_ub 665 .a .a .a false false false 87 500,
    .degv_ub 6794 .a .a .b false false true 3 8,
    .degv_ub 7180 .a .a .b false true true 3 8,
    .degu_ub 5299 .a .a .r false false false 87 500,
    .degu_ub 10622 .a .a .r false false true 87 500,
    .degu_ub 5320 .a .a .r false true true 87 500,
    .e_ub 24430 .a .a false 1 8], [
    .cb_01 91 .a .b .a false false false,
    .maxnbr 18720 .a .b .b false false false,
    .maxnbr 21188 .a .b .b false true false,
    .he_uv 29222 .a .b .b false true false,
    .he_uv 33445 .a .b .r false false false,
    .he_u0 141877 .a .b .r false false false,
    .he_uv 206484 .a .b .r false false true,
    .he_u0 142223 .a .b .r false false true,
    .cb_v0 2857 .a .b .r false true false,
    .he_uv 247743 .a .b .r false true false,
    .he_u0 118976 .a .b .r false true false,
    .he_uv 248176 .a .b .r false true true,
    .he_u0 119700 .a .b .r false true true,
    .R01 45 .a .b false,
    .degu_ub 504 .a .b .r false false true 87 500,
    .degv_ub 42670 .a .b .r false true false 3 8], [
    .maxnbr 7025 .a .b .b true true false,
    .he_uv 18409 .a .b .b true true false,
    .cb_v0 6722 .a .b .r true false false,
    .he_u0 137002 .a .b .r true false false,
    .cb_v0 3171 .a .b .r true false true,
    .he_u0 135329 .a .b .r true false true,
    .cb_v0 37575 .a .b .r true true false,
    .he_u0 116516 .a .b .r true true false,
    .degv_ub 43436 .a .b .r true false false 3 8,
    .degv_ub 30702 .a .b .r true true false 3 8], [
    .he_u0 442612 .a .r .r false false false,
    .he_uv 383421 .a .r .r false false true,
    .he_u0 444637 .a .r .r false false true,
    .cb_v0 2356 .a .r .r false true false,
    .he_u0 858514 .a .r .r false true false,
    .he_uv 538136 .a .r .r false true true,
    .he_u0 864158 .a .r .r false true true,
    .degu_ub 2428 .a .r .r false false true 87 500,
    .degv_ub 48388 .a .r .r false true false 3 8,
    .degu_ub 3950 .a .r .r false true true 87 500,
    .e_ub 216784 .a .r false 1 8], [
    .he_01 2506 .a .r .b true false false,
    .cb_v0 30352 .a .r .r true true false,
    .he_u0 443899 .a .r .r true true false,
    .degv_ub 42162 .a .r .r true true false 3 8,
    .degu_ub 853 .a .r .r true true false 87 500,
    .e_ub 217290 .a .r true 1 8], [
    .he_v0 802 .b .a .r false false true,
    .he_v0 1509 .b .a .r false true false,
    .Ru0 20 .b .a false], [], [
    .R01 88 .b .b false,
    .degu_ub 528 .b .b .r false false false 87 500,
    .degv_ub 34013 .b .b .r false false true 3 8,
    .degu_ub 2868 .b .b .r false false true 87 500,
    .degv_ub 37330 .b .b .r false true true 3 8,
    .degu_ub 2594 .b .b .r false true true 87 500,
    .e_ub 41 .b .b false 1 8], [
    .he_uv 1610188 .b .r .r false true false,
    .he_uv 554589 .b .r .r false true true,
    .Ru0 656 .b .r false,
    .degu_ub 398 .b .r .r false false false 87 500,
    .degv_ub 113266 .b .r .r false false true 3 8,
    .degu_ub 4855 .b .r .r false true false 87 500,
    .degu_ub 75 .b .r .r false true true 87 500,
    .e_ub 272 .b .r false 1 8], [
    .he_01 47562 .b .r .a true false false,
    .he_01 50017 .b .r .a true false true,
    .he_01 49175 .b .r .a true true false,
    .he_01 2113 .b .r .b true false false,
    .he_01 235 .b .r .r true false false,
    .he_uv 1635212 .b .r .r true true false,
    .Ru0 539 .b .r true,
    .degu_ub 4749 .b .r .r true true false 87 500], [
    .cb_v0 2789 .r .a .b false true true], [
    .cb_v0 371 .r .a .r true false false,
    .cb_v0 3001 .r .a .r true false true,
    .cb_v0 265 .r .a .r true true false], [
    .cb_v0 2835 .r .b .b false false false,
    .cb_v0 4222 .r .b .b false true false,
    .cb_v0 133954 .r .b .r false true false,
    .cb_v0 133102 .r .b .r false true true,
    .Ru0 1016 .r .b false], [
    .cb_v0 133728 .r .b .r true true false,
    .Ru0 1053 .r .b true], [
    .he_uv 2835 .r .r .r false false false,
    .he_uv 291101 .r .r .r false false true,
    .cb_v0 158 .r .r .r false true false,
    .he_uv 573538 .r .r .r false true true,
    .e_ub 66302 .r .r false 1 8], [
    .he_01 82480 .r .r .b true false false,
    .he_01 163883 .r .r .b true false true,
    .he_01 1161 .r .r .r true false true,
    .cb_v0 1214 .r .r .r true true false,
    .Rv0 53 .r .r true,
    .e_ub 66467 .r .r true 1 8]⟩
  sosAny := []
  sosC0 := ⟨[], [], []⟩
  sosPair := ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩
}
private abbrev cert_C10_lin : List LinItem := cert_C10_b.allLin
private abbrev cert_C10_sos : List SosItem := cert_C10_b.allSos
private theorem cert_C10_bok : cert_C10_b.ok = true := by decide +kernel

private theorem cert_C10_valid : certValid cert_C10_cfg cert_C10_lin cert_C10_sos = true := by
  decide +kernel

private theorem cert_C10_n0 :
    ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C10_b) orb)) = true := by
  decide +kernel

private theorem cert_C10_n1 :
    ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C10_b) orb)) = true := by
  decide +kernel

private theorem cert_C10_neg :
    allCanons.all (fun g => isNegInt (symEval (evalCert cert_C10_lin cert_C10_sos) g)) = true :=
  allCanons_neg_of_buckets cert_C10_b cert_C10_bok (allCanonOrbits_all_of_2 _ cert_C10_n0 cert_C10_n1)

-- C11_H1_ab_lt_71_100 (mode=max_edge, 92 lin, 34 sos, max_val=-20640)
private abbrev cert_C11_cfg : CertCfg := ⟨false, 0, 1, 1, 8, 0, 1, 87, 500, 3, 8, 0, 1, 3, 8, 361, 500, 71, 100⟩

private def cert_C11_b : CertBuckets := {
  linAny := [
    .fcut_10R_A 106144,
    .fcut_10R_B 104501]
  linC0 := ⟨[], [
    .hcut_uv 299923 .b,
    .hcut_vu 298162 .b], [
    .hcut_uv 123013 .r,
    .hcut_vu 174625 .r]⟩
  linPair := ⟨[
    .Rv0 141578 .a .a false,
    .ab_lb_uv 9269 .a .a .b false false false 71 100,
    .degv_ub 15234 .a .a .b false false false 3 8,
    .ab_lb_uv 9344 .a .a .b false false true 71 100,
    .ab_lb_uv 36801 .a .a .r false false false 71 100,
    .ab_ub_uv 297 .a .a .r false true true 361 500,
    .e_ub 2170 .a .a false 1 8], [
    .Rv0 4365 .a .b false,
    .R01 16 .a .b false,
    .ab_lb_uv 61215 .a .b .b false true false 71 100,
    .ab_lb_uv 38715 .a .b .r false false false 71 100,
    .ab_lb_uv 56806 .a .b .r false false true 71 100,
    .deg0_lb 275 .a .b .r false false true 87 500,
    .degv_ub 197957 .a .b .r false false true 3 8,
    .ab_lb_uv 55968 .a .b .r false true false 71 100,
    .degv_ub 51741 .a .b .r false true false 3 8,
    .ab_lb_uv 125685 .a .b .r false true true 71 100,
    .e_ub 112671 .a .b false 1 8], [
    .ab_lb_uv 61293 .a .b .b true true false 71 100,
    .degv_ub 85950 .a .b .b true true false 3 8,
    .e_ub 192395 .a .b true 1 8], [
    .cb_v0 826813 .a .r .r false false true,
    .Rv0 44110 .a .r false,
    .R01 1074 .a .r false,
    .ab_lb_uv 106529 .a .r .r false false true 71 100,
    .degu_ub 1594182 .a .r .r false false true 3 8,
    .ab_lb_uv 230877 .a .r .r false true true 71 100,
    .degu_ub 901622 .a .r .r false true true 3 8,
    .e_ub 32750 .a .r false 1 8], [
    .he_01 57694 .a .r .a true false false,
    .he_01 208620 .a .r .b true false false,
    .he_01 100918 .a .r .b true true false,
    .he_01 27494 .a .r .r true false false,
    .he_01 25851 .a .r .r true false true,
    .cb_v0 129022 .a .r .r true true false,
    .ab_lb_uv 54465 .a .r .r true true false 71 100,
    .degv_ub 631973 .a .r .r true true false 3 8], [], [
    .Ru0 71219 .b .a true], [
    .cb_u0 1562053 .b .b .r false true true,
    .Ru0 12501 .b .b false,
    .ab_lb_uv 7134 .b .b .r false false false 71 100,
    .e_ub 44626 .b .b false 1 8], [
    .Ru0 263235 .b .r false,
    .ab_lb_uv 104456 .b .r .r false false true 71 100,
    .ab_lb_uv 110998 .b .r .r false true false 71 100,
    .ab_lb_uv 365995 .b .r .r false true true 71 100,
    .degu_ub 2332018 .b .r .r false true true 3 8,
    .e_ub 416438 .b .r false 1 8], [
    .he_01 169095 .b .r .a true false false,
    .he_01 977393 .b .r .b true false true,
    .he_01 1413469 .b .r .r true false true,
    .cb_u0 548924 .b .r .r true true false,
    .he_01 20537 .b .r .r true true false,
    .Ru0 82336 .b .r true,
    .ab_lb_uv 112299 .b .r .r true true false 71 100,
    .e_ub 425018 .b .r true 1 8], [
    .cb_v0 84777 .r .a .a false true false,
    .cb_u0 251740 .r .a .b false false true,
    .cb_u0 188345 .r .a .b false true false,
    .cb_u0 1535495 .r .a .r false false false,
    .cb_u0 7789759 .r .a .r false true false,
    .cb_u0 1795253 .r .a .r false true true], [
    .cb_v0 57156 .r .a .a true true false,
    .cb_v0 575378 .r .a .b true true false,
    .cb_u0 1881802 .r .a .r true true false], [
    .cb_u0 379045 .r .b .b false true false,
    .cb_v0 935911 .r .b .r false false false,
    .cb_v0 7253183 .r .b .r false true false,
    .cb_v0 11217301 .r .b .r false true true], [
    .cb_u0 1907798 .r .b .b true true false,
    .cb_u0 1748103 .r .b .r true false true,
    .cb_u0 1476703 .r .b .r true true false,
    .cb_v0 8185654 .r .b .r true true false,
    .Rv0 19704 .r .b true], [
    .cb_u0 5803314 .r .r .r false true false,
    .cb_v0 2807724 .r .r .r false true false,
    .ab_lb_uv 59910 .r .r .r false false false 71 100,
    .ab_lb_uv 49084 .r .r .r false false true 71 100,
    .ab_lb_uv 157588 .r .r .r false true true 71 100,
    .e_ub 815838 .r .r false 1 8], [
    .he_01 403083 .r .r .a true false false,
    .he_01 2354047 .r .r .b true false false,
    .he_01 7470521 .r .r .b true false true,
    .comp_A 82237 .r .r true,
    .Ru0 134272 .r .r true,
    .e_ub 852279 .r .r true 1 8]⟩
  sosAny := [
    .q0v 229 (v16 (-1) (-25) 3 9 (-6) (-25) 3 3 14 4 9 (-6) 14 4 8 0),
    .q0v 1572 (v16 (-6) 6 (-1) (-14) (-22) 6 (-1) 12 (-1) 25 (-14) (-22) (-1) 25 2 (-1)),
    .q0v 370 (v16 (-2) (-7) 6 (-3) 25 (-7) 6 (-6) (-3) 25 (-3) 25 (-3) 25 (-19) (-17))]
  sosC0 := ⟨[
    .q1w_d0 201 .a (v6 25 0 (-25) (-15) (-2) (-8)),
    .q1w_cbv0 537 .a (v6 8 0 10 6 (-25) (-21)),
    .q1w_heu0 2163 .a (v6 10 0 9 10 (-25) (-23))], [
    .q1w_cbu0 258 .b (v6 10 6 8 0 (-25) (-21)),
    .q1w_hev0 118 .b (v6 (-5) (-8) 3 0 20 (-25)),
    .q1w_maxev0 51 .b (v6 8 (-13) 4 0 (-25) 23),
    .q1w_cbu0 177 .b (v6 4 25 (-1) 0 (-14) (-16))], [
    .q1w_cbv0 1139 .r (v6 6 (-1) (-25) 8 2 2),
    .q1w_d0 719 .r (v6 (-25) (-6) 20 21 (-3) 1),
    .q1w_cbu0 1389 .r (v6 13 9 (-25) (-4) 11 6),
    .q1w_cbu0 1363 .r (v6 13 22 5 (-12) (-25) 1),
    .q1w_cbv0 3561 .r (v6 13 (-9) 4 17 (-25) 0)]⟩
  sosPair := ⟨[], [
    .q2v 266 .a .b false (v12 1 1 0 0 (-2) 0 (-3) 0 1 (-16) (-13) 25)], [
    .q2v 67 .a .b true (v12 (-11) 5 0 0 11 0 (-5) 0 0 25 (-25) 0),
    .q2v 127 .a .b true (v12 (-13) (-18) 0 0 25 0 0 0 20 (-12) (-2) 0)], [
    .q2v 5 .a .r false (v12 (-25) 6 0 0 20 19 (-20) 11 13 2 (-11) 0)], [
    .q2v 4935 .a .r true (v12 13 (-2) 0 0 (-25) (-3) (-24) 0 12 (-25) 12 0),
    .q2v 3496 .a .r true (v12 (-8) 25 0 0 (-7) (-7) (-6) 0 1 0 8 0)], [], [], [], [
    .q2v 43 .b .r false (v12 8 25 5 (-9) (-13) (-6) 0 0 19 4 (-19) 2),
    .q2v 25 .b .r false (v12 19 (-3) (-15) 16 (-25) 8 0 0 3 1 8 (-1))], [
    .q2v 3446 .b .r true (v12 (-25) (-3) (-24) 0 13 (-2) 0 0 12 (-25) 12 0),
    .q2v 749 .b .r true (v12 (-3) (-11) (-5) 0 (-8) 25 0 0 2 (-1) 8 0),
    .q2v 1024 .b .r true (v12 (-10) (-25) (-25) 0 21 (-18) 0 0 18 0 22 0)], [], [], [], [], [
    .q2v 593 .r .r false (v12 0 (-9) 9 0 0 (-9) 9 0 0 25 (-25) 0),
    .q2v 2953 .r .r false (v12 7 (-10) (-10) (-25) 7 (-10) (-10) (-25) 14 (-22) (-22) 0),
    .q2v 2432 .r .r false (v12 0 25 (-25) 0 0 (-25) 25 0 0 0 0 0),
    .q2v 19337 .r .r false (v12 (-7) (-17) (-17) (-22) 1 15 15 25 4 0 0 0),
    .q2v 10147 .r .r false (v12 0 11 (-11) 0 0 11 (-11) 0 0 25 (-25) 0)], [
    .q2v 1258 .r .r true (v12 (-25) 12 12 0 25 (-12) (-12) 0 0 0 0 0),
    .q2v 4154 .r .r true (v12 0 6 (-6) 0 0 25 (-25) 0 0 0 0 0),
    .q2v 1297 .r .r true (v12 0 25 (-25) 0 0 (-6) 6 0 0 0 0 0)]⟩
}
private abbrev cert_C11_lin : List LinItem := cert_C11_b.allLin
private abbrev cert_C11_sos : List SosItem := cert_C11_b.allSos
private theorem cert_C11_bok : cert_C11_b.ok = true := by decide +kernel

private theorem cert_C11_valid : certValid cert_C11_cfg cert_C11_lin cert_C11_sos = true := by
  decide +kernel

private theorem cert_C11_n0 :
    ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C11_b) orb)) = true := by
  decide +kernel

private theorem cert_C11_n1 :
    ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C11_b) orb)) = true := by
  decide +kernel

private theorem cert_C11_neg :
    allCanons.all (fun g => isNegInt (symEval (evalCert cert_C11_lin cert_C11_sos) g)) = true :=
  allCanons_neg_of_buckets cert_C11_b cert_C11_bok (allCanonOrbits_all_of_2 _ cert_C11_n0 cert_C11_n1)

end Helpers

/- ## Section 5: Main reduction theorem -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1.H3 := by
  intro hH1 hH2 hH3 hH4
  intro V _ G hTF hn12 heLo0 heHi0 hmom hα hcol3 hcol4 hC5 hCaseB hquad hcub hVNa hδ0 hAllHeavy hTriCov
  classical
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  have hn : 0 < n := by omega
  by_contra hNoSparse
  push Not at hNoSparse
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2 := hNoSparse
  have hdeg25 : ∀ x : V, 5 * ((G.neighborSet x).ncard : ℤ) ≤ 2 * (n : ℤ) := fun x => by
    have := deg_lt_two_fifths_of_alpha G hTF hα x; omega
  have hab45 : ∀ x y : V, G.Adj x y →
      5 * (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ≤ 4 * (n : ℤ) := fun x y _ => by
    have hx := deg_lt_two_fifths_of_alpha G hTF hα x
    have hy := deg_lt_two_fifths_of_alpha G hTF hα y; omega
  have he_pos : 0 < e := by nlinarith
  have he_le_n2 : (e : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
  obtain ⟨uM, vM, huvM, hmaxM⟩ := exists_max_edge G he_pos
  -- Unconditional max-edge bounds (`C1`, `C2`, `C5`, `C6`, `C8`)
  have he403 : 2500 * e < 403 * n ^ 2 := by
    by_contra hge; push Not at hge
    exact cert_refute G uM vM cert_C1_cfg
      ⟨hn, hTF, hH, hα, hCaseB, hAllHeavy, hVNa, huvM, hmaxM,
       by dsimp [cert_C1_cfg]; exact_mod_cast hge, by simpa [cert_C1_cfg, n, e] using he_le_n2, by simp [cert_C1_cfg],
       fun _ => by simp [cert_C1_cfg], hdeg25, by simp [cert_C1_cfg], hdeg25 uM, hab45, by simp [cert_C1_cfg] <;> positivity⟩
      cert_C1_lin cert_C1_sos cert_C1_valid cert_C1_neg
  have hab73 : ∀ x y : V, G.Adj x y →
      100 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 73 * n := by
    have hM : 100 * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard) < 73 * n := by
      by_contra hge; push Not at hge
      exact cert_refute G uM vM cert_C2_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hAllHeavy, hVNa, huvM, hmaxM,
         by simp [cert_C2_cfg], by simpa [cert_C2_cfg, n, e] using he_le_n2, by simp [cert_C2_cfg],
         fun _ => by simp [cert_C2_cfg], hdeg25, by simp [cert_C2_cfg], hdeg25 uM, hab45, by dsimp [cert_C2_cfg]; exact_mod_cast hge⟩
        cert_C2_lin cert_C2_sos cert_C2_valid cert_C2_neg
    intro x y hxy; have := hmaxM x y hxy; omega
  have hab73_z : ∀ x y : V, G.Adj x y →
      100 * (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ≤ 73 * (n : ℤ) :=
    fun x y hxy => by have := hab73 x y hxy; omega
  have hab363 : ∀ x y : V, G.Adj x y →
      500 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 363 * n := by
    have hM : 500 * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard) < 363 * n := by
      by_contra hge; push Not at hge
      exact cert_refute G uM vM cert_C5_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hAllHeavy, hVNa, huvM, hmaxM,
         by simp [cert_C5_cfg], by simpa [cert_C5_cfg, n, e] using he_le_n2, by simp [cert_C5_cfg],
         fun _ => by simp [cert_C5_cfg], hdeg25, by simp [cert_C5_cfg], hdeg25 uM, hab73_z, by dsimp [cert_C5_cfg]; exact_mod_cast hge⟩
        cert_C5_lin cert_C5_sos cert_C5_valid cert_C5_neg
    intro x y hxy; have := hmaxM x y hxy; omega
  have hab363_z : ∀ x y : V, G.Adj x y →
      500 * (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ≤ 363 * (n : ℤ) :=
    fun x y hxy => by have := hab363 x y hxy; omega
  have he425 : 25 * e < 4 * n ^ 2 := by
    by_contra hge; push Not at hge
    exact cert_refute G uM vM cert_C6_cfg
      ⟨hn, hTF, hH, hα, hCaseB, hAllHeavy, hVNa, huvM, hmaxM,
       by dsimp [cert_C6_cfg]; exact_mod_cast hge, by simpa [cert_C6_cfg, n, e] using he_le_n2, by simp [cert_C6_cfg],
       fun _ => by simp [cert_C6_cfg], hdeg25, by simp [cert_C6_cfg], hdeg25 uM, hab363_z, by simp [cert_C6_cfg] <;> positivity⟩
      cert_C6_lin cert_C6_sos cert_C6_valid cert_C6_neg
  have heR43 : 1000 * (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).edgeSet.ncard < 43 * n ^ 2 := by
    by_contra hge; push Not at hge
    exact cert_refute G uM vM cert_C8_cfg
      ⟨hn, hTF, hH, hα, hCaseB, hAllHeavy, hVNa, huvM, hmaxM,
       by simp [cert_C8_cfg], by simpa [cert_C8_cfg, n, e] using he_le_n2, by dsimp [cert_C8_cfg]; exact_mod_cast hge,
       fun _ => by simp [cert_C8_cfg], hdeg25, by simp [cert_C8_cfg], hdeg25 uM, hab45, by simp [cert_C8_cfg] <;> positivity⟩
      cert_C8_lin cert_C8_sos cert_C8_valid cert_C8_neg
  have hAllHeavyMom : n * e ≤ 2 * (∑ v, (G.neighborSet v).ncard ^ 2) := allHeavy_moment G hAllHeavy
  have hmaxBundle : ∃ u v : V, G.Adj u v ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2 :=
    ⟨uM, vM, huvM, hmaxM, heR43⟩
  -- Split on whether `G` has an isolated vertex (`H5`) or `∀ x, 0 < d(x)` (`H1`–`H4`)
  by_cases hPos : ∀ x : V, 0 < (G.neighborSet x).ncard
  · obtain ⟨uD, vD, huvD, hminD, hmaxNbrD⟩ := exists_min_deg_max_nbr G hn hPos
    have hduD63 : 200 * ((G.neighborSet uD).ncard : ℤ) ≤ 63 * (n : ℤ) := by
      obtain ⟨w, hw⟩ := hδ0
      have := hminD w; omega
    -- Step 3 (`C3`): `∀ x, 23 * n < 200 * d(x)`
    have hdeg23 : ∀ x : V, 23 * n < 200 * (G.neighborSet x).ncard := by
      have hD : 23 * n < 200 * (G.neighborSet uD).ncard := by
        by_contra hle; push Not at hle
        exact cert_refute G uD vD cert_C3_cfg
          ⟨hn, hTF, hH, hα, hCaseB, hAllHeavy, hVNa, huvD, ⟨hminD, hmaxNbrD⟩,
           by simp [cert_C3_cfg], by simpa [cert_C3_cfg, n, e] using he_le_n2, by simp [cert_C3_cfg],
           fun _ => by simp [cert_C3_cfg], hdeg25, by simp [cert_C3_cfg], by dsimp [cert_C3_cfg]; exact_mod_cast hle, hab73_z, by simp [cert_C3_cfg] <;> positivity⟩
          cert_C3_lin cert_C3_sos cert_C3_valid cert_C3_neg
      intro x; have := hminD x; omega
    -- Step 4 (`C4`): `3 * n^2 < 25 * e`
    have he325 : 3 * n ^ 2 < 25 * e := by
      by_contra hle; push Not at hle
      exact cert_refute G uD vD cert_C4_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hAllHeavy, hVNa, huvD, ⟨hminD, hmaxNbrD⟩,
         by simp [cert_C4_cfg], by dsimp [cert_C4_cfg]; exact_mod_cast hle, by simp [cert_C4_cfg],
         fun _ => by simp [cert_C4_cfg], hdeg25, by simp [cert_C4_cfg], hdeg25 uD, hab45, by simp [cert_C4_cfg] <;> positivity⟩
        cert_C4_lin cert_C4_sos cert_C4_valid cert_C4_neg
    -- Step 7 (`C7`): `∀ x ~ y, 500 * (d(x) + d(y)) < 361 * n`
    have hab361 : ∀ x y : V, G.Adj x y →
        500 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 361 * n := by
      have hM : 500 * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard) < 361 * n := by
        by_contra hge; push Not at hge
        exact cert_refute G uM vM cert_C7_cfg
          ⟨hn, hTF, hH, hα, hCaseB, hAllHeavy, hVNa, huvM, hmaxM,
           by dsimp [cert_C7_cfg]; exact_mod_cast le_of_lt he325, by simpa [cert_C7_cfg, n, e] using he_le_n2, by simp [cert_C7_cfg],
           fun _ => by simp [cert_C7_cfg], hdeg25, by dsimp [cert_C7_cfg]; have := hdeg23 uM; omega, hdeg25 uM, hab363_z,
           by dsimp [cert_C7_cfg]; exact_mod_cast hge⟩
          cert_C7_lin cert_C7_sos cert_C7_valid cert_C7_neg
      intro x y hxy; have := hmaxM x y hxy; omega
    have hab361_z : ∀ x y : V, G.Adj x y →
        500 * (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ≤ 361 * (n : ℤ) :=
      fun x y hxy => by have := hab361 x y hxy; omega
    -- Step 9 (`C9`): `1000 * d(uD) < 313 * n`
    have hδ313 : ∃ x : V, 1000 * (G.neighborSet x).ncard < 313 * n := by
      refine ⟨uD, ?_⟩
      by_contra hge; push Not at hge
      exact cert_refute G uD vD cert_C9_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hAllHeavy, hVNa, huvD, ⟨hminD, hmaxNbrD⟩,
         by simp [cert_C9_cfg], by simpa [cert_C9_cfg, n, e] using he_le_n2, by simp [cert_C9_cfg],
         fun _ => by simp [cert_C9_cfg], hdeg25, by dsimp [cert_C9_cfg]; exact_mod_cast hge, hduD63, hab45, by simp [cert_C9_cfg] <;> positivity⟩
        cert_C9_lin cert_C9_sos cert_C9_valid cert_C9_neg
    have hC4 : 16 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a :=
      fun hn16 => exists_C4_of_ge_16 G hTF hn16 he325 hAllHeavyMom
    have habBundle : ∀ x y : V, G.Adj x y →
        n ≤ 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
        500 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 361 * n :=
      fun x y hxy => ⟨hAllHeavy x y hxy, hab361 x y hxy⟩
    -- Split on `8 * e ≤ n^2` vs `n^2 < 8 * e`
    by_cases he18 : 8 * e ≤ n ^ 2
    · -- Leaf `H1`: Low-density sliver `0.120 < e/n^2 ≤ 0.125`
      have hα38 : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n :=
        alpha_lt_3_8_of_le_eighth G hn hH hα he18
      have hdeg38 : ∀ x : V, 8 * ((G.neighborSet x).ncard : ℤ) ≤ 3 * (n : ℤ) := fun x => by
        have hind : G.IsIndepSet (G.neighborSet x) := fun a ha b hb _ hab =>
          not_adj_of_cliqueFree_three hTF ha hab hb
        have := hα38 (G.neighborSet x) hind; omega
      -- Step 10 (`C10`): `∀ x, 87 * n < 500 * d(x)` on `8 * e ≤ n^2`
      have hdeg87 : ∀ x : V, 87 * n < 500 * (G.neighborSet x).ncard := by
        have hD : 87 * n < 500 * (G.neighborSet uD).ncard := by
          by_contra hle; push Not at hle
          exact cert_refute G uD vD cert_C10_cfg
            ⟨hn, hTF, hH, hα, hCaseB, hAllHeavy, hVNa, huvD, ⟨hminD, hmaxNbrD⟩,
             by simp [cert_C10_cfg], by dsimp [cert_C10_cfg]; rw [one_mul]; exact_mod_cast he18, by simp [cert_C10_cfg],
             fun _ => by simp [cert_C10_cfg], hdeg38, by simp [cert_C10_cfg], by dsimp [cert_C10_cfg]; exact_mod_cast hle, hab45, by simp [cert_C10_cfg] <;> positivity⟩
            cert_C10_lin cert_C10_sos cert_C10_valid cert_C10_neg
        intro x; have := hminD x; omega
      have hdeg87_z : ∀ x : V, 87 * (n : ℤ) ≤ 500 * ((G.neighborSet x).ncard : ℤ) :=
        fun x => by have := hdeg87 x; omega
      -- Step 11 (`C11`): `∀ x ~ y, 100 * (d(x) + d(y)) < 71 * n` on `8 * e ≤ n^2`
      have hab71 : ∀ x y : V, G.Adj x y →
          100 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 71 * n := by
        have hM : 100 * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard) < 71 * n := by
          by_contra hge; push Not at hge
          exact cert_refute G uM vM cert_C11_cfg
            ⟨hn, hTF, hH, hα, hCaseB, hAllHeavy, hVNa, huvM, hmaxM,
             by simp [cert_C11_cfg], by dsimp [cert_C11_cfg]; rw [one_mul]; exact_mod_cast he18, by simp [cert_C11_cfg],
             hdeg87_z, hdeg38, by simp [cert_C11_cfg], hdeg38 uM, hab361_z, by dsimp [cert_C11_cfg]; exact_mod_cast hge⟩
            cert_C11_lin cert_C11_sos cert_C11_valid cert_C11_neg
        intro x y hxy; have := hmaxM x y hxy; omega
      have hδ14 : ∃ x : V, 4 * (G.neighborSet x).ncard ≤ n := by
        refine ⟨uD, ?_⟩
        have hsum : ∑ x : V, (G.neighborSet x).ncard = 2 * e := (two_mul_edgeSet_ncard G).symm
        have hle : n * (G.neighborSet uD).ncard ≤ ∑ x : V, (G.neighborSet x).ncard := by
          calc n * (G.neighborSet uD).ncard
              = ∑ _x : V, (G.neighborSet uD).ncard := by simp [n]
            _ ≤ ∑ x : V, (G.neighborSet x).ncard := Finset.sum_le_sum fun x _ => hminD x
        nlinarith
      obtain ⟨V', hV1, hV2⟩ := hH1 V G hTF hn12 he325 he18 hAllHeavyMom hmom hα38 hC5 hCaseB hquad hcub
        hVNa hdeg87 hδ14 (fun x y hxy => ⟨hAllHeavy x y hxy, hab71 x y hxy⟩) hmaxBundle hTriCov hC4
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · -- Dense core `n^2 < 8 * e` and `25 * e < 4 * n^2`
      push Not at he18
      by_cases h3 : G.Colorable 3
      · -- Leaf `H2`: 3-colorable dense core
        have hcol3_sorted := exists_sorted_three_coloring G h3 hα
        obtain ⟨V', hV1, hV2⟩ := hH2 V G hTF hn12 he18 he425 hAllHeavyMom hmom hα hcol3_sorted hC5
          hCaseB hquad hcub hVNa hdeg23 hδ313 habBundle hmaxBundle hTriCov hC4
        exact absurd hV2 (not_le.mpr (hH V' hV1))
      · -- Leaf `H3`: Non-3-colorable dense core
        obtain ⟨V', hV1, hV2⟩ := hH3 V G hTF hn12 he18 he425 hAllHeavyMom hmom hα h3 hC5
          hCaseB hquad hcub hVNa hdeg23 hδ313 habBundle hmaxBundle hTriCov hC4
        exact absurd hV2 (not_le.mpr (hH V' hV1))
  · -- Leaf `H4`: Isolated-vertex branch (`∃ z, d(z) = 0`)
    push Not at hPos
    obtain ⟨z, hz⟩ := hPos
    have hz0 : (G.neighborSet z).ncard = 0 := Nat.eq_zero_of_le_zero hz
    have hnoniso : ∀ x : V, 0 < (G.neighborSet x).ncard → n < 10 * (G.neighborSet x).ncard := by
      intro x hx
      have hne : (G.neighborSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨y, hy⟩ := hne
      have hxy : G.Adj x y := hy
      have h1 := hAllHeavy x y hxy
      have h2 := deg_lt_two_fifths_of_alpha G hTF hα y
      omega
    obtain ⟨V', hV1, hV2⟩ := hH4 V G hTF hn12 heLo0 he425 hAllHeavyMom hmom hα hcol3 hcol4 hC5
      hCaseB hquad hcub hVNa ⟨z, hz0⟩ hnoniso (fun x y hxy => ⟨hAllHeavy x y hxy, hab363 x y hxy⟩)
      hmaxBundle hTriCov
    exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1
