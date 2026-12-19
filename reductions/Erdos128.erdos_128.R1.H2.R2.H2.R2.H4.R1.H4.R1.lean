import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H4.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H4

/-!
# Reduction of `Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H4`
# (Mixed-edges + triple-covering Case B)

Using a unified exact finite-`n` 135-state asymmetric 2-rooted 4-free-vertex with-replacement
flag algebra engine (`R4`) bootstrapped between an ordered maximum-weight heavy edge `uM ~ vM`
(`d(uM) ≤ d(vM)`) and a maximum-degree vertex `uX` (`4 * d(uX) > n`) paired with its
maximum-degree neighbor `vX`, together with fractional-cut duality and weighted `Q0w`/`Q1w`
sum-of-squares certificates, we tighten global and regime-specific invariants across `H4`:
1. Raises the global edge-density floor from `934 / 10000 = 0.0934` to **`197 / 2000 = 0.0985`**
   (`197 * n^2 < 2000 * e`), eliminating `0.0934 < e / n^2 ≤ 0.0985`.
2. Lowers the global edge-density ceiling from `83 / 500 = 0.166` to **`79 / 500 = 0.158`**
   (`500 * e < 79 * n^2`), eliminating `0.158 ≤ e / n^2 < 0.166`.
3. Sharpens the minimum-degree ceiling from `63 / 200 = 0.315` to **`1 / 4 = 0.250`**
   (`∃ v, 4 * d(v) < n`), and proves `∃ v, n < 4 * d(v)` directly from mixed edges.
4. Lowers the universal edge degree-sum ceiling from `4 / 5 = 0.800` to **`361 / 500 = 0.722`**
   (`∀ x ~ y, 500 * (d(x) + d(y)) < 361 * n`), and bounds the ordered max-weight edge `uM ~ vM`
   by `93 * n < 500 * d(uM)` and `250 * e(G[R_M]) < 11 * n^2`.
5. Splits the tightened core into four disjoint structural leaves:
   * `H1`: Ultra-low non-4-colorable band (`197 * n^2 < 2000 * e`, `9 * e ≤ n^2`), with
     `¬ G.Colorable 4`, `8 * α(G) < 3 * n`, `200 * d(v) < 69 * n`, `8 * (d(x) + d(y)) < 5 * n`,
     `3 * n^2 < 500 * e(G[R_M])`, `¬ (G.induce R_M).Colorable 2`, and `26 ≤ n → ∃ C_4`.
   * `H2`: Intermediate sliver (`n^2 < 9 * e`, `8 * e ≤ n^2`), with `8 * α(G) < 3 * n`,
     `125 * (d(x) + d(y)) < 89 * n`, and `21 ≤ n → ∃ C_4`.
   * `H3`: 3-colorable dense core (`n^2 < 8 * e`, `500 * e < 79 * n^2`), with sorted 3-coloring,
     `26 * n < 125 * d(uM)`, `1000 * e(G[R_M]) < 43 * n^2`, and `16 ≤ n → ∃ C_4`.
   * `H4`: Non-3-colorable dense core (`n^2 < 8 * e`, `500 * e < 79 * n^2`, `¬ G.Colorable 3`,
     `26 * n < 125 * d(uM)`, `1000 * e(G[R_M]) < 43 * n^2`,
     `¬ G.Colorable 4 → ¬ (G.induce R_M).Colorable 2`, and `16 ≤ n → ∃ C_4`).
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1

/- ## Section 0: Disjoint tightened child leaves H1..H4 -/

/-- `H1`: Ultra-low non-4-colorable mixed-edge band (`0.0985 < e/n^2 ≤ 1/9`, `α < 3n/8`, `Δ < 69n/200`, `d(x)+d(y) < 5n/8`, `0.006 n^2 < e(R_M) < 0.044 n^2`, `G[R_M]` non-bipartite). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d (v : V) := (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n →
    197 * n ^ 2 < 2000 * e → 9 * e ≤ n ^ 2 →
    ¬ G.Colorable 4 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v : V, 200 * d v < 69 * n) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 8 * (d x + d y) < 5 * n) →
    (∃ u v : V,
      let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ n < 2 * (d u + d v) ∧ 93 * n < 500 * d u ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      3 * n ^ 2 < 500 * (G.induce R).edgeSet.ncard ∧
      250 * (G.induce R).edgeSet.ncard < 11 * n ^ 2 ∧
      ¬ (G.induce R).Colorable 2) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * (d u' + d v') < n) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (26 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H2`: Intermediate mixed-edge sliver (`1/9 < e/n^2 ≤ 1/8`, `α < 3n/8`, `d(x)+d(y) < 89n/125`, `δ < n/4`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d (v : V) := (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (G.Colorable 3 → 3 * n ^ 2 < 25 * e) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 125 * (d x + d y) < 89 * n) →
    (∃ u v : V,
      let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ n < 2 * (d u + d v) ∧ 93 * n < 500 * d u ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      250 * (G.induce R).edgeSet.ncard < 11 * n ^ 2) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * (d u' + d v') < n) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (21 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H3`: 3-colorable dense mixed-edge core (`1/8 < e/n^2 < 79/500`, sorted 3-coloring, `d(x)+d(y) < 361n/500`, `26n < 125 d(uM)`, `e(R_M) < 43n^2/1000`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d (v : V) := (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n →
    n ^ 2 < 8 * e → 500 * e < 79 * n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∃ A B C : Set V,
      A ∪ B ∪ C = Set.univ ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      G.IsIndepSet A ∧ G.IsIndepSet B ∧ G.IsIndepSet C ∧
      C.ncard ≤ B.ncard ∧ B.ncard ≤ A.ncard ∧
      5 * A.ncard < 2 * n ∧ n < 5 * C.ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 500 * (d x + d y) < 361 * n) →
    (∃ u v : V,
      let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ n < 2 * (d u + d v) ∧ 26 * n < 125 * d u ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce R).edgeSet.ncard < 43 * n ^ 2) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * (d u' + d v') < n) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (16 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H4`: Non-3-colorable dense mixed-edge core (`1/8 < e/n^2 < 79/500`, `¬ G.Colorable 3`, `d(x)+d(y) < 361n/500`, `26n < 125 d(uM)`, `e(R_M) < 43n^2/1000`). -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d (v : V) := (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n →
    n ^ 2 < 8 * e → 500 * e < 79 * n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    ¬ G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 500 * (d x + d y) < 361 * n) →
    (∃ u v : V,
      let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ n < 2 * (d u + d v) ∧ 26 * n < 125 * d u ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce R).edgeSet.ncard < 43 * n ^ 2 ∧
      (¬ G.Colorable 4 → ¬ (G.induce R).Colorable 2)) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * (d u' + d v') < n) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (16 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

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


/-- In a triangle-free `C_4`-free graph, `∑ d(v)^2 ≤ n * (n - 1)` and hence `4 * e^2 ≤ n^2 * (n - 1)`. -/
private lemma exists_C4_of_four_e_sq_gt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hgt : Fintype.card V ^ 2 * (Fintype.card V - 1) < 4 * G.edgeSet.ncard ^ 2) :
    ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  set n := Fintype.card V
  by_contra hnoC4
  push Not at hnoC4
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
  have hcount_rhs : (∑ u : V, ∑ w : V, if u ≠ w then #((Finset.univ : Finset V).filter (fun v => G.Adj u v ∧ G.Adj w v)) else 0) +
      2 * G.edgeSet.ncard ≤ n * (n - 1) := by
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
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => hcomb u w
      · have h3 : ∀ u : V, (∑ w : V, if u ≠ w then 1 else 0) = n - 1 := by
          intro u
          have : (∑ w : V, if u ≠ w then 1 else 0) = #((Finset.univ : Finset V).erase u) := by
            rw [← Finset.card_filter]; congr 1; ext w; simp [Finset.mem_erase, ne_comm]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        rw [Finset.sum_congr rfl (fun u _ => h3 u), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hedge : (∑ u : V, ∑ w : V, if G.Adj u w then 1 else 0) = 2 * G.edgeSet.ncard := by
      rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
    omega
  have hsum_deg : (∑ v : V, (G.neighborSet v).ncard) = 2 * G.edgeSet.ncard := by
    exact (two_mul_edgeSet_ncard G).symm
  have hD_le : (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤ n * (n - 1) := by
    have hsplit : (∑ v : V, (G.neighborSet v).ncard * ((G.neighborSet v).ncard - 1)) +
        (∑ v : V, (G.neighborSet v).ncard) = ∑ v : V, (G.neighborSet v).ncard ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      cases hd : (G.neighborSet v).ncard with
      | zero => simp
      | succ k =>
        change (k + 1) * k + (k + 1) = (k + 1) ^ 2
        ring
    omega
  have hcs : (∑ v : V, (G.neighborSet v).ncard) ^ 2 ≤ n * (∑ v : V, (G.neighborSet v).ncard ^ 2) := by
    simpa [n] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun _ => (1 : ℕ)) (fun v => (G.neighborSet v).ncard)
  rw [hsum_deg] at hcs
  have hmul : 4 * G.edgeSet.ncard ^ 2 ≤ n * (n * (n - 1)) := by
    have h1 : (2 * G.edgeSet.ncard) ^ 2 = 4 * G.edgeSet.ncard ^ 2 := by ring
    have h2 : n * (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤ n * (n * (n - 1)) :=
      Nat.mul_le_mul_left n hD_le
    omega
  have : n * (n * (n - 1)) = n ^ 2 * (n - 1) := by ring
  omega

/-- Existence of an ordered maximum-weight edge `u ~ v` with `d(u) ≤ d(v)`. -/
private lemma exists_max_edge_ordered {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (he : 0 < G.edgeSet.ncard) :
    ∃ u v : V, G.Adj u v ∧ (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard ∧
      ∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
  let E : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  have hEne : E.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : crossEdges G Finset.univ Finset.univ = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        by_cases hxy : G.Adj x y
        · exfalso
          have hmem : (x, y) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          rw [hne] at hmem; exact Finset.notMem_empty _ hmem
        · simp [hxy]
    rw [crossEdges_univ_eq_two_mul] at hzero; omega
  obtain ⟨⟨u0, v0⟩, hmem, hmax⟩ :=
    Finset.exists_max_image E (fun p => (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard) hEne
  have huv0 : G.Adj u0 v0 := (Finset.mem_filter.mp hmem).2
  have hmax' : ∀ x y : V, G.Adj x y →
      (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet u0).ncard + (G.neighborSet v0).ncard :=
    fun x y hxy => hmax (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
  by_cases hle : (G.neighborSet u0).ncard ≤ (G.neighborSet v0).ncard
  · exact ⟨u0, v0, huv0, hle, hmax'⟩
  · exact ⟨v0, u0, huv0.symm, by omega, fun x y hxy => by have := hmax' x y hxy; omega⟩

/-- Existence of a maximum-degree vertex `u` with `n < 4 * d(u)` paired with its max-degree neighbor `v`. -/
private lemma exists_max_deg_max_nbr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hHeavy : ∃ u v : V, G.Adj u v ∧ Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    ∃ u v : V, G.Adj u v ∧ Fintype.card V < 4 * (G.neighborSet u).ncard ∧
      (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet u).ncard) ∧
      (∀ x : V, G.Adj u x → (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) := by
  obtain ⟨u0, v0, _, hcov⟩ := hHeavy
  have hne : (Finset.univ : Finset V).Nonempty := ⟨u0, Finset.mem_univ _⟩
  obtain ⟨u, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun x : V => (G.neighborSet x).ncard) hne
  have hdu0 := hmax u0 (Finset.mem_univ _)
  have hdv0 := hmax v0 (Finset.mem_univ _)
  have h4du : Fintype.card V < 4 * (G.neighborSet u).ncard := by omega
  have hNne : (Finset.univ.filter (G.Adj u)).Nonempty := by
    by_contra hne'
    rw [Finset.not_nonempty_iff_eq_empty] at hne'
    have h0 : (G.neighborSet u).ncard = 0 := by rw [ncard_neighborSet_eq_card_filter, hne']; rfl
    omega
  obtain ⟨v, hv, hmaxv⟩ := Finset.exists_max_image (Finset.univ.filter (G.Adj u))
    (fun x : V => (G.neighborSet x).ncard) hNne
  exact ⟨u, v, (Finset.mem_filter.mp hv).2, h4du,
    fun x => hmax x (Finset.mem_univ _),
    fun x hx => hmaxv x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩

/-- In a triangle-free graph, if `G` is not 4-colorable then `G[V \ (N(u) ∪ N(v))]` is not bipartite. -/
private lemma not_bipartite_R_of_not_four_colorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hnot4 : ¬ G.Colorable 4) (u v : V) :
    ¬ (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Colorable 2 := by
  intro ⟨colR⟩
  apply hnot4
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => if hux : G.Adj u x then (0 : Fin 4)
      else if hvx : G.Adj v x then (1 : Fin 4)
      else if colR ⟨x, by simp [SimpleGraph.mem_neighborSet, hux, hvx]⟩ = 0 then (2 : Fin 4)
      else (3 : Fin 4)) ?_⟩
  intro x y hxy
  by_cases hux : G.Adj u x <;> by_cases huy : G.Adj u y
  · exact absurd hxy (not_adj_of_common_nbr hTF hux huy)
  · by_cases hvy : G.Adj v y <;> simp [hux, huy, hvy]
    split_ifs <;> decide
  · by_cases hvx : G.Adj v x <;> simp [hux, huy, hvx]
    split_ifs <;> decide
  · by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
    · exact absurd hxy (not_adj_of_common_nbr hTF hvx hvy)
    · simp [hux, huy, hvx, hvy]; split_ifs <;> decide
    · simp [hux, huy, hvx, hvy]; split_ifs <;> decide
    · simp only [hux, huy, hvx, hvy, ↓reduceDIte]
      have hvalid := colR.valid (v := ⟨x, by simp [SimpleGraph.mem_neighborSet, hux, hvx]⟩)
        (w := ⟨y, by simp [SimpleGraph.mem_neighborSet, huy, hvy]⟩) hxy
      rcases hx0 : colR ⟨x, by simp [SimpleGraph.mem_neighborSet, hux, hvx]⟩ with ⟨kx, hkx⟩
      rcases hy0 : colR ⟨y, by simp [SimpleGraph.mem_neighborSet, huy, hvy]⟩ with ⟨ky, hky⟩
      interval_cases kx <;> interval_cases ky
      · exfalso; exact hvalid (by rw [hx0, hy0])
      · simp
      · simp
      · exfalso; exact hvalid (by rw [hx0, hy0])

private lemma exists_sorted_three_coloring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h3 : G.Colorable 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) :
    ∃ A B C : Set V,
      A ∪ B ∪ C = Set.univ ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      G.IsIndepSet A ∧ G.IsIndepSet B ∧ G.IsIndepSet C ∧
      C.ncard ≤ B.ncard ∧ B.ncard ≤ A.ncard ∧
      5 * A.ncard < 2 * Fintype.card V ∧ Fintype.card V < 5 * C.ncard := by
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
  have hcolor (w : V) : col w = 0 ∨ col w = 1 ∨ col w = 2 := by
    rcases hcw : col w with ⟨k, hk⟩
    interval_cases k <;> simp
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
      exact hcolor w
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
  have hdisj (i j : Fin 3) (hij : i ≠ j) :
      Disjoint {w : V | col w = i} {w : V | col w = j} := by
    rw [Set.disjoint_left]
    exact fun _ hi hj => hij (hi.symm.trans hj)
  have hcover :
      ({w : V | col w = 0} : Set V) ∪ {w | col w = 1} ∪ {w | col w = 2} = Set.univ := by
    ext w
    simpa only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, or_assoc] using hcolor w
  exact ⟨_, _, _, hcover, hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide),
    hind 0, hind 1, hind 2, h21', h10', h0_lt, h2_gt⟩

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

private def mkR4 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x0 x1 x2 x3 : V) : R4 :=
  ⟨vcol G u v x0, vcol G u v x1, vcol G u v x2, vcol G u v x3,
   decide (G.Adj x0 x1), decide (G.Adj x0 x2), decide (G.Adj x0 x3),
   decide (G.Adj x1 x2), decide (G.Adj x1 x3), decide (G.Adj x2 x3)⟩

private def ofVerts {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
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


private structure V3 where
  a : ℤ
  b : ℤ
  r : ℤ

private def v3 (a b r : ℤ) : V3 := ⟨a, b, r⟩

private def evalV3 (w : V3) (c : C3) : ℤ :=
  match c with
  | .a => w.a
  | .b => w.b
  | .r => w.r

private inductive LinItem where
  | deg0_ub (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | degu_ub (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | degu_lb (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | degv_ub (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | ab_ub_uv (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | ab_ub_01 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | ab_ub_u0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | ab_ub_v0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | ab_lb_uv (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | du_le_dv (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | he_uv (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxe_01 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxe_u0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxe_v0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | du_gt_14 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxdeg0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxdegv (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxnbr (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | cb_u0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | cb_v0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | cb_01 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | e_ub (c : ℤ) (t0 t1 : C3) (x01 : Bool) (num den : ℤ)
  | e_lb (c : ℤ) (t0 t1 : C3) (x01 : Bool) (num den : ℤ)
  | eR_ub (c : ℤ) (t0 t1 : C3) (x01 : Bool) (num den : ℤ)
  | eR_lb (c : ℤ) (t0 t1 : C3) (x01 : Bool) (num den : ℤ)
  | R01 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | Ru0 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | Rv0 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | VNa_0 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | VNa_u (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | comp_0 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | comp_A (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | eqAB_uv (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | hcut_uv (c : ℤ) (t0 : C3)
  | hcut_vu (c : ℤ) (t0 : C3)
  | fcut_xR1_A (c : ℤ) (t0 : C3)
  | fcut_xR1_B (c : ℤ) (t0 : C3)
  | fcut_ARx (c : ℤ) (t0 : C3)
  | fcut_BRx (c : ℤ) (t0 : C3)
  | idc_A (c : ℤ) (t0 : C3)
  | fcut_10R_A (c : ℤ)
  | fcut_10R_B (c : ℤ)
  | cut1v_u (c : ℤ)
  | cut1v_v (c : ℤ)

private def evalLinItem (l : LinItem) (g : R4) : ℤ :=
  match l with
  | .deg0_ub c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (num - den * b2i g.e03) else 0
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
  | .du_le_dv c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .b) - b2i (g.c3.beq .a)) else 0
  | .he_uv c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (if !(g.c3.beq .r) then 1 else -1) else 0
  | .maxe_01 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (!(g.c3.beq .r)) - b2i (g.e03 || g.e13)) else 0
  | .maxe_u0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .b) - b2i g.e03) else 0
  | .maxe_v0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .a) - b2i g.e03) else 0
  | .du_gt_14 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (4 * b2i (g.c3.beq .a) - 1) else 0
  | .maxdeg0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .a) - b2i g.e03) else 0
  | .maxdegv c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .a) - b2i (g.c3.beq .b)) else 0
  | .maxnbr c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .b) - b2i g.e03) else 0
  | .cb_u0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.c3.beq .a || g.e03)) else 0
  | .cb_v0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.c3.beq .b || g.e03)) else 0
  | .cb_01 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.e03 || g.e13)) else 0
  | .e_ub c t0 t1 x01 num den =>
    if matchPair g t0 t1 x01 then c * (2 * num - den * b2i g.e23) else 0
  | .e_lb c t0 t1 x01 num den =>
    if matchPair g t0 t1 x01 then c * (den * b2i g.e23 - 2 * num) else 0
  | .eR_ub c t0 t1 x01 num den =>
    if matchPair g t0 t1 x01 then c * (2 * num - den * b2i (g.c2.beq .r && g.c3.beq .r && g.e23)) else 0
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
  | .VNa_u c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      c * (b2i (!(g.c2.beq .a)) * (1 - 2 * b2i (g.c3.beq .a)) - 2 * b2i (!(g.c2.beq .a) && !(g.c3.beq .a) && g.e23))
    else 0
  | .comp_0 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      if !g.e02 && !g.e03 then c * (25 * b2i g.e23 - 4) else 0
    else 0
  | .comp_A c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      if !(g.c2.beq .a) && !(g.c3.beq .a) then c * (25 * b2i g.e23 - 4) else 0
    else 0
  | .eqAB_uv c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      c * (25 * b2i (g.c2.beq .a && g.c3.beq .b && g.e23) - 2 * b2i (!(g.c2.beq .r) && !(g.c3.beq .r)))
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
  | .idc_A c t0 =>
    if g.c0.beq t0 then
      c * (25 * (1 - 2 * b2i (g.c1.beq .a)) * b2i g.e23 - 4 * b2i (!(g.c1.beq .a) && !(g.c2.beq .a)))
    else 0
  | .fcut_10R_A c =>
    c * (200 * b2i (g.c2.beq .a && g.c3.beq .r && g.e23 && g.c0.beq .r) * (1 - 2 * b2i (g.c1.beq .a)) +
         50 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23) * (1 - 2 * b2i (g.c0.beq .a)) * (1 - 2 * b2i (g.c1.beq .a)) -
         8 * b2i (g.c0.beq .r && g.c1.beq .r))
  | .fcut_10R_B c =>
    c * (200 * b2i (g.c2.beq .b && g.c3.beq .r && g.e23 && g.c0.beq .r) * (1 - 2 * b2i (g.c1.beq .b)) +
         50 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23) * (1 - 2 * b2i (g.c0.beq .b)) * (1 - 2 * b2i (g.c1.beq .b)) -
         8 * b2i (g.c0.beq .r && g.c1.beq .r))
  | .cut1v_u c =>
    c * (200 * b2i (g.c2.beq .a && !(g.c3.beq .a) && g.e23 && !(g.c0.beq .a)) * (1 - 2 * b2i (g.c1.beq .a)) +
         50 * b2i (!(g.c2.beq .a) && !(g.c3.beq .a) && g.e23) * (1 - 2 * b2i (g.c0.beq .a)) * (1 - 2 * b2i (g.c1.beq .a)) -
         8 * b2i (!(g.c0.beq .a) && !(g.c1.beq .a)))
  | .cut1v_v c =>
    c * (200 * b2i (g.c2.beq .b && !(g.c3.beq .b) && g.e23 && !(g.c0.beq .b)) * (1 - 2 * b2i (g.c1.beq .b)) +
         50 * b2i (!(g.c2.beq .b) && !(g.c3.beq .b) && g.e23) * (1 - 2 * b2i (g.c0.beq .b)) * (1 - 2 * b2i (g.c1.beq .b)) -
         8 * b2i (!(g.c0.beq .b) && !(g.c1.beq .b)))

private inductive SosItem where
  | q0v (c : ℤ) (w : V16)
  | q2v (c : ℤ) (t0 t1 : C3) (x01 : Bool) (w : V12)
  | q1w_d0 (c : ℤ) (t0 : C3) (num den : ℤ) (w : V6)
  | q1w_cbu0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_cbv0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_heuv (c : ℤ) (t0 : C3) (w : V6)
  | q1w_dudv (c : ℤ) (t0 : C3) (w : V6)
  | q1w_maxeu0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_maxev0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_maxdeg0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_du14 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_maxnbr (c : ℤ) (t0 : C3) (w : V6)
  | q1w_abuv (c : ℤ) (t0 : C3) (num den : ℤ) (w : V6)
  | q1w_abu0 (c : ℤ) (t0 : C3) (num den : ℤ) (w : V6)
  | q1w_abv0 (c : ℤ) (t0 : C3) (num den : ℤ) (w : V6)
  | q0w_compA (c : ℤ) (w : V3)
  | q0w_compB (c : ℤ) (w : V3)
  | q0w_VNau (c : ℤ) (w : V3)
  | q0w_VNav (c : ℤ) (w : V3)
  | q0w_eqAB (c : ℤ) (w : V3)
  | q0w_eub (c : ℤ) (num den : ℤ) (w : V3)
  | q0w_elb (c : ℤ) (num den : ℤ) (w : V3)

private def evalSosItem (s : SosItem) (g : R4) : ℤ :=
  match s with
  | .q0v c w => c * evalV16 w g.c0 g.c1 g.e01 * evalV16 w g.c2 g.c3 g.e23
  | .q2v c t0 t1 x01 w =>
    if matchPair g t0 t1 x01 then c * evalV12 w g.c2 g.e02 g.e12 * evalV12 w g.c3 g.e03 g.e13 else 0
  | .q1w_d0 c t0 num den w =>
    if g.c0.beq t0 then c * (num - den * b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_cbu0 c t0 w =>
    if g.c0.beq t0 then c * (1 - 2 * b2i (g.c3.beq .a || g.e03)) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_cbv0 c t0 w =>
    if g.c0.beq t0 then c * (1 - 2 * b2i (g.c3.beq .b || g.e03)) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_heuv c t0 w =>
    if g.c0.beq t0 then c * (if !(g.c3.beq .r) then 1 else -1) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_dudv c t0 w =>
    if g.c0.beq t0 then c * (b2i (g.c3.beq .b) - b2i (g.c3.beq .a)) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_maxeu0 c t0 w =>
    if g.c0.beq t0 then c * (b2i (g.c3.beq .b) - b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_maxev0 c t0 w =>
    if g.c0.beq t0 then c * (b2i (g.c3.beq .a) - b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_maxdeg0 c t0 w =>
    if g.c0.beq t0 then c * (b2i (g.c3.beq .a) - b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_du14 c t0 w =>
    if g.c0.beq t0 then c * (4 * b2i (g.c3.beq .a) - 1) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_maxnbr c t0 w =>
    if g.c0.beq t0 then c * (b2i (g.c3.beq .b) - b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_abuv c t0 num den w =>
    if g.c0.beq t0 then c * (num - den * b2i (!(g.c3.beq .r))) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_abu0 c t0 num den w =>
    if g.c0.beq t0 then c * (num - den * b2i (g.c3.beq .a || g.e03)) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_abv0 c t0 num den w =>
    if g.c0.beq t0 then c * (num - den * b2i (g.c3.beq .b || g.e03)) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q0w_compA c w =>
    c * (if !(g.c2.beq .a) && !(g.c3.beq .a) then 25 * b2i g.e23 - 4 else 0) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_compB c w =>
    c * (if !(g.c2.beq .b) && !(g.c3.beq .b) then 25 * b2i g.e23 - 4 else 0) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_VNau c w =>
    c * (b2i (!(g.c2.beq .a)) * (1 - 2 * b2i (g.c3.beq .a)) - 2 * b2i (!(g.c2.beq .a) && !(g.c3.beq .a) && g.e23)) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_VNav c w =>
    c * (b2i (!(g.c2.beq .b)) * (1 - 2 * b2i (g.c3.beq .b)) - 2 * b2i (!(g.c2.beq .b) && !(g.c3.beq .b) && g.e23)) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_eqAB c w =>
    c * (25 * b2i (g.c2.beq .a && g.c3.beq .b && g.e23) - 2 * b2i (!(g.c2.beq .r) && !(g.c3.beq .r))) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_eub c num den w =>
    c * (2 * num - den * b2i g.e23) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_elb c num den w =>
    c * (den * b2i g.e23 - 2 * num) * evalV3 w g.c0 * evalV3 w g.c1

private def evalCert (lin : List LinItem) (sos : List SosItem) (g : R4) : ℤ :=
  sos.foldl (fun acc s => acc + evalSosItem s g)
    (lin.foldl (fun acc l => acc + evalLinItem l g) 0)

private structure CertCfg where
  isMaxDeg : Bool
  eLoNum : ℤ
  eLoDen : ℤ
  eHiNum : ℤ
  eHiDen : ℤ
  eRLoNum : ℤ
  eRLoDen : ℤ
  eRHiNum : ℤ
  eRHiDen : ℤ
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
  | .degu_ub c _ _ _ _ _ _ num den => isNonnegInt c &&
      (((num == cfg.duHiNum) && (den == cfg.duHiDen)) || ((num == cfg.degHiNum) && (den == cfg.degHiDen)))
  | .degu_lb c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.duLoNum) && (den == cfg.duLoDen)
  | .degv_ub c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.degHiNum) && (den == cfg.degHiDen)
  | .ab_ub_uv c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.abHiNum) && (den == cfg.abHiDen)
  | .ab_ub_01 c _ _ _ x01 _ _ num den => isNonnegInt c && x01 && (num == cfg.abHiNum) && (den == cfg.abHiDen)
  | .ab_ub_u0 c t0 _ _ _ _ _ num den => isNonnegInt c && t0.beq .a && (num == cfg.abHiNum) && (den == cfg.abHiDen)
  | .ab_ub_v0 c t0 _ _ _ _ _ num den => isNonnegInt c && t0.beq .b && (num == cfg.abHiNum) && (den == cfg.abHiDen)
  | .ab_lb_uv c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.abLoUvNum) && (den == cfg.abLoUvDen)
  | .du_le_dv c _ _ _ _ _ _ => isNonnegInt c && !cfg.isMaxDeg
  | .he_uv c _ _ _ _ _ _ => isNonnegInt c && !cfg.isMaxDeg
  | .maxe_01 c _ _ _ x01 _ _ => isNonnegInt c && !cfg.isMaxDeg && x01
  | .maxe_u0 c t0 _ _ _ _ _ => isNonnegInt c && !cfg.isMaxDeg && t0.beq .a
  | .maxe_v0 c t0 _ _ _ _ _ => isNonnegInt c && !cfg.isMaxDeg && t0.beq .b
  | .du_gt_14 c _ _ _ _ _ _ => isNonnegInt c && cfg.isMaxDeg
  | .maxdeg0 c _ _ _ _ _ _ => isNonnegInt c && cfg.isMaxDeg
  | .maxdegv c _ _ _ _ _ _ => isNonnegInt c && cfg.isMaxDeg
  | .maxnbr c t0 _ _ _ _ _ => isNonnegInt c && cfg.isMaxDeg && t0.beq .a
  | .cb_u0 c t0 _ _ _ _ _ => isNonnegInt c && !(t0.beq .a)
  | .cb_v0 c t0 _ _ _ _ _ => isNonnegInt c && !(t0.beq .b)
  | .cb_01 c _ _ _ x01 _ _ => isNonnegInt c && !x01
  | .e_ub c _ _ _ num den => isNonnegInt c && (num == cfg.eHiNum) && (den == cfg.eHiDen)
  | .e_lb c _ _ _ num den => isNonnegInt c && (num == cfg.eLoNum) && (den == cfg.eLoDen)
  | .eR_ub c _ _ _ num den => isNonnegInt c && (num == cfg.eRHiNum) && (den == cfg.eRHiDen)
  | .eR_lb c _ _ _ num den => isNonnegInt c && (num == cfg.eRLoNum) && (den == cfg.eRLoDen)
  | .R01 c _ _ x01 => isNonnegInt c && !x01
  | .Ru0 c t0 _ _ => isNonnegInt c && !(t0.beq .a)
  | .Rv0 c t0 _ _ => isNonnegInt c && !(t0.beq .b)
  | .VNa_0 c _ _ _ => isNonnegInt c
  | .VNa_u c _ _ _ => isNonnegInt c
  | .comp_0 c _ _ _ => isNonnegInt c
  | .comp_A c _ _ _ => isNonnegInt c
  | .eqAB_uv c _ _ _ => isNonnegInt c && !cfg.isMaxDeg
  | .hcut_uv c _ => isNonnegInt c && !cfg.isMaxDeg
  | .hcut_vu c _ => isNonnegInt c && !cfg.isMaxDeg
  | .fcut_xR1_A c _ => isNonnegInt c && !cfg.isMaxDeg
  | .fcut_xR1_B c _ => isNonnegInt c && !cfg.isMaxDeg
  | .fcut_ARx c t0 => isNonnegInt c && !cfg.isMaxDeg && !(t0.beq .b)
  | .fcut_BRx c t0 => isNonnegInt c && !cfg.isMaxDeg && !(t0.beq .a)
  | .idc_A c _ => isNonnegInt c
  | .fcut_10R_A c => isNonnegInt c
  | .fcut_10R_B c => isNonnegInt c
  | .cut1v_u c => isNonnegInt c
  | .cut1v_v c => isNonnegInt c

private def sosValid (cfg : CertCfg) (s : SosItem) : Bool :=
  match s with
  | .q0v c _ => isNonnegInt c
  | .q2v c _ _ _ _ => isNonnegInt c
  | .q1w_d0 c _ num den _ => isNonnegInt c && (num == cfg.degHiNum) && (den == cfg.degHiDen)
  | .q1w_cbu0 c t0 _ => isNonnegInt c && !(t0.beq .a)
  | .q1w_cbv0 c t0 _ => isNonnegInt c && !(t0.beq .b)
  | .q1w_heuv c _ _ => isNonnegInt c && !cfg.isMaxDeg
  | .q1w_dudv c _ _ => isNonnegInt c && !cfg.isMaxDeg
  | .q1w_maxeu0 c t0 _ => isNonnegInt c && !cfg.isMaxDeg && t0.beq .a
  | .q1w_maxev0 c t0 _ => isNonnegInt c && !cfg.isMaxDeg && t0.beq .b
  | .q1w_maxdeg0 c _ _ => isNonnegInt c && cfg.isMaxDeg
  | .q1w_du14 c _ _ => isNonnegInt c && cfg.isMaxDeg
  | .q1w_maxnbr c t0 _ => isNonnegInt c && cfg.isMaxDeg && t0.beq .a
  | .q1w_abuv c _ num den _ => isNonnegInt c && (num == cfg.abHiNum) && (den == cfg.abHiDen)
  | .q1w_abu0 c t0 num den _ => isNonnegInt c && t0.beq .a && (num == cfg.abHiNum) && (den == cfg.abHiDen)
  | .q1w_abv0 c t0 num den _ => isNonnegInt c && t0.beq .b && (num == cfg.abHiNum) && (den == cfg.abHiDen)
  | .q0w_compA c _ => isNonnegInt c
  | .q0w_compB c _ => isNonnegInt c
  | .q0w_VNau c _ => isNonnegInt c
  | .q0w_VNav c _ => isNonnegInt c
  | .q0w_eqAB c _ => isNonnegInt c && !cfg.isMaxDeg
  | .q0w_eub c num den _ => isNonnegInt c && (num == cfg.eHiNum) && (den == cfg.eHiDen)
  | .q0w_elb c num den _ => isNonnegInt c && (num == cfg.eLoNum) && (den == cfg.eLoDen)

private def certValid (cfg : CertCfg) (lin : List LinItem) (sos : List SosItem) : Bool :=
  lin.all (linValid cfg) && sos.all (sosValid cfg)

private structure CertHyp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (cfg : CertCfg) : Prop where
  hn : 0 < Fintype.card V
  hTF : G.CliqueFree 3
  hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2
  hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V
  hCaseB : ∀ x y : V, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V
  hVNa : ∀ x : V, 4 * (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard <
    (Fintype.card V - 1 - (G.neighborSet x).ncard) * (Fintype.card V - 2 * (G.neighborSet x).ncard)
  huv : G.Adj u v
  hmode : if cfg.isMaxDeg then
      (Fintype.card V < 4 * (G.neighborSet u).ncard) ∧
      (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet u).ncard) ∧
      (∀ x : V, G.Adj u x → (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard)
    else
      ((G.neighborSet u).ncard ≤ (G.neighborSet v).ncard) ∧
      (Fintype.card V ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard)
  heLo : cfg.eLoNum * (Fintype.card V : ℤ) ^ 2 ≤ cfg.eLoDen * (G.edgeSet.ncard : ℤ)
  heHi : cfg.eHiDen * (G.edgeSet.ncard : ℤ) ≤ cfg.eHiNum * (Fintype.card V : ℤ) ^ 2
  heRLo : cfg.eRLoNum * (Fintype.card V : ℤ) ^ 2 ≤
    cfg.eRLoDen * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ)
  heRHi : cfg.eRHiDen * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) ≤
    cfg.eRHiNum * (Fintype.card V : ℤ) ^ 2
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
  erw [sum_fin4_raw (fun a b d x3 => if matchTri (mkR4 G u v a b d x3) t0 t1 t2 x01 x02 x12 then c * body a b d x3 else 0)]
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
  erw [sum_fin4_raw (fun a b x2 x3 => if matchPair (mkR4 G u v a b x2 x3) t0 t1 x01 then c * body a b x2 x3 else 0)]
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
  erw [sum_fin4_raw (fun a x1 x2 x3 => if (mkR4 G u v a x1 x2 x3).c0.beq t0 then c * body a x1 x2 x3 else 0)]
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
  erw [sum_fin4_raw (fun a x1 x2 x3 => if (mkR4 G u v a x1 x2 x3).c0.beq t0 then c * wt a x3 * evalV6 w (vcol G u v x1) (decide (G.Adj a x1)) * evalV6 w (vcol G u v x2) (decide (G.Adj a x2)) else 0)]
  refine Finset.sum_nonneg fun a _ => ?_
  by_cases hm : (vcol G u v a).beq t0 = true
  · simp only [mkR4, hm, ↓reduceIte]
    let g : V → ℤ := fun z => evalV6 w (vcol G u v z) (decide (G.Adj a z))
    have hfac : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, c * wt a x3 * g x1 * g x2) =
        c * (∑ x3 : V, wt a x3) * ((∑ x1 : V, g x1) * (∑ x2 : V, g x2)) := by
      have h1 : ∀ x1 x2 : V, (∑ x3 : V, c * wt a x3 * g x1 * g x2) =
          c * (∑ x3 : V, wt a x3) * g x1 * g x2 := fun x1 x2 => by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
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

private lemma sum_q0w_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : ℤ) (hc : 0 ≤ c) (w : V3) (W : V → V → ℤ)
    (hW : 0 ≤ ∑ x2 : V, ∑ x3 : V, W x2 x3) :
    0 ≤ ∑ f : Fin 4 → V,
      c * W (f 2) (f 3) * evalV3 w (vcol G u v (f 0)) * evalV3 w (vcol G u v (f 1)) := by
  rw [sum_fin4_raw (fun x0 x1 x2 x3 => c * W x2 x3 * evalV3 w (vcol G u v x0) * evalV3 w (vcol G u v x1))]
  have hfac : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
      c * W x2 x3 * evalV3 w (vcol G u v x0) * evalV3 w (vcol G u v x1)) =
      c * (∑ x2 : V, ∑ x3 : V, W x2 x3) * (∑ x0 : V, evalV3 w (vcol G u v x0)) ^ 2 := by
    have hinner : ∀ x0 x1 : V,
        (∑ x2 : V, ∑ x3 : V, c * W x2 x3 * evalV3 w (vcol G u v x0) * evalV3 w (vcol G u v x1)) =
        (c * (∑ x2 : V, ∑ x3 : V, W x2 x3)) * evalV3 w (vcol G u v x0) * evalV3 w (vcol G u v x1) := by
      intro x0 x1
      have h1 : ∀ x2 : V, (∑ x3 : V, c * W x2 x3 * evalV3 w (vcol G u v x0) * evalV3 w (vcol G u v x1)) =
          (c * (∑ x3 : V, W x2 x3)) * evalV3 w (vcol G u v x0) * evalV3 w (vcol G u v x1) := fun x2 => by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hinner, mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul]; ring
  rw [hfac]
  exact mul_nonneg (mul_nonneg hc hW) (sq_nonneg _)

private lemma sum_VNa_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hVNa : ∀ x : V, 4 * (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard <
      (Fintype.card V - 1 - (G.neighborSet x).ncard) * (Fintype.card V - 2 * (G.neighborSet x).ncard))
    (a : V) (pa : V → Bool) (hpa : ∀ z : V, pa z = true ↔ G.Adj a z) :
    0 ≤ ∑ x2 : V, ∑ x3 : V,
      (b2i (!(pa x2)) * (1 - 2 * b2i (pa x3)) - 2 * b2i (!(pa x2) && !(pa x3) && decide (G.Adj x2 x3))) := by
  set n := Fintype.card V
  have hpeq : ∀ z : V, pa z = decide (G.Adj a z) := fun z =>
    Bool.eq_iff_iff.mpr (by rw [hpa, decide_eq_true_eq])
  simp_rw [hpeq]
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
    have hSeq : Finset.univ.filter (fun z : V => (!decide (G.Adj a z)) = true) = S := by ext z; simp [S]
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
  have hda_lt : 5 * (G.neighborSet a).ncard < 2 * n := deg_lt_two_fifths_of_alpha G hTF hα a
  have hvna := hVNa a
  have hmul_le : (n - 1 - (G.neighborSet a).ncard) * (n - 2 * (G.neighborSet a).ncard) ≤
      (n - (G.neighborSet a).ncard) * (n - 2 * (G.neighborSet a).ncard) :=
    Nat.mul_le_mul_right _ (by omega)
  have hvna2 : 4 * (G.induce (Set.univ \ G.neighborSet a)).edgeSet.ncard ≤
      (n - (G.neighborSet a).ncard) * (n - 2 * (G.neighborSet a).ncard) := by omega
  have hvna_z : 4 * ((G.induce (Set.univ \ G.neighborSet a)).edgeSet.ncard : ℤ) ≤
      ((n : ℤ) - ((G.neighborSet a).ncard : ℤ)) * ((n : ℤ) - 2 * ((G.neighborSet a).ncard : ℤ)) := by
    have hs1 : ((n - (G.neighborSet a).ncard : ℕ) : ℤ) = (n : ℤ) - ((G.neighborSet a).ncard : ℤ) := by omega
    have hs2 : ((n - 2 * (G.neighborSet a).ncard : ℕ) : ℤ) = (n : ℤ) - 2 * ((G.neighborSet a).ncard : ℤ) := by omega
    rw [← hs1, ← hs2]; exact_mod_cast hvna2
  linarith

private lemma sum_comp_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (a : V) (pa : V → Bool) (hpa : ∀ z : V, pa z = true ↔ G.Adj a z) :
    0 ≤ ∑ x2 : V, ∑ x3 : V,
      if !(pa x2) && !(pa x3) then 25 * b2i (decide (G.Adj x2 x3)) - 4 else 0 := by
  set n := Fintype.card V
  have hpeq : ∀ z : V, pa z = decide (G.Adj a z) := fun z =>
    Bool.eq_iff_iff.mpr (by rw [hpa, decide_eq_true_eq])
  simp_rw [hpeq]
  apply sum_dense_subset_nonneg G hn hH (fun z => !decide (G.Adj a z))
  have hda_lt : 5 * (G.neighborSet a).ncard < 2 * n := deg_lt_two_fifths_of_alpha G hTF hα a
  have hcomp : #(Finset.univ.filter (fun z : V => (!decide (G.Adj a z)) = true)) +
      (G.neighborSet a).ncard = n := by
    have h1 : (∑ z : V, b2i (!decide (G.Adj a z))) + (∑ z : V, b2i (decide (G.Adj a z))) = (n : ℤ) := by
      rw [← Finset.sum_add_distrib]
      trans ∑ _z : V, (1 : ℤ)
      · refine Finset.sum_congr rfl fun z _ => ?_; cases decide (G.Adj a z) <;> simp [b2i]
      · simp [n]
    rw [sum_b2i_eq_card, sum_b2i_adj] at h1; omega
  omega

private lemma sum_eR_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (∑ x2 : V, ∑ x3 : V, b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3))) =
      2 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) := by
  let R : Finset V := Finset.univ.filter (fun z => (vcol G u v z).beq .r = true)
  have hRset : (R : Set V) = Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by
    ext z; simp [R, vcol_eq_r_iff, SimpleGraph.mem_neighborSet]
  have hcr : (∑ x2 : V, ∑ x3 : V, b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3))) =
      (crossEdges G R R : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ R)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : (vcol G u v x2).beq .r = true := (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : (vcol G u v x3).beq .r = true := (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : (vcol G u v x3).beq .r = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : (vcol G u v x2).beq .r = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  rw [hcr, crossEdges_self_eq_two_mul_induce, hRset]; push_cast; rfl

private lemma sum_e_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x2 : V, ∑ x3 : V, b2i (decide (G.Adj x2 x3))) = 2 * (G.edgeSet.ncard : ℤ) := by
  have h : (∑ x2 : V, ∑ x3 : V, b2i (decide (G.Adj x2 x3))) = (crossEdges G Finset.univ Finset.univ : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by
      by_cases hadj : G.Adj x2 x3 <;> simp [hadj, b2i]
  rw [h, crossEdges_univ_eq_two_mul]; push_cast; rfl

set_option maxHeartbeats 3200000 in
private lemma sum_linItem_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (cfg : CertCfg) (H : CertHyp G u v cfg)
    (l : LinItem) (hv : linValid cfg l = true) :
    0 ≤ ∑ f : Fin 4 → V, evalLinItem l (ofVerts G u v f) := by
  set n := Fintype.card V
  have hdu_lt : 5 * (G.neighborSet u).ncard < 2 * n := deg_lt_two_fifths_of_alpha G H.hTF H.hα u
  have hdv_lt : 5 * (G.neighborSet v).ncard < 2 * n := deg_lt_two_fifths_of_alpha G H.hTF H.hα v
  have hcardA : #(Finset.univ.filter (fun z : V => (vcol G u v z).beq .a = true)) = (G.neighborSet u).ncard := by
    have h1 := sum_b2i_vcol_a G u v; rw [sum_b2i_eq_card] at h1; omega
  have hcardB : #(Finset.univ.filter (fun z : V => (vcol G u v z).beq .b = true)) = (G.neighborSet v).ncard := by
    have h1 := sum_b2i_vcol_b G H.hTF H.huv; rw [sum_b2i_eq_card] at h1; omega
  have hcardR : #(Finset.univ.filter (fun z : V => (vcol G u v z).beq .r = true)) +
      (G.neighborSet u).ncard + (G.neighborSet v).ncard = n := by
    have h1 : (∑ z : V, b2i ((vcol G u v z).beq .r)) +
        (∑ z : V, b2i ((vcol G u v z).beq .a)) +
        (∑ z : V, b2i ((vcol G u v z).beq .b)) = (n : ℤ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      trans ∑ _z : V, (1 : ℤ)
      · refine Finset.sum_congr rfl fun z _ => ?_; cases vcol G u v z <;> rfl
      · simp [n]
    rw [sum_b2i_eq_card, sum_b2i_vcol_a, sum_b2i_vcol_b G H.hTF H.huv] at h1; omega
  cases l with
  | deg0_ub c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun a _ _ z => (cfg.degHiNum - cfg.degHiDen * b2i (decide (G.Adj a z)))) fun a _ _ _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_adj]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [H.hdegHi a]
  | degu_ub c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
    obtain ⟨hc, hcase⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ z => (num - den * b2i ((vcol G u v z).beq .a))) fun _ _ _ _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_a]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [H.hduHi]
      · linarith [H.hdegHi u]
  | degu_lb c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ z => (cfg.duLoDen * b2i ((vcol G u v z).beq .a) - cfg.duLoNum)) fun _ _ _ _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_a]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [H.hduLo]
  | degv_ub c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ z => (cfg.degHiNum - cfg.degHiDen * b2i ((vcol G u v z).beq .b))) fun _ _ _ _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_b G H.hTF H.huv]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [H.hdegHi v]
  | ab_ub_uv c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ z => (cfg.abHiNum - cfg.abHiDen * b2i (!((vcol G u v z).beq .r)))) fun _ _ _ _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_ne_r G H.hTF H.huv]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [H.habHi u v H.huv]
  | ab_ub_01 c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨hc, rfl⟩, rfl⟩, rfl⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 true x02 x12
      (fun a b _ z => (cfg.abHiNum - cfg.abHiDen * b2i ((decide (G.Adj a z)) || (decide (G.Adj b z))))) fun a b _ hm => by
      simp only [matchTri, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_true_eq] at hm
      have hab : G.Adj a b := hm.1.1.2
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_of_adj G H.hTF hab]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [H.habHi a b hab]
  | ab_ub_u0 c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨hc, ht0⟩, rfl⟩, rfl⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun a _ _ z => (cfg.abHiNum - cfg.abHiDen * b2i ((vcol G u v z).beq .a || (decide (G.Adj a z))))) fun a _ _ hm => by
      simp only [matchTri, mkR4, Bool.and_eq_true] at hm
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp (by rw [← (C3.beq_eq_true _ _).mp ht0]; exact hm.1.1.1.1.1)
      have hpeq : ∀ z : V, ((vcol G u v z).beq .a || decide (G.Adj a z)) = (decide (G.Adj u z) || decide (G.Adj a z)) := fun z => by
        have ha : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
        rw [ha]
      simp_rw [hpeq]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_of_adj G H.hTF hua]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [H.habHi u a hua]
  | ab_ub_v0 c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨hc, ht0⟩, rfl⟩, rfl⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun a _ _ z => (cfg.abHiNum - cfg.abHiDen * b2i ((vcol G u v z).beq .b || (decide (G.Adj a z))))) fun a _ _ hm => by
      simp only [matchTri, mkR4, Bool.and_eq_true] at hm
      have hva : G.Adj v a := (vcol_eq_b_iff H.hTF H.huv a).mp (by rw [← (C3.beq_eq_true _ _).mp ht0]; exact hm.1.1.1.1.1)
      have hpeq : ∀ z : V, ((vcol G u v z).beq .b || decide (G.Adj a z)) = (decide (G.Adj v z) || decide (G.Adj a z)) := fun z => by
        have hb : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
        rw [hb]
      simp_rw [hpeq]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_of_adj G H.hTF hva]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [H.habHi v a hva]
  | ab_lb_uv c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ z => (cfg.abLoUvDen * b2i (!((vcol G u v z).beq .r)) - cfg.abLoUvNum)) fun _ _ _ _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_ne_r G H.hTF H.huv]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [H.habLoUv]
  | du_le_dv c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ z => (b2i ((vcol G u v z).beq .b) - b2i ((vcol G u v z).beq .a))) fun _ _ _ _ => by
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_vcol_a]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.1)
  | he_uv c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ z => (if !((vcol G u v z).beq .r) then 1 else -1)) fun _ _ _ _ => by
      have hite : ∀ z : V, (if !((vcol G u v z).beq .r) then (1 : ℤ) else -1) = 2 * b2i (!((vcol G u v z).beq .r)) - 1 :=
        fun z => by cases (vcol G u v z).beq .r <;> rfl
      simp_rw [hite, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_ne_r G H.hTF H.huv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; omega
  | maxe_01 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, rfl⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 true x02 x12
      (fun a b _ z => (b2i (!((vcol G u v z).beq .r)) - b2i ((decide (G.Adj a z)) || (decide (G.Adj b z))))) fun a b _ hmatch => by
      simp only [matchTri, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_true_eq] at hmatch
      have hab : G.Adj a b := hmatch.1.1.2
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_ne_r G H.hTF H.huv, sum_b2i_or_adj_of_adj G H.hTF hab]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.2.2 a b hab)
  | maxe_u0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun a _ _ z => (b2i ((vcol G u v z).beq .b) - b2i (decide (G.Adj a z)))) fun a _ _ hmatch => by
      simp only [matchTri, mkR4, Bool.and_eq_true] at hmatch
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp (by rw [← (C3.beq_eq_true _ _).mp ht0]; exact hmatch.1.1.1.1.1)
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_adj]
      have := hm.2.2 u a hua; omega
  | maxe_v0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun a _ _ z => (b2i ((vcol G u v z).beq .a) - b2i (decide (G.Adj a z)))) fun a _ _ hmatch => by
      simp only [matchTri, mkR4, Bool.and_eq_true] at hmatch
      have hva : G.Adj v a := (vcol_eq_b_iff H.hTF H.huv a).mp (by rw [← (C3.beq_eq_true _ _).mp ht0]; exact hmatch.1.1.1.1.1)
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_a, sum_b2i_adj]
      have := hm.2.2 v a hva; omega
  | du_gt_14 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ z => (4 * b2i ((vcol G u v z).beq .a) - 1)) fun _ _ _ _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_a]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; omega
  | maxdeg0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun a _ _ z => (b2i ((vcol G u v z).beq .a) - b2i (decide (G.Adj a z)))) fun a _ _ _ => by
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_a, sum_b2i_adj]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.2.1 a)
  | maxdegv c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ z => (b2i ((vcol G u v z).beq .a) - b2i ((vcol G u v z).beq .b))) fun _ _ _ _ => by
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_a, sum_b2i_vcol_b G H.hTF H.huv]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.2.1 v)
  | maxnbr c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun a _ _ z => (b2i ((vcol G u v z).beq .b) - b2i (decide (G.Adj a z)))) fun a _ _ hmatch => by
      simp only [matchTri, mkR4, Bool.and_eq_true] at hmatch
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp (by rw [← (C3.beq_eq_true _ _).mp ht0]; exact hmatch.1.1.1.1.1)
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_adj]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.2.2 a hua)
  | cb_u0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun a _ _ z => (1 - 2 * b2i ((vcol G u v z).beq .a || (decide (G.Adj a z))))) fun a _ _ hmatch => by
      simp only [matchTri, mkR4, Bool.and_eq_true] at hmatch
      have hnua : ¬ G.Adj u a := fun h => by
        have h1 : (vcol G u v a).beq .a = true := (vcol_eq_a_iff u v a).mpr h
        have h2 : vcol G u v a = t0 := (C3.beq_eq_true _ _).mp hmatch.1.1.1.1.1
        rw [h2, ht0] at h1; exact Bool.false_ne_true h1
      have hpeq : ∀ z : V, ((vcol G u v z).beq .a || decide (G.Adj a z)) = (decide (G.Adj u z) || decide (G.Adj a z)) := fun z => by
        have ha : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
        rw [ha]
      simp_rw [hpeq]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_ncard]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have := H.hCaseB u a hnua; omega
  | cb_v0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun a _ _ z => (1 - 2 * b2i ((vcol G u v z).beq .b || (decide (G.Adj a z))))) fun a _ _ hmatch => by
      simp only [matchTri, mkR4, Bool.and_eq_true] at hmatch
      have hnva : ¬ G.Adj v a := fun h => by
        have h1 : (vcol G u v a).beq .b = true := (vcol_eq_b_iff H.hTF H.huv a).mpr h
        have h2 : vcol G u v a = t0 := (C3.beq_eq_true _ _).mp hmatch.1.1.1.1.1
        rw [h2, ht0] at h1; exact Bool.false_ne_true h1
      have hpeq : ∀ z : V, ((vcol G u v z).beq .b || decide (G.Adj a z)) = (decide (G.Adj v z) || decide (G.Adj a z)) := fun z => by
        have hb : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
        rw [hb]
      simp_rw [hpeq]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_ncard]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have := H.hCaseB v a hnva; omega
  | cb_01 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, rfl⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 false x02 x12
      (fun a b _ z => (1 - 2 * b2i ((decide (G.Adj a z)) || (decide (G.Adj b z))))) fun a b _ hmatch => by
      simp only [matchTri, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_false_iff_not] at hmatch
      have hnab : ¬ G.Adj a b := hmatch.1.1.2
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_ncard]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have := H.hCaseB a b hnab; omega
  | e_ub c t0 t1 x01 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x z => (2 * cfg.eHiNum - cfg.eHiDen * b2i (decide (G.Adj x z)))) fun _ _ _ => by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_e_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heHi]
  | e_lb c t0 t1 x01 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x z => (cfg.eLoDen * b2i (decide (G.Adj x z)) - 2 * cfg.eLoNum)) fun _ _ _ => by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_e_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heLo]
  | eR_ub c t0 t1 x01 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x z => (2 * cfg.eRHiNum - cfg.eRHiDen * b2i ((vcol G u v x).beq .r && (vcol G u v z).beq .r && (decide (G.Adj x z))))) fun _ _ _ => by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_eR_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heRHi]
  | eR_lb c t0 t1 x01 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x z => (cfg.eRLoDen * b2i ((vcol G u v x).beq .r && (vcol G u v z).beq .r && (decide (G.Adj x z))) - 2 * cfg.eRLoNum)) fun _ _ _ => by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_eR_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heRLo]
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
          · refine Finset.sum_congr rfl fun z _ => ?_; cases decide (G.Adj a z) <;> cases decide (G.Adj b z) <;> rfl
          · simp [n]
        rw [sum_b2i_eq_card, sum_b2i_or_adj_ncard] at h1; omega
      omega
    have hfin := sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 false _ hbody
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : matchPair (ofVerts G u v f) t0 t1 false = true
    · simp only [if_pos hm, ofVerts, mkR4]
      simp only [Bool.and_assoc, mul_ite, mul_zero]
    · simp only [if_neg hm]
  | Ru0 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    have hbody : ∀ a b : V, matchPair (mkR4 G u v a b a a) t0 t1 x01 = true →
        0 ≤ ∑ x2 : V, ∑ x3 : V,
          if (!((vcol G u v x2).beq .a) && !decide (G.Adj a x2)) && (!((vcol G u v x3).beq .a) && !decide (G.Adj a x3)) then
            25 * b2i (decide (G.Adj x2 x3)) - 4
          else 0 := fun a b hm => by
      simp only [matchPair, mkR4, Bool.and_eq_true] at hm
      have hnua : ¬ G.Adj u a := fun h => by
        have h1 : (vcol G u v a).beq .a = true := (vcol_eq_a_iff u v a).mpr h
        have h2 : vcol G u v a = t0 := (C3.beq_eq_true _ _).mp hm.1.1
        rw [h2, ht0] at h1; exact Bool.false_ne_true h1
      apply sum_dense_subset_nonneg G H.hn H.hH (fun z => !((vcol G u v z).beq .a) && !decide (G.Adj a z))
      have hcb := H.hCaseB u a hnua
      have hcomp : #(Finset.univ.filter (fun z : V => (!((vcol G u v z).beq .a) && !decide (G.Adj a z)) = true)) +
          (G.neighborSet u ∪ G.neighborSet a).ncard = n := by
        have h1 : (∑ z : V, b2i (!((vcol G u v z).beq .a) && !decide (G.Adj a z))) +
            (∑ z : V, b2i (decide (G.Adj u z) || decide (G.Adj a z))) = (n : ℤ) := by
          rw [← Finset.sum_add_distrib]
          trans ∑ _z : V, (1 : ℤ)
          · refine Finset.sum_congr rfl fun z _ => ?_
            have ha : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
            rw [ha]; cases decide (G.Adj u z) <;> cases decide (G.Adj a z) <;> rfl
          · simp [n]
        rw [sum_b2i_eq_card, sum_b2i_or_adj_ncard] at h1; omega
      omega
    have hfin := sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01 _ hbody
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : matchPair (ofVerts G u v f) t0 t1 x01 = true
    · simp only [if_pos hm, ofVerts, mkR4]
      simp only [Bool.and_assoc, mul_ite, mul_zero]
    · simp only [if_neg hm]
  | Rv0 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    have hbody : ∀ a b : V, matchPair (mkR4 G u v a b a a) t0 t1 x01 = true →
        0 ≤ ∑ x2 : V, ∑ x3 : V,
          if (!((vcol G u v x2).beq .b) && !decide (G.Adj a x2)) && (!((vcol G u v x3).beq .b) && !decide (G.Adj a x3)) then
            25 * b2i (decide (G.Adj x2 x3)) - 4
          else 0 := fun a b hm => by
      simp only [matchPair, mkR4, Bool.and_eq_true] at hm
      have hnva : ¬ G.Adj v a := fun h => by
        have h1 : (vcol G u v a).beq .b = true := (vcol_eq_b_iff H.hTF H.huv a).mpr h
        have h2 : vcol G u v a = t0 := (C3.beq_eq_true _ _).mp hm.1.1
        rw [h2, ht0] at h1; exact Bool.false_ne_true h1
      apply sum_dense_subset_nonneg G H.hn H.hH (fun z => !((vcol G u v z).beq .b) && !decide (G.Adj a z))
      have hcb := H.hCaseB v a hnva
      have hcomp : #(Finset.univ.filter (fun z : V => (!((vcol G u v z).beq .b) && !decide (G.Adj a z)) = true)) +
          (G.neighborSet v ∪ G.neighborSet a).ncard = n := by
        have h1 : (∑ z : V, b2i (!((vcol G u v z).beq .b) && !decide (G.Adj a z))) +
            (∑ z : V, b2i (decide (G.Adj v z) || decide (G.Adj a z))) = (n : ℤ) := by
          rw [← Finset.sum_add_distrib]
          trans ∑ _z : V, (1 : ℤ)
          · refine Finset.sum_congr rfl fun z _ => ?_
            have hb : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
            rw [hb]; cases decide (G.Adj v z) <;> cases decide (G.Adj a z) <;> rfl
          · simp [n]
        rw [sum_b2i_eq_card, sum_b2i_or_adj_ncard] at h1; omega
      omega
    have hfin := sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01 _ hbody
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : matchPair (ofVerts G u v f) t0 t1 x01 = true
    · simp only [if_pos hm, ofVerts, mkR4]
      simp only [Bool.and_assoc, mul_ite, mul_zero]
    · simp only [if_neg hm]
  | VNa_0 c t0 t1 x01 =>
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 x01 _ fun a _ _ =>
      sum_VNa_aux G H.hTF H.hα H.hVNa a (fun z => decide (G.Adj a z)) (fun z => decide_eq_true_iff)
  | VNa_u c t0 t1 x01 =>
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 x01 _ fun _ _ _ =>
      sum_VNa_aux G H.hTF H.hα H.hVNa u (fun z => (vcol G u v z).beq .a) (vcol_eq_a_iff u v)
  | comp_0 c t0 t1 x01 =>
    have hfin := sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 x01 _ fun a _ _ =>
      sum_comp_aux G H.hn H.hTF H.hH H.hα a (fun z => decide (G.Adj a z)) (fun z => decide_eq_true_iff)
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : matchPair (ofVerts G u v f) t0 t1 x01 = true
    · have hm' := hm
      dsimp only [ofVerts, mkR4] at hm'
      simp only [if_pos hm, if_pos hm', ofVerts, mkR4, mul_ite, mul_zero]
      erw [if_pos hm]
      rfl
    · simp only [if_neg hm]
  | comp_A c t0 t1 x01 =>
    have hfin := sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 x01 _ fun _ _ _ =>
      sum_comp_aux G H.hn H.hTF H.hH H.hα u (fun z => (vcol G u v z).beq .a) (vcol_eq_a_iff u v)
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases hm : matchPair (ofVerts G u v f) t0 t1 x01 = true
    · have hm' := hm
      dsimp only [ofVerts, mkR4] at hm'
      simp only [if_pos hm, if_pos hm', ofVerts, mkR4, mul_ite, mul_zero]
      erw [if_pos hm]
      rfl
    · simp only [if_neg hm]
  | eqAB_uv c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01 _ fun _ _ _ =>
      sum_eqAB_aux G H.hTF H.hn H.hH u v H.huv hm.2.1
        (fun z => (vcol G u v z).beq .a) (fun z => (vcol G u v z).beq .b) (fun z => !((vcol G u v z).beq .r))
        (vcol_eq_a_iff u v) (vcol_eq_b_iff H.hTF H.huv) (vcol_ne_r_iff u v)
  | hcut_uv c t0 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 _ fun _ _ =>
      sum_hcut_aux G H.hTF H.hH H.hα u v H.huv hm.2.1
        (fun z => (vcol G u v z).beq .a) (fun z => (vcol G u v z).beq .b)
        (vcol_eq_a_iff u v) (vcol_eq_b_iff H.hTF H.huv)
  | hcut_vu c t0 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 _ fun _ _ =>
      sum_hcut_aux G H.hTF H.hH H.hα v u H.huv.symm (by have := hm.2.1; omega)
        (fun z => (vcol G u v z).beq .b) (fun z => (vcol G u v z).beq .a)
        (vcol_eq_b_iff H.hTF H.huv) (vcol_eq_a_iff u v)
  | fcut_xR1_A c t0 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    have hR_le : 2 * #(Finset.univ.filter (fun z : V => (vcol G u v z).beq .r = true)) ≤ n := by omega
    have hfin := sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 _ fun _ _ =>
      sum_fcut_xR1_aux G H.hH (fun z => (vcol G u v z).beq .a) (fun z => (vcol G u v z).beq .r)
        (fun z => by cases vcol G u v z <;> rfl)
        (fun x y hx hy hxy => not_adj_of_cliqueFree_three H.hTF ((vcol_eq_a_iff u v x).mp hx) hxy ((vcol_eq_a_iff u v y).mp hy))
        hR_le (by omega)
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem, ofVerts, mkR4]
    by_cases h0 : (vcol G u v (f 0)).beq t0 = true
    · simp only [h0, ↓reduceIte]; cases (vcol G u v (f 1)).beq .r <;> simp
    · simp [h0]
  | fcut_xR1_B c t0 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    have hR_le : 2 * #(Finset.univ.filter (fun z : V => (vcol G u v z).beq .r = true)) ≤ n := by omega
    have hfin := sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 _ fun _ _ =>
      sum_fcut_xR1_aux G H.hH (fun z => (vcol G u v z).beq .b) (fun z => (vcol G u v z).beq .r)
        (fun z => by cases vcol G u v z <;> rfl)
        (fun x y hx hy hxy => not_adj_of_cliqueFree_three H.hTF ((vcol_eq_b_iff H.hTF H.huv x).mp hx) hxy ((vcol_eq_b_iff H.hTF H.huv y).mp hy))
        hR_le (by omega)
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem, ofVerts, mkR4]
    by_cases h0 : (vcol G u v (f 0)).beq t0 = true
    · simp only [h0, ↓reduceIte]; cases (vcol G u v (f 1)).beq .r <;> simp
    · simp [h0]
  | fcut_ARx c t0 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    have hR_le : 2 * #(Finset.univ.filter (fun z : V => (vcol G u v z).beq .r = true)) ≤ n := by omega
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
        rw [haeq, ht0] at h1; exact Bool.false_ne_true h1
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
                cases decide (G.Adj a z) <;> simp_all [C3.beq, b2i]
            · simp [n]
          rw [sum_b2i_eq_card, sum_b2i_eq_card, sum_b2i_or_adj_ncard] at h1; omega
        omega
    have hfin := sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 _ hbody
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases h0 : (ofVerts G u v f).c0.beq t0 = true
    · have h0' : (vcol G u v (f 0)).beq t0 = true := h0
      simp only [if_pos h0, if_pos h0', ofVerts, mkR4, Bool.and_assoc]
      rfl
    · simp only [if_neg h0]
  | fcut_BRx c t0 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    have hR_le : 2 * #(Finset.univ.filter (fun z : V => (vcol G u v z).beq .r = true)) ≤ n := by omega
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
        rw [haeq, ht0] at h1; exact Bool.false_ne_true h1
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
                cases decide (G.Adj a z) <;> simp_all [C3.beq, b2i]
            · simp [n]
          rw [sum_b2i_eq_card, sum_b2i_eq_card, sum_b2i_or_adj_ncard] at h1; omega
        omega
    have hfin := sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 _ hbody
    convert hfin using 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [evalLinItem]
    by_cases h0 : (ofVerts G u v f).c0.beq t0 = true
    · have h0' : (vcol G u v (f 0)).beq t0 = true := h0
      simp only [if_pos h0, if_pos h0', ofVerts, mkR4, Bool.and_assoc]
      rfl
    · simp only [if_neg h0]
  | idc_A c t0 =>
    exact sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hv) t0
      (fun _ x1 x2 x3 =>
        25 * (1 - 2 * b2i ((vcol G u v x1).beq .a)) * b2i (decide (G.Adj x2 x3)) -
          4 * b2i (!((vcol G u v x1).beq .a) && !((vcol G u v x2).beq .a))) fun _ _ => by
      have hind : G.IsIndepSet (G.neighborSet u) := fun x hx y hy _ hxy =>
        not_adj_of_common_nbr H.hTF hx hy hxy
      have hidc := indep_density_coupling G H.hn H.hH H.hα (G.neighborSet u) hind
      have hsum1 : (∑ x1 : V, (1 - 2 * b2i ((vcol G u v x1).beq .a))) = (n : ℤ) - 2 * ((G.neighborSet u).ncard : ℤ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_a]; simp [n]
      have hsum_not : (∑ z : V, b2i (!((vcol G u v z).beq .a))) = (n : ℤ) - ((G.neighborSet u).ncard : ℤ) := by
        have h1 : (∑ z : V, b2i (!((vcol G u v z).beq .a))) + (∑ z : V, b2i ((vcol G u v z).beq .a)) = (n : ℤ) := by
          rw [← Finset.sum_add_distrib]
          trans ∑ _z : V, (1 : ℤ)
          · refine Finset.sum_congr rfl fun z _ => ?_; cases (vcol G u v z).beq .a <;> rfl
          · simp [n]
        rw [sum_b2i_vcol_a] at h1; omega
      have hsplit : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
            (25 * (1 - 2 * b2i ((vcol G u v x1).beq .a)) * b2i (decide (G.Adj x2 x3)) -
             4 * b2i (!((vcol G u v x1).beq .a) && !((vcol G u v x2).beq .a)))) =
          50 * ((n : ℤ) - 2 * ((G.neighborSet u).ncard : ℤ)) * (G.edgeSet.ncard : ℤ) -
          4 * (n : ℤ) * ((n : ℤ) - ((G.neighborSet u).ncard : ℤ)) ^ 2 := by
        simp_rw [Finset.sum_sub_distrib]
        have ht1 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
              25 * (1 - 2 * b2i ((vcol G u v x1).beq .a)) * b2i (decide (G.Adj x2 x3))) =
            50 * ((n : ℤ) - 2 * ((G.neighborSet u).ncard : ℤ)) * (G.edgeSet.ncard : ℤ) := by
          have h1 : ∀ x1 : V, (∑ x2 : V, ∑ x3 : V,
                25 * (1 - 2 * b2i ((vcol G u v x1).beq .a)) * b2i (decide (G.Adj x2 x3))) =
              (25 * (1 - 2 * b2i ((vcol G u v x1).beq .a))) * (2 * (G.edgeSet.ncard : ℤ)) := fun x1 => by
            simp_rw [← Finset.mul_sum]; rw [sum_e_eq]
          simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, hsum1]; ring
        have ht2 : (∑ x1 : V, ∑ x2 : V, ∑ _x3 : V,
              4 * b2i (!((vcol G u v x1).beq .a) && !((vcol G u v x2).beq .a))) =
            4 * (n : ℤ) * ((n : ℤ) - ((G.neighborSet u).ncard : ℤ)) ^ 2 := by
          have hmul : ∀ x1 x2 : V, b2i (!((vcol G u v x1).beq .a) && !((vcol G u v x2).beq .a)) =
              b2i (!((vcol G u v x1).beq .a)) * b2i (!((vcol G u v x2).beq .a)) := fun x1 x2 => by
            cases (vcol G u v x1).beq .a <;> cases (vcol G u v x2).beq .a <;> rfl
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmul]
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum_not]
          ring
        rw [ht1, ht2]
      rw [hsplit]
      have hidc_z : 2 * (n : ℤ) * ((n : ℤ) - ((G.neighborSet u).ncard : ℤ)) ^ 2 <
          25 * ((n : ℤ) - 2 * ((G.neighborSet u).ncard : ℤ)) * (G.edgeSet.ncard : ℤ) := by
        have hs1 : ((n - (G.neighborSet u).ncard : ℕ) : ℤ) = (n : ℤ) - ((G.neighborSet u).ncard : ℤ) := by omega
        have hs2 : ((n - 2 * (G.neighborSet u).ncard : ℕ) : ℤ) = (n : ℤ) - 2 * ((G.neighborSet u).ncard : ℤ) := by omega
        have hcast : ((2 * n * (n - (G.neighborSet u).ncard) ^ 2 : ℕ) : ℤ) <
            ((25 * (n - 2 * (G.neighborSet u).ncard) * G.edgeSet.ncard : ℕ) : ℤ) := by exact_mod_cast hidc
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hs1, hs2] at hcast; exact hcast
      linarith
  | fcut_10R_A c =>
    rw [sum_fin4_eq]
    have hbody := sum_fcut_10R_aux G H.hH (fun z => (vcol G u v z).beq .a) (fun z => (vcol G u v z).beq .r)
      (fun z => by cases vcol G u v z <;> rfl)
      (fun x y hx hy hxy => not_adj_of_cliqueFree_three H.hTF ((vcol_eq_a_iff u v x).mp hx) hxy ((vcol_eq_a_iff u v y).mp hy))
      (by omega) (by omega)
    dsimp only [evalLinItem, mkR4]
    simp_rw [← Finset.mul_sum]
    exact mul_nonneg (zero_le_of_isNonnegInt hv) hbody
  | fcut_10R_B c =>
    rw [sum_fin4_eq]
    have hbody := sum_fcut_10R_aux G H.hH (fun z => (vcol G u v z).beq .b) (fun z => (vcol G u v z).beq .r)
      (fun z => by cases vcol G u v z <;> rfl)
      (fun x y hx hy hxy => not_adj_of_cliqueFree_three H.hTF ((vcol_eq_b_iff H.hTF H.huv x).mp hx) hxy ((vcol_eq_b_iff H.hTF H.huv y).mp hy))
      (by omega) (by omega)
    dsimp only [evalLinItem, mkR4]
    simp_rw [← Finset.mul_sum]
    exact mul_nonneg (zero_le_of_isNonnegInt hv) hbody
  | cut1v_u c =>
    rw [sum_fin4_eq]
    have hcardNotA : #(Finset.univ.filter (fun z : V => (!((vcol G u v z).beq .a)) = true)) +
        (G.neighborSet u).ncard = n := by
      have h1 : (∑ z : V, b2i (!((vcol G u v z).beq .a))) + (∑ z : V, b2i ((vcol G u v z).beq .a)) = (n : ℤ) := by
        rw [← Finset.sum_add_distrib]
        trans ∑ _z : V, (1 : ℤ)
        · refine Finset.sum_congr rfl fun z _ => ?_; cases (vcol G u v z).beq .a <;> rfl
        · simp [n]
      rw [sum_b2i_eq_card, sum_b2i_vcol_a] at h1; omega
    have hbody := sum_fcut_10R_aux G H.hH (fun z => (vcol G u v z).beq .a) (fun z => !((vcol G u v z).beq .a))
      (fun z => by cases (vcol G u v z).beq .a <;> rfl)
      (fun x y hx hy hxy => not_adj_of_cliqueFree_three H.hTF ((vcol_eq_a_iff u v x).mp hx) hxy ((vcol_eq_a_iff u v y).mp hy))
      (by omega) (by omega)
    dsimp only [evalLinItem, mkR4]
    simp_rw [← Finset.mul_sum]
    exact mul_nonneg (zero_le_of_isNonnegInt hv) hbody
  | cut1v_v c =>
    rw [sum_fin4_eq]
    have hcardNotB : #(Finset.univ.filter (fun z : V => (!((vcol G u v z).beq .b)) = true)) +
        (G.neighborSet v).ncard = n := by
      have h1 : (∑ z : V, b2i (!((vcol G u v z).beq .b))) + (∑ z : V, b2i ((vcol G u v z).beq .b)) = (n : ℤ) := by
        rw [← Finset.sum_add_distrib]
        trans ∑ _z : V, (1 : ℤ)
        · refine Finset.sum_congr rfl fun z _ => ?_; cases (vcol G u v z).beq .b <;> rfl
        · simp [n]
      rw [sum_b2i_eq_card, sum_b2i_vcol_b G H.hTF H.huv] at h1; omega
    have hbody := sum_fcut_10R_aux G H.hH (fun z => (vcol G u v z).beq .b) (fun z => !((vcol G u v z).beq .b))
      (fun z => by cases (vcol G u v z).beq .b <;> rfl)
      (fun x y hx hy hxy => not_adj_of_cliqueFree_three H.hTF ((vcol_eq_b_iff H.hTF H.huv x).mp hx) hxy ((vcol_eq_b_iff H.hTF H.huv y).mp hy))
      (by omega) (by omega)
    dsimp only [evalLinItem, mkR4]
    simp_rw [← Finset.mul_sum]
    exact mul_nonneg (zero_le_of_isNonnegInt hv) hbody

private lemma sum_sosItem_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (cfg : CertCfg) (H : CertHyp G u v cfg)
    (s : SosItem) (hv : sosValid cfg s = true) :
    0 ≤ ∑ f : Fin 4 → V, evalSosItem s (ofVerts G u v f) := by
  set n := Fintype.card V
  cases s with
  | q0v c w =>
    rw [sum_fin4_eq]
    dsimp only [evalSosItem, mkR4]
    have hfac : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          c * evalV16 w (vcol G u v x0) (vcol G u v x1) (decide (G.Adj x0 x1)) *
              evalV16 w (vcol G u v x2) (vcol G u v x3) (decide (G.Adj x2 x3))) =
        c * (∑ x0 : V, ∑ x1 : V, evalV16 w (vcol G u v x0) (vcol G u v x1) (decide (G.Adj x0 x1))) ^ 2 := by
      have h1 : ∀ x0 x1 : V, (∑ x2 : V, ∑ x3 : V,
            c * evalV16 w (vcol G u v x0) (vcol G u v x1) (decide (G.Adj x0 x1)) *
                evalV16 w (vcol G u v x2) (vcol G u v x3) (decide (G.Adj x2 x3))) =
          (c * evalV16 w (vcol G u v x0) (vcol G u v x1) (decide (G.Adj x0 x1))) *
            (∑ x2 : V, ∑ x3 : V, evalV16 w (vcol G u v x2) (vcol G u v x3) (decide (G.Adj x2 x3))) := fun x0 x1 => by
        simp_rw [← Finset.mul_sum]
      simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hfac]
    exact mul_nonneg (zero_le_of_isNonnegInt hv) (sq_nonneg _)
  | q2v c t0 t1 x01 w =>
    simp only [evalSosItem, mul_assoc]
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 x01
      (fun a b x2 x3 =>
        evalV12 w (vcol G u v x2) (decide (G.Adj a x2)) (decide (G.Adj b x2)) *
          evalV12 w (vcol G u v x3) (decide (G.Adj a x3)) (decide (G.Adj b x3))) fun a b _ => by
      have hfac : (∑ x2 : V, ∑ x3 : V,
            evalV12 w (vcol G u v x2) (decide (G.Adj a x2)) (decide (G.Adj b x2)) *
            evalV12 w (vcol G u v x3) (decide (G.Adj a x3)) (decide (G.Adj b x3))) =
          (∑ x2 : V, evalV12 w (vcol G u v x2) (decide (G.Adj a x2)) (decide (G.Adj b x2))) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      rw [hfac]; exact sq_nonneg _
  | q1w_d0 c t0 num den w =>
    simp only [sosValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => cfg.degHiNum - cfg.degHiDen * b2i (decide (G.Adj a z))) fun a _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_adj]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [H.hdegHi a]
  | q1w_cbu0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => 1 - 2 * b2i ((vcol G u v z).beq .a || decide (G.Adj a z))) fun a ha => by
      have hnua : ¬ G.Adj u a := fun h => by
        have h1 : (vcol G u v a).beq .a = true := (vcol_eq_a_iff u v a).mpr h
        have h2 : vcol G u v a = t0 := (C3.beq_eq_true _ _).mp ha
        rw [h2, ht0] at h1; exact Bool.false_ne_true h1
      have hpeq : ∀ z : V, ((vcol G u v z).beq .a || decide (G.Adj a z)) = (decide (G.Adj u z) || decide (G.Adj a z)) := fun z => by
        have h' : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
        rw [h']
      simp_rw [hpeq]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_ncard]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have := H.hCaseB u a hnua; omega
  | q1w_cbv0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, ht0⟩ := hv
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => 1 - 2 * b2i ((vcol G u v z).beq .b || decide (G.Adj a z))) fun a ha => by
      have hnva : ¬ G.Adj v a := fun h => by
        have h1 : (vcol G u v a).beq .b = true := (vcol_eq_b_iff H.hTF H.huv a).mpr h
        have h2 : vcol G u v a = t0 := (C3.beq_eq_true _ _).mp ha
        rw [h2, ht0] at h1; exact Bool.false_ne_true h1
      have hpeq : ∀ z : V, ((vcol G u v z).beq .b || decide (G.Adj a z)) = (decide (G.Adj v z) || decide (G.Adj a z)) := fun z => by
        have h' : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
        rw [h']
      simp_rw [hpeq]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_ncard]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have := H.hCaseB v a hnva; omega
  | q1w_heuv c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun _ z => if !((vcol G u v z).beq .r) then 1 else -1) fun _ _ => by
      have hite : ∀ z : V, (if !((vcol G u v z).beq .r) then (1 : ℤ) else -1) = 2 * b2i (!((vcol G u v z).beq .r)) - 1 :=
        fun z => by cases (vcol G u v z).beq .r <;> rfl
      simp_rw [hite, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_ne_r G H.hTF H.huv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; omega
  | q1w_dudv c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun _ z => b2i ((vcol G u v z).beq .b) - b2i ((vcol G u v z).beq .a)) fun _ _ => by
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_vcol_a]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.1)
  | q1w_maxeu0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => b2i ((vcol G u v z).beq .b) - b2i (decide (G.Adj a z))) fun a ha => by
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp (by rw [← (C3.beq_eq_true _ _).mp ht0]; exact ha)
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_adj]
      have := hm.2.2 u a hua; omega
  | q1w_maxev0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => b2i ((vcol G u v z).beq .a) - b2i (decide (G.Adj a z))) fun a ha => by
      have hva : G.Adj v a := (vcol_eq_b_iff H.hTF H.huv a).mp (by rw [← (C3.beq_eq_true _ _).mp ht0]; exact ha)
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_a, sum_b2i_adj]
      have := hm.2.2 v a hva; omega
  | q1w_maxdeg0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => b2i ((vcol G u v z).beq .a) - b2i (decide (G.Adj a z))) fun a _ => by
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_a, sum_b2i_adj]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.2.1 a)
  | q1w_du14 c t0 w =>
    simp only [sosValid, Bool.and_eq_true] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun _ z => 4 * b2i ((vcol G u v z).beq .a) - 1) fun _ _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_a]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; omega
  | q1w_maxnbr c t0 w =>
    simp only [sosValid, Bool.and_eq_true] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => b2i ((vcol G u v z).beq .b) - b2i (decide (G.Adj a z))) fun a ha => by
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp (by rw [← (C3.beq_eq_true _ _).mp ht0]; exact ha)
      rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_adj]
      exact Int.sub_nonneg.mpr (by exact_mod_cast hm.2.2 a hua)
  | q1w_abuv c t0 num den w =>
    simp only [sosValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun _ z => cfg.abHiNum - cfg.abHiDen * b2i (!((vcol G u v z).beq .r))) fun _ _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_ne_r G H.hTF H.huv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.habHi u v H.huv]
  | q1w_abu0 c t0 num den w =>
    simp only [sosValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨hc, ht0⟩, rfl⟩, rfl⟩ := hv
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => cfg.abHiNum - cfg.abHiDen * b2i ((vcol G u v z).beq .a || decide (G.Adj a z))) fun a ha => by
      have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp (by rw [← (C3.beq_eq_true _ _).mp ht0]; exact ha)
      have hpeq : ∀ z : V, ((vcol G u v z).beq .a || decide (G.Adj a z)) = (decide (G.Adj u z) || decide (G.Adj a z)) := fun z => by
        have h' : (vcol G u v z).beq .a = decide (G.Adj u z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
        rw [h']
      simp_rw [hpeq]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_of_adj G H.hTF hua]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.habHi u a hua]
  | q1w_abv0 c t0 num den w =>
    simp only [sosValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨hc, ht0⟩, rfl⟩, rfl⟩ := hv
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w (fun a z => cfg.abHiNum - cfg.abHiDen * b2i ((vcol G u v z).beq .b || decide (G.Adj a z))) fun a ha => by
      have hva : G.Adj v a := (vcol_eq_b_iff H.hTF H.huv a).mp (by rw [← (C3.beq_eq_true _ _).mp ht0]; exact ha)
      have hpeq : ∀ z : V, ((vcol G u v z).beq .b || decide (G.Adj a z)) = (decide (G.Adj v z) || decide (G.Adj a z)) := fun z => by
        have h' : (vcol G u v z).beq .b = decide (G.Adj v z) := Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
        rw [h']
      simp_rw [hpeq]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_of_adj G H.hTF hva]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.habHi v a hva]
  | q0w_compA c w =>
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hv) w
      (fun x2 x3 => if !((vcol G u v x2).beq .a) && !((vcol G u v x3).beq .a) then 25 * b2i (decide (G.Adj x2 x3)) - 4 else 0)
      (sum_comp_aux G H.hn H.hTF H.hH H.hα u (fun z => (vcol G u v z).beq .a) (vcol_eq_a_iff u v))
  | q0w_compB c w =>
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hv) w
      (fun x2 x3 => if !((vcol G u v x2).beq .b) && !((vcol G u v x3).beq .b) then 25 * b2i (decide (G.Adj x2 x3)) - 4 else 0)
      (sum_comp_aux G H.hn H.hTF H.hH H.hα v (fun z => (vcol G u v z).beq .b) (vcol_eq_b_iff H.hTF H.huv))
  | q0w_VNau c w =>
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hv) w
      (fun x2 x3 => b2i (!((vcol G u v x2).beq .a)) * (1 - 2 * b2i ((vcol G u v x3).beq .a)) -
        2 * b2i (!((vcol G u v x2).beq .a) && !((vcol G u v x3).beq .a) && decide (G.Adj x2 x3)))
      (sum_VNa_aux G H.hTF H.hα H.hVNa u (fun z => (vcol G u v z).beq .a) (vcol_eq_a_iff u v))
  | q0w_VNav c w =>
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hv) w
      (fun x2 x3 => b2i (!((vcol G u v x2).beq .b)) * (1 - 2 * b2i ((vcol G u v x3).beq .b)) -
        2 * b2i (!((vcol G u v x2).beq .b) && !((vcol G u v x3).beq .b) && decide (G.Adj x2 x3)))
      (sum_VNa_aux G H.hTF H.hα H.hVNa v (fun z => (vcol G u v z).beq .b) (vcol_eq_b_iff H.hTF H.huv))
  | q0w_eqAB c w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hc) w
      (fun x2 x3 => 25 * b2i ((vcol G u v x2).beq .a && (vcol G u v x3).beq .b && decide (G.Adj x2 x3)) -
        2 * b2i (!((vcol G u v x2).beq .r) && !((vcol G u v x3).beq .r)))
      (sum_eqAB_aux G H.hTF H.hn H.hH u v H.huv hm.2.1
        (fun z => (vcol G u v z).beq .a) (fun z => (vcol G u v z).beq .b) (fun z => !((vcol G u v z).beq .r))
        (vcol_eq_a_iff u v) (vcol_eq_b_iff H.hTF H.huv) (vcol_ne_r_iff u v))
  | q0w_eub c num den w =>
    simp only [sosValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hc) w
      (fun x2 x3 => 2 * cfg.eHiNum - cfg.eHiDen * b2i (decide (G.Adj x2 x3))) (by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sum_e_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heHi])
  | q0w_elb c num den w =>
    simp only [sosValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hc) w
      (fun x2 x3 => cfg.eLoDen * b2i (decide (G.Adj x2 x3)) - 2 * cfg.eLoNum) (by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sum_e_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heLo])


/- ### Fast bucketed Int evaluator + deduplicated S_4 orbits + 2-chunk kernel check -/

private def fcut10RA_wt (c0 c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c0, c2, c3, e23 with
    | .r, .a, .r, true => match c1 with | .a => -200 | _ => 200
    | _, _, _, _ => 0
  let t2 : ℤ := match c2, c3, e23 with
    | .r, .r, true =>
      match c0, c1 with
      | .a, .a => 50 | .a, _ => -50 | _, .a => -50 | _, _ => 50
    | _, _, _ => 0
  let t3 : ℤ := match c0, c1 with | .r, .r => -8 | _, _ => 0
  Int.add (Int.add t1 t2) t3

private lemma fcut10RA_wt_eq (c0 c1 c2 c3 : C3) (e23 : Bool) :
    fcut10RA_wt c0 c1 c2 c3 e23 =
      200 * b2i (c2.beq .a && c3.beq .r && e23 && c0.beq .r) * (1 - 2 * b2i (c1.beq .a)) +
      50 * b2i (c2.beq .r && c3.beq .r && e23) * (1 - 2 * b2i (c0.beq .a)) * (1 - 2 * b2i (c1.beq .a)) -
      8 * b2i (c0.beq .r && c1.beq .r) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def fcut10RB_wt (c0 c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c0, c2, c3, e23 with
    | .r, .b, .r, true => match c1 with | .b => -200 | _ => 200
    | _, _, _, _ => 0
  let t2 : ℤ := match c2, c3, e23 with
    | .r, .r, true =>
      match c0, c1 with
      | .b, .b => 50 | .b, _ => -50 | _, .b => -50 | _, _ => 50
    | _, _, _ => 0
  let t3 : ℤ := match c0, c1 with | .r, .r => -8 | _, _ => 0
  Int.add (Int.add t1 t2) t3

private lemma fcut10RB_wt_eq (c0 c1 c2 c3 : C3) (e23 : Bool) :
    fcut10RB_wt c0 c1 c2 c3 e23 =
      200 * b2i (c2.beq .b && c3.beq .r && e23 && c0.beq .r) * (1 - 2 * b2i (c1.beq .b)) +
      50 * b2i (c2.beq .r && c3.beq .r && e23) * (1 - 2 * b2i (c0.beq .b)) * (1 - 2 * b2i (c1.beq .b)) -
      8 * b2i (c0.beq .r && c1.beq .r) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def cut1vu_wt (c0 c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c0, c2, c3, e23 with
    | .a, _, _, _ | _, _, .a, _ | _, _, _, false => 0
    | _, .a, _, true => match c1 with | .a => -200 | _ => 200
    | _, _, _, true => 0
  let t2 : ℤ := match c2, c3, e23 with
    | .a, _, _ | _, .a, _ | _, _, false => 0
    | _, _, true =>
      match c0, c1 with
      | .a, .a => 50 | .a, _ => -50 | _, .a => -50 | _, _ => 50
  let t3 : ℤ := match c0, c1 with | .a, _ | _, .a => 0 | _, _ => -8
  Int.add (Int.add t1 t2) t3

private lemma cut1vu_wt_eq (c0 c1 c2 c3 : C3) (e23 : Bool) :
    cut1vu_wt c0 c1 c2 c3 e23 =
      200 * b2i (c2.beq .a && !(c3.beq .a) && e23 && !(c0.beq .a)) * (1 - 2 * b2i (c1.beq .a)) +
      50 * b2i (!(c2.beq .a) && !(c3.beq .a) && e23) * (1 - 2 * b2i (c0.beq .a)) * (1 - 2 * b2i (c1.beq .a)) -
      8 * b2i (!(c0.beq .a) && !(c1.beq .a)) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def cut1vv_wt (c0 c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c0, c2, c3, e23 with
    | .b, _, _, _ | _, _, .b, _ | _, _, _, false => 0
    | _, .b, _, true => match c1 with | .b => -200 | _ => 200
    | _, _, _, true => 0
  let t2 : ℤ := match c2, c3, e23 with
    | .b, _, _ | _, .b, _ | _, _, false => 0
    | _, _, true =>
      match c0, c1 with
      | .b, .b => 50 | .b, _ => -50 | _, .b => -50 | _, _ => 50
  let t3 : ℤ := match c0, c1 with | .b, _ | _, .b => 0 | _, _ => -8
  Int.add (Int.add t1 t2) t3

private lemma cut1vv_wt_eq (c0 c1 c2 c3 : C3) (e23 : Bool) :
    cut1vv_wt c0 c1 c2 c3 e23 =
      200 * b2i (c2.beq .b && !(c3.beq .b) && e23 && !(c0.beq .b)) * (1 - 2 * b2i (c1.beq .b)) +
      50 * b2i (!(c2.beq .b) && !(c3.beq .b) && e23) * (1 - 2 * b2i (c0.beq .b)) * (1 - 2 * b2i (c1.beq .b)) -
      8 * b2i (!(c0.beq .b) && !(c1.beq .b)) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def matchTri3 (g : R4) (t2 : C3) (x02 x12 : Bool) : Bool :=
  g.c2.beq t2 && boolEq g.e02 x02 && boolEq g.e12 x12

private lemma matchPair_self (g : R4) : matchPair g g.c0 g.c1 g.e01 = true := by
  rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  cases c0 <;> cases c1 <;> cases e01 <;> rfl

private lemma matchTri_self (g : R4) (t2 : C3) (x02 x12 : Bool) :
    matchTri g g.c0 g.c1 t2 g.e01 x02 x12 = matchTri3 g t2 x02 x12 := by
  rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  cases c0 <;> cases c1 <;> cases e01 <;> simp [matchTri, matchTri3, C3.beq, boolEq]

private def addLinAnyFast (acc : ℤ) (l : LinItem) (g : R4) : ℤ :=
  match l with
  | .fcut_10R_A c =>
    let wt := fcut10RA_wt g.c0 g.c1 g.c2 g.c3 g.e23
    if wt == 0 then acc else Int.add acc (Int.mul c wt)
  | .fcut_10R_B c =>
    let wt := fcut10RB_wt g.c0 g.c1 g.c2 g.c3 g.e23
    if wt == 0 then acc else Int.add acc (Int.mul c wt)
  | .cut1v_u c =>
    let wt := cut1vu_wt g.c0 g.c1 g.c2 g.c3 g.e23
    if wt == 0 then acc else Int.add acc (Int.mul c wt)
  | .cut1v_v c =>
    let wt := cut1vv_wt g.c0 g.c1 g.c2 g.c3 g.e23
    if wt == 0 then acc else Int.add acc (Int.mul c wt)
  | l => Int.add acc (evalLinItem l g)

private lemma addLinAnyFast_eq (acc : ℤ) (l : LinItem) (g : R4) :
    addLinAnyFast acc l g = acc + evalLinItem l g := by
  have hIadd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hImul : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  cases l <;> dsimp only [addLinAnyFast, evalLinItem]
  case fcut_10R_A => rw [← fcut10RA_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  case fcut_10R_B => rw [← fcut10RB_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  case cut1v_u => rw [← cut1vu_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  case cut1v_v => rw [← cut1vv_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  all_goals rfl

private def hcutuv_wt (c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c2, c3, e23 with
    | .a, .b, true => match c1 with | .a => -25 | _ => 25
    | _, _, _ => 0
  let t2 : ℤ := match c3 with | .b => -1 | _ => 0
  Int.add t1 t2

private lemma hcutuv_wt_eq (c1 c2 c3 : C3) (e23 : Bool) :
    hcutuv_wt c1 c2 c3 e23 =
      25 * b2i (c2.beq .a && c3.beq .b && e23) * (1 - 2 * b2i (c1.beq .a)) - b2i (c3.beq .b) := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def hcutvu_wt (c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c2, c3, e23 with
    | .b, .a, true => match c1 with | .b => -25 | _ => 25
    | _, _, _ => 0
  let t2 : ℤ := match c3 with | .a => -1 | _ => 0
  Int.add t1 t2

private lemma hcutvu_wt_eq (c1 c2 c3 : C3) (e23 : Bool) :
    hcutvu_wt c1 c2 c3 e23 =
      25 * b2i (c2.beq .b && c3.beq .a && e23) * (1 - 2 * b2i (c1.beq .b)) - b2i (c3.beq .a) := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def fcutxR1A_wt (c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c2, c3, e23 with
    | .a, .r, true => match c1 with | .r => -50 | _ => 50
    | .r, .r, true => match c1 with | .a => 50 | _ => 0
    | _, _, _ => 0
  let t2 : ℤ := match c1 with | .a => -2 | _ => 0
  Int.add t1 t2

private lemma fcutxR1A_wt_eq (c1 c2 c3 : C3) (e23 : Bool) :
    fcutxR1A_wt c1 c2 c3 e23 =
      50 * b2i (c2.beq .a && c3.beq .r && e23) * (if !(c1.beq .r) then 1 else -1) +
      50 * b2i (c2.beq .r && c3.beq .r && e23 && c1.beq .a) -
      2 * b2i (c1.beq .a) := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def fcutxR1B_wt (c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c2, c3, e23 with
    | .b, .r, true => match c1 with | .r => -50 | _ => 50
    | .r, .r, true => match c1 with | .b => 50 | _ => 0
    | _, _, _ => 0
  let t2 : ℤ := match c1 with | .b => -2 | _ => 0
  Int.add t1 t2

private lemma fcutxR1B_wt_eq (c1 c2 c3 : C3) (e23 : Bool) :
    fcutxR1B_wt c1 c2 c3 e23 =
      50 * b2i (c2.beq .b && c3.beq .r && e23) * (if !(c1.beq .r) then 1 else -1) +
      50 * b2i (c2.beq .r && c3.beq .r && e23 && c1.beq .b) -
      2 * b2i (c1.beq .b) := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def fcutARx_wt (c1 c2 c3 : C3) (e01 e02 e03 e23 : Bool) : ℤ :=
  let t1 : ℤ := if !e02 && !e03 && e23 then
    match c2, c3 with
    | .a, .r => if c1.beq .r && !e01 then -50 else 50
    | .r, .r => if c1.beq .a && !e01 then 50 else 0
    | _, _ => 0
    else 0
  let t2 : ℤ := if c1.beq .a && !e01 then -2 else 0
  Int.add t1 t2

private lemma fcutARx_wt_eq (c1 c2 c3 : C3) (e01 e02 e03 e23 : Bool) :
    fcutARx_wt c1 c2 c3 e01 e02 e03 e23 =
      50 * b2i (c2.beq .a && !e02 && c3.beq .r && !e03 && e23) *
        (if c1.beq .r && !e01 then -1 else 1) +
      50 * b2i (c2.beq .r && !e02 && c3.beq .r && !e03 && e23 && c1.beq .a && !e01) -
      2 * b2i (c1.beq .a && !e01) := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases e01 <;> cases e02 <;> cases e03 <;> cases e23 <;> rfl

private def fcutBRx_wt (c1 c2 c3 : C3) (e01 e02 e03 e23 : Bool) : ℤ :=
  let t1 : ℤ := if !e02 && !e03 && e23 then
    match c2, c3 with
    | .b, .r => if c1.beq .r && !e01 then -50 else 50
    | .r, .r => if c1.beq .b && !e01 then 50 else 0
    | _, _ => 0
    else 0
  let t2 : ℤ := if c1.beq .b && !e01 then -2 else 0
  Int.add t1 t2

private lemma fcutBRx_wt_eq (c1 c2 c3 : C3) (e01 e02 e03 e23 : Bool) :
    fcutBRx_wt c1 c2 c3 e01 e02 e03 e23 =
      50 * b2i (c2.beq .b && !e02 && c3.beq .r && !e03 && e23) *
        (if c1.beq .r && !e01 then -1 else 1) +
      50 * b2i (c2.beq .r && !e02 && c3.beq .r && !e03 && e23 && c1.beq .b && !e01) -
      2 * b2i (c1.beq .b && !e01) := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases e01 <;> cases e02 <;> cases e03 <;> cases e23 <;> rfl

private def idcA_wt (c1 c2 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := if e23 then (match c1 with | .a => -25 | _ => 25) else 0
  let t2 : ℤ := match c1, c2 with | .a, _ | _, .a => 0 | _, _ => -4
  Int.add t1 t2

private lemma idcA_wt_eq (c1 c2 : C3) (e23 : Bool) :
    idcA_wt c1 c2 e23 =
      25 * (1 - 2 * b2i (c1.beq .a)) * b2i e23 - 4 * b2i (!(c1.beq .a) && !(c2.beq .a)) := by
  cases c1 <;> cases c2 <;> cases e23 <;> rfl

private def addLinC0Fast (acc : ℤ) (l : LinItem) (g : R4) : ℤ :=
  match l with
  | .hcut_uv c _ =>
    let wt := hcutuv_wt g.c1 g.c2 g.c3 g.e23
    if wt == 0 then acc else Int.add acc (Int.mul c wt)
  | .hcut_vu c _ =>
    let wt := hcutvu_wt g.c1 g.c2 g.c3 g.e23
    if wt == 0 then acc else Int.add acc (Int.mul c wt)
  | .fcut_xR1_A c _ =>
    let wt := fcutxR1A_wt g.c1 g.c2 g.c3 g.e23
    if wt == 0 then acc else Int.add acc (Int.mul c wt)
  | .fcut_xR1_B c _ =>
    let wt := fcutxR1B_wt g.c1 g.c2 g.c3 g.e23
    if wt == 0 then acc else Int.add acc (Int.mul c wt)
  | .fcut_ARx c _ =>
    let wt := fcutARx_wt g.c1 g.c2 g.c3 g.e01 g.e02 g.e03 g.e23
    if wt == 0 then acc else Int.add acc (Int.mul c wt)
  | .fcut_BRx c _ =>
    let wt := fcutBRx_wt g.c1 g.c2 g.c3 g.e01 g.e02 g.e03 g.e23
    if wt == 0 then acc else Int.add acc (Int.mul c wt)
  | .idc_A c _ =>
    let wt := idcA_wt g.c1 g.c2 g.e23
    if wt == 0 then acc else Int.add acc (Int.mul c wt)
  | l => Int.add acc (evalLinItem l g)

private def addLinPairFast (acc : ℤ) (l : LinItem) (g : R4) : ℤ :=
  match l with
  | .deg0_ub c _ _ t2 _ x02 x12 num den =>
    if matchTri3 g t2 x02 x12 then Int.add acc (Int.mul c (if g.e03 then Int.sub num den else num)) else acc
  | .degu_ub c _ _ t2 _ x02 x12 num den =>
    if matchTri3 g t2 x02 x12 then Int.add acc (Int.mul c (if g.c3.beq .a then Int.sub num den else num)) else acc
  | .degu_lb c _ _ t2 _ x02 x12 num den =>
    if matchTri3 g t2 x02 x12 then Int.add acc (Int.mul c (if g.c3.beq .a then Int.sub den num else Int.neg num)) else acc
  | .degv_ub c _ _ t2 _ x02 x12 num den =>
    if matchTri3 g t2 x02 x12 then Int.add acc (Int.mul c (if g.c3.beq .b then Int.sub num den else num)) else acc
  | .ab_ub_uv c _ _ t2 _ x02 x12 num den =>
    if matchTri3 g t2 x02 x12 then Int.add acc (Int.mul c (if !(g.c3.beq .r) then Int.sub num den else num)) else acc
  | .ab_ub_01 c _ _ t2 _ x02 x12 num den =>
    if matchTri3 g t2 x02 x12 then Int.add acc (Int.mul c (if g.e03 || g.e13 then Int.sub num den else num)) else acc
  | .ab_ub_u0 c _ _ t2 _ x02 x12 num den =>
    if matchTri3 g t2 x02 x12 then Int.add acc (Int.mul c (if g.c3.beq .a || g.e03 then Int.sub num den else num)) else acc
  | .ab_ub_v0 c _ _ t2 _ x02 x12 num den =>
    if matchTri3 g t2 x02 x12 then Int.add acc (Int.mul c (if g.c3.beq .b || g.e03 then Int.sub num den else num)) else acc
  | .ab_lb_uv c _ _ t2 _ x02 x12 num den =>
    if matchTri3 g t2 x02 x12 then Int.add acc (Int.mul c (if !(g.c3.beq .r) then Int.sub den num else Int.neg num)) else acc
  | .du_le_dv c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3 with | .b => Int.add acc c | .a => Int.sub acc c | .r => acc
    else acc
  | .he_uv c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3 with | .r => Int.sub acc c | _ => Int.add acc c
    else acc
  | .maxe_01 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match !(g.c3.beq .r), (g.e03 || g.e13) with
      | true, false => Int.add acc c | false, true => Int.sub acc c | _, _ => acc
    else acc
  | .maxe_u0 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3.beq .b, g.e03 with
      | true, false => Int.add acc c | false, true => Int.sub acc c | _, _ => acc
    else acc
  | .maxe_v0 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3.beq .a, g.e03 with
      | true, false => Int.add acc c | false, true => Int.sub acc c | _, _ => acc
    else acc
  | .du_gt_14 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3 with | .a => Int.add acc (Int.mul c 3) | _ => Int.sub acc c
    else acc
  | .maxdeg0 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3.beq .a, g.e03 with
      | true, false => Int.add acc c | false, true => Int.sub acc c | _, _ => acc
    else acc
  | .maxdegv c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3 with | .a => Int.add acc c | .b => Int.sub acc c | .r => acc
    else acc
  | .maxnbr c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3.beq .b, g.e03 with
      | true, false => Int.add acc c | false, true => Int.sub acc c | _, _ => acc
    else acc
  | .cb_u0 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      if g.c3.beq .a || g.e03 then Int.sub acc c else Int.add acc c
    else acc
  | .cb_v0 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      if g.c3.beq .b || g.e03 then Int.sub acc c else Int.add acc c
    else acc
  | .cb_01 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      if g.e03 || g.e13 then Int.sub acc c else Int.add acc c
    else acc
  | .e_ub c _ _ _ num den =>
    Int.add acc (Int.mul c (Int.sub (Int.mul 2 num) (if g.e23 then den else 0)))
  | .e_lb c _ _ _ num den =>
    Int.add acc (Int.mul c (Int.sub (if g.e23 then den else 0) (Int.mul 2 num)))
  | .eR_ub c _ _ _ num den =>
    Int.add acc (Int.mul c (Int.sub (Int.mul 2 num) (if g.c2.beq .r && g.c3.beq .r && g.e23 then den else 0)))
  | .eR_lb c _ _ _ num den =>
    Int.add acc (Int.mul c (Int.sub (if g.c2.beq .r && g.c3.beq .r && g.e23 then den else 0) (Int.mul 2 num)))
  | .R01 c _ _ _ =>
    if !g.e02 && !g.e12 && !g.e03 && !g.e13 then
      Int.add acc (Int.mul c (if g.e23 then 21 else -4))
    else acc
  | .Ru0 c _ _ _ =>
    if !(g.c2.beq .a) && !g.e02 && !(g.c3.beq .a) && !g.e03 then
      Int.add acc (Int.mul c (if g.e23 then 21 else -4))
    else acc
  | .Rv0 c _ _ _ =>
    if !(g.c2.beq .b) && !g.e02 && !(g.c3.beq .b) && !g.e03 then
      Int.add acc (Int.mul c (if g.e23 then 21 else -4))
    else acc
  | .VNa_0 c _ _ _ =>
    if g.e02 then acc
    else if g.e03 || g.e23 then Int.sub acc c
    else Int.add acc c
  | .VNa_u c _ _ _ =>
    match g.c2, g.c3, g.e23 with
    | .a, _, _ => acc
    | _, .a, _ => Int.sub acc c
    | _, _, true => Int.sub acc c
    | _, _, false => Int.add acc c
  | .comp_0 c _ _ _ =>
    if !g.e02 && !g.e03 then
      Int.add acc (Int.mul c (if g.e23 then 21 else -4))
    else acc
  | .comp_A c _ _ _ =>
    if !(g.c2.beq .a) && !(g.c3.beq .a) then
      Int.add acc (Int.mul c (if g.e23 then 21 else -4))
    else acc
  | .eqAB_uv c _ _ _ =>
    match g.c2, g.c3, g.e23 with
    | .a, .b, true => Int.add acc (Int.mul c 23)
    | .r, _, _ | _, .r, _ => acc
    | _, _, _ => Int.add acc (Int.mul c (-2))
  | l => Int.add acc (evalLinItem l g)

private def addSosAnyFast (acc : ℤ) (s : SosItem) (g : R4) : ℤ :=
  match s with
  | .q0v c w =>
    let a := evalV16 w g.c0 g.c1 g.e01
    let b := evalV16 w g.c2 g.c3 g.e23
    if a == 0 || b == 0 then acc else Int.add acc (Int.mul (Int.mul c a) b)
  | .q0w_compA c w =>
    match g.c2, g.c3, g.e23 with
    | .a, _, _ | _, .a, _ => acc
    | _, _, true => Int.add acc (Int.mul (Int.mul (Int.mul c 21) (evalV3 w g.c0)) (evalV3 w g.c1))
    | _, _, false => Int.add acc (Int.mul (Int.mul (Int.mul c (-4)) (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_compB c w =>
    match g.c2, g.c3, g.e23 with
    | .b, _, _ | _, .b, _ => acc
    | _, _, true => Int.add acc (Int.mul (Int.mul (Int.mul c 21) (evalV3 w g.c0)) (evalV3 w g.c1))
    | _, _, false => Int.add acc (Int.mul (Int.mul (Int.mul c (-4)) (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_VNau c w =>
    match g.c2, g.c3, g.e23 with
    | .a, _, _ => acc
    | _, .a, _ | _, _, true => Int.sub acc (Int.mul (Int.mul c (evalV3 w g.c0)) (evalV3 w g.c1))
    | _, _, false => Int.add acc (Int.mul (Int.mul c (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_VNav c w =>
    match g.c2, g.c3, g.e23 with
    | .b, _, _ => acc
    | _, .b, _ | _, _, true => Int.sub acc (Int.mul (Int.mul c (evalV3 w g.c0)) (evalV3 w g.c1))
    | _, _, false => Int.add acc (Int.mul (Int.mul c (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_eqAB c w =>
    match g.c2, g.c3, g.e23 with
    | .a, .b, true => Int.add acc (Int.mul (Int.mul (Int.mul c 23) (evalV3 w g.c0)) (evalV3 w g.c1))
    | .r, _, _ | _, .r, _ => acc
    | _, _, _ => Int.add acc (Int.mul (Int.mul (Int.mul c (-2)) (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_eub c num den w =>
    let fac := Int.sub (Int.mul 2 num) (if g.e23 then den else 0)
    Int.add acc (Int.mul (Int.mul (Int.mul c fac) (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_elb c num den w =>
    let fac := Int.sub (if g.e23 then den else 0) (Int.mul 2 num)
    Int.add acc (Int.mul (Int.mul (Int.mul c fac) (evalV3 w g.c0)) (evalV3 w g.c1))
  | s => Int.add acc (evalSosItem s g)

private def addSosC0Fast (acc : ℤ) (s : SosItem) (g : R4) : ℤ :=
  match s with
  | .q1w_d0 c _ num den w =>
    let fac := if g.e03 then Int.sub num den else num
    Int.add acc (Int.mul (Int.mul (Int.mul c fac) (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
  | .q1w_cbu0 c _ w =>
    let p := Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02)
    if g.c3.beq .a || g.e03 then Int.sub acc p else Int.add acc p
  | .q1w_cbv0 c _ w =>
    let p := Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02)
    if g.c3.beq .b || g.e03 then Int.sub acc p else Int.add acc p
  | .q1w_heuv c _ w =>
    let p := Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02)
    match g.c3 with | .r => Int.sub acc p | _ => Int.add acc p
  | .q1w_dudv c _ w =>
    match g.c3 with
    | .b => Int.add acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | .a => Int.sub acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | .r => acc
  | .q1w_maxeu0 c _ w =>
    match g.c3.beq .b, g.e03 with
    | true, false => Int.add acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | false, true => Int.sub acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | _, _ => acc
  | .q1w_maxev0 c _ w =>
    match g.c3.beq .a, g.e03 with
    | true, false => Int.add acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | false, true => Int.sub acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | _, _ => acc
  | .q1w_maxdeg0 c _ w =>
    match g.c3.beq .a, g.e03 with
    | true, false => Int.add acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | false, true => Int.sub acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | _, _ => acc
  | .q1w_du14 c _ w =>
    let p := Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02)
    match g.c3 with | .a => Int.add acc (Int.mul 3 p) | _ => Int.sub acc p
  | .q1w_maxnbr c _ w =>
    match g.c3.beq .b, g.e03 with
    | true, false => Int.add acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | false, true => Int.sub acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | _, _ => acc
  | .q1w_abuv c _ num den w =>
    let fac := if !(g.c3.beq .r) then Int.sub num den else num
    Int.add acc (Int.mul (Int.mul (Int.mul c fac) (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
  | .q1w_abu0 c _ num den w =>
    let fac := if g.c3.beq .a || g.e03 then Int.sub num den else num
    Int.add acc (Int.mul (Int.mul (Int.mul c fac) (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
  | .q1w_abv0 c _ num den w =>
    let fac := if g.c3.beq .b || g.e03 then Int.sub num den else num
    Int.add acc (Int.mul (Int.mul (Int.mul c fac) (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
  | s => Int.add acc (evalSosItem s g)

private def addSosPairFast (acc : ℤ) (s : SosItem) (g : R4) : ℤ :=
  match s with
  | .q2v c _ _ _ w =>
    let a := evalV12 w g.c2 g.e02 g.e12
    let b := evalV12 w g.c3 g.e03 g.e13
    if a == 0 || b == 0 then acc else Int.add acc (Int.mul (Int.mul c a) b)
  | s => Int.add acc (evalSosItem s g)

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

private lemma C3Buckets.mem_get {α : Type} {p : C3 → α → Bool} {cb : C3Buckets α}
    (hok : cb.ok p = true) (c0 : C3) {x : α} (hx : x ∈ cb.get c0) : p c0 x = true := by
  simp only [C3Buckets.ok, Bool.and_eq_true, List.all_eq_true] at hok
  cases c0
  · exact hok.1.1 x hx
  · exact hok.1.2 x hx
  · exact hok.2 x hx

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
  pb.aa0 ++ pb.ab0 ++ pb.ab1 ++ pb.ar0 ++ pb.ar1 ++ pb.ba0 ++ pb.ba1 ++ pb.bb0 ++
  pb.br0 ++ pb.br1 ++ pb.ra0 ++ pb.ra1 ++ pb.rb0 ++ pb.rb1 ++ pb.rr0 ++ pb.rr1

private def PairBuckets.ok {α : Type} (p : C3 → C3 → Bool → α → Bool) (pb : PairBuckets α) : Bool :=
  pb.aa0.all (p .a .a false) && pb.ab0.all (p .a .b false) && pb.ab1.all (p .a .b true) &&
  pb.ar0.all (p .a .r false) && pb.ar1.all (p .a .r true) && pb.ba0.all (p .b .a false) &&
  pb.ba1.all (p .b .a true) && pb.bb0.all (p .b .b false) && pb.br0.all (p .b .r false) &&
  pb.br1.all (p .b .r true) && pb.ra0.all (p .r .a false) && pb.ra1.all (p .r .a true) &&
  pb.rb0.all (p .r .b false) && pb.rb1.all (p .r .b true) && pb.rr0.all (p .r .r false) &&
  pb.rr1.all (p .r .r true)

private lemma PairBuckets.mem_get {α : Type} {p : C3 → C3 → Bool → α → Bool} {pb : PairBuckets α}
    (hok : pb.ok p = true) (c0 c1 : C3) (e01 : Bool) {x : α} (hx : x ∈ pb.get c0 c1 e01) :
    p c0 c1 e01 x = true := by
  simp only [PairBuckets.ok, Bool.and_eq_true, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  cases c0 <;> cases c1 <;> cases e01 <;> simp only [PairBuckets.get] at hx
  · exact h0 x hx
  · cases hx
  · exact h1 x hx
  · exact h2 x hx
  · exact h3 x hx
  · exact h4 x hx
  · exact h5 x hx
  · exact h6 x hx
  · exact h7 x hx
  · cases hx
  · exact h8 x hx
  · exact h9 x hx
  · exact h10 x hx
  · exact h11 x hx
  · exact h12 x hx
  · exact h13 x hx
  · exact h14 x hx
  · exact h15 x hx

private def linHasC0 (t0 : C3) : LinItem → Bool
  | .hcut_uv _ c0 | .hcut_vu _ c0 | .fcut_xR1_A _ c0 | .fcut_xR1_B _ c0
  | .fcut_ARx _ c0 | .fcut_BRx _ c0 | .idc_A _ c0 => c0.beq t0
  | _ => false

private lemma linHasC0_zero (t0 : C3) (l : LinItem) (g : R4)
    (h1 : linHasC0 t0 l = true) (h2 : g.c0.beq t0 = false) : evalLinItem l g = 0 := by
  cases l <;> dsimp only [linHasC0] at h1
  all_goals try (exact absurd h1 (by decide))
  all_goals
    have heq := (C3.beq_eq_true _ t0).mp h1
    subst heq
    simp [evalLinItem, h2]

private lemma addLinC0Fast_eq (acc : ℤ) (l : LinItem) (g : R4)
    (hc : linHasC0 g.c0 l = true) : addLinC0Fast acc l g = acc + evalLinItem l g := by
  have hIadd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hImul : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have hc0 : g.c0.beq g.c0 = true := by cases g.c0 <;> rfl
  cases l <;> dsimp only [linHasC0] at hc
  all_goals try (exact absurd hc (by decide))
  all_goals
    have heq := (C3.beq_eq_true _ g.c0).mp hc
    subst heq
    dsimp only [addLinC0Fast, evalLinItem]
    simp only [hc0, ite_true]
  case hcut_uv => rw [← hcutuv_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  case hcut_vu => rw [← hcutvu_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  case fcut_xR1_A => rw [← fcutxR1A_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  case fcut_xR1_B => rw [← fcutxR1B_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  case fcut_ARx => rw [← fcutARx_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  case fcut_BRx => rw [← fcutBRx_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  case idc_A => rw [← idcA_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]

private def linHasPair (t0 t1 : C3) (x01 : Bool) : LinItem → Bool
  | .deg0_ub _ a b _ e _ _ _ _ | .degu_ub _ a b _ e _ _ _ _ | .degu_lb _ a b _ e _ _ _ _
  | .degv_ub _ a b _ e _ _ _ _ | .ab_ub_uv _ a b _ e _ _ _ _ | .ab_ub_01 _ a b _ e _ _ _ _
  | .ab_ub_u0 _ a b _ e _ _ _ _ | .ab_ub_v0 _ a b _ e _ _ _ _ | .ab_lb_uv _ a b _ e _ _ _ _
  | .du_le_dv _ a b _ e _ _ | .he_uv _ a b _ e _ _ | .maxe_01 _ a b _ e _ _
  | .maxe_u0 _ a b _ e _ _ | .maxe_v0 _ a b _ e _ _ | .du_gt_14 _ a b _ e _ _
  | .maxdeg0 _ a b _ e _ _ | .maxdegv _ a b _ e _ _ | .maxnbr _ a b _ e _ _
  | .cb_u0 _ a b _ e _ _ | .cb_v0 _ a b _ e _ _ | .cb_01 _ a b _ e _ _
  | .e_ub _ a b e _ _ | .e_lb _ a b e _ _ | .eR_ub _ a b e _ _ | .eR_lb _ a b e _ _
  | .R01 _ a b e | .Ru0 _ a b e | .Rv0 _ a b e | .VNa_0 _ a b e | .VNa_u _ a b e
  | .comp_0 _ a b e | .comp_A _ a b e | .eqAB_uv _ a b e =>
    a.beq t0 && b.beq t1 && boolEq e x01
  | _ => false

private lemma matchTri_false_of_matchPair_false (g : R4) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
    (h : matchPair g t0 t1 x01 = false) : matchTri g t0 t1 t2 x01 x02 x12 = false := by
  simp only [matchTri, matchPair, Bool.and_eq_false_iff] at h ⊢
  tauto

private lemma linHasPair_zero (t0 t1 : C3) (x01 : Bool) (l : LinItem) (g : R4)
    (h1 : linHasPair t0 t1 x01 l = true) (h2 : matchPair g t0 t1 x01 = false) :
    evalLinItem l g = 0 := by
  cases l <;> dsimp only [linHasPair] at h1
  all_goals try (exact absurd h1 (by decide))
  all_goals
    simp only [Bool.and_eq_true, C3.beq_eq_true, boolEq_eq_true] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
    simp [evalLinItem, h2, matchTri_false_of_matchPair_false g _ _ _ _ _ _ h2]

private lemma addLinPairFast_eq (acc : ℤ) (l : LinItem) (g : R4)
    (hp : linHasPair g.c0 g.c1 g.e01 l = true) : addLinPairFast acc l g = acc + evalLinItem l g := by
  have hIadd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hIsub : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  have hImul : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have hIneg : ∀ a : ℤ, Int.neg a = -a := fun _ => rfl
  have hmp : matchPair g g.c0 g.c1 g.e01 = true := matchPair_self g
  cases l <;> dsimp only [linHasPair] at hp
  all_goals try (exact absurd hp (by decide))
  all_goals
    simp only [Bool.and_eq_true, C3.beq_eq_true, boolEq_eq_true] at hp
    rcases hp with ⟨⟨rfl, rfl⟩, rfl⟩
    dsimp only [addLinPairFast, evalLinItem]
  case deg0_ub => rw [matchTri_self]; cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, b2i] <;> ring
  case degu_ub => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case degu_lb => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, hIneg, C3.beq, b2i] <;> ring
  case degv_ub => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case ab_ub_uv => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case ab_ub_01 => rw [matchTri_self]; cases g.e03 <;> cases g.e13 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, b2i] <;> ring
  case ab_ub_u0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case ab_ub_v0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case ab_lb_uv => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, hIneg, C3.beq, b2i] <;> ring
  case du_le_dv => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case he_uv => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case maxe_01 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> cases g.e13 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case maxe_u0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case maxe_v0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case du_gt_14 => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case maxdeg0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case maxdegv => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case maxnbr => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case cb_u0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case cb_v0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case cb_01 => rw [matchTri_self]; cases g.e03 <;> cases g.e13 <;> split_ifs <;> simp_all [hIadd, hIsub, b2i] <;> ring
  case e_ub => simp only [hmp, ite_true]; cases g.e23 <;> simp [hIadd, hIsub, hImul, b2i] <;> ring
  case e_lb => simp only [hmp, ite_true]; cases g.e23 <;> simp [hIadd, hIsub, hImul, b2i] <;> ring
  case eR_ub => simp only [hmp, ite_true]; cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case eR_lb => simp only [hmp, ite_true]; cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case R01 => simp only [hmp, ite_true]; cases g.e23 <;> split_ifs <;> simp_all [hIadd, hImul, b2i] <;> ring
  case Ru0 => simp only [hmp, ite_true]; cases g.e23 <;> split_ifs <;> simp_all [hIadd, hImul, b2i] <;> ring
  case Rv0 => simp only [hmp, ite_true]; cases g.e23 <;> split_ifs <;> simp_all [hIadd, hImul, b2i] <;> ring
  case VNa_0 => simp only [hmp, ite_true]; cases g.e02 <;> cases g.e03 <;> cases g.e23 <;> simp [hIadd, hIsub, b2i] <;> ring
  case VNa_u => simp only [hmp, ite_true]; cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hIsub, C3.beq, b2i] <;> ring
  case comp_0 => simp only [hmp, ite_true]; cases g.e23 <;> split_ifs <;> simp_all [hIadd, hImul, b2i] <;> ring
  case comp_A => simp only [hmp, ite_true]; cases g.e23 <;> split_ifs <;> simp_all [hIadd, hImul, b2i] <;> ring
  case eqAB_uv => simp only [hmp, ite_true]; cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hImul, C3.beq, b2i] <;> ring

private lemma addSosAnyFast_eq (acc : ℤ) (s : SosItem) (g : R4) :
    addSosAnyFast acc s g = acc + evalSosItem s g := by
  have hIadd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hIsub : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  have hImul : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  cases s <;> dsimp only [addSosAnyFast, evalSosItem]
  case q0v =>
    split_ifs with h
    · simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h <;> simp [h]
    · simp [hIadd, hImul]
  case q0w_compA => cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hImul, C3.beq, b2i] <;> ring
  case q0w_compB => cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hImul, C3.beq, b2i] <;> ring
  case q0w_VNau => cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q0w_VNav => cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q0w_eqAB => cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hImul, C3.beq, b2i] <;> ring
  case q0w_eub => cases g.e23 <;> simp [hIadd, hIsub, hImul, b2i] <;> ring
  case q0w_elb => cases g.e23 <;> simp [hIadd, hIsub, hImul, b2i] <;> ring
  all_goals rfl

private def sosHasC0 (t0 : C3) : SosItem → Bool
  | .q1w_d0 _ c0 _ _ _ | .q1w_cbu0 _ c0 _ | .q1w_cbv0 _ c0 _ | .q1w_heuv _ c0 _
  | .q1w_dudv _ c0 _ | .q1w_maxeu0 _ c0 _ | .q1w_maxev0 _ c0 _ | .q1w_maxdeg0 _ c0 _
  | .q1w_du14 _ c0 _ | .q1w_maxnbr _ c0 _
  | .q1w_abuv _ c0 _ _ _ | .q1w_abu0 _ c0 _ _ _ | .q1w_abv0 _ c0 _ _ _ => c0.beq t0
  | _ => false

private lemma sosHasC0_zero (t0 : C3) (s : SosItem) (g : R4)
    (h1 : sosHasC0 t0 s = true) (h2 : g.c0.beq t0 = false) : evalSosItem s g = 0 := by
  cases s <;> dsimp only [sosHasC0] at h1
  all_goals try (exact absurd h1 (by decide))
  all_goals
    have heq := (C3.beq_eq_true _ t0).mp h1
    subst heq
    simp [evalSosItem, h2]

private lemma addSosC0Fast_eq (acc : ℤ) (s : SosItem) (g : R4)
    (hc : sosHasC0 g.c0 s = true) : addSosC0Fast acc s g = acc + evalSosItem s g := by
  have hIadd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hIsub : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  have hImul : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have hc0 : g.c0.beq g.c0 = true := by cases g.c0 <;> rfl
  cases s <;> dsimp only [sosHasC0] at hc
  all_goals try (exact absurd hc (by decide))
  all_goals
    have heq := (C3.beq_eq_true _ g.c0).mp hc
    subst heq
    dsimp only [addSosC0Fast, evalSosItem]
    simp only [hc0, ite_true]
  case q1w_d0 => cases g.e03 <;> simp [hIadd, hIsub, hImul, b2i] <;> ring
  case q1w_cbu0 => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_cbv0 => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_heuv => cases g.c3 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_dudv => cases g.c3 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_maxeu0 => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_maxev0 => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_maxdeg0 => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_du14 => cases g.c3 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_maxnbr => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_abuv => cases g.c3 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_abu0 => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_abv0 => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring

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

private lemma addSosPairFast_eq (acc : ℤ) (s : SosItem) (g : R4)
    (hp : sosHasPair g.c0 g.c1 g.e01 s = true) : addSosPairFast acc s g = acc + evalSosItem s g := by
  have hIadd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hImul : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  cases s <;> dsimp only [sosHasPair] at hp
  all_goals try (exact absurd hp (by decide))
  simp only [Bool.and_eq_true, C3.beq_eq_true, boolEq_eq_true] at hp
  rcases hp with ⟨⟨rfl, rfl⟩, rfl⟩
  dsimp only [addSosPairFast, evalSosItem]
  simp only [matchPair_self, ite_true]
  split_ifs with h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h <;> simp [h]
  · simp [hIadd, hImul]

private lemma foldl_add_zero {α : Type} (f : α → ℤ) (xs : List α) (a : ℤ)
    (h : ∀ x ∈ xs, f x = 0) : xs.foldl (fun acc x => acc + f x) a = a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h x List.mem_cons_self, add_zero]
    exact ih a (fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma foldl_step_eq {α : Type} (s1 s2 : ℤ → α → ℤ) (xs : List α) (a : ℤ)
    (h : ∀ acc x, x ∈ xs → s1 acc x = s2 acc x) :
    xs.foldl s1 a = xs.foldl s2 a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h a x List.mem_cons_self]
    exact ih _ (fun acc y hy => h acc y (List.mem_cons_of_mem x hy))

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

private def evalBucketsFast (b : CertBuckets) (g : R4) : ℤ :=
  let a0 := b.linAny.foldl (fun acc l => addLinAnyFast acc l g) 0
  let a1 := (b.linC0.get g.c0).foldl (fun acc l => addLinC0Fast acc l g) a0
  let a2 := (b.linPair.get g.c0 g.c1 g.e01).foldl (fun acc l => addLinPairFast acc l g) a1
  let a3 := b.sosAny.foldl (fun acc s => addSosAnyFast acc s g) a2
  let a4 := (b.sosC0.get g.c0).foldl (fun acc s => addSosC0Fast acc s g) a3
  (b.sosPair.get g.c0 g.c1 g.e01).foldl (fun acc s => addSosPairFast acc s g) a4

private lemma evalBucketsFast_eq (b : CertBuckets) (hok : b.ok = true) (g : R4) :
    evalBucketsFast b g = evalCert b.allLin b.allSos g := by
  simp only [CertBuckets.ok, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨hlc, hlp⟩, hsc⟩, hsp⟩
  dsimp only [evalBucketsFast, evalCert, CertBuckets.allLin, CertBuckets.allSos]
  rw [foldl_step_eq (fun acc s => addSosPairFast acc s g) (fun acc s => acc + evalSosItem s g) _ _
    (fun acc s hs => addSosPairFast_eq acc s g (PairBuckets.mem_get hsp g.c0 g.c1 g.e01 hs))]
  rw [foldl_step_eq (fun acc s => addSosC0Fast acc s g) (fun acc s => acc + evalSosItem s g) _ _
    (fun acc s hs => addSosC0Fast_eq acc s g (C3Buckets.mem_get hsc g.c0 hs))]
  rw [foldl_step_eq (fun acc s => addSosAnyFast acc s g) (fun acc s => acc + evalSosItem s g) _ _
    (fun acc s _ => addSosAnyFast_eq acc s g)]
  rw [foldl_step_eq (fun acc l => addLinPairFast acc l g) (fun acc l => acc + evalLinItem l g) _ _
    (fun acc l hl => addLinPairFast_eq acc l g (PairBuckets.mem_get hlp g.c0 g.c1 g.e01 hl))]
  rw [foldl_step_eq (fun acc l => addLinC0Fast acc l g) (fun acc l => acc + evalLinItem l g) _ _
    (fun acc l hl => addLinC0Fast_eq acc l g (C3Buckets.mem_get hlc g.c0 hl))]
  rw [foldl_step_eq (fun acc l => addLinAnyFast acc l g) (fun acc l => acc + evalLinItem l g) _ _
    (fun acc l _ => addLinAnyFast_eq acc l g)]
  simp only [List.foldl_append]
  rw [c3Buckets_foldl evalLinItem linHasC0 linHasC0_zero b.linC0 hlc g]
  rw [pairBuckets_foldl evalLinItem linHasPair linHasPair_zero b.linPair hlp g]
  rw [c3Buckets_foldl evalSosItem sosHasC0 sosHasC0_zero b.sosC0 hsc g]
  rw [pairBuckets_foldl evalSosItem sosHasPair sosHasPair_zero b.sosPair hsp g]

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
      have hsum := removeManyR4_sum F x k xs ys hr
      simp only [List.foldl_cons]
      rw [verifyOrbit_sum F rest ys _ h, hsum]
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

private theorem cert_refute {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (cfg : CertCfg) (H : CertHyp G u v cfg)
    (lin : List LinItem) (sos : List SosItem)
    (hvalid : certValid cfg lin sos = true)
    (hneg : allCanons.all (fun g => isNegInt (symEval (evalCert lin sos) g)) = true) : False := by
  simp only [certValid, Bool.and_eq_true] at hvalid
  have hlin : ∀ l ∈ lin, 0 ≤ ∑ f : Fin 4 → V, evalLinItem l (ofVerts G u v f) := fun l hl =>
    sum_linItem_nonneg G u v cfg H l (List.all_eq_true.mp hvalid.1 l hl)
  have hsos : ∀ s ∈ sos, 0 ≤ ∑ f : Fin 4 → V, evalSosItem s (ofVerts G u v f) := fun s hs =>
    sum_sosItem_nonneg G u v cfg H s (List.all_eq_true.mp hvalid.2 s hs)
  have hnonneg : 0 ≤ ∑ f : Fin 4 → V, evalCert lin sos (ofVerts G u v f) := by
    unfold evalCert
    exact sum_foldl_nonneg G u v evalSosItem sos
      (fun g => lin.foldl (fun acc l => acc + evalLinItem l g) 0)
      (sum_foldl_nonneg G u v evalLinItem lin (fun _ => 0) (by simp) hlin) hsos
  exact flagR4_refute G H.hTF H.hn u v H.huv (evalCert lin sos) hnonneg hneg

/- ## Section 4: Exact integer certificates C1..C12b -/

/- ## Section 4: Exact integer certificates C1..C12b -/

/-- Certificate `C1` (`C1_e_gt_197_2000`, mode `max_edge`, max_val = `-67410568`). -/
private abbrev cert_C1_cfg : CertCfg := ⟨false, 934, 10000, 197, 2000, 0, 1, 1, 1, 3, 8, 0, 1, 3, 8, 4, 5, 0, 1⟩
private def cert_C1_b : CertBuckets := {
  linAny := [.fcut_10R_A 4993819103,
   .fcut_10R_B 6446490534],
  linC0 := ⟨[.hcut_uv 8440681967 .a], [.hcut_vu 31059377491 .b], [.hcut_uv 13451248923 .r]⟩,
  linPair := ⟨[.du_le_dv 13854851599 .a .a .b false true true,
   .Rv0 3027848041 .a .a false,
   .R01 113027669 .a .a false,
   .e_ub 154431164 .a .a false 197 2000], [.he_uv 62282520821 .a .b .b false false false,
   .he_uv 75800182007 .a .b .b false true false,
   .he_uv 169306743156 .a .b .r false true true,
   .R01 756292171 .a .b false], [.du_le_dv 64504310712 .a .b .r true false true,
   .he_uv 30133650977 .a .b .r true false true,
   .he_uv 79946957393 .a .b .r true true false,
   .Rv0 182903324 .a .b true,
   .eqAB_uv 2313615056 .a .b true,
   .e_ub 191980447 .a .b true 197 2000], [.he_uv 19718764368 .a .r .r false true false,
   .he_uv 146579485113 .a .r .r false true true,
   .Rv0 2471802308 .a .r false,
   .R01 441858897 .a .r false,
   .eqAB_uv 12663230453 .a .r false,
   .e_ub 49140887 .a .r false 197 2000], [], [], [], [.he_uv 232532988226 .b .b .r false false true,
   .Ru0 65913685 .b .b false], [.he_uv 19219271786 .b .r .r false true false,
   .he_uv 356799315210 .b .r .r false true true,
   .R01 1436073178 .b .r false,
   .e_ub 78807225 .b .r false 197 2000], [.he_uv 4175461063 .b .r .r true true false,
   .eqAB_uv 30396968770 .b .r true,
   .e_ub 82766429 .b .r true 197 2000], [.Rv0 13120358610 .r .a false], [.comp_0 37976666 .r .a true,
   .Rv0 3791589506 .r .a true], [.Ru0 1225660761 .r .b false], [.Ru0 74338744 .r .b true,
   .Rv0 3563072677 .r .b true], [.R01 1033744108 .r .r false,
   .e_ub 183671843 .r .r false 197 2000], [.eqAB_uv 12022447844 .r .r true,
   .e_ub 122097342 .r .r true 197 2000]⟩,
  sosAny := [.q0w_eub 17226 197 2000 (v3 (-60) (-17) 56),
   .q0w_eqAB 14134761 (v3 33 (-60) 21),
   .q0w_eub 29875 197 2000 (v3 6 (-57) 60),
   .q0v 37744123 (v16 60 (-37) (-8) 2 45 (-37) (-8) 2 (-9) (-26) 2 45 (-9) (-26) (-1) 18),
   .q0w_compA 4353937 (v3 (-60) 13 25),
   .q0w_eqAB 6635356 (v3 (-47) (-35) 60),
   .q0v 98666329 (v16 (-60) 29 19 0 (-30) 29 19 (-13) 10 17 0 (-30) 10 17 4 (-22)),
   .q0w_compA 11055783 (v3 44 (-60) 7),
   .q0w_compB 3562526 (v3 (-45) (-60) 54),
   .q0w_eub 94128 197 2000 (v3 (-60) 50 (-1)),
   .q0v 44274850 (v16 56 (-60) (-4) (-7) 8 (-60) (-4) 43 (-12) 1 (-7) 8 (-12) 1 18 (-16)),
   .q0w_compA 5561409 (v3 (-60) (-9) 35),
   .q0w_eqAB 2306802 (v3 (-60) 55 (-31))],
  sosC0 := ⟨[.q1w_heuv 11333541 .a (v6 (-34) 0 17 (-21) 60 17),
   .q1w_cbv0 2915304 .a (v6 25 0 (-60) (-2) 16 (-46)),
   .q1w_dudv 2270865 .a (v6 60 0 (-31) (-39) 13 (-20)),
   .q1w_maxeu0 959421 .a (v6 29 0 (-3) (-60) 0 (-28)),
   .q1w_cbv0 38653809 .a (v6 9 0 4 21 (-20) 60),
   .q1w_heuv 72486526 .a (v6 (-42) 0 60 49 (-22) 33),
   .q1w_dudv 181486593 .a (v6 60 0 (-45) (-46) 21 (-28)),
   .q1w_dudv 64116740 .a (v6 (-60) 0 14 46 (-5) 32)], [.q1w_heuv 38705054 .b (v6 (-32) (-33) (-10) 0 25 60),
   .q1w_heuv 1487686 .b (v6 (-60) 53 (-1) 0 18 50),
   .q1w_dudv 57081967 .b (v6 60 48 (-28) 0 (-5) 8),
   .q1w_maxev0 6894918 .b (v6 27 20 (-60) 0 34 (-28)),
   .q1w_dudv 7157737 .b (v6 4 58 2 0 (-16) 60),
   .q1w_dudv 38097931 .b (v6 (-29) (-44) 15 0 8 (-60)),
   .q1w_maxev0 19525233 .b (v6 (-42) (-17) 60 0 (-24) 15)], [.q1w_heuv 7263935 .r (v6 22 (-60) 9 (-1) 0 (-28)),
   .q1w_heuv 42733552 .r (v6 6 (-11) 8 0 (-6) (-60)),
   .q1w_cbv0 147678523 .r (v6 1 14 60 54 (-36) (-11)),
   .q1w_heuv 24844996 .r (v6 (-33) 20 60 (-11) (-44) (-6)),
   .q1w_heuv 37249141 .r (v6 32 (-25) 3 (-14) (-20) (-60)),
   .q1w_cbv0 16668488 .r (v6 (-45) (-37) 35 60 (-14) 48),
   .q1w_heuv 24537044 .r (v6 14 8 (-60) (-9) 42 (-13)),
   .q1w_heuv 56259037 .r (v6 (-16) 4 (-13) (-2) 5 60),
   .q1w_dudv 31974166 .r (v6 (-50) (-27) (-47) (-44) 39 60),
   .q1w_dudv 23139758 .r (v6 (-24) 60 35 9 (-49) 51),
   .q1w_dudv 48466174 .r (v6 (-35) (-60) 41 (-3) 9 (-52)),
   .q1w_cbv0 13268314 .r (v6 (-60) 30 29 42 (-3) 48),
   .q1w_heuv 82340428 .r (v6 56 11 (-60) (-35) 26 (-37)),
   .q1w_heuv 1845268 .r (v6 31 31 38 15 (-60) (-60)),
   .q1w_cbu0 14600228 .r (v6 28 60 (-27) (-48) (-7) 21),
   .q1w_cbv0 4124595 .r (v6 (-60) 0 51 6 14 (-12)),
   .q1w_dudv 33548292 .r (v6 15 60 (-16) (-20) (-21) 55)]⟩,
  sosPair := ⟨[.q2v 830983 .a .a false (v12 23 0 0 0 (-35) (-3) (-3) 0 5 (-39) (-39) 60),
   .q2v 1033037 .a .a false (v12 9 0 0 0 27 18 18 (-60) (-21) 12 12 11),
   .q2v 4001241 .a .a false (v12 60 0 0 0 (-42) (-46) (-46) (-20) (-17) 11 11 41),
   .q2v 24220152 .a .a false (v12 0 0 0 0 0 (-7) 7 0 0 (-60) 60 0),
   .q2v 677534 .a .a false (v12 7 0 0 0 (-17) 51 51 (-60) (-13) 12 12 39),
   .q2v 144486 .a .a false (v12 56 0 0 0 (-60) 39 39 (-19) (-38) 40 40 38)], [.q2v 8391793 .a .b false (v12 (-4) 17 0 0 16 0 41 0 (-32) 15 0 60),
   .q2v 5607857 .a .b false (v12 23 (-11) 0 0 (-6) 0 (-60) 0 30 (-53) (-30) (-3)),
   .q2v 1838081 .a .b false (v12 (-28) (-23) 0 0 14 0 6 0 32 (-38) (-60) 34),
   .q2v 829161 .a .b false (v12 (-11) 23 0 0 10 0 48 0 (-30) 29 3 60)], [.q2v 7763208 .a .b true (v12 (-48) (-4) 0 0 60 0 6 0 (-21) 51 (-24) 0),
   .q2v 636813 .a .b true (v12 (-17) (-23) 0 0 60 0 36 0 (-37) 32 (-4) 0)], [.q2v 10000 .a .r false (v12 4 60 0 0 16 41 24 (-54) (-15) (-8) (-13) (-32)),
   .q2v 6851745 .a .r false (v12 (-25) 35 0 0 (-11) 15 25 (-18) (-8) 60 1 (-32)),
   .q2v 3561939 .a .r false (v12 (-3) 20 0 0 (-10) (-60) (-6) 59 7 3 21 (-35)),
   .q2v 6432522 .a .r false (v12 8 (-26) 0 0 (-10) 13 1 40 9 (-54) 12 60)], [.q2v 5165014 .a .r true (v12 (-60) 23 0 0 (-3) (-27) 55 0 34 9 (-54) 0),
   .q2v 25414062 .a .r true (v12 11 60 0 0 (-47) (-36) (-44) 0 6 38 2 0),
   .q2v 82260268 .a .r true (v12 51 3 0 0 (-29) (-28) (-18) 0 (-8) (-46) 60 0),
   .q2v 5099003 .a .r true (v12 58 58 0 0 (-60) 12 (-33) 0 (-31) 11 52 0)], [], [], [.q2v 2043346 .b .b false (v12 30 5 5 23 (-60) 0 0 0 42 (-27) (-27) 20),
   .q2v 25261 .b .b false (v12 0 28 (-28) 0 0 0 0 0 0 60 (-60) 0),
   .q2v 3706073 .b .b false (v12 0 36 (-36) 0 0 0 0 0 0 60 (-60) 0)], [.q2v 4222659 .b .r false (v12 (-21) (-13) (-16) 5 32 60 0 0 (-25) 0 22 9),
   .q2v 3892606 .b .r false (v12 4 30 1 60 5 (-4) 0 0 (-11) 1 (-26) 58),
   .q2v 1897730 .b .r false (v12 (-30) 28 16 (-25) 34 60 0 0 (-33) (-10) 29 41),
   .q2v 4762348 .b .r false (v12 22 (-28) (-5) 27 (-14) (-60) 0 0 38 (-52) (-48) 7),
   .q2v 1925285 .b .r false (v12 (-23) 3 9 (-9) 3 60 0 0 (-24) 53 32 (-28)),
   .q2v 1094714 .b .r false (v12 37 19 (-25) 29 (-33) (-60) 0 0 37 (-19) (-57) 10)], [.q2v 3001615 .b .r true (v12 22 (-8) (-20) 0 (-36) 36 0 0 17 32 (-60) 0),
   .q2v 6237261 .b .r true (v12 24 12 (-42) 0 (-24) 14 0 0 29 10 (-60) 0)], [], [], [], [], [.q2v 18413476 .r .r false (v12 0 (-39) 39 0 0 (-11) 11 0 0 (-60) 60 0),
   .q2v 901682 .r .r false (v12 21 22 22 (-1) (-1) (-60) (-60) (-4) 21 (-57) (-57) 56),
   .q2v 14284569 .r .r false (v12 0 (-40) 40 0 0 (-18) 18 0 0 (-60) 60 0),
   .q2v 1379765 .r .r false (v12 10 (-18) (-18) 9 7 (-11) (-11) 18 (-9) 28 28 (-60)),
   .q2v 4225568 .r .r false (v12 14 34 34 28 (-22) (-60) (-60) (-9) 7 11 11 (-3))], [.q2v 11459282 .r .r true (v12 0 60 (-60) 0 0 (-15) 15 0 0 39 (-39) 0),
   .q2v 4658678 .r .r true (v12 30 60 60 0 (-25) (-27) (-27) 0 (-52) 38 38 0),
   .q2v 19402349 .r .r true (v12 0 41 (-41) 0 0 16 (-16) 0 0 60 (-60) 0),
   .q2v 1852962 .r .r true (v12 0 (-52) 52 0 0 60 (-60) 0 0 40 (-40) 0),
   .q2v 1289820 .r .r true (v12 5 49 49 0 (-39) (-7) (-7) 0 (-56) 60 60 0),
   .q2v 22891767 .r .r true (v12 0 60 (-60) 0 0 6 (-6) 0 0 53 (-53) 0),
   .q2v 1245637 .r .r true (v12 (-37) (-47) (-47) 0 28 34 34 0 60 (-50) (-50) 0),
   .q2v 20996141 .r .r true (v12 0 60 (-60) 0 0 (-2) 2 0 0 60 (-60) 0)]⟩
}
private theorem cert_C1_bok : cert_C1_b.ok = true := by decide +kernel
private theorem cert_C1_valid : certValid cert_C1_cfg cert_C1_b.allLin cert_C1_b.allSos = true := by decide +kernel
private theorem cert_C1_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C1_b) orb)) = true := by decide +kernel
private theorem cert_C1_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C1_b) orb)) = true := by decide +kernel
private lemma cert_C1_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C1_b.allLin cert_C1_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C1_b cert_C1_bok (allCanonOrbits_all_of_2 _ cert_C1_n0 cert_C1_n1)

/-- Certificate `C2` (`C2_ab_lt_364_500`, mode `max_edge`, max_val = `-1098`). -/
private abbrev cert_C2_cfg : CertCfg := ⟨false, 197, 2000, 83, 500, 0, 1, 1, 1, 2, 5, 0, 1, 2, 5, 4, 5, 364, 500⟩
private def cert_C2_b : CertBuckets := {
  linAny := [.fcut_10R_A 14580,
   .fcut_10R_B 18058],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.degv_ub 40170 .a .a .a false false false 2 5,
   .ab_lb_uv 881 .a .a .a false false false 364 500,
   .degv_ub 160 .a .a .b false false false 2 5,
   .degv_ub 320 .a .a .b false false true 2 5,
   .degv_ub 160 .a .a .b false true true 2 5,
   .ab_lb_uv 881 .a .a .r false false false 364 500,
   .degv_ub 488192 .a .a .r false true true 2 5,
   .ab_lb_uv 1204 .a .a .r false true true 364 500,
   .Rv0 50072 .a .a false], [.du_le_dv 1042478 .a .b .r false false true,
   .ab_lb_uv 7005 .a .b .r false false true 364 500,
   .ab_lb_uv 4576 .a .b .r false true false 364 500,
   .ab_lb_uv 14535 .a .b .r false true true 364 500], [.du_le_dv 1042478 .a .b .r true false true,
   .ab_lb_uv 7005 .a .b .r true false true 364 500,
   .ab_lb_uv 4576 .a .b .r true true false 364 500], [.cb_v0 67794 .a .r .r false false false,
   .du_le_dv 933652 .a .r .r false false true,
   .ab_lb_uv 7962 .a .r .r false true false 364 500,
   .du_le_dv 928842 .a .r .r false true true,
   .ab_lb_uv 4580 .a .r .r false true true 364 500,
   .Rv0 11810 .a .r false], [.degv_ub 381480 .a .r .r true true false 2 5,
   .ab_lb_uv 8811 .a .r .r true true false 364 500,
   .Rv0 55684 .a .r true], [], [], [.du_le_dv 320 .b .b .b false false false,
   .ab_lb_uv 1641 .b .b .r false false false 364 500,
   .du_le_dv 568271 .b .b .r false false true,
   .du_le_dv 988708 .b .b .r false true true,
   .Ru0 100 .b .b false], [.cb_u0 107 .b .r .r false false false,
   .degv_ub 31248 .b .r .r false false true 2 5,
   .du_le_dv 1826121 .b .r .r false true false,
   .ab_lb_uv 7770 .b .r .r false true false 364 500,
   .ab_lb_uv 7007 .b .r .r false true true 364 500], [.du_le_dv 1826214 .b .r .r true true false,
   .ab_lb_uv 7772 .b .r .r true true false 364 500], [.cb_v0 568117 .r .a .a false false false,
   .cb_u0 784605 .r .a .a false true false,
   .cb_v0 568117 .r .a .a false true false,
   .cb_u0 197193 .r .a .b false false false,
   .cb_v0 644161 .r .a .b false false false,
   .cb_u0 197193 .r .a .b false false true,
   .cb_v0 644161 .r .a .b false false true,
   .cb_v0 536791 .r .a .b false true false,
   .cb_v0 536791 .r .a .b false true true,
   .cb_v0 240306 .r .a .r false false false,
   .cb_v0 1337152 .r .a .r false false true,
   .cb_u0 573485 .r .a .r false true false,
   .deg0_ub 146295 .r .a .r false true true 2 5], [.cb_u0 677235 .r .a .a true true false], [.cb_u0 311873 .r .b .b false false false,
   .cb_v0 534637 .r .b .b false false false,
   .cb_u0 1041684 .r .b .b false true false,
   .cb_v0 991048 .r .b .b false true false,
   .cb_u0 397350 .r .b .r false false false,
   .cb_v0 385442 .r .b .r false false false,
   .cb_u0 397350 .r .b .r false false true,
   .cb_v0 385442 .r .b .r false false true], [.cb_u0 729811 .r .b .b true true false,
   .cb_v0 259218 .r .b .b true true false], [.cb_v0 261020 .r .r .r false false false,
   .cb_u0 96613 .r .r .r false false true,
   .ab_lb_uv 1615 .r .r .r false false true 364 500,
   .du_le_dv 110187 .r .r .r false true true,
   .ab_lb_uv 6098 .r .r .r false true true 364 500], [.maxe_01 801947 .r .r .a true false true,
   .maxe_01 193225 .r .r .r true false false,
   .VNa_u 96613 .r .r true,
   .VNa_0 67794 .r .r true]⟩,
  sosAny := [],
  sosC0 := ⟨[], [], []⟩,
  sosPair := ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩
}
private theorem cert_C2_bok : cert_C2_b.ok = true := by decide +kernel
private theorem cert_C2_valid : certValid cert_C2_cfg cert_C2_b.allLin cert_C2_b.allSos = true := by decide +kernel
private theorem cert_C2_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C2_b) orb)) = true := by decide +kernel
private theorem cert_C2_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C2_b) orb)) = true := by decide +kernel
private lemma cert_C2_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C2_b.allLin cert_C2_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C2_b cert_C2_bok (allCanonOrbits_all_of_2 _ cert_C2_n0 cert_C2_n1)

/-- Certificate `C3` (`C3_e_lt_79_500`, mode `max_deg_max_nbr`, max_val = `-1964400`). -/
private abbrev cert_C3_cfg : CertCfg := ⟨true, 79, 500, 83, 500, 0, 1, 1, 1, 2, 5, 0, 1, 2, 5, 364, 500, 0, 1⟩
private def cert_C3_b : CertBuckets := {
  linAny := [],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.cb_01 5055404710 .a .a .r false false true,
   .maxnbr 1202762491 .a .a .r false true true,
   .R01 17925871 .a .a false,
   .e_lb 1724815 .a .a false 79 500], [.cb_01 3189331773 .a .b .a false false true,
   .cb_01 1988157855 .a .b .b false true false,
   .cb_v0 1181241544 .a .b .r false false true,
   .cb_v0 3165143560 .a .b .r false true false,
   .cb_v0 1872562670 .a .b .r false true true,
   .cb_01 10376416546 .a .b .r false true true], [.maxnbr 5789497883 .a .b .r true false true,
   .e_lb 4494927 .a .b true 79 500], [.cb_01 4047113674 .a .r .a false false true,
   .cb_01 82619755 .a .r .b false false true,
   .maxdegv 516200202 .a .r .r false false true,
   .cb_01 706358200 .a .r .r false true false,
   .cb_01 2218943033 .a .r .r false true true,
   .maxnbr 1037295 .a .r .r false true true,
   .R01 77563434 .a .r false], [.e_lb 12948544 .a .r true 79 500], [.cb_u0 1881894635 .b .a .r false false true,
   .cb_u0 3733843985 .b .a .r false true true], [.maxdeg0 3273397104 .b .a .r true false true,
   .Ru0 40217714 .b .a true], [.maxdegv 207866616 .b .b .b false false false,
   .cb_01 5639616006 .b .b .r false false true,
   .maxdegv 398337358 .b .b .r false true true,
   .e_lb 1784455 .b .b false 79 500], [.cb_01 657873160 .b .r .a false true true,
   .cb_01 4403191391 .b .r .b false false true,
   .cb_01 1968084285 .b .r .r false true false,
   .cb_01 1386024548 .b .r .r false true true,
   .R01 67383020 .b .r false,
   .e_lb 4427640 .b .r false 79 500], [.e_lb 18297191 .b .r true 79 500], [.cb_v0 51506140 .r .a .b false false true,
   .cb_v0 3690033710 .r .a .b false true false,
   .cb_u0 5694374708 .r .a .b false true true,
   .cb_u0 362059048 .r .a .r false false false,
   .cb_u0 290745319 .r .a .r false true false], [.cb_u0 4955804882 .r .a .b true false false,
   .cb_v0 4198099249 .r .a .b true false true,
   .cb_v0 184438083 .r .a .r true false false,
   .cb_v0 2657880708 .r .a .r true false true], [.cb_v0 957096449 .r .b .r false false false], [.cb_u0 5431253507 .r .b .r true false true], [.cb_01 37803073 .r .r .a false false true,
   .cb_u0 81401346 .r .r .r false false true,
   .cb_v0 34749653 .r .r .r false false true,
   .cb_u0 3420449735 .r .r .r false true false,
   .cb_v0 1397901248 .r .r .r false true false,
   .cb_u0 2529331362 .r .r .r false true true,
   .cb_v0 2716866762 .r .r .r false true true,
   .maxdegv 583223185 .r .r .r false true true,
   .e_lb 3008411 .r .r false 79 500], [.cb_v0 3210460900 .r .r .r true true false]⟩,
  sosAny := [.q0w_compB 209476 (v3 12 (-25) 10),
   .q0v 3393769 (v16 16 (-25) (-21) 13 5 (-25) (-21) 21 (-5) 3 13 5 (-5) 3 (-8) (-6)),
   .q0w_elb 4482 79 500 (v3 (-25) 25 0),
   .q0v 624557 (v16 (-12) 2 3 (-4) 7 2 3 6 5 (-5) (-4) 7 5 (-5) (-5) 25),
   .q0w_elb 14059 79 500 (v3 10 (-24) 25),
   .q0v 29734 (v16 3 (-13) 3 25 10 (-13) 3 (-16) (-15) 25 25 10 (-15) 25 (-21) 11),
   .q0v 793574 (v16 (-6) (-10) 1 (-5) 14 (-10) 1 0 9 4 (-5) 14 9 4 (-3) (-25)),
   .q0v 295146 (v16 (-23) 1 (-6) 10 (-3) 1 (-6) 8 25 (-20) 10 (-3) 25 (-20) 0 (-3)),
   .q0v 567049 (v16 (-25) 14 21 2 7 14 21 (-25) 8 14 2 7 8 14 (-17) 6),
   .q0w_elb 15357 79 500 (v3 (-14) (-3) 25),
   .q0v 316167 (v16 11 10 (-2) (-21) 5 10 (-2) 25 (-21) 9 (-21) 5 (-21) 9 (-2) (-19)),
   .q0v 661259 (v16 (-6) 12 1 11 (-3) 12 1 (-6) (-1) (-3) 11 (-3) (-1) (-3) (-3) (-25)),
   .q0w_compA 373553 (v3 (-25) 11 11)],
  sosC0 := ⟨[.q1w_maxnbr 3498847 .a (v6 12 0 (-21) 0 25 17),
   .q1w_maxnbr 6560264 .a (v6 (-8) 0 13 3 8 (-25)),
   .q1w_maxnbr 7414249 .a (v6 2 0 7 19 (-4) (-25)),
   .q1w_cbv0 2094046 .a (v6 (-9) 0 24 1 8 25),
   .q1w_maxdeg0 1193951 .a (v6 (-15) 0 12 25 18 (-22)),
   .q1w_maxnbr 2720625 .a (v6 2 0 15 (-16) (-12) (-25)),
   .q1w_abuv 23165 .a 364 500 (v6 10 0 (-25) (-24) 12 9),
   .q1w_abu0 2674 .a 364 500 (v6 (-25) 0 16 5 11 11),
   .q1w_maxdeg0 822047 .a (v6 14 0 (-5) (-25) (-10) (-4)),
   .q1w_maxnbr 12000368 .a (v6 12 0 (-21) (-25) 19 14),
   .q1w_abuv 5620 .a 364 500 (v6 (-4) 0 19 (-25) 19 (-15))], [.q1w_maxdeg0 372550 .b (v6 (-14) 7 9 0 (-15) 25),
   .q1w_maxdeg0 770898 .b (v6 (-16) 5 25 0 0 (-20)),
   .q1w_cbu0 2007677 .b (v6 8 0 (-7) 0 9 25),
   .q1w_maxdeg0 11742555 .b (v6 (-10) (-2) (-2) 0 5 25),
   .q1w_cbu0 4000216 .b (v6 25 1 (-7) 0 5 11),
   .q1w_maxdeg0 3728211 .b (v6 (-25) 6 20 0 2 0),
   .q1w_maxdeg0 5633401 .b (v6 (-5) (-21) 2 0 (-9) 25),
   .q1w_maxdeg0 1194757 .b (v6 (-2) 11 14 0 (-25) (-1)),
   .q1w_maxdeg0 5272843 .b (v6 (-20) (-25) 20 0 2 4),
   .q1w_abuv 15542 .b 364 500 (v6 (-1) 25 1 0 (-21) 4)], [.q1w_cbu0 3228784 .r (v6 0 (-25) 12 (-8) 9 1),
   .q1w_cbu0 701140 .r (v6 12 9 14 (-25) (-13) (-9)),
   .q1w_cbv0 1749973 .r (v6 19 (-4) (-9) (-10) (-7) 25),
   .q1w_cbv0 4450392 .r (v6 (-15) 1 (-2) 25 (-4) 20),
   .q1w_maxdeg0 6242972 .r (v6 2 (-14) 23 (-5) (-19) (-25)),
   .q1w_abuv 500 .r 364 500 (v6 24 (-14) 12 (-25) 1 (-7)),
   .q1w_cbu0 1849592 .r (v6 19 25 (-23) (-1) (-3) (-10)),
   .q1w_cbv0 2321126 .r (v6 25 13 (-18) 10 (-17) 11),
   .q1w_maxdeg0 581073 .r (v6 25 8 (-20) (-15) (-1) (-14)),
   .q1w_cbu0 1542745 .r (v6 12 (-23) (-21) (-3) 25 1),
   .q1w_cbu0 9922886 .r (v6 (-11) (-14) 11 12 4 (-25)),
   .q1w_maxdeg0 6343313 .r (v6 11 1 5 14 (-25) (-8)),
   .q1w_cbu0 2538842 .r (v6 25 3 (-24) (-17) 11 (-6)),
   .q1w_cbv0 1597545 .r (v6 (-25) 24 7 (-10) 15 6),
   .q1w_maxdeg0 5083525 .r (v6 6 6 14 0 (-23) (-25)),
   .q1w_abuv 10326 .r 364 500 (v6 (-25) 1 (-8) 15 7 16)]⟩,
  sosPair := ⟨[], [.q2v 6374060 .a .b false (v12 (-5) 14 0 0 (-11) 0 8 0 (-10) 11 25 (-3)),
   .q2v 1248599 .a .b false (v12 0 0 0 0 (-3) 0 3 0 (-1) (-25) 25 1)], [.q2v 9707451 .a .b true (v12 (-5) 8 0 0 15 0 (-8) 0 0 13 (-25) 0)], [.q2v 6364521 .a .r false (v12 (-2) 8 0 0 7 (-25) (-3) 11 (-5) (-5) (-3) 9),
   .q2v 1832305 .a .r false (v12 9 (-5) 0 0 (-12) 25 (-7) (-1) 1 2 (-3) 2)], [.q2v 6253392 .a .r true (v12 (-14) 15 0 0 12 9 6 0 12 14 (-25) 0),
   .q2v 3333346 .a .r true (v12 (-17) (-25) 0 0 22 9 21 0 2 (-11) 9 0),
   .q2v 2732008 .a .r true (v12 0 (-20) 0 0 16 (-11) 9 0 (-14) (-3) 25 0)], [], [], [.q2v 65843 .b .b false (v12 15 (-12) (-12) (-6) 3 0 0 0 7 3 3 (-25))], [.q2v 283580 .b .r false (v12 6 17 25 (-9) (-14) (-24) 0 0 9 (-20) 13 12),
   .q2v 5411644 .b .r false (v12 14 (-25) 8 7 (-13) 4 0 0 (-1) (-3) 4 6),
   .q2v 1205971 .b .r false (v12 (-14) 16 1 (-25) 9 (-14) 0 0 11 (-5) 1 23),
   .q2v 1730785 .b .r false (v12 (-19) 14 (-10) 0 9 14 0 0 (-7) 25 (-1) (-7))], [.q2v 5489523 .b .r true (v12 6 (-12) 4 0 7 (-16) 0 0 (-15) (-9) 25 0),
   .q2v 4120779 .b .r true (v12 (-12) (-4) (-3) 0 8 (-25) 0 0 2 (-8) 21 0)], [], [], [], [], [.q2v 1343107 .r .r false (v12 (-25) 25 25 (-24) 25 (-25) (-25) 25 0 0 0 0),
   .q2v 24328 .r .r false (v12 (-6) (-25) (-25) (-15) 9 15 15 (-3) 6 11 11 (-6)),
   .q2v 430980 .r .r false (v12 (-3) 13 13 (-18) 5 (-25) (-25) (-3) 7 13 13 11)], [.q2v 847222 .r .r true (v12 0 (-25) 25 0 0 25 (-25) 0 0 (-1) 1 0),
   .q2v 9974484 .r .r true (v12 0 17 (-17) 0 0 18 (-18) 0 0 25 (-25) 0),
   .q2v 6040939 .r .r true (v12 (-5) (-23) (-23) 0 4 0 0 0 25 (-1) (-1) 0),
   .q2v 127203 .r .r true (v12 0 25 (-25) 0 0 (-2) 2 0 0 (-1) 1 0),
   .q2v 3561543 .r .r true (v12 (-25) (-19) (-19) 0 20 3 3 0 16 8 8 0),
   .q2v 2604137 .r .r true (v12 0 14 (-14) 0 0 25 (-25) 0 0 (-9) 9 0),
   .q2v 3796920 .r .r true (v12 (-11) (-10) (-10) 0 13 (-14) (-14) 0 25 (-5) (-5) 0),
   .q2v 1670662 .r .r true (v12 0 18 (-18) 0 0 (-19) 19 0 0 (-25) 25 0)]⟩
}
private theorem cert_C3_bok : cert_C3_b.ok = true := by decide +kernel
private theorem cert_C3_valid : certValid cert_C3_cfg cert_C3_b.allLin cert_C3_b.allSos = true := by decide +kernel
private theorem cert_C3_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C3_b) orb)) = true := by decide +kernel
private theorem cert_C3_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C3_b) orb)) = true := by decide +kernel
private lemma cert_C3_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C3_b.allLin cert_C3_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C3_b cert_C3_bok (allCanonOrbits_all_of_2 _ cert_C3_n0 cert_C3_n1)

/-- Certificate `C4` (`C4_ab_lt_361_500`, mode `max_edge`, max_val = `-17559966`). -/
private abbrev cert_C4_cfg : CertCfg := ⟨false, 197, 2000, 79, 500, 0, 1, 1, 1, 2, 5, 0, 1, 2, 5, 364, 500, 361, 500⟩
private def cert_C4_b : CertBuckets := {
  linAny := [.fcut_10R_A 32168672,
   .fcut_10R_B 57166448],
  linC0 := ⟨[.hcut_vu 512643 .a], [], []⟩,
  linPair := ⟨[.du_le_dv 86955650 .a .a .b false false false,
   .ab_lb_uv 27061 .a .a .b false false false 361 500,
   .du_le_dv 90713942 .a .a .b false false true,
   .ab_ub_uv 25558 .a .a .b false true true 364 500,
   .ab_ub_u0 1694 .a .a .b false true true 364 500,
   .Rv0 30739565 .a .a false,
   .R01 4572 .a .a false], [.cb_01 104700 .a .b .a false false true,
   .du_le_dv 2956551 .a .b .b false false false,
   .ab_lb_uv 508191 .a .b .b false false false 361 500,
   .du_le_dv 3967684 .a .b .b false true false,
   .ab_lb_uv 1133971 .a .b .b false true false 361 500,
   .du_le_dv 26206535 .a .b .r false false false,
   .du_le_dv 41719950 .a .b .r false false true,
   .ab_lb_uv 18382664 .a .b .r false false true 361 500,
   .ab_lb_uv 10362576 .a .b .r false true false 361 500,
   .du_le_dv 263320982 .a .b .r false true true,
   .R01 25443 .a .b false,
   .eqAB_uv 343471 .a .b false], [.ab_lb_uv 624245 .a .b .b true true false 361 500,
   .ab_ub_uv 387794 .a .b .r true false false 364 500,
   .ab_lb_uv 18323285 .a .b .r true false true 361 500,
   .ab_lb_uv 10398593 .a .b .r true true false 361 500], [.du_le_dv 2423766449 .a .r .r false false true,
   .maxe_u0 57860498 .a .r .r false false true,
   .ab_lb_uv 18898502 .a .r .r false true false 361 500,
   .du_le_dv 4392705559 .a .r .r false true true,
   .ab_lb_uv 5349334 .a .r .r false true true 361 500], [.ab_lb_uv 19776927 .a .r .r true true false 361 500], [.Ru0 528219 .b .a false], [.cb_u0 1315295 .b .a .r true false false], [.ab_ub_uv 552257 .b .b .b false false false 364 500,
   .ab_ub_uv 1622826 .b .b .r false false false 364 500,
   .du_le_dv 999022372 .b .b .r false true true,
   .ab_lb_uv 39837 .b .b .r false true true 361 500], [.du_le_dv 3171863891 .b .r .r false true false,
   .ab_lb_uv 34654530 .b .r .r false true false 361 500,
   .R01 43689 .b .r false], [.maxe_01 4191506218 .b .r .r true false true,
   .du_le_dv 3111946270 .b .r .r true true false,
   .ab_lb_uv 34678217 .b .r .r true true false 361 500], [.cb_u0 764816821 .r .a .a false false false,
   .cb_v0 1251384290 .r .a .a false false false,
   .cb_v0 1811011786 .r .a .a false true false,
   .cb_u0 5811315 .r .a .b false false false,
   .cb_v0 656109 .r .a .b false false true,
   .cb_u0 30423360 .r .a .b false true false,
   .cb_u0 38627969 .r .a .b false true true,
   .cb_v0 1155686 .r .a .b false true true,
   .cb_u0 1416380888 .r .a .r false false false,
   .cb_v0 55904721 .r .a .r false false false,
   .cb_u0 1328078227 .r .a .r false false true,
   .cb_v0 45927382 .r .a .r false false true], [.cb_v0 513456219 .r .a .a true true false,
   .cb_v0 821572236 .r .a .b true false false,
   .cb_u0 66941163 .r .a .b true false true,
   .cb_v0 783278649 .r .a .b true false true,
   .cb_v0 3118969214 .r .a .r true false false,
   .cb_v0 3142105261 .r .a .r true false true,
   .deg0_ub 649034548 .r .a .r true true false 2 5], [.cb_u0 414232692 .r .b .b false false false,
   .cb_v0 206909833 .r .b .b false false false,
   .cb_u0 1645370111 .r .b .b false true false,
   .cb_u0 119675756 .r .b .r false false false,
   .cb_v0 1184816494 .r .b .r false false false,
   .cb_u0 143953978 .r .b .r false false true,
   .cb_v0 1220665239 .r .b .r false false true,
   .cb_v0 4153859413 .r .b .r false true false], [.cb_u0 1231225715 .r .b .b true true false,
   .cb_u0 3048282939 .r .b .r true false false,
   .cb_u0 3120958315 .r .b .r true false true,
   .deg0_ub 64939594 .r .b .r true true false 2 5,
   .cb_v0 1647977638 .r .b .r true true false], [.cb_01 5161626 .r .r .b false false true,
   .cb_u0 458613388 .r .r .r false false false,
   .cb_u0 390174652 .r .r .r false false true,
   .cb_v0 68514081 .r .r .r false false true,
   .cb_01 75346 .r .r .r false false true,
   .du_le_dv 1181274240 .r .r .r false false true,
   .ab_lb_uv 6073237 .r .r .r false false true 361 500,
   .cb_u0 458688734 .r .r .r false true true,
   .du_le_dv 3933015779 .r .r .r false true true,
   .ab_lb_uv 16969707 .r .r .r false true true 361 500], [.maxe_01 1047144056 .r .r .a true false true,
   .maxe_01 345090509 .r .r .b true false true,
   .ab_ub_01 1116458 .r .r .b true false true 364 500,
   .maxe_01 458688734 .r .r .r true false false]⟩,
  sosAny := [.q0v 96910 (v16 (-25) (-2) 3 0 (-9) (-2) 3 20 0 8 0 (-9) 0 8 0 0),
   .q0w_compB 12902 (v3 24 (-25) 18),
   .q0w_VNav 62223 (v3 (-25) 19 0),
   .q0w_VNav 585325 (v3 (-8) (-10) 25)],
  sosC0 := ⟨[.q1w_d0 1785 .a 2 5 (v6 (-12) 0 18 6 (-18) 25),
   .q1w_cbv0 1018 .a (v6 (-2) 0 15 (-25) (-16) 13),
   .q1w_abu0 291 .a 364 500 (v6 (-12) 0 22 22 (-25) 4)], [.q1w_cbu0 558152 .b (v6 9 11 8 0 (-25) (-25)),
   .q1w_abv0 5 .b 364 500 (v6 7 24 (-14) 0 25 (-17))], [.q1w_heuv 5891810 .r (v6 (-1) (-25) (-1) 24 (-1) 0),
   .q1w_heuv 880531 .r (v6 9 (-25) 9 (-25) 10 0),
   .q1w_abuv 42859 .r 364 500 (v6 0 25 0 (-25) 0 0)]⟩,
  sosPair := ⟨[.q2v 323672 .a .a false (v12 (-8) 0 0 0 (-10) (-10) (-10) (-10) 25 25 25 25)], [.q2v 1762 .a .b false (v12 22 23 0 0 (-19) 0 (-15) 0 (-23) 25 25 (-4))], [.q2v 721 .a .b true (v12 (-14) 2 0 0 25 0 (-16) 0 (-15) 13 2 0)], [.q2v 163637 .a .r false (v12 3 (-25) 0 0 3 16 (-1) 12 (-5) 0 8 0)], [.q2v 62812 .a .r true (v12 (-4) (-7) 0 0 4 4 (-7) 0 21 0 (-25) 0),
   .q2v 434016 .a .r true (v12 (-5) (-14) 0 0 (-5) 25 1 0 (-7) 0 2 0)], [], [], [.q2v 156 .b .b false (v12 (-22) 22 22 (-25) 1 0 0 0 10 (-11) (-11) 12)], [], [.q2v 43 .b .r true (v12 25 1 (-24) 0 1 1 0 0 6 0 (-5) 0),
   .q2v 1836 .b .r true (v12 (-6) (-2) 5 0 (-2) (-1) 0 0 23 0 (-25) 0)], [], [], [], [], [.q2v 150692 .r .r false (v12 7 (-8) (-8) (-23) (-6) 5 5 25 (-1) 0 0 0)], []⟩
}
private theorem cert_C4_bok : cert_C4_b.ok = true := by decide +kernel
private theorem cert_C4_valid : certValid cert_C4_cfg cert_C4_b.allLin cert_C4_b.allSos = true := by decide +kernel
private theorem cert_C4_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C4_b) orb)) = true := by decide +kernel
private theorem cert_C4_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C4_b) orb)) = true := by decide +kernel
private lemma cert_C4_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C4_b.allLin cert_C4_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C4_b cert_C4_bok (allCanonOrbits_all_of_2 _ cert_C4_n0 cert_C4_n1)

/-- Certificate `C5` (`C5_duM_gt_93_500`, mode `max_edge`, max_val = `-608904`). -/
private abbrev cert_C5_cfg : CertCfg := ⟨false, 197, 2000, 79, 500, 0, 1, 1, 1, 2, 5, 0, 1, 93, 500, 361, 500, 0, 1⟩
private def cert_C5_b : CertBuckets := {
  linAny := [.fcut_10R_B 432357,
   .cut1v_v 398640],
  linC0 := ⟨[.hcut_uv 1373385 .a], [], [.hcut_uv 537476 .r,
   .fcut_ARx 12736 .r]⟩,
  linPair := ⟨[.degu_ub 1382 .a .a .a false false false 93 500,
   .he_uv 2148317 .a .a .b false false true,
   .degu_ub 36691 .a .a .b false true true 93 500,
   .degu_ub 40380 .a .a .r false false false 93 500,
   .degu_ub 64575 .a .a .r false false true 93 500,
   .he_uv 7050665 .a .a .r false true true,
   .degu_ub 55027 .a .a .r false true true 93 500], [.he_uv 6587488 .a .b .b false false false,
   .degu_ub 4952 .a .b .b false false false 93 500,
   .he_uv 9546234 .a .b .b false true false,
   .degu_ub 21113 .a .b .b false true false 93 500,
   .he_uv 25206816 .a .b .r false false true,
   .degu_ub 46949 .a .b .r false false true 93 500,
   .he_uv 6513568 .a .b .r false true false,
   .he_uv 17049525 .a .b .r false true true,
   .R01 1710 .a .b false,
   .eqAB_uv 1234067 .a .b false], [.he_uv 1282198 .a .b .b true true false,
   .maxe_01 17564 .a .b .b true true false,
   .degu_ub 276116 .a .b .r true false false 93 500,
   .he_uv 40404044 .a .b .r true false true,
   .degu_ub 568175 .a .b .r true false true 93 500,
   .he_uv 4718054 .a .b .r true true false,
   .degu_ub 273367 .a .b .r true true false 93 500,
   .eqAB_uv 1235035 .a .b true], [.cb_01 801034 .a .r .a false false true,
   .degu_ub 57539 .a .r .r false false true 93 500,
   .he_uv 33425311 .a .r .r false true false,
   .degu_ub 208389 .a .r .r false true false 93 500,
   .he_uv 62278015 .a .r .r false true true,
   .degu_ub 410491 .a .r .r false true true 93 500,
   .R01 17537 .a .r false], [.maxe_01 89203 .a .r .a true false true,
   .maxe_01 1613911 .a .r .b true false true,
   .maxe_01 1149094 .a .r .b true true false,
   .he_uv 34648952 .a .r .r true true false,
   .degu_ub 215153 .a .r .r true true false 93 500,
   .eqAB_uv 11796 .a .r true], [.maxe_v0 17367114 .b .a .a false false false,
   .maxe_v0 17505442 .b .a .a false true false,
   .maxe_v0 68141844 .b .a .r false false false,
   .maxe_v0 77018048 .b .a .r false false true,
   .maxe_v0 5244976 .b .a .r false true false], [.maxe_v0 99083 .b .a .b true false true,
   .maxe_v0 74196595 .b .a .r true false false,
   .maxe_v0 84240884 .b .a .r true false true,
   .maxe_v0 10677580 .b .a .r true true false], [.degu_ub 67353 .b .b .r false false false 93 500,
   .he_uv 17882873 .b .b .r false false true,
   .maxe_v0 140575 .b .b .r false false true,
   .degu_ub 65499 .b .b .r false false true 93 500,
   .maxe_v0 26762085 .b .b .r false true false,
   .he_uv 9997802 .b .b .r false true true,
   .maxe_v0 26838786 .b .b .r false true true,
   .R01 5951 .b .b false,
   .eqAB_uv 450717 .b .b false], [.cb_01 394564 .b .r .a false false true,
   .cb_01 503022 .b .r .a false true true,
   .maxe_v0 111317703 .b .r .r false false false,
   .degu_ub 90039 .b .r .r false false false 93 500,
   .maxe_v0 122401811 .b .r .r false false true,
   .degu_ub 7084 .b .r .r false false true 93 500,
   .he_uv 94279445 .b .r .r false true false,
   .maxe_v0 235729028 .b .r .r false true false,
   .degu_ub 847295 .b .r .r false true false 93 500,
   .he_uv 91654856 .b .r .r false true true,
   .maxe_v0 246902109 .b .r .r false true true,
   .degu_ub 673072 .b .r .r false true true 93 500,
   .eqAB_uv 1077080 .b .r false], [.maxe_01 5682544 .b .r .a true false true,
   .maxe_01 114935 .b .r .b true false true,
   .he_uv 111156889 .b .r .r true true false,
   .maxe_v0 121916878 .b .r .r true true false,
   .degu_ub 960012 .b .r .r true true false 93 500,
   .eqAB_uv 1090620 .b .r true], [.cb_v0 871101 .r .a .a false true false,
   .cb_v0 6813572 .r .a .b false false false,
   .cb_v0 761757 .r .a .b false false true,
   .cb_v0 3071127 .r .a .r false true false,
   .cb_v0 5818062 .r .a .r false true true], [.cb_v0 6382532 .r .a .b true false false,
   .deg0_ub 176185 .r .a .b true false true 2 5,
   .cb_v0 863483 .r .a .r true false false,
   .cb_v0 478260 .r .a .r true false true], [.cb_v0 1348625 .r .b .b false false false,
   .cb_v0 4347853 .r .b .b false true false,
   .cb_v0 5497568 .r .b .r false false false,
   .cb_v0 12524610 .r .b .r false true false,
   .cb_v0 9422697 .r .b .r false true true], [.cb_v0 15414403 .r .b .r true true false], [.cb_01 441843 .r .r .a false true true,
   .cb_v0 7444880 .r .r .r false false false,
   .degu_ub 11903 .r .r .r false false false 93 500,
   .cb_v0 7450441 .r .r .r false false true,
   .he_uv 31081780 .r .r .r false false true,
   .degu_ub 278589 .r .r .r false false true 93 500,
   .cb_v0 3754788 .r .r .r false true false,
   .cb_v0 5714877 .r .r .r false true true,
   .he_uv 91423016 .r .r .r false true true,
   .degu_ub 588232 .r .r .r false true true 93 500,
   .eqAB_uv 32473 .r .r false], [.maxe_01 39629 .r .r .b true false false,
   .maxe_01 5317497 .r .r .r true false false,
   .maxe_01 3829496 .r .r .r true false true]⟩,
  sosAny := [.q0v 174 (v16 (-17) (-6) (-2) (-11) (-2) (-6) (-2) (-25) 10 (-6) (-11) (-2) 10 (-6) 18 10),
   .q0w_VNav 11049 (v3 (-25) 24 (-8))],
  sosC0 := ⟨[.q1w_dudv 1642 .a (v6 8 0 (-9) 18 (-9) 25),
   .q1w_abu0 36 .a 361 500 (v6 25 0 (-17) (-13) 2 (-3))], [.q1w_d0 684 .b 2 5 (v6 (-2) (-11) (-24) 0 25 (-2))], [.q1w_d0 38 .r 2 5 (v6 (-5) 13 6 (-25) 1 3),
   .q1w_cbv0 5182 .r (v6 (-20) 0 25 0 (-15) 0),
   .q1w_heuv 13357 .r (v6 7 0 25 0 (-17) (-19))]⟩,
  sosPair := ⟨[], [], [.q2v 251 .a .b true (v12 2 25 0 0 21 0 19 0 (-23) 2 1 0)], [.q2v 172 .a .r false (v12 25 (-2) 0 0 (-21) 11 (-14) 1 1 0 (-8) 7)], [.q2v 3852 .a .r true (v12 7 (-9) 0 0 (-17) 25 (-7) 0 (-8) 7 (-1) 0),
   .q2v 213 .a .r true (v12 15 25 0 0 (-6) (-7) (-4) 0 (-12) 15 19 0)], [], [], [.q2v 5 .b .b false (v12 (-20) 7 7 2 17 0 0 0 (-20) 12 12 (-25))], [], [], [], [], [], [], [], [.q2v 2326 .r .r true (v12 0 3 (-3) 0 0 (-9) 9 0 0 (-25) 25 0)]⟩
}
private theorem cert_C5_bok : cert_C5_b.ok = true := by decide +kernel
private theorem cert_C5_valid : certValid cert_C5_cfg cert_C5_b.allLin cert_C5_b.allSos = true := by decide +kernel
private theorem cert_C5_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C5_b) orb)) = true := by decide +kernel
private theorem cert_C5_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C5_b) orb)) = true := by decide +kernel
private lemma cert_C5_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C5_b.allLin cert_C5_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C5_b cert_C5_bok (allCanonOrbits_all_of_2 _ cert_C5_n0 cert_C5_n1)

/-- Certificate `C6` (`C6_eR_lt_11_250`, mode `max_edge`, max_val = `-7840596`). -/
private abbrev cert_C6_cfg : CertCfg := ⟨false, 197, 2000, 79, 500, 11, 250, 1, 1, 2, 5, 0, 1, 2, 5, 361, 500, 0, 1⟩
private def cert_C6_b : CertBuckets := {
  linAny := [],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.du_le_dv 218511969 .a .a .b false false true,
   .he_uv 543446226 .a .a .b false false true,
   .eR_lb 2385255 .a .a false 11 250], [.he_uv 2325046363 .a .b .b false false false,
   .he_uv 5858746881 .a .b .b false true false,
   .he_uv 1403670931 .a .b .r false false false,
   .du_le_dv 44678423 .a .b .r false true false,
   .he_uv 5721636560 .a .b .r false true false,
   .R01 22537179 .a .b false,
   .eR_lb 61205696 .a .b false 11 250], [.he_uv 510399269 .a .b .b true true false,
   .he_uv 420282570 .a .b .r true false true,
   .du_le_dv 29737734 .a .b .r true true false,
   .he_uv 2285124771 .a .b .r true true false,
   .eR_lb 26167924 .a .b true 11 250], [.du_le_dv 983557660 .a .r .r false true true,
   .he_uv 5422682179 .a .r .r false true true,
   .R01 52911707 .a .r false], [.maxe_01 13044904781 .a .r .a true false true,
   .maxe_01 12242434708 .a .r .b true false true,
   .eR_lb 105256046 .a .r true 11 250], [], [], [.he_uv 144031702 .b .b .r false false false,
   .he_uv 2242669692 .b .b .r false false true,
   .du_le_dv 176964045 .b .b .r false true true,
   .eR_lb 26135872 .b .b false 11 250], [.he_uv 2331882434 .b .r .r false false false,
   .he_uv 527146855 .b .r .r false false true,
   .he_uv 5437349727 .b .r .r false true false,
   .R01 83130765 .b .r false], [.maxe_01 11411599773 .b .r .a true false true,
   .maxe_01 8706247993 .b .r .b true false true,
   .he_uv 9867695096 .b .r .r true true false,
   .maxe_01 406752251 .b .r .r true true false,
   .eR_lb 88887743 .b .r true 11 250], [.cb_v0 649644463 .r .a .a false true false,
   .Ru0 184674036 .r .a false,
   .Rv0 212567081 .r .a false], [.cb_v0 4083207514 .r .a .b true false false,
   .cb_v0 717394711 .r .a .b true false true,
   .cb_u0 68472753 .r .a .b true true false,
   .cb_v0 1317651494 .r .a .r true true false], [.Ru0 122728074 .r .b false,
   .Rv0 256433890 .r .b false], [], [.he_uv 12709005125 .r .r .r false true true], [.maxe_01 1135590527 .r .r .a true false false,
   .maxe_01 22859379483 .r .r .a true false true,
   .maxe_01 21435470315 .r .r .b true false true,
   .maxe_01 27659043747 .r .r .r true false false,
   .maxe_01 18156236489 .r .r .r true false true,
   .Ru0 963616874 .r .r true,
   .Rv0 739473534 .r .r true,
   .eR_lb 131643455 .r .r true 11 250]⟩,
  sosAny := [.q0w_VNau 301782 (v3 (-25) (-18) 22),
   .q0w_VNav 2942431 (v3 (-14) (-25) 19),
   .q0w_eqAB 189865 (v3 (-10) (-25) 18),
   .q0v 638521 (v16 (-8) 5 (-8) 9 (-17) 5 (-8) (-3) 14 (-20) 9 (-17) 14 (-20) (-25) 12),
   .q0v 248781 (v16 (-15) (-1) (-1) 1 25 (-1) (-1) 8 4 (-17) 1 25 4 (-17) (-1) (-8)),
   .q0w_compA 169086 (v3 (-25) 2 11),
   .q0w_elb 500 197 2000 (v3 (-25) 14 6),
   .q0v 3407681 (v16 0 (-8) (-9) 17 (-25) (-8) (-9) 4 12 (-16) 17 (-25) 12 (-16) (-10) (-23)),
   .q0v 281217 (v16 (-14) 24 22 4 (-10) 24 22 (-13) 0 12 4 (-10) 0 12 1 (-25)),
   .q0w_compB 99102 (v3 (-25) (-6) 16),
   .q0v 597446 (v16 1 (-9) 1 15 (-19) (-9) 1 6 (-3) 8 15 (-19) (-3) 8 (-25) 24),
   .q0w_elb 898 197 2000 (v3 (-3) (-25) 15)],
  sosC0 := ⟨[.q1w_heuv 6290260 .a (v6 0 0 0 0 (-8) 25),
   .q1w_dudv 735367 .a (v6 (-4) 0 25 (-18) 2 1),
   .q1w_dudv 6384325 .a (v6 5 0 6 8 (-6) 25),
   .q1w_cbv0 2712448 .a (v6 (-5) 0 (-7) 0 10 (-25)),
   .q1w_dudv 1771225 .a (v6 (-7) 0 (-25) (-14) 23 (-11)),
   .q1w_maxeu0 645769 .a (v6 (-2) 0 (-18) 25 2 16),
   .q1w_abuv 11344 .a 361 500 (v6 4 0 3 5 (-9) 25),
   .q1w_abu0 6073 .a 361 500 (v6 (-1) 0 1 9 (-7) 25),
   .q1w_d0 727286 .a 2 5 (v6 3 0 (-13) (-25) 12 (-16)),
   .q1w_dudv 56473 .a (v6 (-10) 0 25 (-8) (-5) (-16)),
   .q1w_heuv 876580 .a (v6 11 0 22 (-25) 4 (-18)),
   .q1w_dudv 515981 .a (v6 25 0 23 25 (-25) (-25)),
   .q1w_maxeu0 4773501 .a (v6 23 0 7 (-2) (-10) (-25))], [.q1w_cbu0 370923 .b (v6 (-11) 1 (-4) 0 11 (-25)),
   .q1w_dudv 6689810 .b (v6 (-25) (-11) (-15) 0 13 25),
   .q1w_maxev0 618100 .b (v6 (-20) 25 12 0 (-3) 17),
   .q1w_abv0 8817 .b 361 500 (v6 (-1) (-6) (-2) 0 8 (-25)),
   .q1w_cbu0 514197 .b (v6 18 16 (-4) 0 (-12) 25),
   .q1w_heuv 5937435 .b (v6 (-25) (-17) 2 0 4 25),
   .q1w_abuv 12926 .b 361 500 (v6 (-25) (-25) (-20) 0 25 12),
   .q1w_dudv 1049153 .b (v6 2 (-25) 0 0 9 (-21)),
   .q1w_maxev0 607686 .b (v6 25 (-23) (-1) 0 (-1) (-15)),
   .q1w_abuv 51073 .b 361 500 (v6 (-2) 1 (-4) 0 (-2) 25),
   .q1w_abv0 2168 .b 361 500 (v6 4 14 (-8) 0 (-4) 25)], [.q1w_cbu0 2631890 .r (v6 8 4 8 25 (-8) (-9)),
   .q1w_cbv0 1024355 .r (v6 25 13 6 5 (-10) (-25)),
   .q1w_heuv 10467219 .r (v6 (-4) (-1) 7 (-4) (-18) 25),
   .q1w_d0 131790 .r 2 5 (v6 (-8) 0 (-6) 25 19 (-19)),
   .q1w_cbu0 3863407 .r (v6 (-11) 5 9 (-9) (-15) 25),
   .q1w_cbv0 1265241 .r (v6 14 2 1 (-16) (-25) 25),
   .q1w_heuv 4957700 .r (v6 2 0 11 (-21) 18 (-25)),
   .q1w_heuv 671396 .r (v6 (-25) 13 1 9 7 (-3)),
   .q1w_abuv 18311 .r 361 500 (v6 (-1) (-3) 8 (-16) 12 (-25))]⟩,
  sosPair := ⟨[.q2v 7044834 .a .a false (v12 0 0 0 0 0 4 (-4) 0 0 25 (-25) 0),
   .q2v 534969 .a .a false (v12 16 0 0 0 2 7 7 5 (-22) 25 25 13),
   .q2v 191249 .a .a false (v12 11 0 0 0 25 (-17) (-17) 13 (-17) 20 20 (-7))], [.q2v 3753397 .a .b false (v12 1 (-18) 0 0 (-10) 0 (-10) 0 16 (-25) (-16) (-16)),
   .q2v 151279 .a .b false (v12 (-21) 9 0 0 (-8) 0 5 0 15 (-15) (-25) 7),
   .q2v 324194 .a .b false (v12 16 25 0 0 (-10) 0 (-18) 0 (-3) 13 (-14) 0)], [.q2v 7770610 .a .b true (v12 7 (-5) 0 0 (-1) 0 2 0 0 (-21) 25 0),
   .q2v 1515589 .a .b true (v12 (-19) 9 0 0 4 0 15 0 (-9) (-8) 25 0),
   .q2v 1400695 .a .b true (v12 (-21) 9 0 0 2 0 (-15) 0 15 (-25) (-12) 0),
   .q2v 151330 .a .b true (v12 3 (-18) 0 0 (-17) 0 13 0 11 0 (-25) 0),
   .q2v 3970607 .a .b true (v12 2 10 0 0 14 0 0 0 (-16) 25 13 0),
   .q2v 709969 .a .b true (v12 6 (-18) 0 0 24 0 (-7) 0 (-7) 25 (-15) 0)], [.q2v 2897640 .a .r false (v12 (-2) (-10) 0 0 (-8) 7 7 (-13) (-7) 25 (-21) (-13)),
   .q2v 1765155 .a .r false (v12 (-1) 3 0 0 (-2) 20 5 (-2) (-11) 9 7 25),
   .q2v 24104715 .a .r false (v12 2 9 0 0 (-4) 4 2 5 (-9) 8 1 25)], [.q2v 14606744 .a .r true (v12 (-8) 14 0 0 (-5) 14 (-3) 0 (-13) 25 0 0),
   .q2v 5281199 .a .r true (v12 9 1 0 0 3 1 2 0 (-19) 11 25 0),
   .q2v 4082011 .a .r true (v12 11 (-22) 0 0 12 (-17) 3 0 9 (-25) 18 0),
   .q2v 2648566 .a .r true (v12 (-2) 3 0 0 25 (-14) (-11) 0 (-7) 2 9 0),
   .q2v 2384805 .a .r true (v12 (-10) 9 0 0 (-7) 2 17 0 (-22) 25 16 0)], [], [], [.q2v 601536 .b .b false (v12 (-8) (-3) (-3) (-9) (-15) 0 0 0 23 (-25) (-25) (-10)),
   .q2v 2276484 .b .b false (v12 (-3) 0 0 7 2 0 0 0 8 (-25) (-25) (-20))], [.q2v 246236 .b .r false (v12 13 (-1) (-5) 12 (-4) 3 0 0 10 (-25) 15 17),
   .q2v 1825753 .b .r false (v12 12 11 5 24 16 16 0 0 (-15) (-8) (-25) (-4)),
   .q2v 8065892 .b .r false (v12 5 11 7 (-7) (-5) (-1) 0 0 (-12) 25 (-20) (-2)),
   .q2v 7291978 .b .r false (v12 (-2) 11 5 5 0 5 0 0 (-7) 0 7 25)], [.q2v 18905422 .b .r true (v12 (-5) 14 (-3) 0 (-8) 14 0 0 (-13) 25 0 0),
   .q2v 3506132 .b .r true (v12 (-15) (-4) (-24) 0 25 2 0 0 (-1) 1 (-7) 0),
   .q2v 1911043 .b .r true (v12 (-17) 0 0 0 (-15) 14 0 0 25 (-22) (-25) 0),
   .q2v 938374 .b .r true (v12 25 (-8) (-3) 0 (-3) 1 0 0 (-20) 17 20 0),
   .q2v 2926339 .b .r true (v12 (-25) 13 21 0 1 10 0 0 (-19) 24 0 0)], [], [], [], [], [.q2v 12858864 .r .r false (v12 0 13 (-13) 0 0 12 (-12) 0 0 25 (-25) 0),
   .q2v 33010307 .r .r false (v12 0 (-12) 12 0 0 (-6) 6 0 0 (-25) 25 0),
   .q2v 16990763 .r .r false (v12 0 (-2) 2 0 0 (-13) 13 0 0 (-25) 25 0)], [.q2v 9820509 .r .r true (v12 (-6) 6 6 0 (-6) 6 6 0 25 (-6) (-6) 0),
   .q2v 39565813 .r .r true (v12 0 (-13) 13 0 0 (-7) 7 0 0 (-25) 25 0)]⟩
}
private theorem cert_C6_bok : cert_C6_b.ok = true := by decide +kernel
private theorem cert_C6_valid : certValid cert_C6_cfg cert_C6_b.allLin cert_C6_b.allSos = true := by decide +kernel
private theorem cert_C6_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C6_b) orb)) = true := by decide +kernel
private theorem cert_C6_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C6_b) orb)) = true := by decide +kernel
private lemma cert_C6_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C6_b.allLin cert_C6_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C6_b cert_C6_bok (allCanonOrbits_all_of_2 _ cert_C6_n0 cert_C6_n1)

/-- Certificate `C7` (`C7_H1_ab_lt_322_500`, mode `max_edge`, max_val = `-722802`). -/
private abbrev cert_C7_cfg : CertCfg := ⟨false, 197, 2000, 1, 9, 0, 1, 1, 1, 3, 8, 0, 1, 3, 8, 4, 5, 322, 500⟩
private def cert_C7_b : CertBuckets := {
  linAny := [.fcut_10R_A 971404,
   .fcut_10R_B 1468028],
  linC0 := ⟨[], [.hcut_uv 2382024 .b,
   .hcut_vu 3775048 .b], [.hcut_vu 5892486 .r]⟩,
  linPair := ⟨[.ab_lb_uv 61 .a .a .b false false false 322 500,
   .degv_ub 18868580 .a .a .r false true true 3 8,
   .Rv0 206282 .a .a false,
   .R01 262 .a .a false,
   .e_ub 1577135 .a .a false 1 9], [.ab_lb_uv 25675 .a .b .b false false false 322 500,
   .ab_lb_uv 26842 .a .b .b false true false 322 500,
   .du_le_dv 47611767 .a .b .r false false true,
   .ab_lb_uv 234370 .a .b .r false false true 322 500,
   .degv_ub 364893 .a .b .r false true false 3 8,
   .ab_lb_uv 131897 .a .b .r false true false 322 500,
   .du_le_dv 15476458 .a .b .r false true true,
   .ab_lb_uv 386753 .a .b .r false true true 322 500,
   .Rv0 598374 .a .b false,
   .e_ub 1853434 .a .b false 1 9], [.maxe_u0 383088 .a .b .b true true false,
   .du_le_dv 47816421 .a .b .r true false true,
   .ab_lb_uv 234317 .a .b .r true false true 322 500,
   .ab_lb_uv 105187 .a .b .r true true false 322 500,
   .comp_0 2313 .a .b true,
   .Rv0 520796 .a .b true,
   .e_ub 3151451 .a .b true 1 9], [.du_le_dv 50496892 .a .r .r false false false,
   .du_le_dv 90937313 .a .r .r false false true,
   .ab_lb_uv 74854 .a .r .r false false true 322 500,
   .du_le_dv 32138131 .a .r .r false true true,
   .maxe_u0 1355811 .a .r .r false true true,
   .Rv0 1616490 .a .r false,
   .e_ub 1112562 .a .r false 1 9], [.degv_ub 19167063 .a .r .r true true false 3 8,
   .cb_v0 5711470 .a .r .r true true false,
   .ab_lb_uv 96263 .a .r .r true true false 322 500,
   .Rv0 611387 .a .r true], [.maxe_v0 20521 .b .a .r false false true,
   .cb_u0 67903 .b .a .r false true false], [], [.ab_lb_uv 78321 .b .b .r false false false 322 500,
   .ab_lb_uv 35490 .b .b .r false false true 322 500,
   .du_le_dv 12377844 .b .b .r false true true,
   .Ru0 34353 .b .b false,
   .R01 14033 .b .b false], [.cb_01 9033 .b .r .a false true true,
   .ab_lb_uv 32696 .b .r .r false false true 322 500,
   .du_le_dv 117022059 .b .r .r false true false,
   .ab_lb_uv 277453 .b .r .r false true false 322 500,
   .du_le_dv 81621969 .b .r .r false true true,
   .maxe_v0 164214 .b .r .r false true true,
   .ab_lb_uv 389612 .b .r .r false true true 322 500], [.du_le_dv 116966189 .b .r .r true true false,
   .ab_lb_uv 277105 .b .r .r true true false 322 500,
   .Ru0 27951 .b .r true,
   .eqAB_uv 13067 .b .r true,
   .e_ub 1614292 .b .r true 1 9], [.cb_u0 4655242 .r .a .a false true false,
   .cb_u0 6698446 .r .a .b false true false,
   .cb_u0 6450291 .r .a .b false true true,
   .cb_u0 11317864 .r .a .r false true true], [.cb_v0 19115996 .r .a .b true false false,
   .cb_u0 2319195 .r .a .b true false true,
   .cb_v0 13141028 .r .a .b true false true,
   .cb_u0 390738 .r .a .r true true false,
   .Rv0 961536 .r .a true], [.cb_v0 313974 .r .b .r false false false,
   .Ru0 7588 .r .b false], [.Rv0 209907 .r .b true], [.ab_lb_uv 30338 .r .r .r false false false 322 500,
   .cb_01 1367373 .r .r .r false false true,
   .ab_lb_uv 146103 .r .r .r false false true 322 500,
   .ab_lb_uv 206452 .r .r .r false true true 322 500,
   .e_ub 11116930 .r .r false 1 9], [.Ru0 40014 .r .r true,
   .Rv0 1381186 .r .r true,
   .e_ub 10822207 .r .r true 1 9]⟩,
  sosAny := [.q0v 17980 (v16 11 (-5) (-23) 25 21 (-5) (-23) (-10) 0 (-20) 25 21 0 (-20) (-7) (-14)),
   .q0w_VNau 6866 (v3 10 (-25) 17),
   .q0w_VNav 1324 (v3 (-25) 13 9),
   .q0w_eqAB 1863 (v3 (-3) (-25) 24),
   .q0v 5190 (v16 (-8) (-4) (-2) 12 (-25) (-4) (-2) 4 (-8) (-1) 12 (-25) (-8) (-1) 21 0),
   .q0w_compA 1928 (v3 (-25) 16 11),
   .q0w_eqAB 2300 (v3 (-25) 7 20),
   .q0w_eub 1019 1 9 (v3 0 21 (-25))],
  sosC0 := ⟨[.q1w_heuv 5560 .a (v6 (-20) 0 4 (-2) 25 (-1)),
   .q1w_dudv 10424 .a (v6 2 0 (-4) (-6) 25 (-23)),
   .q1w_dudv 175 .a (v6 (-10) 0 20 (-25) 4 7),
   .q1w_maxeu0 4212 .a (v6 23 0 (-10) (-18) (-3) (-25)),
   .q1w_cbv0 34 .a (v6 (-9) 0 (-17) 25 17 (-14)),
   .q1w_dudv 7929 .a (v6 25 0 6 (-6) (-21) (-4))], [.q1w_maxev0 47 .b (v6 12 (-2) (-6) 0 10 (-25)),
   .q1w_cbu0 119 .b (v6 5 20 (-2) 0 2 (-25))], [.q1w_d0 4792 .r 3 8 (v6 (-11) (-25) 17 19 (-4) (-9)),
   .q1w_cbu0 2817 .r (v6 (-16) (-25) 10 1 13 (-5)),
   .q1w_cbv0 90301 .r (v6 11 25 (-18) (-12) 0 (-6)),
   .q1w_cbu0 23237 .r (v6 22 6 (-19) (-25) 9 9),
   .q1w_cbv0 1755 .r (v6 (-19) 18 13 (-25) 4 11),
   .q1w_heuv 34422 .r (v6 7 (-25) (-3) 2 6 (-14)),
   .q1w_dudv 32856 .r (v6 25 18 (-17) (-20) (-8) 13)]⟩,
  sosPair := ⟨[.q2v 6 .a .a false (v12 (-16) 0 0 0 (-9) 17 17 (-10) 25 2 2 3)], [.q2v 155 .a .b false (v12 3 (-2) 0 0 3 0 (-13) 0 (-1) 14 (-25) 7)], [], [.q2v 118 .a .r false (v12 (-24) 19 0 0 13 (-25) (-7) (-10) 15 6 12 5),
   .q2v 31 .a .r false (v12 9 (-25) 0 0 (-9) (-11) (-20) (-8) 19 (-19) 14 5)], [.q2v 16883 .a .r true (v12 25 (-24) 0 0 (-21) (-23) (-16) 0 15 (-11) 6 0),
   .q2v 9012 .a .r true (v12 (-9) 25 0 0 2 (-21) (-9) 0 17 (-6) (-13) 0),
   .q2v 1166 .a .r true (v12 (-2) 25 0 0 (-5) 13 (-19) 0 (-5) 5 0 0)], [], [], [.q2v 225 .b .b false (v12 0 12 (-12) 0 0 0 0 0 0 25 (-25) 0),
   .q2v 11 .b .b false (v12 6 (-14) (-14) 25 (-5) 0 0 0 11 8 8 (-24))], [], [.q2v 312 .b .r true (v12 (-12) 25 (-16) 0 17 (-21) 0 0 (-15) 0 15 0),
   .q2v 949 .b .r true (v12 2 20 (-6) 0 (-9) 25 0 0 (-12) 0 (-4) 0),
   .q2v 5 .b .r true (v12 (-25) 25 12 0 6 (-19) 0 0 (-4) (-17) 13 0)], [], [], [], [], [.q2v 19828 .r .r false (v12 0 (-23) 23 0 0 (-5) 5 0 0 (-25) 25 0),
   .q2v 2438 .r .r false (v12 (-1) (-4) (-4) (-22) 4 6 6 25 (-4) 2 2 0),
   .q2v 21174 .r .r false (v12 0 25 (-25) 0 0 (-3) 3 0 0 25 (-25) 0)], [.q2v 4900 .r .r true (v12 0 0 0 0 0 0 0 0 0 25 (-25) 0),
   .q2v 10329 .r .r true (v12 (-13) 13 13 0 4 0 0 0 (-23) 25 25 0),
   .q2v 906 .r .r true (v12 10 (-11) (-11) 0 (-23) 25 25 0 (-6) 8 8 0),
   .q2v 1937 .r .r true (v12 0 0 0 0 0 25 (-25) 0 0 25 (-25) 0),
   .q2v 24337 .r .r true (v12 0 25 (-25) 0 0 (-10) 10 0 0 10 (-10) 0),
   .q2v 2147 .r .r true (v12 17 (-25) (-25) 0 1 (-8) (-8) 0 9 (-15) (-15) 0)]⟩
}
private theorem cert_C7_bok : cert_C7_b.ok = true := by decide +kernel
private theorem cert_C7_valid : certValid cert_C7_cfg cert_C7_b.allLin cert_C7_b.allSos = true := by decide +kernel
private theorem cert_C7_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C7_b) orb)) = true := by decide +kernel
private theorem cert_C7_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C7_b) orb)) = true := by decide +kernel
private lemma cert_C7_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C7_b.allLin cert_C7_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C7_b cert_C7_bok (allCanonOrbits_all_of_2 _ cert_C7_n0 cert_C7_n1)

/-- Certificate `C8` (`C8_H1_Delta_lt_69_200`, mode `max_deg_max_nbr`, max_val = `-5035854`). -/
private abbrev cert_C8_cfg : CertCfg := ⟨true, 197, 2000, 1, 9, 0, 1, 1, 1, 3, 8, 69, 200, 3, 8, 322, 500, 0, 1⟩
private def cert_C8_b : CertBuckets := {
  linAny := [.fcut_10R_A 323966,
   .fcut_10R_B 9782870,
   .cut1v_u 87521935],
  linC0 := ⟨[.idc_A 23366444 .a], [], []⟩,
  linPair := ⟨[.degu_lb 16301574 .a .a .b false false true 69 200,
   .degu_lb 23668670 .a .a .b false true true 69 200,
   .degu_lb 220227 .a .a .r false false true 69 200,
   .maxnbr 5232855 .a .a .r false true true,
   .R01 6704567 .a .a false], [.degu_lb 594356 .a .b .b false false false 69 200,
   .degu_lb 78337418 .a .b .b false true false 69 200,
   .maxnbr 19453115 .a .b .r false true false,
   .degu_lb 84159662 .a .b .r false true false 69 200,
   .degu_lb 91377790 .a .b .r false true true 69 200,
   .comp_A 9140441 .a .b false], [.cb_v0 715842 .a .b .b true true false,
   .ab_ub_uv 2926 .a .b .b true true false 322 500,
   .degu_lb 78036733 .a .b .b true true false 69 200,
   .degu_lb 85891086 .a .b .r true false false 69 200,
   .degu_lb 58134317 .a .b .r true false true 69 200,
   .maxnbr 34646921 .a .b .r true true false,
   .degu_lb 171486682 .a .b .r true true false 69 200,
   .e_ub 10130751 .a .b true 1 9], [.degu_lb 2015457 .a .r .r false false false 69 200,
   .maxnbr 1641862114 .a .r .r false false true,
   .maxnbr 8341164 .a .r .r false true false,
   .degu_lb 90493418 .a .r .r false true false 69 200,
   .maxnbr 3436472600 .a .r .r false true true,
   .degu_lb 93751656 .a .r .r false true true 69 200,
   .R01 848516 .a .r false,
   .e_ub 3724835 .a .r false 1 9], [.degu_lb 89794434 .a .r .r true true false 69 200], [.Ru0 212724780 .b .a false], [.maxdeg0 1096322 .b .a .a true true false,
   .Ru0 200813402 .b .a true], [.degu_lb 8387583 .b .b .b false false false 69 200,
   .degu_lb 11301498 .b .b .r false false false 69 200,
   .degu_lb 95497168 .b .b .r false false true 69 200,
   .e_ub 137918815 .b .b false 1 9], [.degu_lb 9726514 .b .r .r false false false 69 200,
   .degu_lb 67076344 .b .r .r false false true 69 200,
   .degu_lb 72620258 .b .r .r false true false 69 200,
   .comp_A 26068737 .b .r false,
   .Ru0 17001986 .b .r false,
   .R01 253130 .b .r false,
   .e_ub 306830584 .b .r false 1 9], [.degu_lb 62969978 .b .r .r true true false 69 200,
   .comp_A 28786521 .b .r true,
   .Ru0 73197626 .b .r true,
   .e_ub 218576117 .b .r true 1 9], [.Ru0 181802793 .r .a false], [.Ru0 177739887 .r .a true,
   .Rv0 1368090 .r .a true], [], [.Ru0 76651072 .r .b true], [.degu_lb 7288535 .r .r .r false false false 69 200,
   .degu_lb 58042949 .r .r .r false false true 69 200,
   .Ru0 21445651 .r .r false,
   .e_ub 142704048 .r .r false 1 9], [.Ru0 23007249 .r .r true]⟩,
  sosAny := [.q0v 138571 (v16 2 (-15) (-25) 12 18 (-15) (-25) 18 0 6 12 18 0 6 (-18) (-4)),
   .q0w_compA 440535 (v3 (-25) 15 20),
   .q0w_eub 787705 1 9 (v3 (-9) 25 25),
   .q0v 191871 (v16 (-4) 7 (-6) 24 19 7 (-6) (-4) (-16) 4 24 19 (-16) 4 (-25) (-19)),
   .q0w_compB 75074 (v3 (-25) 10 15),
   .q0v 485562 (v16 3 3 4 (-4) (-5) 3 4 (-1) (-16) 11 (-4) (-5) (-16) 11 16 (-25)),
   .q0w_VNau 1037205 (v3 (-22) 25 5),
   .q0w_eub 89183 1 9 (v3 (-21) 21 25),
   .q0w_compA 232772 (v3 13 (-25) (-8)),
   .q0w_VNau 3051490 (v3 (-25) 7 16)],
  sosC0 := ⟨[.q1w_maxnbr 47284 .a (v6 8 0 11 25 (-22) (-10))], [.q1w_du14 1327938 .b (v6 24 25 (-11) 0 (-13) (-14)),
   .q1w_cbu0 150051 .b (v6 (-21) 14 20 0 (-1) (-25)),
   .q1w_abuv 1494 .b 322 500 (v6 (-2) (-25) 1 0 20 (-24)),
   .q1w_cbu0 247043 .b (v6 (-11) (-3) (-1) 0 25 (-25)),
   .q1w_du14 277981 .b (v6 20 20 2 0 (-15) (-25)),
   .q1w_abuv 1273 .b 322 500 (v6 (-6) (-1) 8 0 10 (-25)),
   .q1w_cbu0 269838 .b (v6 (-17) 13 (-21) 0 25 9),
   .q1w_maxdeg0 1709040 .b (v6 (-12) (-19) 6 0 1 25),
   .q1w_du14 2959476 .b (v6 (-3) 2 (-1) 0 (-7) 25),
   .q1w_abuv 153 .b 322 500 (v6 (-9) 0 (-15) 0 25 (-25)),
   .q1w_abv0 506 .b 322 500 (v6 (-4) (-13) 10 0 (-11) 25)], [.q1w_cbv0 59608 .r (v6 (-19) 25 (-4) (-13) 10 5),
   .q1w_cbu0 223586 .r (v6 (-20) (-25) 12 18 9 1),
   .q1w_d0 68930 .r 3 8 (v6 6 4 (-22) (-5) 3 25),
   .q1w_maxdeg0 773031 .r (v6 25 16 (-7) (-4) (-15) (-19)),
   .q1w_du14 3146091 .r (v6 7 8 (-9) 25 (-9) 25),
   .q1w_d0 3966 .r 3 8 (v6 6 7 (-13) 25 (-6) 19),
   .q1w_cbu0 353697 .r (v6 16 (-2) (-20) 25 (-6) 6),
   .q1w_maxdeg0 108462 .r (v6 (-3) 17 (-11) 19 (-3) 25),
   .q1w_du14 7804807 .r (v6 10 12 (-1) (-24) (-3) (-25)),
   .q1w_abuv 100 .r 322 500 (v6 (-14) (-8) 14 (-25) 10 (-18))]⟩,
  sosPair := ⟨[.q2v 2415 .a .a false (v12 (-3) 0 0 0 (-6) 21 21 (-25) 13 (-18) (-18) 15)], [.q2v 201399 .a .b false (v12 7 (-20) 0 0 6 0 3 0 (-13) (-8) (-9) 25),
   .q2v 106244 .a .b false (v12 4 (-24) 0 0 8 0 (-2) 0 16 (-25) (-13) (-8)),
   .q2v 18047 .a .b false (v12 (-2) (-4) 0 0 3 0 (-25) 0 9 18 (-13) 4)], [.q2v 70960 .a .b true (v12 3 4 0 0 (-6) 0 12 0 (-21) 3 25 0),
   .q2v 6079 .a .b true (v12 1 (-5) 0 0 21 0 (-25) 0 8 0 (-13) 0)], [.q2v 185020 .a .r false (v12 15 18 0 0 (-13) (-22) 1 (-13) (-11) (-25) 6 (-13))], [.q2v 7098 .a .r true (v12 14 (-6) 0 0 (-13) 10 6 0 (-25) 25 16 0),
   .q2v 45273 .a .r true (v12 5 (-5) 0 0 (-25) 14 (-12) 0 (-9) 15 19 0),
   .q2v 3871 .a .r true (v12 18 11 0 0 4 18 (-16) 0 (-8) 2 (-25) 0)], [], [], [.q2v 3953760 .b .b false (v12 0 1 (-1) 0 0 0 0 0 0 (-25) 25 0),
   .q2v 720116 .b .b false (v12 (-24) (-24) (-24) (-24) 11 0 0 0 11 15 15 25),
   .q2v 1276342 .b .b false (v12 0 (-4) 4 0 0 0 0 0 0 (-25) 25 0)], [.q2v 3385 .b .r false (v12 (-25) 19 12 (-4) 4 (-5) 0 0 11 (-6) (-1) (-1)),
   .q2v 13084 .b .r false (v12 (-9) 22 13 (-25) (-4) (-7) 0 0 1 (-1) 11 0),
   .q2v 142684 .b .r false (v12 (-17) (-9) (-16) (-5) 0 23 0 0 (-1) 9 25 (-18)),
   .q2v 72334 .b .r false (v12 (-5) 8 0 (-2) 9 1 0 0 (-15) (-9) 25 5),
   .q2v 8907 .b .r false (v12 5 (-15) (-7) 25 1 8 0 0 (-12) 12 14 (-8)),
   .q2v 879019 .b .r false (v12 (-3) 4 2 7 (-11) 3 0 0 14 13 (-19) (-25))], [.q2v 3221657 .b .r true (v12 5 2 1 0 (-10) 16 0 0 (-11) 2 25 0),
   .q2v 191081 .b .r true (v12 2 19 (-13) 0 13 (-14) 0 0 (-14) 25 7 0)], [], [], [], [], [.q2v 183393 .r .r false (v12 0 3 (-3) 0 0 (-19) 19 0 0 (-25) 25 0),
   .q2v 1665 .r .r false (v12 16 (-11) (-11) 13 (-25) 5 5 2 (-3) 23 23 (-8)),
   .q2v 25569 .r .r false (v12 8 (-9) (-9) 15 9 19 19 (-25) (-8) (-8) (-8) 10),
   .q2v 2257892 .r .r false (v12 0 (-5) 5 0 0 (-25) 25 0 0 (-21) 21 0),
   .q2v 99507 .r .r false (v12 (-4) (-7) (-7) 1 8 (-8) (-8) (-25) 7 (-8) (-8) (-17))], [.q2v 147444 .r .r true (v12 0 21 (-21) 0 0 25 (-25) 0 0 22 (-22) 0),
   .q2v 59926 .r .r true (v12 15 1 1 0 (-25) 20 20 0 (-1) 9 9 0),
   .q2v 1489872 .r .r true (v12 0 8 (-8) 0 0 15 (-15) 0 0 25 (-25) 0),
   .q2v 763498 .r .r true (v12 0 5 (-5) 0 0 (-25) 25 0 0 (-14) 14 0),
   .q2v 1751057 .r .r true (v12 (-3) (-3) (-3) 0 4 (-25) (-25) 0 7 (-3) (-3) 0),
   .q2v 100012 .r .r true (v12 0 (-18) 18 0 0 (-7) 7 0 0 25 (-25) 0)]⟩
}
private theorem cert_C8_bok : cert_C8_b.ok = true := by decide +kernel
private theorem cert_C8_valid : certValid cert_C8_cfg cert_C8_b.allLin cert_C8_b.allSos = true := by decide +kernel
private theorem cert_C8_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C8_b) orb)) = true := by decide +kernel
private theorem cert_C8_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C8_b) orb)) = true := by decide +kernel
private lemma cert_C8_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C8_b.allLin cert_C8_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C8_b cert_C8_bok (allCanonOrbits_all_of_2 _ cert_C8_n0 cert_C8_n1)

/-- Certificate `C9` (`C9_H1_ab_lt_5_8`, mode `max_edge`, max_val = `-230172`). -/
private abbrev cert_C9_cfg : CertCfg := ⟨false, 197, 2000, 1, 9, 0, 1, 1, 1, 69, 200, 0, 1, 69, 200, 322, 500, 5, 8⟩
private def cert_C9_b : CertBuckets := {
  linAny := [.fcut_10R_A 5710400,
   .fcut_10R_B 6711082],
  linC0 := ⟨[], [.hcut_uv 2671407 .b,
   .hcut_vu 18357449 .b], [.hcut_uv 993438 .r,
   .hcut_vu 34255714 .r]⟩,
  linPair := ⟨[.ab_lb_uv 4364049 .a .a .b false false false 5 8,
   .du_le_dv 157450 .a .a .b false false true,
   .ab_lb_uv 583774 .a .a .b false true true 5 8,
   .degv_ub 1664741 .a .a .r false true true 69 200,
   .R01 20221 .a .a false], [.ab_lb_uv 1070176 .a .b .b false false false 5 8,
   .du_le_dv 57690444 .a .b .b false true false,
   .du_le_dv 430545574 .a .b .r false false true,
   .degv_ub 1028156 .a .b .r false true false 69 200,
   .ab_lb_uv 68497425 .a .b .r false true false 5 8,
   .du_le_dv 30668118 .a .b .r false true true,
   .ab_lb_uv 38495874 .a .b .r false true true 5 8,
   .R01 45300 .a .b false], [.du_le_dv 448720927 .a .b .r true false true,
   .ab_lb_uv 12322821 .a .b .r true false true 5 8,
   .ab_lb_uv 58836813 .a .b .r true true false 5 8,
   .comp_0 13990 .a .b true,
   .e_ub 2115079 .a .b true 1 9], [.du_le_dv 24370680 .a .r .r false false false,
   .ab_lb_uv 9029931 .a .r .r false false true 5 8,
   .ab_lb_uv 60205784 .a .r .r false true false 5 8,
   .ab_lb_uv 30412786 .a .r .r false true true 5 8,
   .Rv0 1917583 .a .r false,
   .R01 65641 .a .r false,
   .e_ub 30612788 .a .r false 1 9], [.degv_ub 79033 .a .r .r true true false 69 200,
   .cb_v0 15546402 .a .r .r true true false,
   .ab_lb_uv 74272295 .a .r .r true true false 5 8,
   .comp_0 5680 .a .r true,
   .eqAB_uv 2027777 .a .r true,
   .e_ub 25859292 .a .r true 1 9], [], [], [.du_le_dv 47015306 .b .b .r false true true,
   .ab_lb_uv 9359998 .b .b .r false true true 5 8,
   .Ru0 586238 .b .b false,
   .R01 105948 .b .b false], [.du_le_dv 202820532 .b .r .r false true false,
   .ab_lb_uv 81443906 .b .r .r false true false 5 8,
   .ab_lb_uv 94433667 .b .r .r false true true 5 8,
   .R01 53465 .b .r false], [.du_le_dv 210328942 .b .r .r true true false,
   .ab_lb_uv 106483964 .b .r .r true true false 5 8,
   .Ru0 113628 .b .r true,
   .e_ub 683249 .b .r true 1 9], [.cb_u0 11755112 .r .a .b false true false,
   .cb_u0 12444443 .r .a .b false true true,
   .cb_u0 31905808 .r .a .r false true true,
   .cb_v0 1211470 .r .a .r false true true,
   .Rv0 1199463 .r .a false], [.cb_v0 650921 .r .a .a true true false,
   .cb_v0 27954256 .r .a .b true false false,
   .cb_v0 20872985 .r .a .r true false true,
   .cb_u0 10318111 .r .a .r true true false,
   .Rv0 86199 .r .a true], [.cb_u0 14646788 .r .b .r false true false,
   .Ru0 290858 .r .b false], [.cb_u0 2265577 .r .b .r true false true,
   .cb_v0 48772 .r .b .r true false true,
   .Rv0 802279 .r .b true], [.ab_lb_uv 11230855 .r .r .r false false false 5 8,
   .cb_u0 1629695 .r .r .r false false true,
   .du_le_dv 79982198 .r .r .r false false true,
   .ab_lb_uv 90363165 .r .r .r false false true 5 8,
   .cb_u0 12471061 .r .r .r false true false,
   .ab_lb_uv 156376445 .r .r .r false true true 5 8,
   .R01 22117 .r .r false,
   .e_ub 17716480 .r .r false 1 9], [.Rv0 1089398 .r .r true,
   .e_ub 15045625 .r .r true 1 9]⟩,
  sosAny := [.q0v 88909 (v16 (-24) (-6) 2 (-2) (-15) (-6) 2 25 3 11 (-2) (-15) 3 11 4 (-4)),
   .q0w_compA 4612 (v3 (-21) (-6) 25),
   .q0w_compB 15740 (v3 1 (-24) 25),
   .q0w_eqAB 43847 (v3 (-24) 25 2),
   .q0w_eqAB 17297 (v3 (-13) (-14) 25),
   .q0w_eub 27837 1 9 (v3 (-22) 25 5),
   .q0v 54218 (v16 15 (-17) (-25) 9 17 (-17) (-25) (-19) 14 14 9 17 14 14 (-9) (-6)),
   .q0w_VNav 140783 (v3 (-25) 0 24),
   .q0w_eub 25697 1 9 (v3 25 (-2) (-9)),
   .q0w_compA 29980 (v3 (-25) 13 12),
   .q0w_compB 12144 (v3 (-25) 24 (-10)),
   .q0w_VNav 209295 (v3 (-18) 25 (-4)),
   .q0w_eub 68141 1 9 (v3 2 (-8) 25)],
  sosC0 := ⟨[.q1w_cbv0 4306 .a (v6 1 0 (-4) 10 (-12) 25),
   .q1w_heuv 27785 .a (v6 10 0 (-21) (-11) 0 25),
   .q1w_dudv 51862 .a (v6 10 0 (-25) 7 17 2),
   .q1w_abu0 20 .a 322 500 (v6 (-3) 0 (-14) (-25) 18 14),
   .q1w_dudv 303276 .a (v6 25 0 (-5) (-1) (-1) (-12))], [.q1w_cbu0 647 .b (v6 24 20 6 0 (-25) (-23)),
   .q1w_abuv 272 .b 322 500 (v6 (-20) (-5) 25 0 (-20) 12),
   .q1w_abuv 48 .b 322 500 (v6 (-23) (-6) 9 0 21 (-25)),
   .q1w_maxev0 1346 .b (v6 (-14) 17 11 0 (-19) 25)], [.q1w_cbu0 8329 .r (v6 16 19 (-9) (-25) (-2) (-3)),
   .q1w_cbv0 167132 .r (v6 (-21) (-20) 25 17 (-2) 4),
   .q1w_heuv 208703 .r (v6 (-10) (-20) 16 25 (-6) (-5)),
   .q1w_cbv0 8810 .r (v6 13 (-25) 0 (-3) 0 3),
   .q1w_dudv 531300 .r (v6 (-25) (-11) 16 12 3 (-19)),
   .q1w_d0 54 .r 69 200 (v6 2 (-25) 0 14 10 (-25)),
   .q1w_cbu0 37816 .r (v6 20 (-19) 17 21 (-10) (-25)),
   .q1w_cbv0 57957 .r (v6 (-25) (-5) 16 (-8) 16 0),
   .q1w_dudv 118329 .r (v6 25 1 4 0 (-9) (-11))]⟩,
  sosPair := ⟨[], [.q2v 9551 .a .b false (v12 (-8) (-15) 0 0 11 0 (-10) 0 20 4 (-25) (-19)),
   .q2v 915 .a .b false (v12 (-13) (-23) 0 0 9 0 11 0 5 11 (-25) 24)], [.q2v 312 .a .b true (v12 (-21) 25 0 0 0 0 3 0 (-8) 16 (-4) 0)], [.q2v 133 .a .r false (v12 (-7) 25 0 0 (-13) 18 13 (-8) (-5) (-2) 14 8),
   .q2v 35944 .a .r false (v12 (-25) (-21) 0 0 22 24 23 16 2 17 (-14) (-25))], [.q2v 5060 .a .r true (v12 9 (-6) 0 0 (-10) 20 (-5) 0 (-25) 0 25 0),
   .q2v 745861 .a .r true (v12 14 10 0 0 (-23) (-25) (-21) 0 11 0 15 0),
   .q2v 8119 .a .r true (v12 11 (-9) 0 0 (-1) (-25) 23 0 (-3) 6 2 0),
   .q2v 6667 .a .r true (v12 (-12) (-2) 0 0 (-4) (-7) 5 0 25 (-11) (-14) 0),
   .q2v 103065 .a .r true (v12 1 25 0 0 3 (-10) (-4) 0 (-3) 15 (-12) 0)], [], [], [.q2v 120 .b .b false (v12 (-25) 23 23 (-20) 2 0 0 0 4 (-7) (-7) 11),
   .q2v 703 .b .b false (v12 12 (-15) (-15) 4 4 0 0 0 (-25) 17 17 (-7)),
   .q2v 129 .b .b false (v12 6 14 14 (-25) 4 0 0 0 (-14) 6 6 13)], [.q2v 2571 .b .r false (v12 15 (-25) 2 10 (-5) (-22) 0 0 15 5 (-9) (-17))], [.q2v 1291 .b .r true (v12 (-16) (-9) 24 0 18 (-18) 0 0 (-25) 2 25 0)], [], [], [], [], [.q2v 42865 .r .r false (v12 0 17 (-17) 0 0 9 (-9) 0 0 25 (-25) 0),
   .q2v 85901 .r .r false (v12 10 23 23 25 (-12) (-18) (-18) (-24) 0 (-3) (-3) 6),
   .q2v 3169 .r .r false (v12 0 (-25) 25 0 0 15 (-15) 0 0 (-15) 15 0)], [.q2v 20747 .r .r true (v12 0 0 0 0 0 0 0 0 0 (-25) 25 0),
   .q2v 12776 .r .r true (v12 4 0 0 0 (-1) 0 0 0 (-25) 13 13 0),
   .q2v 40385 .r .r true (v12 0 4 (-4) 0 0 (-25) 25 0 0 (-17) 17 0),
   .q2v 40480 .r .r true (v12 0 (-25) 25 0 0 7 (-7) 0 0 (-16) 16 0)]⟩
}
private theorem cert_C9_bok : cert_C9_b.ok = true := by decide +kernel
private theorem cert_C9_valid : certValid cert_C9_cfg cert_C9_b.allLin cert_C9_b.allSos = true := by decide +kernel
private theorem cert_C9_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C9_b) orb)) = true := by decide +kernel
private theorem cert_C9_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C9_b) orb)) = true := by decide +kernel
private lemma cert_C9_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C9_b.allLin cert_C9_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C9_b cert_C9_bok (allCanonOrbits_all_of_2 _ cert_C9_n0 cert_C9_n1)

/-- Certificate `C10` (`C10_H1_eR_gt_3_500`, mode `max_edge`, max_val = `-120416`). -/
private abbrev cert_C10_cfg : CertCfg := ⟨false, 197, 2000, 1, 9, 0, 1, 3, 500, 69, 200, 0, 1, 69, 200, 5, 8, 0, 1⟩
private def cert_C10_b : CertBuckets := {
  linAny := [.fcut_10R_A 1291140,
   .fcut_10R_B 1490389],
  linC0 := ⟨[.fcut_xR1_A 2089045 .a], [.hcut_uv 83304 .b,
   .hcut_vu 17039762 .b], [.hcut_uv 3557720 .r,
   .fcut_xR1_A 2750347 .r,
   .fcut_xR1_B 2959931 .r,
   .fcut_ARx 320858 .r,
   .fcut_BRx 412667 .r]⟩,
  linPair := ⟨[.du_le_dv 747205 .a .a .b false true true,
   .ab_ub_uv 206585 .a .a .b false true true 5 8,
   .Rv0 285133 .a .a false,
   .e_ub 6899051 .a .a false 1 9,
   .eR_ub 123252 .a .a false 3 500], [.du_le_dv 1104360 .a .b .b false true false,
   .du_le_dv 46813049 .a .b .r false false true,
   .ab_ub_uv 4228326 .a .b .r false true true 5 8,
   .R01 19303 .a .b false], [.ab_ub_uv 1385554 .a .b .r true false false 5 8,
   .du_le_dv 58326333 .a .b .r true false true,
   .ab_ub_uv 124126 .a .b .r true true false 5 8,
   .comp_0 33299 .a .b true,
   .Rv0 33640 .a .b true,
   .e_ub 1419905 .a .b true 1 9,
   .eR_ub 14830 .a .b true 3 500], [.du_le_dv 4435802 .a .r .r false false false,
   .du_le_dv 22673777 .a .r .r false false true,
   .ab_ub_uv 481601 .a .r .r false true false 5 8,
   .ab_ub_uv 1776312 .a .r .r false true true 5 8,
   .Rv0 551851 .a .r false,
   .R01 8324 .a .r false,
   .e_ub 3749211 .a .r false 1 9,
   .eR_ub 30693 .a .r false 3 500], [.Rv0 254484 .a .r true,
   .e_ub 4255596 .a .r true 1 9], [], [], [.Ru0 1236620 .b .b false,
   .R01 55488 .b .b false,
   .e_ub 1787890 .b .b false 1 9,
   .eR_ub 114520 .b .b false 3 500], [.du_le_dv 9232651 .b .r .r false true true,
   .ab_ub_uv 3313968 .b .r .r false true true 5 8,
   .ab_ub_v0 21839 .b .r .r false true true 5 8,
   .Ru0 419817 .b .r false,
   .e_ub 5070884 .b .r false 1 9,
   .eR_ub 147932 .b .r false 3 500], [.e_ub 3254930 .b .r true 1 9,
   .eR_ub 221946 .b .r true 3 500], [], [.Ru0 235978 .r .a true], [], [.Rv0 254899 .r .b true], [.du_le_dv 62691109 .r .r .r false false true,
   .ab_ub_uv 1119258 .r .r .r false true true 5 8,
   .e_ub 11685837 .r .r false 1 9,
   .eR_ub 220443 .r .r false 3 500], [.e_ub 9745062 .r .r true 1 9,
   .eR_ub 218697 .r .r true 3 500]⟩,
  sosAny := [.q0v 2263 (v16 (-5) (-2) 25 9 2 (-2) 25 (-7) 10 (-3) 9 2 10 (-3) (-21) (-20)),
   .q0v 2040 (v16 (-25) 17 (-4) 12 22 17 (-4) 0 (-9) (-23) 12 22 (-9) (-23) 0 6),
   .q0v 238 (v16 0 3 11 3 (-11) 3 11 22 2 0 3 (-11) 2 0 (-25) (-1)),
   .q0w_VNau 21015 (v3 0 (-25) 21),
   .q0v 44669 (v16 19 (-25) (-16) 6 19 (-25) (-16) (-3) 0 (-3) 6 19 0 (-3) 5 (-6)),
   .q0w_compA 8198 (v3 (-25) 12 15),
   .q0w_compB 3170 (v3 20 (-25) 12),
   .q0v 27969 (v16 (-10) 3 4 0 (-9) 3 4 25 (-6) 7 0 (-9) (-6) 7 (-7) (-4)),
   .q0w_compB 2308 (v3 2 (-25) 24),
   .q0w_eqAB 3163 (v3 (-25) (-1) 21),
   .q0w_eqAB 28465 (v3 10 (-25) 11)],
  sosC0 := ⟨[.q1w_cbv0 5366 .a (v6 (-14) 0 (-2) (-15) 10 25),
   .q1w_abuv 899 .a 5 8 (v6 (-18) 0 25 (-3) 3 0),
   .q1w_d0 50 .a 69 200 (v6 25 0 (-12) (-22) (-6) (-14)),
   .q1w_cbv0 8466 .a (v6 19 0 10 2 (-18) (-25)),
   .q1w_dudv 4304 .a (v6 1 0 (-9) (-25) (-2) 18),
   .q1w_maxeu0 34008 .a (v6 (-25) 0 22 23 (-3) 12),
   .q1w_abu0 3910 .a 5 8 (v6 25 0 (-6) (-9) (-15) (-14)),
   .q1w_cbv0 4010 .a (v6 7 0 (-9) (-13) 11 (-25)),
   .q1w_maxeu0 13932 .a (v6 19 0 9 8 (-21) (-25)),
   .q1w_dudv 36159 .a (v6 19 0 (-6) (-25) 25 (-14)),
   .q1w_maxeu0 5762 .a (v6 (-11) 0 10 25 (-1) (-2))], [.q1w_d0 20 .b 69 200 (v6 23 11 (-25) 0 12 (-7)),
   .q1w_heuv 9775 .b (v6 (-6) (-14) (-14) 0 25 4),
   .q1w_maxev0 2516 .b (v6 7 22 8 0 (-11) (-25)),
   .q1w_cbu0 2306 .b (v6 0 (-3) 19 0 (-25) 6),
   .q1w_cbu0 12264 .b (v6 10 12 3 0 (-5) (-25)),
   .q1w_heuv 10044 .b (v6 9 9 (-25) 0 22 (-6)),
   .q1w_dudv 617 .b (v6 0 25 8 0 (-10) (-21))], [.q1w_cbu0 1890 .r (v6 2 (-3) (-25) 23 10 2),
   .q1w_cbv0 4779 .r (v6 (-23) (-24) 4 (-15) 25 6),
   .q1w_heuv 32907 .r (v6 9 25 (-9) 11 (-10) 17),
   .q1w_d0 685 .r 69 200 (v6 25 23 (-24) (-25) 1 (-2)),
   .q1w_cbv0 19308 .r (v6 (-25) 2 19 4 2 8),
   .q1w_heuv 28553 .r (v6 (-2) (-5) (-1) 25 (-6) 17),
   .q1w_dudv 72648 .r (v6 (-12) (-15) 9 (-12) 5 (-25)),
   .q1w_cbv0 17039 .r (v6 (-12) (-16) 11 25 (-3) 2),
   .q1w_dudv 121826 .r (v6 12 25 (-6) (-14) (-12) 16),
   .q1w_dudv 33008 .r (v6 25 (-16) 1 (-12) 3 0)]⟩,
  sosPair := ⟨[.q2v 451 .a .a false (v12 13 0 0 0 (-15) (-25) (-25) 14 (-16) 14 14 19),
   .q2v 2381 .a .a false (v12 0 0 0 0 0 (-1) 1 0 0 (-25) 25 0)], [.q2v 5071 .a .b false (v12 (-9) (-4) 0 0 (-14) 0 (-1) 0 25 6 11 (-20)),
   .q2v 23 .a .b false (v12 0 16 0 0 (-2) 0 7 0 (-17) 25 11 (-10))], [.q2v 2347 .a .b true (v12 (-16) (-5) 0 0 (-19) 0 (-7) 0 21 25 16 0),
   .q2v 803 .a .b true (v12 12 (-17) 0 0 (-13) 0 10 0 22 (-25) 2 0),
   .q2v 26456 .a .b true (v12 5 2 0 0 (-20) 0 (-20) 0 8 13 25 0)], [.q2v 3239 .a .r false (v12 2 14 0 0 3 12 3 20 (-11) 25 (-21) 2),
   .q2v 321 .a .r false (v12 (-12) 4 0 0 25 (-24) (-9) 0 14 (-10) (-23) (-1))], [.q2v 9716 .a .r true (v12 1 0 0 0 9 (-25) 12 0 5 (-2) (-5) 0),
   .q2v 17760 .a .r true (v12 7 (-25) 0 0 3 16 (-8) 0 (-4) (-6) 6 0),
   .q2v 6516 .a .r true (v12 (-15) 11 0 0 11 (-6) (-8) 0 22 (-1) (-25) 0),
   .q2v 71672 .a .r true (v12 (-13) (-23) 0 0 15 25 17 0 0 0 (-8) 0)], [], [], [.q2v 25 .b .b false (v12 (-25) 17 17 (-6) (-2) 0 0 0 15 (-5) (-5) 4),
   .q2v 404 .b .b false (v12 0 7 (-7) 0 0 0 0 0 0 25 (-25) 0),
   .q2v 3683 .b .b false (v12 0 5 (-5) 0 0 0 0 0 0 (-25) 25 0)], [.q2v 261 .b .r false (v12 (-4) 5 10 (-12) (-25) 20 0 0 11 9 7 3),
   .q2v 3575 .b .r false (v12 (-14) 2 3 (-6) 17 25 0 0 (-16) (-3) (-5) 4)], [.q2v 7020 .b .r true (v12 (-3) 12 (-3) 0 18 (-13) 0 0 (-25) 10 21 0),
   .q2v 580 .b .r true (v12 (-2) 17 (-9) 0 (-6) 6 0 0 3 25 (-9) 0)], [], [], [], [], [.q2v 14421 .r .r false (v12 0 (-6) 6 0 0 25 (-25) 0 0 8 (-8) 0),
   .q2v 17024 .r .r false (v12 0 (-17) 17 0 0 (-19) 19 0 0 (-25) 25 0),
   .q2v 1725 .r .r false (v12 0 25 (-25) 0 0 (-15) 15 0 0 19 (-19) 0),
   .q2v 1661 .r .r false (v12 (-8) (-14) (-14) (-11) 6 21 21 25 (-4) 3 3 (-16))], [.q2v 10759 .r .r true (v12 0 24 (-24) 0 0 (-6) 6 0 0 25 (-25) 0),
   .q2v 7617 .r .r true (v12 11 (-25) (-25) 0 (-14) 1 1 0 9 (-1) (-1) 0),
   .q2v 12562 .r .r true (v12 0 5 (-5) 0 0 25 (-25) 0 0 1 (-1) 0),
   .q2v 9748 .r .r true (v12 0 0 0 0 0 19 (-19) 0 0 25 (-25) 0),
   .q2v 1601 .r .r true (v12 1 (-2) (-2) 0 (-25) 15 15 0 6 (-2) (-2) 0),
   .q2v 15224 .r .r true (v12 0 (-22) 22 0 0 25 (-25) 0 0 3 (-3) 0),
   .q2v 739 .r .r true (v12 9 20 20 0 4 12 12 0 (-25) 9 9 0),
   .q2v 1223 .r .r true (v12 (-25) 21 21 0 (-24) 20 20 0 0 12 12 0),
   .q2v 8181 .r .r true (v12 0 25 (-25) 0 0 15 (-15) 0 0 11 (-11) 0)]⟩
}
private theorem cert_C10_bok : cert_C10_b.ok = true := by decide +kernel
private theorem cert_C10_valid : certValid cert_C10_cfg cert_C10_b.allLin cert_C10_b.allSos = true := by decide +kernel
private theorem cert_C10_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C10_b) orb)) = true := by decide +kernel
private theorem cert_C10_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C10_b) orb)) = true := by decide +kernel
private lemma cert_C10_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C10_b.allLin cert_C10_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C10_b cert_C10_bok (allCanonOrbits_all_of_2 _ cert_C10_n0 cert_C10_n1)

/-- Certificate `C11` (`C11_H2_ab_lt_89_125`, mode `max_edge`, max_val = `-2117444`). -/
private abbrev cert_C11_cfg : CertCfg := ⟨false, 1, 9, 1, 8, 0, 1, 1, 1, 3, 8, 0, 1, 3, 8, 361, 500, 89, 125⟩
private def cert_C11_b : CertBuckets := {
  linAny := [.fcut_10R_A 2510363,
   .fcut_10R_B 3430067],
  linC0 := ⟨[], [.hcut_uv 6314766 .b,
   .hcut_vu 6302091 .b], [.hcut_uv 562379 .r,
   .hcut_vu 10865048 .r]⟩,
  linPair := ⟨[.ab_lb_uv 506163 .a .a .b false false false 89 125,
   .cb_v0 180002 .a .a .b false false true,
   .ab_lb_uv 141318 .a .a .b false false true 89 125,
   .degv_ub 30604925 .a .a .r false true true 3 8,
   .Rv0 2024309 .a .a false,
   .R01 10600 .a .a false,
   .e_ub 1663398 .a .a false 1 8], [.ab_lb_uv 544418 .a .b .b false false false 89 125,
   .du_le_dv 716660 .a .b .b false true false,
   .ab_lb_uv 537721 .a .b .b false true false 89 125,
   .cb_v0 694271 .a .b .r false false true,
   .ab_lb_uv 866841 .a .b .r false false true 89 125,
   .degv_ub 2747876 .a .b .r false true false 3 8,
   .cb_v0 594409 .a .b .r false true false,
   .ab_lb_uv 62768 .a .b .r false true false 89 125,
   .ab_lb_uv 2461299 .a .b .r false true true 89 125,
   .R01 7729 .a .b false], [.du_le_dv 2863832 .a .b .r true false true,
   .ab_lb_uv 674363 .a .b .r true false true 89 125,
   .comp_0 10699 .a .b true,
   .Rv0 64759 .a .b true,
   .e_ub 51821 .a .b true 1 8], [.du_le_dv 231126245 .a .r .r false false true,
   .ab_lb_uv 2565631 .a .r .r false false true 89 125,
   .ab_lb_uv 64071 .a .r .r false true false 89 125,
   .du_le_dv 380184686 .a .r .r false true true,
   .ab_lb_uv 5145260 .a .r .r false true true 89 125,
   .Rv0 1974333 .a .r false,
   .R01 19973 .a .r false,
   .e_ub 8617472 .a .r false 1 8], [.degv_ub 34828106 .a .r .r true true false 3 8,
   .ab_lb_uv 1623794 .a .r .r true true false 89 125,
   .Rv0 1493547 .a .r true,
   .e_ub 8719723 .a .r true 1 8], [.cb_u0 1641282 .b .a .r false true false], [.maxe_v0 497137 .b .a .a true true false,
   .maxe_v0 1194880 .b .a .r true false true,
   .Ru0 3999 .b .a true], [.ab_lb_uv 535117 .b .b .r false false false 89 125,
   .R01 238 .b .b false], [.cb_01 203830 .b .r .a false true true,
   .ab_lb_uv 1258711 .b .r .r false false false 89 125,
   .degv_ub 44214791 .b .r .r false false true 3 8,
   .maxe_v0 3489031 .b .r .r false false true,
   .du_le_dv 399402012 .b .r .r false true false,
   .ab_lb_uv 3774958 .b .r .r false true false 89 125,
   .degv_ub 3076333 .b .r .r false true true 3 8,
   .Ru0 2247495 .b .r false,
   .R01 3165 .b .r false], [.du_le_dv 373782463 .b .r .r true true false,
   .ab_lb_uv 2779365 .b .r .r true true false 89 125,
   .Ru0 1815758 .b .r true], [.cb_u0 10670515 .r .a .a false false false,
   .cb_u0 2510053 .r .a .b false false false,
   .cb_v0 2673159 .r .a .b false false false,
   .cb_u0 946713 .r .a .b false true false,
   .cb_u0 20450945 .r .a .r false false false,
   .cb_u0 19760990 .r .a .r false true false,
   .cb_v0 26347214 .r .a .r false true false,
   .cb_u0 6537274 .r .a .r false true true], [.cb_v0 21371129 .r .a .r true false true,
   .cb_u0 5862094 .r .a .r true true false,
   .Rv0 255305 .r .a true], [.cb_u0 11704073 .r .b .b false true false,
   .cb_u0 17351157 .r .b .r false true false,
   .cb_v0 35428090 .r .b .r false true false,
   .cb_u0 7452185 .r .b .r false true true,
   .cb_v0 41767088 .r .b .r false true true,
   .Rv0 162797 .r .b false], [.cb_u0 17120130 .r .b .r true false true,
   .cb_v0 7905576 .r .b .r true true false], [.cb_01 781280 .r .r .a false false true,
   .cb_01 79518 .r .r .b false false true,
   .ab_lb_uv 477279 .r .r .r false false false 89 125,
   .cb_01 6215165 .r .r .r false false true,
   .ab_lb_uv 1601064 .r .r .r false false true 89 125,
   .cb_u0 55610410 .r .r .r false true false,
   .cb_v0 15319519 .r .r .r false true false,
   .du_le_dv 8938390 .r .r .r false true true,
   .ab_lb_uv 2369884 .r .r .r false true true 89 125,
   .e_ub 28995085 .r .r false 1 8], [.maxe_01 4822883 .r .r .r true false false,
   .e_ub 28762176 .r .r true 1 8]⟩,
  sosAny := [.q0v 3994 (v16 (-25) 10 5 (-6) (-11) 10 5 23 1 7 (-6) (-11) 1 7 (-12) 0),
   .q0w_compB 5154 (v3 12 (-25) 23),
   .q0w_VNav 11719 (v3 (-25) 23 (-2)),
   .q0w_VNav 39001 (v3 (-9) (-9) 25),
   .q0w_eqAB 9921 (v3 (-16) (-5) 25)],
  sosC0 := ⟨[.q1w_dudv 56487 .a (v6 (-2) 0 6 9 25 (-25))], [.q1w_heuv 20530 .b (v6 (-9) (-12) 25 0 (-18) (-20)),
   .q1w_abuv 253 .b 361 500 (v6 (-6) (-25) 15 0 (-9) (-1)),
   .q1w_abv0 7 .b 361 500 (v6 14 10 (-18) 0 25 (-13))], [.q1w_d0 9844 .r 3 8 (v6 (-11) (-19) 10 25 (-4) 7),
   .q1w_cbv0 24453 .r (v6 25 22 (-25) (-7) (-3) (-2)),
   .q1w_heuv 17340 .r (v6 (-16) 16 14 24 (-18) 25),
   .q1w_heuv 58508 .r (v6 (-4) 25 (-5) (-22) 7 10),
   .q1w_dudv 162001 .r (v6 (-8) (-25) 5 1 21 (-2)),
   .q1w_dudv 123302 .r (v6 7 (-5) (-6) 13 0 25),
   .q1w_abuv 5 .r 361 500 (v6 25 23 (-2) (-9) (-17) (-1)),
   .q1w_abuv 333 .r 361 500 (v6 (-1) 3 (-2) 25 (-12) 17)]⟩,
  sosPair := ⟨[], [.q2v 5404 .a .b false (v12 15 16 0 0 (-25) 0 (-25) 0 12 6 22 12)], [], [.q2v 41816 .a .r false (v12 (-7) 13 0 0 3 9 (-1) 4 (-5) 25 (-7) 0),
   .q2v 35808 .a .r false (v12 5 23 0 0 (-11) (-25) (-13) (-25) 12 5 1 0)], [.q2v 196 .a .r true (v12 3 2 0 0 22 (-4) (-25) 0 10 0 (-8) 0),
   .q2v 38022 .a .r true (v12 (-5) 25 0 0 (-8) (-14) (-6) 0 3 0 11 0)], [], [], [], [.q2v 42995 .b .r false (v12 (-5) (-20) (-8) (-18) 11 25 0 0 (-8) (-1) (-9) 0)], [.q2v 13640 .b .r true (v12 (-14) 25 (-9) 0 (-3) 1 0 0 (-7) 0 7 0),
   .q2v 99798 .b .r true (v12 (-25) (-23) (-24) 0 14 19 0 0 8 0 11 0)], [], [], [], [], [.q2v 87614 .r .r false (v12 (-6) 9 9 25 (-5) 2 2 6 (-7) 10 10 4),
   .q2v 139525 .r .r false (v12 3 9 9 9 (-1) (-12) (-12) (-25) 5 (-6) (-6) (-2)),
   .q2v 68719 .r .r false (v12 0 11 (-11) 0 0 12 (-12) 0 0 25 (-25) 0)], [.q2v 12757 .r .r true (v12 0 0 0 0 0 0 0 0 0 (-25) 25 0)]⟩
}
private theorem cert_C11_bok : cert_C11_b.ok = true := by decide +kernel
private theorem cert_C11_valid : certValid cert_C11_cfg cert_C11_b.allLin cert_C11_b.allSos = true := by decide +kernel
private theorem cert_C11_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C11_b) orb)) = true := by decide +kernel
private theorem cert_C11_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C11_b) orb)) = true := by decide +kernel
private lemma cert_C11_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C11_b.allLin cert_C11_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C11_b cert_C11_bok (allCanonOrbits_all_of_2 _ cert_C11_n0 cert_C11_n1)

/-- Certificate `C12a` (`C12a_core_eR_lt_43_1000`, mode `max_edge`, max_val = `-118680`). -/
private abbrev cert_C12a_cfg : CertCfg := ⟨false, 1, 8, 79, 500, 43, 1000, 1, 1, 2, 5, 0, 1, 2, 5, 361, 500, 0, 1⟩
private def cert_C12a_b : CertBuckets := {
  linAny := [],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.maxe_u0 262198411 .a .a .r false false true,
   .du_le_dv 45256789 .a .a .r false true true,
   .he_uv 72879640 .a .a .r false true true,
   .e_lb 139667 .a .a false 1 8,
   .eR_lb 269558 .a .a false 43 1000], [.he_uv 24092376 .a .b .r false false false,
   .he_uv 187844383 .a .b .r false false true,
   .he_uv 99162068 .a .b .r false true false,
   .du_le_dv 169560202 .a .b .r false true true,
   .he_uv 325098579 .a .b .r false true true,
   .maxe_u0 27103124 .a .b .r false true true,
   .e_lb 4857923 .a .b false 1 8,
   .eR_lb 233116 .a .b false 43 1000], [.he_uv 3894363 .a .b .b true true false,
   .maxe_u0 32103962 .a .b .b true true false,
   .maxe_01 44957587 .a .b .r true false false,
   .maxe_u0 150274000 .a .b .r true false false,
   .he_uv 219130561 .a .b .r true false true,
   .maxe_u0 241541553 .a .b .r true false true,
   .he_uv 268005531 .a .b .r true true false,
   .maxe_01 93945664 .a .b .r true true false,
   .maxe_u0 65278411 .a .b .r true true false], [.he_uv 404597461 .a .r .r false true true,
   .eR_lb 232284 .a .r false 43 1000], [.maxe_01 62761531 .a .r .a true false false,
   .maxe_01 144603728 .a .r .a true false true,
   .maxe_01 179417240 .a .r .b true false false,
   .maxe_01 203965757 .a .r .b true true false,
   .maxe_01 776431371 .a .r .r true false false,
   .maxe_01 240805674 .a .r .r true false true,
   .maxe_01 1343857909 .a .r .r true true false,
   .e_lb 60000472 .a .r true 1 8,
   .eR_lb 1244595 .a .r true 43 1000], [.maxe_v0 12713731 .b .a .r false false false,
   .maxe_v0 54535377 .b .a .r false true false,
   .maxe_v0 45817498 .b .a .r false true true], [.maxe_v0 396513724 .b .a .a true true false], [.he_uv 553476 .b .b .b false false false,
   .he_uv 721978221 .b .b .r false false true,
   .du_le_dv 73132191 .b .b .r false true true,
   .e_lb 2363421 .b .b false 1 8,
   .eR_lb 467896 .b .b false 43 1000], [.cb_01 1994320 .b .r .a false false true,
   .maxe_v0 144650088 .b .r .r false true true], [.maxe_01 67588181 .b .r .a true false true,
   .maxe_01 171860064 .b .r .a true true false,
   .maxe_01 12907661 .b .r .b true false true,
   .maxe_01 1072337869 .b .r .r true false false,
   .maxe_01 1041298041 .b .r .r true true false,
   .e_lb 24361296 .b .r true 1 8,
   .eR_lb 647868 .b .r true 43 1000], [.Ru0 10222541 .r .a false,
   .Rv0 307520 .r .a false], [.Ru0 10316293 .r .a true,
   .Rv0 4378041 .r .a true], [], [.Ru0 5056496 .r .b true,
   .Rv0 3712971 .r .b true], [.Rv0 6076731 .r .r false,
   .eR_lb 131670 .r .r false 43 1000], [.maxe_01 657443464 .r .r .a true false true,
   .maxe_01 550207510 .r .r .b true false true,
   .maxe_01 1774104596 .r .r .r true false false,
   .maxe_01 1648960455 .r .r .r true false true,
   .Ru0 67222409 .r .r true,
   .Rv0 64015834 .r .r true,
   .e_lb 21278526 .r .r true 1 8,
   .eR_lb 1350340 .r .r true 43 1000]⟩,
  sosAny := [.q0w_VNav 9949 (v3 (-25) (-25) 25),
   .q0w_elb 38502 1 8 (v3 0 16 (-25)),
   .q0v 79660 (v16 (-4) (-8) 8 6 (-15) (-8) 8 1 10 (-9) 6 (-15) 10 (-9) (-25) 16),
   .q0v 20608 (v16 2 11 (-15) 13 (-3) 11 (-15) 1 (-14) 10 13 (-3) (-14) 10 (-10) 25),
   .q0v 34046 (v16 (-25) (-13) 9 19 (-7) (-13) 9 16 (-12) 13 19 (-7) (-12) 13 3 (-21)),
   .q0v 20637 (v16 22 (-4) (-8) 12 (-16) (-4) (-8) (-4) (-20) 25 12 (-16) (-20) 25 20 (-25)),
   .q0v 111022 (v16 (-16) 9 11 (-12) 6 9 11 (-13) (-1) 3 (-12) 6 (-1) 3 25 (-14)),
   .q0v 115500 (v16 0 4 5 9 (-8) 4 5 0 6 (-13) 9 (-8) 6 (-13) (-4) (-25)),
   .q0v 47227 (v16 6 (-20) (-4) (-1) 25 (-20) (-4) 21 (-5) (-7) (-1) 25 (-5) (-7) 11 (-20)),
   .q0w_compB 5735 (v3 (-25) 24 0),
   .q0w_eqAB 3559 (v3 (-13) (-25) 19),
   .q0w_elb 6551 1 8 (v3 (-21) 16 25)],
  sosC0 := ⟨[.q1w_dudv 230696 .a (v6 (-6) 0 (-7) 0 1 25),
   .q1w_maxeu0 136020 .a (v6 25 0 (-14) (-2) (-8) 2),
   .q1w_heuv 52640 .a (v6 (-25) 0 10 1 13 (-10)),
   .q1w_abuv 5660 .a 361 500 (v6 (-4) 0 1 7 (-5) 25),
   .q1w_abuv 539 .a 361 500 (v6 (-22) 0 15 (-10) 19 (-25))], [.q1w_heuv 28521 .b (v6 (-7) (-12) (-9) 0 25 (-15)),
   .q1w_dudv 35631 .b (v6 25 (-12) 11 0 (-10) (-19)),
   .q1w_maxev0 53887 .b (v6 25 (-15) (-18) 0 (-8) 21),
   .q1w_maxev0 108655 .b (v6 0 5 (-25) 0 23 (-9)),
   .q1w_abuv 4092 .b 361 500 (v6 (-10) 3 2 0 (-5) 25),
   .q1w_d0 51077 .b 2 5 (v6 25 14 7 0 (-10) (-24)),
   .q1w_maxev0 312687 .b (v6 (-3) (-7) (-18) 0 (-6) 25),
   .q1w_abuv 961 .b 361 500 (v6 15 15 (-4) 0 (-11) 25),
   .q1w_heuv 16981 .b (v6 (-18) (-14) 14 0 25 (-20)),
   .q1w_dudv 55420 .b (v6 (-6) (-25) 17 0 (-5) 0),
   .q1w_abv0 500 .b 361 500 (v6 5 0 7 0 0 (-25))], [.q1w_heuv 234912 .r (v6 (-6) (-4) 8 (-15) (-15) 25),
   .q1w_heuv 368779 .r (v6 0 (-2) (-13) 25 (-7) 14),
   .q1w_cbv0 12495 .r (v6 (-7) 3 25 (-12) (-10) 3),
   .q1w_cbv0 295272 .r (v6 9 25 (-7) (-12) (-2) (-1)),
   .q1w_heuv 200359 .r (v6 (-10) 5 0 (-1) 25 (-25)),
   .q1w_heuv 113588 .r (v6 3 (-25) 5 (-11) 4 (-3)),
   .q1w_dudv 176841 .r (v6 (-22) (-25) 10 (-1) 8 (-12)),
   .q1w_d0 95124 .r 2 5 (v6 (-13) 7 (-4) 19 (-6) 25),
   .q1w_cbu0 83535 .r (v6 (-15) (-17) (-25) (-25) 19 22),
   .q1w_abuv 2960 .r 361 500 (v6 7 (-11) 2 (-11) 10 (-25))]⟩,
  sosPair := ⟨[.q2v 524904 .a .a false (v12 0 0 0 0 0 9 (-9) 0 0 25 (-25) 0)], [.q2v 559791 .a .b false (v12 2 0 0 0 (-10) 0 4 0 (-5) 4 17 25)], [.q2v 757183 .a .b true (v12 (-3) (-11) 0 0 (-1) 0 3 0 8 (-25) 9 0),
   .q2v 77153 .a .b true (v12 (-21) 25 0 0 (-8) 0 10 0 (-7) (-22) 3 0),
   .q2v 1015355 .a .b true (v12 (-3) 0 0 0 8 0 0 0 6 (-6) (-25) 0),
   .q2v 255891 .a .b true (v12 (-9) 13 0 0 (-14) 0 (-5) 0 (-2) 25 (-11) 0),
   .q2v 116070 .a .b true (v12 25 10 0 0 (-16) 0 (-5) 0 (-2) (-8) (-6) 0),
   .q2v 202835 .a .b true (v12 (-25) 3 0 0 10 0 (-1) 0 3 (-25) 23 0)], [], [.q2v 2345811 .a .r true (v12 3 (-8) 0 0 0 (-8) 3 0 15 (-25) 0 0),
   .q2v 63283 .a .r true (v12 (-25) 25 0 0 5 (-12) 6 0 20 (-11) (-9) 0)], [], [], [.q2v 211873 .b .b false (v12 0 12 (-12) 0 0 0 0 0 0 25 (-25) 0)], [.q2v 94968 .b .r false (v12 (-7) 5 (-6) (-1) 2 3 0 0 14 (-25) 22 (-20))], [.q2v 1638897 .b .r true (v12 0 8 (-3) 0 (-3) 8 0 0 (-15) 25 0 0),
   .q2v 1058 .b .r true (v12 (-1) 19 (-4) 0 25 (-22) 0 0 (-20) (-2) 25 0),
   .q2v 159145 .b .r true (v12 (-25) 0 15 0 (-13) 10 0 0 18 (-11) (-23) 0)], [], [], [], [], [.q2v 4002940 .r .r false (v12 0 (-11) 11 0 0 (-11) 11 0 0 (-25) 25 0)], [.q2v 794281 .r .r true (v12 0 3 (-3) 0 0 3 (-3) 0 0 25 (-25) 0),
   .q2v 203252 .r .r true (v12 0 (-3) 3 0 0 (-19) 19 0 0 (-25) 25 0),
   .q2v 730163 .r .r true (v12 (-11) 1 1 0 0 0 0 0 25 (-6) (-6) 0),
   .q2v 150602 .r .r true (v12 2 2 2 0 (-15) 9 9 0 25 (-7) (-7) 0),
   .q2v 887791 .r .r true (v12 0 (-13) 13 0 0 (-10) 10 0 0 (-25) 25 0)]⟩
}
private theorem cert_C12a_bok : cert_C12a_b.ok = true := by decide +kernel
private theorem cert_C12a_valid : certValid cert_C12a_cfg cert_C12a_b.allLin cert_C12a_b.allSos = true := by decide +kernel
private theorem cert_C12a_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C12a_b) orb)) = true := by decide +kernel
private theorem cert_C12a_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C12a_b) orb)) = true := by decide +kernel
private lemma cert_C12a_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C12a_b.allLin cert_C12a_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C12a_b cert_C12a_bok (allCanonOrbits_all_of_2 _ cert_C12a_n0 cert_C12a_n1)

/-- Certificate `C12b` (`C12b_core_duM_gt_26_125`, mode `max_edge`, max_val = `-1269600`). -/
private abbrev cert_C12b_cfg : CertCfg := ⟨false, 1, 8, 79, 500, 0, 1, 1, 1, 2, 5, 0, 1, 26, 125, 361, 500, 0, 1⟩
private def cert_C12b_b : CertBuckets := {
  linAny := [.fcut_10R_B 14628393],
  linC0 := ⟨[.hcut_vu 29696121 .a], [.hcut_vu 4683869 .b], [.hcut_vu 107333594 .r]⟩,
  linPair := ⟨[.degu_ub 8318902 .a .a .a false false false 26 125,
   .cb_01 4820318 .a .a .b false false true,
   .degu_ub 44182603 .a .a .b false false true 26 125,
   .e_lb 51165919 .a .a false 1 8], [.degu_ub 324413 .a .b .r false false false 26 125,
   .degu_ub 8896064 .a .b .r false false true 26 125,
   .degu_ub 36619571 .a .b .r false true false 26 125,
   .cb_v0 2062418133 .a .b .r false true true,
   .degu_ub 88487759 .a .b .r false true true 26 125,
   .eqAB_uv 2909690 .a .b false,
   .e_lb 118175589 .a .b false 1 8], [.maxe_01 17296596 .a .b .a true false false,
   .degu_ub 10296349 .a .b .b true true false 26 125,
   .degu_ub 47707265 .a .b .r true false false 26 125,
   .degu_ub 100919735 .a .b .r true true false 26 125], [.cb_01 102684353 .a .r .b false false true,
   .cb_01 204597728 .a .r .b false true true,
   .degu_ub 46574690 .a .r .r false false false 26 125,
   .cb_01 1311714 .a .r .r false false true,
   .degu_ub 88573999 .a .r .r false false true 26 125,
   .cb_01 19729519 .a .r .r false true false,
   .degu_ub 248558529 .a .r .r false true false 26 125,
   .degu_ub 175286915 .a .r .r false true true 26 125,
   .R01 68920 .a .r false,
   .e_lb 418573269 .a .r false 1 8], [.maxe_01 1634198910 .a .r .a true false false,
   .maxe_01 1200937508 .a .r .b true false false,
   .maxe_01 5056320862 .a .r .b true false true,
   .maxe_01 549244446 .a .r .b true true false,
   .maxe_01 15081702953 .a .r .r true false false,
   .maxe_01 13146142332 .a .r .r true false true,
   .maxe_01 2649742862 .a .r .r true true false,
   .e_lb 470743206 .a .r true 1 8], [.maxe_v0 2239808023 .b .a .a false true false,
   .maxe_v0 2301780608 .b .a .b false false false,
   .maxe_v0 37440144 .b .a .b false false true,
   .maxe_v0 2575187514 .b .a .r false false false,
   .maxe_v0 5282709417 .b .a .r false true false,
   .maxe_v0 3846380031 .b .a .r false true true], [.maxe_v0 5519073541 .b .a .b true false false,
   .maxe_v0 3413500228 .b .a .b true false true,
   .maxe_v0 2778550288 .b .a .r true false false,
   .maxe_v0 299176506 .b .a .r true false true,
   .Ru0 1548132 .b .a true], [.degu_ub 14755207 .b .b .b false false false 26 125,
   .maxe_v0 3032947649 .b .b .r false false false,
   .degu_ub 46684600 .b .b .r false false true 26 125,
   .maxe_v0 5142332043 .b .b .r false true false,
   .maxe_v0 2922772629 .b .b .r false true true,
   .R01 19618542 .b .b false,
   .e_lb 172582568 .b .b false 1 8], [.maxe_v0 7598135643 .b .r .r false false false,
   .degu_ub 21533825 .b .r .r false false false 26 125,
   .maxe_v0 6089123312 .b .r .r false false true,
   .degu_ub 46225390 .b .r .r false false true 26 125,
   .maxe_v0 15562947580 .b .r .r false true false,
   .degu_ub 75296414 .b .r .r false true false 26 125,
   .maxe_v0 13850990558 .b .r .r false true true,
   .degu_ub 59534921 .b .r .r false true true 26 125,
   .e_lb 182740334 .b .r false 1 8], [.maxe_01 110755876 .b .r .a true false false,
   .maxe_v0 5244202005 .b .r .r true true false,
   .degu_ub 33428493 .b .r .r true true false 26 125], [.cb_v0 196763234 .r .a .b false false true,
   .cb_u0 42687183 .r .a .b false true false,
   .cb_v0 2225395453 .r .a .r false true true], [.cb_v0 487891275 .r .a .b true false false,
   .cb_v0 2395624082 .r .a .b true false true,
   .cb_v0 2081580117 .r .a .r true true false], [.cb_v0 2326618981 .r .b .b false true false,
   .cb_v0 19065120 .r .b .r false true false,
   .cb_v0 1906131755 .r .b .r false true true,
   .Ru0 266925 .r .b false], [], [.cb_01 799697 .r .r .r false false true,
   .degu_ub 75886741 .r .r .r false false true 26 125,
   .cb_v0 2364607140 .r .r .r false true true,
   .e_lb 414585141 .r .r false 1 8], [.maxe_01 2297158644 .r .r .a true false false,
   .maxe_01 301205486 .r .r .b true false false,
   .maxe_01 1563509119 .r .r .b true false true,
   .maxe_01 6215437655 .r .r .r true false false,
   .maxe_01 7661907793 .r .r .r true false true,
   .Ru0 1082522 .r .r true,
   .e_lb 400043455 .r .r true 1 8]⟩,
  sosAny := [.q0w_compB 18995 (v3 17 (-25) 9),
   .q0w_elb 169435 1 8 (v3 0 25 (-25)),
   .q0v 123732 (v16 (-25) (-4) 1 (-20) 2 (-4) 1 9 7 (-4) (-20) 2 7 (-4) 12 (-11)),
   .q0w_elb 88265 1 8 (v3 25 (-25) 0),
   .q0v 243875 (v16 8 0 (-10) 5 10 0 (-10) (-25) 4 3 5 10 4 3 3 (-7)),
   .q0w_VNav 1797099 (v3 (-25) 19 (-3))],
  sosC0 := ⟨[.q1w_cbv0 1207663 .a (v6 (-5) 0 25 6 (-2) (-7)),
   .q1w_dudv 1112482 .a (v6 24 0 (-16) 16 (-24) 25),
   .q1w_cbv0 1315656 .a (v6 (-25) 0 (-15) 2 16 (-15)),
   .q1w_abuv 4069 .a 361 500 (v6 25 0 (-15) (-14) (-1) (-2)),
   .q1w_d0 43094 .a 2 5 (v6 0 0 5 21 (-25) 24),
   .q1w_cbv0 1352475 .a (v6 4 0 16 (-25) 17 (-7)),
   .q1w_maxeu0 6759706 .a (v6 (-1) 0 4 (-6) (-20) 25),
   .q1w_maxeu0 2751080 .a (v6 (-21) 0 25 13 (-7) (-7)),
   .q1w_abuv 100 .a 361 500 (v6 23 0 21 20 (-23) (-25)),
   .q1w_abu0 5544 .a 361 500 (v6 (-1) 0 (-18) (-10) 2 25)], [.q1w_d0 1259475 .b 2 5 (v6 8 (-12) 15 0 (-5) (-25)),
   .q1w_abv0 4319 .b 361 500 (v6 (-9) 3 25 0 (-19) (-4))], [.q1w_cbu0 2415603 .r (v6 25 14 (-20) (-10) 5 (-6)),
   .q1w_d0 275711 .r 2 5 (v6 (-17) 21 2 (-3) (-8) 25),
   .q1w_cbu0 865876 .r (v6 0 (-12) (-25) (-12) 20 8),
   .q1w_cbu0 557378 .r (v6 (-12) 18 0 (-10) (-6) 25),
   .q1w_cbv0 686658 .r (v6 17 (-20) (-17) 25 (-16) (-11)),
   .q1w_dudv 1809492 .r (v6 25 (-24) (-7) (-22) 12 (-25)),
   .q1w_cbu0 110158 .r (v6 (-19) 7 11 (-25) (-4) 12),
   .q1w_cbv0 1755203 .r (v6 (-25) 13 (-14) 20 (-9) 10),
   .q1w_cbv0 783005 .r (v6 16 (-3) (-25) 4 (-4) (-2)),
   .q1w_heuv 1460124 .r (v6 (-9) 11 (-4) (-5) (-2) 25),
   .q1w_dudv 10869019 .r (v6 (-5) 25 (-4) 7 (-9) 24),
   .q1w_dudv 128139 .r (v6 25 17 3 1 (-10) (-16)),
   .q1w_abuv 25455 .r 361 500 (v6 (-15) 17 (-2) 10 (-6) 25),
   .q1w_abuv 22926 .r 361 500 (v6 (-23) (-25) 15 14 1 (-1))]⟩,
  sosPair := ⟨[.q2v 932370 .a .a false (v12 0 0 0 0 0 (-12) 12 0 0 (-25) 25 0)], [], [.q2v 257049 .a .b true (v12 7 3 0 0 10 0 (-25) 0 15 7 (-20) 0),
   .q2v 8885888 .a .b true (v12 25 17 0 0 (-8) 0 (-7) 0 (-3) (-8) (-3) 0)], [.q2v 122093 .a .r false (v12 4 (-23) 0 0 5 4 7 (-25) 15 (-25) (-1) (-18))], [.q2v 4514329 .a .r true (v12 4 (-13) 0 0 (-4) (-5) 4 0 (-5) (-25) 25 0),
   .q2v 23027501 .a .r true (v12 (-8) (-25) 0 0 8 0 5 0 2 (-14) 14 0)], [], [], [.q2v 47655 .b .b false (v12 (-3) 13 13 (-14) 13 0 0 0 (-13) (-14) (-14) 25)], [.q2v 4173 .b .r false (v12 17 (-8) (-25) 6 (-16) (-11) 0 0 15 (-2) (-4) 14)], [.q2v 71862 .b .r true (v12 11 (-23) (-2) 0 3 (-20) 0 0 25 (-15) (-12) 0),
   .q2v 1548342 .b .r true (v12 11 (-14) 5 0 6 (-5) 0 0 9 (-25) (-2) 0)], [], [], [], [], [.q2v 7607 .r .r false (v12 8 (-7) (-7) (-7) 2 (-6) (-6) 3 5 (-3) (-3) (-25)),
   .q2v 27100 .r .r false (v12 (-20) (-25) (-25) (-22) 13 12 12 10 2 1 1 (-2))], [.q2v 3737 .r .r true (v12 (-25) 13 13 0 10 (-12) (-12) 0 19 (-8) (-8) 0),
   .q2v 35185 .r .r true (v12 0 25 (-25) 0 0 23 (-23) 0 0 1 (-1) 0)]⟩
}
private theorem cert_C12b_bok : cert_C12b_b.ok = true := by decide +kernel
private theorem cert_C12b_valid : certValid cert_C12b_cfg cert_C12b_b.allLin cert_C12b_b.allSos = true := by decide +kernel
private theorem cert_C12b_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C12b_b) orb)) = true := by decide +kernel
private theorem cert_C12b_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C12b_b) orb)) = true := by decide +kernel
private lemma cert_C12b_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C12b_b.allLin cert_C12b_b.allSos) g)) = true :=
  allCanons_neg_of_buckets cert_C12b_b cert_C12b_bok (allCanonOrbits_all_of_2 _ cert_C12b_n0 cert_C12b_n1)

end Helpers

/- ## Section 5: Main reduction theorem -/

private lemma four_e_sq_gt_of_density {n e a b : ℕ}
    (hn : 0 < n) (hb : 0 < b) (hdensity : a * n ^ 2 < b * e)
    (hthreshold : b ^ 2 ≤ 4 * a ^ 2 * n) :
    n ^ 2 * (n - 1) < 4 * e ^ 2 := by
  have hsquare := Nat.pow_lt_pow_left hdensity (show 2 ≠ 0 by decide)
  apply Nat.lt_of_mul_lt_mul_left (a := b ^ 2)
  calc
    b ^ 2 * (n ^ 2 * (n - 1)) < b ^ 2 * n ^ 2 * n := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ (4 * a ^ 2 * n) * n ^ 2 * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_right (n ^ 2) hthreshold)
    _ = 4 * (a * n ^ 2) ^ 2 := by ring
    _ < 4 * (b * e) ^ 2 := Nat.mul_lt_mul_of_pos_left hsquare (by decide)
    _ = b ^ 2 * (4 * e ^ 2) := by ring

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1.H4 := by
  intro hH1 hH2 hH3 hH4 V _ G hTF hn12 h934 h83 hmom hα h3col h4col hC5 hCaseB hquad hcub hVNa _ hHeavy hLight hTriCov
  classical
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ n →
      50 * (G.induce V').edgeSet.ncard > n ^ 2 := fun V' hV' => hno V' hV'
  have hn : 0 < n := by omega
  have he_pos : 0 < e := by
    have : 934 * n ^ 2 < 10000 * e := h934
    have : 0 < n ^ 2 := by positivity
    omega
  have hdeg25 : ∀ x : V, 5 * ((G.neighborSet x).ncard : ℤ) ≤ 2 * (n : ℤ) := fun x => by
    have := deg_lt_two_fifths_of_alpha G hTF hα x; omega
  have hab45 : ∀ x y : V, G.Adj x y →
      5 * (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ≤ 4 * (n : ℤ) :=
    fun x y _ => by linarith [hdeg25 x, hdeg25 y]
  have heR_le_n2 : ∀ u v : V,
      ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) ≤ (n : ℤ) ^ 2 := by
    intro u v
    have h1 : 2 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard ≤ n ^ 2 := by
      have hcr := crossEdges_self_eq_two_mul_induce G (Finset.univ.filter (fun z : V => z ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v)))
      have hle : crossEdges G (Finset.univ.filter (fun z : V => z ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v)))
          (Finset.univ.filter (fun z : V => z ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v))) ≤
          crossEdges G Finset.univ Finset.univ := by
        simp only [crossEdges_eq_sum_ite]
        refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hset : ((Finset.univ.filter (fun z : V => z ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v)) : Finset V) : Set V) =
          Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by ext z; simp
      rw [hset] at hcr
      rw [crossEdges_univ_eq_two_mul] at hle
      have h2 : 2 * e < n ^ 2 := by nlinarith
      exact (hcr.ge.trans hle).trans h2.le
    have hle : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard ≤
        2 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard := by
      simpa only [one_mul] using Nat.mul_le_mul_right
        (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard (by decide : 1 ≤ 2)
    exact_mod_cast hle.trans h1
  -- Free minimum-degree ceiling `δ < n / 4` from `hLight`
  have hδ14 : ∃ v : V, 4 * (G.neighborSet v).ncard < n := by
    obtain ⟨u', v', _, hlt⟩ := hLight
    by_cases hle : (G.neighborSet u').ncard ≤ (G.neighborSet v').ncard
    · exact ⟨u', by omega⟩
    · exact ⟨v', by omega⟩
  -- Ordered max-weight heavy edge `uM ~ vM` (`d(uM) ≤ d(vM)`)
  obtain ⟨uM, vM, huvM, hleM, hmaxM⟩ := exists_max_edge_ordered G he_pos
  have hcovM : n < 2 * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard) := by
    obtain ⟨u0, v0, huv0, h0⟩ := hHeavy
    have := hmaxM u0 v0 huv0; omega
  have hmodeM : ((G.neighborSet uM).ncard ≤ (G.neighborSet vM).ncard) ∧
      (n ≤ 2 * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard)) ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet uM).ncard + (G.neighborSet vM).ncard) := ⟨hleM, by omega, hmaxM⟩
  -- Maximum-degree vertex `uX` paired with max-degree neighbor `vX`
  obtain ⟨uX, vX, huvX, h4duX, hmaxX, hmaxNbrX⟩ := exists_max_deg_max_nbr G hHeavy
  have hmodeX : (n < 4 * (G.neighborSet uX).ncard) ∧
      (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet uX).ncard) ∧
      (∀ x : V, G.Adj uX x → (G.neighborSet x).ncard ≤ (G.neighborSet vX).ncard) := ⟨h4duX, hmaxX, hmaxNbrX⟩
  -- Step 1 (`C1`): `197 * n^2 < 2000 * e` (`e/n^2 > 0.0985`)
  have he197 : 197 * n ^ 2 < 2000 * e := by
    by_contra hle; push Not at hle
    have he8 : 8 * e ≤ n ^ 2 := by nlinarith
    have hα38 := alpha_lt_3_8_of_le_eighth G hn hH hα he8
    have hdeg38 : ∀ x : V, 8 * ((G.neighborSet x).ncard : ℤ) ≤ 3 * (n : ℤ) := fun x => by
      have hind : G.IsIndepSet (G.neighborSet x) := fun a ha b hb _ hab =>
        not_adj_of_common_nbr hTF ha hb hab
      have := hα38 (G.neighborSet x) hind; omega
    exact cert_refute G uM vM cert_C1_cfg
      ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvM, hmodeM,
       by dsimp only [cert_C1_cfg]; exact_mod_cast (show 934 * n ^ 2 ≤ 10000 * e by omega),
       by dsimp only [cert_C1_cfg]; exact_mod_cast hle, by dsimp only [cert_C1_cfg]; simp only [zero_mul, one_mul]; positivity, by simpa using heR_le_n2 uM vM,
       hdeg38, by dsimp only [cert_C1_cfg]; simp only [zero_mul, one_mul]; positivity, hdeg38 uM, hab45, by dsimp only [cert_C1_cfg]; simp only [zero_mul, one_mul]; positivity⟩
      cert_C1_b.allLin cert_C1_b.allSos cert_C1_valid cert_C1_neg
  -- Step 2 (`C2`): `∀ x ~ y, 500 * (d(x) + d(y)) < 364 * n`
  have hab364 : ∀ x y : V, G.Adj x y →
      500 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 364 * n := by
    have hM : 500 * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard) < 364 * n := by
      by_contra hge; push Not at hge
      exact cert_refute G uM vM cert_C2_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvM, hmodeM,
         by dsimp only [cert_C2_cfg]; exact_mod_cast (show 197 * n ^ 2 ≤ 2000 * e by omega),
         by dsimp only [cert_C2_cfg]; exact_mod_cast (show 500 * e ≤ 83 * n ^ 2 by omega),
         by dsimp only [cert_C2_cfg]; simp only [zero_mul, one_mul]; positivity, by simpa using heR_le_n2 uM vM,
         hdeg25, by dsimp only [cert_C2_cfg]; simp only [zero_mul, one_mul]; positivity, hdeg25 uM, hab45, by dsimp only [cert_C2_cfg]; exact_mod_cast hge⟩
        cert_C2_b.allLin cert_C2_b.allSos cert_C2_valid cert_C2_neg
    intro x y hxy; have := hmaxM x y hxy; omega
  have hab364_z : ∀ x y : V, G.Adj x y →
      500 * (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ≤ 364 * (n : ℤ) :=
    fun x y hxy => by have := hab364 x y hxy; omega
  -- Step 3 (`C3`): `500 * e < 79 * n^2` (`e/n^2 < 0.158`) via `max_deg_max_nbr`
  have he79 : 500 * e < 79 * n ^ 2 := by
    by_contra hge; push Not at hge
    exact cert_refute G uX vX cert_C3_cfg
      ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvX, hmodeX,
       by dsimp only [cert_C3_cfg]; exact_mod_cast hge, by dsimp only [cert_C3_cfg]; exact_mod_cast (show 500 * e ≤ 83 * n ^ 2 by omega),
       by dsimp only [cert_C3_cfg]; simp only [zero_mul, one_mul]; positivity, by simpa using heR_le_n2 uX vX,
       hdeg25, by dsimp only [cert_C3_cfg]; simp only [zero_mul, one_mul]; positivity, hdeg25 uX, hab364_z, by dsimp only [cert_C3_cfg]; simp only [zero_mul, one_mul]; positivity⟩
      cert_C3_b.allLin cert_C3_b.allSos cert_C3_valid cert_C3_neg
  -- Step 4 (`C4`): `∀ x ~ y, 500 * (d(x) + d(y)) < 361 * n` (`0.722`)
  have hab361 : ∀ x y : V, G.Adj x y →
      500 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 361 * n := by
    have hM : 500 * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard) < 361 * n := by
      by_contra hge; push Not at hge
      exact cert_refute G uM vM cert_C4_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvM, hmodeM,
         by dsimp only [cert_C4_cfg]; exact_mod_cast (show 197 * n ^ 2 ≤ 2000 * e by omega),
         by dsimp only [cert_C4_cfg]; exact_mod_cast (show 500 * e ≤ 79 * n ^ 2 by omega),
         by dsimp only [cert_C4_cfg]; simp only [zero_mul, one_mul]; positivity, by simpa using heR_le_n2 uM vM,
         hdeg25, by dsimp only [cert_C4_cfg]; simp only [zero_mul, one_mul]; positivity, hdeg25 uM, hab364_z, by dsimp only [cert_C4_cfg]; exact_mod_cast hge⟩
        cert_C4_b.allLin cert_C4_b.allSos cert_C4_valid cert_C4_neg
    intro x y hxy; have := hmaxM x y hxy; omega
  have hab361_z : ∀ x y : V, G.Adj x y →
      500 * (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ≤ 361 * (n : ℤ) :=
    fun x y hxy => by have := hab361 x y hxy; omega
  -- Step 5 (`C5`): `93 * n < 500 * d(uM)`
  have hduM93 : 93 * n < 500 * (G.neighborSet uM).ncard := by
    by_contra hle; push Not at hle
    exact cert_refute G uM vM cert_C5_cfg
      ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvM, hmodeM,
       by dsimp only [cert_C5_cfg]; exact_mod_cast (show 197 * n ^ 2 ≤ 2000 * e by omega),
       by dsimp only [cert_C5_cfg]; exact_mod_cast (show 500 * e ≤ 79 * n ^ 2 by omega),
       by dsimp only [cert_C5_cfg]; simp only [zero_mul, one_mul]; positivity, by simpa using heR_le_n2 uM vM,
       hdeg25, by dsimp only [cert_C5_cfg]; simp only [zero_mul, one_mul]; positivity, by dsimp only [cert_C5_cfg]; exact_mod_cast hle, hab361_z, by dsimp only [cert_C5_cfg]; simp only [zero_mul, one_mul]; positivity⟩
      cert_C5_b.allLin cert_C5_b.allSos cert_C5_valid cert_C5_neg
  -- Step 6 (`C6`): `250 * e(G[R_M]) < 11 * n^2` (`0.044`)
  have heR11 : 250 * (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).edgeSet.ncard < 11 * n ^ 2 := by
    by_contra hge; push Not at hge
    exact cert_refute G uM vM cert_C6_cfg
      ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvM, hmodeM,
       by dsimp only [cert_C6_cfg]; exact_mod_cast (show 197 * n ^ 2 ≤ 2000 * e by omega),
       by dsimp only [cert_C6_cfg]; exact_mod_cast (show 500 * e ≤ 79 * n ^ 2 by omega),
       by dsimp only [cert_C6_cfg]; exact_mod_cast hge, by simpa using heR_le_n2 uM vM,
       hdeg25, by dsimp only [cert_C6_cfg]; simp only [zero_mul, one_mul]; positivity, hdeg25 uM, hab361_z, by dsimp only [cert_C6_cfg]; simp only [zero_mul, one_mul]; positivity⟩
      cert_C6_b.allLin cert_C6_b.allSos cert_C6_valid cert_C6_neg
  -- Case split on density thresholds `9 * e ≤ n^2`, `8 * e ≤ n^2`, and chromatic number
  by_cases he9 : 9 * e ≤ n ^ 2
  · -- Leaf `H1`: Ultra-low non-4-colorable band (`197 * n^2 < 2000 * e` and `9 * e ≤ n^2`)
    have hnot4 : ¬ G.Colorable 4 := fun hc4 => by have := h4col hc4; omega
    have hnotBipR : ¬ (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).Colorable 2 :=
      not_bipartite_R_of_not_four_colorable G hTF hnot4 uM vM
    have he8 : 8 * e ≤ n ^ 2 := by omega
    have hα38 := alpha_lt_3_8_of_le_eighth G hn hH hα he8
    have hdeg38 : ∀ x : V, 8 * ((G.neighborSet x).ncard : ℤ) ≤ 3 * (n : ℤ) := fun x => by
      have hind : G.IsIndepSet (G.neighborSet x) := fun a ha b hb _ hab =>
        not_adj_of_common_nbr hTF ha hb hab
      have := hα38 (G.neighborSet x) hind; omega
    -- Step 7 (`C7`): `∀ x ~ y, 500 * (d(x) + d(y)) < 322 * n`
    have hab322 : ∀ x y : V, G.Adj x y →
        500 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 322 * n := by
      have hM : 500 * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard) < 322 * n := by
        by_contra hge; push Not at hge
        exact cert_refute G uM vM cert_C7_cfg
          ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvM, hmodeM,
           by dsimp only [cert_C7_cfg]; exact_mod_cast (show 197 * n ^ 2 ≤ 2000 * e by omega),
           by dsimp only [cert_C7_cfg]; exact_mod_cast (show 9 * e ≤ 1 * n ^ 2 by omega), by dsimp only [cert_C7_cfg]; simp only [zero_mul, one_mul]; positivity, by simpa using heR_le_n2 uM vM,
           hdeg38, by dsimp only [cert_C7_cfg]; simp only [zero_mul, one_mul]; positivity, hdeg38 uM, hab45, by dsimp only [cert_C7_cfg]; exact_mod_cast hge⟩
          cert_C7_b.allLin cert_C7_b.allSos cert_C7_valid cert_C7_neg
      intro x y hxy; have := hmaxM x y hxy; omega
    have hab322_z : ∀ x y : V, G.Adj x y →
        500 * (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ≤ 322 * (n : ℤ) :=
      fun x y hxy => by have := hab322 x y hxy; omega
    -- Step 8 (`C8`): `∀ v, 200 * d(v) < 69 * n` (`Δ < 0.345 n`) via `max_deg_max_nbr`
    have hDelta69 : ∀ x : V, 200 * (G.neighborSet x).ncard < 69 * n := by
      have hX : 200 * (G.neighborSet uX).ncard < 69 * n := by
        by_contra hge; push Not at hge
        exact cert_refute G uX vX cert_C8_cfg
          ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvX, hmodeX,
           by dsimp only [cert_C8_cfg]; exact_mod_cast (show 197 * n ^ 2 ≤ 2000 * e by omega),
           by dsimp only [cert_C8_cfg]; exact_mod_cast (show 9 * e ≤ 1 * n ^ 2 by omega), by dsimp only [cert_C8_cfg]; simp only [zero_mul, one_mul]; positivity, by simpa using heR_le_n2 uX vX,
           hdeg38, by dsimp only [cert_C8_cfg]; exact_mod_cast hge, hdeg38 uX, hab322_z, by dsimp only [cert_C8_cfg]; simp only [zero_mul, one_mul]; positivity⟩
          cert_C8_b.allLin cert_C8_b.allSos cert_C8_valid cert_C8_neg
      intro x; have := hmaxX x; omega
    have hdeg69_z : ∀ x : V, 200 * ((G.neighborSet x).ncard : ℤ) ≤ 69 * (n : ℤ) :=
      fun x => by have := hDelta69 x; omega
    -- Step 9 (`C9`): `∀ x ~ y, 8 * (d(x) + d(y)) < 5 * n` (`0.625`)
    have hab58 : ∀ x y : V, G.Adj x y →
        8 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 5 * n := by
      have hM : 8 * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard) < 5 * n := by
        by_contra hge; push Not at hge
        exact cert_refute G uM vM cert_C9_cfg
          ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvM, hmodeM,
           by dsimp only [cert_C9_cfg]; exact_mod_cast (show 197 * n ^ 2 ≤ 2000 * e by omega),
           by dsimp only [cert_C9_cfg]; exact_mod_cast (show 9 * e ≤ 1 * n ^ 2 by omega), by dsimp only [cert_C9_cfg]; simp only [zero_mul, one_mul]; positivity, by simpa using heR_le_n2 uM vM,
           hdeg69_z, by dsimp only [cert_C9_cfg]; simp only [zero_mul, one_mul]; positivity, hdeg69_z uM, hab322_z, by dsimp only [cert_C9_cfg]; exact_mod_cast hge⟩
          cert_C9_b.allLin cert_C9_b.allSos cert_C9_valid cert_C9_neg
      intro x y hxy; have := hmaxM x y hxy; omega
    have hab58_z : ∀ x y : V, G.Adj x y →
        8 * (((G.neighborSet x).ncard : ℤ) + ((G.neighborSet y).ncard : ℤ)) ≤ 5 * (n : ℤ) :=
      fun x y hxy => by have := hab58 x y hxy; omega
    -- Step 10 (`C10`): `3 * n^2 < 500 * e(G[R_M])` (`0.006`)
    have heR3 : 3 * n ^ 2 < 500 * (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).edgeSet.ncard := by
      by_contra hle; push Not at hle
      exact cert_refute G uM vM cert_C10_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvM, hmodeM,
         by dsimp only [cert_C10_cfg]; exact_mod_cast (show 197 * n ^ 2 ≤ 2000 * e by omega),
         by dsimp only [cert_C10_cfg]; exact_mod_cast (show 9 * e ≤ 1 * n ^ 2 by omega), by simp,
         by
           change (500 : ℤ) * _ ≤ 3 * (n : ℤ) ^ 2
           exact_mod_cast hle,
         hdeg69_z, by simp, hdeg69_z uM, hab58_z, by simp; positivity⟩
        cert_C10_b.allLin cert_C10_b.allSos cert_C10_valid cert_C10_neg
    have hC4_26 : 26 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := fun hn26 =>
      exists_C4_of_four_e_sq_gt G hTF
        (four_e_sq_gt_of_density hn (by decide) he197 (by omega))
    obtain ⟨V', hV1, hV2⟩ := hH1 V G hTF hn12 he197 he9 hnot4 hmom hα38 hC5 hCaseB hquad hcub
      hVNa hDelta69 hδ14 hab58 ⟨uM, vM, huvM, hleM, hcovM, hduM93, hmaxM, heR3, heR11, hnotBipR⟩
      hLight hTriCov hC4_26
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  · push Not at he9
    by_cases he8 : 8 * e ≤ n ^ 2
    · -- Leaf `H2`: Intermediate sliver (`n^2 < 9 * e` and `8 * e ≤ n^2`)
      have hα38 := alpha_lt_3_8_of_le_eighth G hn hH hα he8
      have hdeg38 : ∀ x : V, 8 * ((G.neighborSet x).ncard : ℤ) ≤ 3 * (n : ℤ) := fun x => by
        have hind : G.IsIndepSet (G.neighborSet x) := fun a ha b hb _ hab =>
          not_adj_of_common_nbr hTF ha hb hab
        have := hα38 (G.neighborSet x) hind; omega
      -- Step 11 (`C11`): `∀ x ~ y, 125 * (d(x) + d(y)) < 89 * n`
      have hab89 : ∀ x y : V, G.Adj x y →
          125 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 89 * n := by
        have hM : 125 * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard) < 89 * n := by
          by_contra hge; push Not at hge
          exact cert_refute G uM vM cert_C11_cfg
            ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvM, hmodeM,
             by dsimp only [cert_C11_cfg]; exact_mod_cast (show 1 * n ^ 2 ≤ 9 * e by omega),
             by dsimp only [cert_C11_cfg]; exact_mod_cast (show 8 * e ≤ 1 * n ^ 2 by omega), by dsimp only [cert_C11_cfg]; simp only [zero_mul, one_mul]; positivity, by simpa using heR_le_n2 uM vM,
             hdeg38, by dsimp only [cert_C11_cfg]; simp only [zero_mul, one_mul]; positivity, hdeg38 uM, hab361_z, by dsimp only [cert_C11_cfg]; exact_mod_cast hge⟩
            cert_C11_b.allLin cert_C11_b.allSos cert_C11_valid cert_C11_neg
        intro x y hxy; have := hmaxM x y hxy; omega
      have hC4_21 : 21 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := fun hn21 =>
        exists_C4_of_four_e_sq_gt G hTF
          (four_e_sq_gt_of_density hn (by decide) (show 1 * n ^ 2 < 9 * e by simpa using he9)
            (by omega))
      obtain ⟨V', hV1, hV2⟩ := hH2 V G hTF hn12 he9 he8 hmom hα38 h3col hC5 hCaseB hquad hcub
        hVNa hδ14 hab89 ⟨uM, vM, huvM, hleM, hcovM, hduM93, hmaxM, heR11⟩ hLight hTriCov hC4_21
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · -- Dense core (`n^2 < 8 * e` and `500 * e < 79 * n^2`)
      push Not at he8
      -- Step 12a (`C12a`): `1000 * e(G[R_M]) < 43 * n^2`
      have heR43 : 1000 * (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).edgeSet.ncard < 43 * n ^ 2 := by
        by_contra hge; push Not at hge
        exact cert_refute G uM vM cert_C12a_cfg
          ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvM, hmodeM,
           by dsimp only [cert_C12a_cfg]; exact_mod_cast (show 1 * n ^ 2 ≤ 8 * e by omega),
           by dsimp only [cert_C12a_cfg]; exact_mod_cast (show 500 * e ≤ 79 * n ^ 2 by omega),
           by dsimp only [cert_C12a_cfg]; exact_mod_cast hge, by simpa using heR_le_n2 uM vM,
           hdeg25, by dsimp only [cert_C12a_cfg]; simp only [zero_mul, one_mul]; positivity, hdeg25 uM, hab361_z, by dsimp only [cert_C12a_cfg]; simp only [zero_mul, one_mul]; positivity⟩
          cert_C12a_b.allLin cert_C12a_b.allSos cert_C12a_valid cert_C12a_neg
      -- Step 12b (`C12b`): `26 * n < 125 * d(uM)`
      have hduM26 : 26 * n < 125 * (G.neighborSet uM).ncard := by
        by_contra hle; push Not at hle
        exact cert_refute G uM vM cert_C12b_cfg
          ⟨hn, hTF, hH, hα, hCaseB, hVNa, huvM, hmodeM,
           by dsimp only [cert_C12b_cfg]; exact_mod_cast (show 1 * n ^ 2 ≤ 8 * e by omega),
           by dsimp only [cert_C12b_cfg]; exact_mod_cast (show 500 * e ≤ 79 * n ^ 2 by omega),
           by dsimp only [cert_C12b_cfg]; simp only [zero_mul, one_mul]; positivity, by simpa using heR_le_n2 uM vM,
           hdeg25, by dsimp only [cert_C12b_cfg]; simp only [zero_mul, one_mul]; positivity, by dsimp only [cert_C12b_cfg]; exact_mod_cast hle, hab361_z, by dsimp only [cert_C12b_cfg]; simp only [zero_mul, one_mul]; positivity⟩
          cert_C12b_b.allLin cert_C12b_b.allSos cert_C12b_valid cert_C12b_neg
      have hC4_16 : 16 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := fun hn16 =>
        exists_C4_of_four_e_sq_gt G hTF
          (four_e_sq_gt_of_density hn (by decide) (show 1 * n ^ 2 < 8 * e by simpa using he8)
            (by omega))
      by_cases h3 : G.Colorable 3
      · -- Leaf `H3`: 3-colorable dense core
        have hcol3_sorted := exists_sorted_three_coloring G h3 hα
        obtain ⟨V', hV1, hV2⟩ := hH3 V G hTF hn12 he8 he79 hmom hα hcol3_sorted hC5 hCaseB hquad hcub
          hVNa hδ14 hab361 ⟨uM, vM, huvM, hleM, hcovM, hduM26, hmaxM, heR43⟩ hLight hTriCov hC4_16
        exact absurd hV2 (not_le.mpr (hH V' hV1))
      · -- Leaf `H4`: Non-3-colorable dense core
        have hnotBipR : ¬ G.Colorable 4 →
            ¬ (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).Colorable 2 :=
          fun h4 => not_bipartite_R_of_not_four_colorable G hTF h4 uM vM
        obtain ⟨V', hV1, hV2⟩ := hH4 V G hTF hn12 he8 he79 hmom hα h3 hC5 hCaseB hquad hcub
          hVNa hδ14 hab361 ⟨uM, vM, huvM, hleM, hcovM, hduM26, hmaxM, heR43, hnotBipR⟩ hLight hTriCov hC4_16
        exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1
