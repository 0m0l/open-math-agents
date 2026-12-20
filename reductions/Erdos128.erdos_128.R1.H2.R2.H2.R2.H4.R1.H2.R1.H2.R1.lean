import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H2.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H2.R1.H2


open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1

/-- `H1`: Non-4-colorable heavy-edge triple-sub-half core with `(G.induce R).Colorable 3`
(so `G` is pair-covering 5-colorable `V = N(u) ⊔ N(v) ⊔ R1 ⊔ R2 ⊔ R3`), density narrowed
to `53/500 < e/n^2 < 1147/10000`, `α < 355n/1000`, max edge `< 5191n/10000`,
`|R1| < 332n/1000`, and min-degree `< 57n/250` with all incident edges sub-half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v : V => (N v).ncard
    G.CliqueFree 3 → 23 ≤ n → ¬ G.Colorable 4 → ¬ G.Colorable 3 →
    53 * n ^ 2 < 500 * e → 10000 * e < 1147 * n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 355 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (N u ∪ N w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ N v)).edgeSet.ncard < (n - 1 - d v) * (n - 2 * d v)) →
    (∃ w : V, (∀ x, d w ≤ d x) ∧ 250 * d w < 57 * n ∧
      ∀ y, G.Adj w y → 2 * (d w + d y) ≤ n ∧ 500 * d y < 139 * n) →
    (∀ x y : V, G.Adj x y → 10000 * (d x + d y) < 5191 * n) →
    (∃ u v : V, let R := Set.univ \ (N u ∪ N v)
      G.Adj u v ∧ d u ≤ d v ∧ n < 2 * (d u + d v) ∧
      2395 * n < 10000 * d u ∧ 10000 * d u < 2596 * n ∧
      n < 4 * d v ∧ 10000 * d v < 2632 * n ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1744 * n ^ 2 < 100000 * (G.induce R).edgeSet.ncard ∧
      100000 * (G.induce R).edgeSet.ncard < 2146 * n ^ 2 ∧
      ¬ (G.induce R).Colorable 2 ∧ (G.induce R).Colorable 3 ∧
      ∃ R1 R2 R3 : Set V,
        G.IsIndepSet R1 ∧ G.IsIndepSet R2 ∧ G.IsIndepSet R3 ∧
        Disjoint R1 R2 ∧ Disjoint R1 R3 ∧ Disjoint R2 R3 ∧ R1 ∪ R2 ∪ R3 = R ∧
        R3.ncard ≤ R2.ncard ∧ R2.ncard ≤ R1.ncard ∧ 1000 * R1.ncard < 332 * n) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (N a ∪ N b ∪ N c).ncard < n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H2`: Non-4-colorable heavy-edge triple-sub-half core with `¬ (G.induce R).Colorable 3`,
forcing `28 ≤ n`, `14 ≤ |R|`, `17 ≤ e(G[R])`, `10000*e < 1153*n^2`, `1000*α < 357*n`,
`1000*(d(x)+d(y)) < 521*n`, oriented heavy edge `0.2385 < d(u)/n < 0.2605`,
`0.2500 < d(v)/n < 0.2642`, `1724*n^2 < 100000*e(G[R]) < 2182*n^2`, and min-degree `< 57n/250`
with all incident edges sub-half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v : V => (N v).ncard
    G.CliqueFree 3 → 28 ≤ n → ¬ G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 10 * e → 10000 * e < 1153 * n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 357 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (N u ∪ N w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ N v)).edgeSet.ncard < (n - 1 - d v) * (n - 2 * d v)) →
    (∃ w : V, (∀ x, d w ≤ d x) ∧ 250 * d w < 57 * n ∧
      ∀ y, G.Adj w y → 2 * (d w + d y) ≤ n ∧ 500 * d y < 139 * n) →
    (∀ x y : V, G.Adj x y → 1000 * (d x + d y) < 521 * n) →
    (∃ u v : V, let R := Set.univ \ (N u ∪ N v)
      G.Adj u v ∧ d u ≤ d v ∧ n < 2 * (d u + d v) ∧
      2385 * n < 10000 * d u ∧ 10000 * d u < 2605 * n ∧
      n < 4 * d v ∧ 10000 * d v < 2642 * n ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
      14 ≤ R.ncard ∧ 17 ≤ (G.induce R).edgeSet.ncard ∧
      1724 * n ^ 2 < 100000 * (G.induce R).edgeSet.ncard ∧
      100000 * (G.induce R).edgeSet.ncard < 2182 * n ^ 2 ∧
      ¬ (G.induce R).Colorable 3) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (N a ∪ N b ∪ N c).ncard < n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

section Helpers

/-! ## Section 1: Graph counting, fractional cuts, and `indep_density_coupling` -/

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

private lemma crossEdges_eq_sum_univ_ite {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (crossEdges G A B : ℤ) =
      ∑ x : V, ∑ y : V, if x ∈ A ∧ y ∈ B ∧ G.Adj x y then (1 : ℤ) else 0 := by
  rw [crossEdges_eq_sum_ite]; push_cast
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      by_cases h : G.Adj x y <;> simp [hx, hy, h]
    · intro y _ hy; simp [hy]
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]

private lemma comp_lb_W {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (W : Finset V) (hW : Fintype.card V ≤ 2 * #W) :
    4 * (#W : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hW_pos : (0 : ℚ) < (#W : ℚ) := by
    have : 0 < #W := by omega
    exact_mod_cast this
  have hW_q : (n : ℚ) ≤ 2 * (#W : ℚ) := by exact_mod_cast hW
  let w : ℚ := (n : ℚ) / (2 * (#W : ℚ))
  have hw0 : 0 ≤ w := div_nonneg (le_of_lt hn_pos) (by linarith)
  have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr hW_q
  let x : V → ℚ := fun v => if v ∈ W then w else 0
  have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := fun v => by
    dsimp only [x]; split_ifs <;> constructor <;> linarith
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
    rw [← Finset.sum_subset (Finset.subset_univ W) (fun v _ hv => by simp [x, hv])]
    have : ∑ v ∈ W, x v = (#W : ℚ) * w := by
      trans ∑ _v ∈ W, w
      · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
      · simp
    rw [this]; dsimp only [w]; field_simp [ne_of_gt hW_pos]; linarith
  have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', h1, h2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd h2 (not_le.mpr (hH V' h1))
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
      w ^ 2 * (crossEdges G W W : ℚ) := by
    rw [← Finset.sum_subset (Finset.subset_univ W)]
    · rw [crossEdges_eq_sum_ite]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_subset (Finset.subset_univ W), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp only [x, hu, hv, ↓reduceIte, mul_ite, mul_one, mul_zero, sq]
      · intro v _ hv; simp [x, hv]
    · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [x, hu]
  rw [hquad] at hedge_gt
  have hmul : 4 * (#W : ℚ) ^ 2 * (n : ℚ) ^ 2 < 4 * (#W : ℚ) ^ 2 * (25 * (w ^ 2 * (crossEdges G W W : ℚ))) :=
    mul_lt_mul_of_pos_left hedge_gt (by positivity)
  have hsimp : 4 * (#W : ℚ) ^ 2 * (25 * (w ^ 2 * (crossEdges G W W : ℚ))) =
      25 * (crossEdges G W W : ℚ) * (n : ℚ) ^ 2 := by
    dsimp only [w]; field_simp [ne_of_gt hW_pos]; ring
  rw [hsimp] at hmul
  have hlt : 4 * (#W : ℚ) ^ 2 < 25 * (crossEdges G W W : ℚ) := by nlinarith
  exact_mod_cast hlt

/-- Unified fractional cut for an independent set `I` and disjoint `S` with `2*|S| ≤ n` and
`n ≤ 2*(|I| + |S|)`: forces `2 * |I| * n^2 ≤ 50 * e(I, S) * (n - 2*|S|) + 50 * (2*e(G[S])) * |I|`. -/
private lemma indep_bipartite_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I S : Finset V)
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hS_le : 2 * #S ≤ Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#I + #S)) :
    2 * (#I : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤
      50 * (crossEdges G I S : ℤ) * ((Fintype.card V : ℤ) - 2 * (#S : ℤ)) +
      50 * (crossEdges G S S : ℤ) * (#I : ℤ) := by
  set n := Fintype.card V
  by_cases hI0 : #I = 0
  · have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI0
    subst hI_empty; simp [crossEdges]
  · have hI_pos : 0 < #I := Nat.pos_of_ne_zero hI0
    have hIq_pos : (0 : ℚ) < (#I : ℚ) := by exact_mod_cast hI_pos
    have hS_le_q : 2 * (#S : ℚ) ≤ (n : ℚ) := by exact_mod_cast hS_le
    have hcov_q : (n : ℚ) ≤ 2 * ((#I : ℚ) + (#S : ℚ)) := by exact_mod_cast hcov
    let w : ℚ := ((n : ℚ) - 2 * (#S : ℚ)) / (2 * (#I : ℚ))
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
    have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let x : V → ℚ := fun v => if v ∈ S then 1 else if v ∈ I then w else 0
    have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := fun v => by
      dsimp only [x]; split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
      rw [← Finset.sum_subset (Finset.subset_univ (S ∪ I)) (fun v _ hv => by
        simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2])]
      rw [Finset.sum_union hdisj.symm]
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
      rw [h1, h2]; dsimp only [w]; field_simp [ne_of_gt hIq_pos]; linarith
    have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
      by_contra hle; push Not at hle
      obtain ⟨V', h1, h2⟩ := fractional_sparse_half_half G x hbox hsum hle
      exact absurd h2 (not_le.mpr (hH V' h1))
    have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        (crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ) := by
      have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
          ∑ u ∈ S ∪ I, ∑ v ∈ S ∪ I, if G.Adj u v then x u * x v else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (S ∪ I))]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (S ∪ I))]
          intro v _ hv; simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2]
        · intro u _ hu; simp only [Finset.mem_union, not_or] at hu
          exact Finset.sum_eq_zero fun v _ => by simp [x, hu.1, hu.2]
      rw [houter, Finset.sum_union hdisj.symm]
      simp_rw [Finset.sum_union hdisj.symm]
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
        2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) := by nlinarith
    have hsimp : 2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) =
        50 * (crossEdges G I S : ℚ) * ((n : ℚ) - 2 * (#S : ℚ)) +
        50 * (crossEdges G S S : ℚ) * (#I : ℚ) := by
      dsimp only [w]; field_simp [ne_of_gt hIq_pos]; ring
    rw [hsimp] at hmul
    exact_mod_cast le_of_lt hmul

/-- Exact independent-set / edge-density coupling: for any independent set `I` with `2*|I| < n`,
`4 * n * (n - |I|)^2 < 50 * (n - 2*|I|) * e`. -/
private lemma indep_density_coupling {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hI_lt : 2 * #I < Fintype.card V) :
    4 * (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - (#I : ℤ)) ^ 2 <
      50 * ((Fintype.card V : ℤ) - 2 * (#I : ℤ)) * (G.edgeSet.ncard : ℤ) := by
  set n := Fintype.card V
  set W : Finset V := Finset.univ \ I
  have hdisj : Disjoint I W := Finset.disjoint_sdiff
  have hunion : I ∪ W = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
  have hcardW : #W = n - #I := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at this; omega
  have hW_ge : n ≤ 2 * #W := by omega
  have hW_pos : (0 : ℚ) < (#W : ℚ) := by
    have : 0 < #W := by omega
    exact_mod_cast this
  have h1 := comp_lb_W G hn hH W hW_ge
  have hI_lt_q : 2 * (#I : ℚ) < (n : ℚ) := by exact_mod_cast hI_lt
  let w : ℚ := ((n : ℚ) - 2 * (#I : ℚ)) / (2 * (#W : ℚ))
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by
    have hWq : (#W : ℚ) = (n : ℚ) - (#I : ℚ) := by
      have : #I + #W = n := by omega
      have : (#I : ℚ) + (#W : ℚ) = (n : ℚ) := by exact_mod_cast this
      linarith
    linarith)
  let x : V → ℚ := fun v => if v ∈ I then 1 else w
  have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := fun v => by
    dsimp only [x]; split_ifs <;> constructor <;> linarith
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1s : ∑ v ∈ I, x v = (#I : ℚ) := by
      trans ∑ _v ∈ I, (1 : ℚ)
      · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
      · simp
    have h2s : ∑ v ∈ W, x v = (#W : ℚ) * w := by
      trans ∑ _v ∈ W, w
      · exact Finset.sum_congr rfl fun v hv => by
          have hvI : v ∉ I := Finset.disjoint_right.mp hdisj hv
          simp [x, hvI]
      · simp
    rw [h1s, h2s]; dsimp only [w]; field_simp [ne_of_gt hW_pos]; linarith
  have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
      2 * w * (crossEdges G I W : ℚ) + w ^ 2 * (crossEdges G W W : ℚ) := by
    rw [← hunion, Finset.sum_union hdisj]
    simp_rw [Finset.sum_union hdisj]
    have hII : (∑ u ∈ I, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by simp [hI u hu v hv]
    have hIW : (∑ u ∈ I, ∑ v ∈ W, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I W : ℚ) := by
      rw [crossEdges_eq_sum_ite]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvI : v ∉ I := Finset.disjoint_right.mp hdisj hv
      simp only [x, hu, hvI, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
    have hWI : (∑ u ∈ W, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I W : ℚ) := by
      rw [crossEdges_comm G I W, crossEdges_eq_sum_ite]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have huI : u ∉ I := Finset.disjoint_right.mp hdisj hu
      simp only [x, huI, hv, ↓reduceIte, mul_one, mul_ite, mul_zero]
    have hWW : (∑ u ∈ W, ∑ v ∈ W, if G.Adj u v then x u * x v else 0) = w ^ 2 * (crossEdges G W W : ℚ) := by
      rw [crossEdges_eq_sum_ite]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have huI : u ∉ I := Finset.disjoint_right.mp hdisj hu
      have hvI : v ∉ I := Finset.disjoint_right.mp hdisj hv
      simp only [x, huI, hvI, ↓reduceIte, mul_ite, mul_one, mul_zero, sq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hII, hIW, hWI, hWW]; ring
  have hedge_decomp : 2 * crossEdges G I W + crossEdges G W W = 2 * G.edgeSet.ncard := by
    have h := crossEdges_univ_eq_two_mul G
    rw [← hunion, crossEdges_union_left G hdisj, crossEdges_union_right G hdisj,
      crossEdges_union_right G hdisj, crossEdges_indep_self G hI, crossEdges_comm G W I] at h
    omega
  have h2q : 4 * (#W : ℚ) ^ 2 * (n : ℚ) ^ 2 <
      100 * (#W : ℚ) * ((n : ℚ) - 2 * (#I : ℚ)) * (crossEdges G I W : ℚ) +
      25 * ((n : ℚ) - 2 * (#I : ℚ)) ^ 2 * (crossEdges G W W : ℚ) := by
    rw [hquad] at hedge_gt
    have hmul : 4 * (#W : ℚ) ^ 2 * (n : ℚ) ^ 2 <
        4 * (#W : ℚ) ^ 2 * (25 * (2 * w * (crossEdges G I W : ℚ) + w ^ 2 * (crossEdges G W W : ℚ))) :=
      mul_lt_mul_of_pos_left hedge_gt (by positivity)
    have hsimp : 4 * (#W : ℚ) ^ 2 * (25 * (2 * w * (crossEdges G I W : ℚ) + w ^ 2 * (crossEdges G W W : ℚ))) =
        100 * (#W : ℚ) * ((n : ℚ) - 2 * (#I : ℚ)) * (crossEdges G I W : ℚ) +
        25 * ((n : ℚ) - 2 * (#I : ℚ)) ^ 2 * (crossEdges G W W : ℚ) := by
      dsimp only [w]; field_simp [ne_of_gt hW_pos]; ring
    linarith
  have h1z : 4 * (#W : ℤ) ^ 2 < 25 * (crossEdges G W W : ℤ) := h1
  have h2z : 4 * (#W : ℤ) ^ 2 * (n : ℤ) ^ 2 <
      100 * (#W : ℤ) * ((n : ℤ) - 2 * (#I : ℤ)) * (crossEdges G I W : ℤ) +
      25 * ((n : ℤ) - 2 * (#I : ℤ)) ^ 2 * (crossEdges G W W : ℤ) := by exact_mod_cast h2q
  have hd_z : 2 * (crossEdges G I W : ℤ) + (crossEdges G W W : ℤ) = 2 * (G.edgeSet.ncard : ℤ) := by
    exact_mod_cast hedge_decomp
  have hWz : (#W : ℤ) = (n : ℤ) - (#I : ℤ) := by
    have : #I + #W = n := by omega
    have : (#I : ℤ) + (#W : ℤ) = (n : ℤ) := by exact_mod_cast this
    linarith
  have hW_pos_z : (0 : ℤ) < (#W : ℤ) := by
    have : 0 < #W := by omega
    exact_mod_cast this
  have hI_lt_z : (0 : ℤ) < (n : ℤ) - 2 * (#I : ℤ) := by
    have : 2 * #I < n := hI_lt
    omega
  have hstep1 : 4 * (#W : ℤ) ^ 2 * (n : ℤ) ^ 2 <
      100 * (#W : ℤ) * ((n : ℤ) - 2 * (#I : ℤ)) * (G.edgeSet.ncard : ℤ) -
      25 * (n : ℤ) * ((n : ℤ) - 2 * (#I : ℤ)) * (crossEdges G W W : ℤ) := by
    have hid : 100 * (#W : ℤ) * ((n : ℤ) - 2 * (#I : ℤ)) * (crossEdges G I W : ℤ) +
        25 * ((n : ℤ) - 2 * (#I : ℤ)) ^ 2 * (crossEdges G W W : ℤ) =
        100 * (#W : ℤ) * ((n : ℤ) - 2 * (#I : ℤ)) * (G.edgeSet.ncard : ℤ) -
        25 * (n : ℤ) * ((n : ℤ) - 2 * (#I : ℤ)) * (crossEdges G W W : ℤ) := by
      rw [hWz]
      linear_combination (50 * ((n : ℤ) - (#I : ℤ)) * ((n : ℤ) - 2 * (#I : ℤ))) * hd_z
    exact h2z.trans_eq hid
  have hstep2 : 4 * (n : ℤ) * ((n : ℤ) - 2 * (#I : ℤ)) * (#W : ℤ) ^ 2 <
      25 * (n : ℤ) * ((n : ℤ) - 2 * (#I : ℤ)) * (crossEdges G W W : ℤ) := by
    have hnn : (0 : ℤ) < (n : ℤ) * ((n : ℤ) - 2 * (#I : ℤ)) := by
      have : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      exact mul_pos this hI_lt_z
    have hmul := mul_lt_mul_of_pos_left h1z hnn
    nlinarith only [hmul]
  have hstep3 : 8 * (n : ℤ) * (#W : ℤ) ^ 3 <
      100 * (#W : ℤ) * ((n : ℤ) - 2 * (#I : ℤ)) * (G.edgeSet.ncard : ℤ) := by
    have hid : 4 * (#W : ℤ) ^ 2 * (n : ℤ) ^ 2 + 4 * (n : ℤ) * ((n : ℤ) - 2 * (#I : ℤ)) * (#W : ℤ) ^ 2 =
        8 * (n : ℤ) * (#W : ℤ) ^ 3 := by rw [hWz]; ring
    nlinarith only [hstep1, hstep2, hid]
  rw [← hWz]
  refine lt_of_mul_lt_mul_left (a := 2 * (#W : ℤ)) ?_ (by positivity)
  nlinarith only [hstep3]

/-! ## Section 2: Recursive 4-colorable subset floor `Q0` -/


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



private lemma subset_four_color_Q0 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (W : Finset V) (col : V → Fin 4)
    (hcol : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → col x ≠ col y)
    (hW : Fintype.card V ≤ 2 * #W) :
    8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
      25 * (crossEdges G W W : ℤ) := by
  have hq := k_color_subset_Q0 G hn hH 4 (le_refl 4) W col hcol hW
  rw [crossEdges_self_eq_two_mul_induce]
  have hq' : 8 * (#W : ℚ) ^ 2 - 4 * (#W : ℚ) * (Fintype.card V : ℚ) + (Fintype.card V : ℚ) ^ 2 <
      25 * (2 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ)) := by linarith
  exact_mod_cast hq'

/-! ## Section 3: Small triangle-free 3-colorability (`|V| ≤ 10`) and 4-chromatic `G[R]` floor -/


private lemma colorable2_of_no_odd_cycle {V : Type} (G : SimpleGraph V)
    (hno : ∀ L, Odd L → ¬ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L))) :
    G.Colorable 2 := by
  classical
  have hno_walk : ∀ (u : V) (p : G.Walk u u), ¬ Odd p.length := by
    intro u p hodd
    have hpos : 0 < p.length := by rcases hodd with ⟨m, hm⟩; omega
    exact hno p.length hodd (cyclic_of_walk p hpos)
  let rep : G.ConnectedComponent → V := fun comp => Quot.out comp
  have hreach : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v := by
    intro v
    have heq : G.connectedComponentMk (rep (G.connectedComponentMk v)) = G.connectedComponentMk v :=
      Quot.out_eq (G.connectedComponentMk v)
    exact SimpleGraph.ConnectedComponent.exact heq
  let distParity : V → Bool := fun v =>
    decide (Even (Classical.choice (hreach v)).length)
  refine ⟨SimpleGraph.Coloring.mk (fun v => if distParity v then 0 else 1) ?_⟩
  intro u v huv
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound huv.reachable
  let pu := Classical.choice (hreach u)
  let pv := Classical.choice (hreach v)
  have hpu_pv : Even (pu.length + 1 + pv.length) := by
    let p_loop : G.Walk (rep (G.connectedComponentMk u)) (rep (G.connectedComponentMk u)) :=
      (pu.append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)).append
        (hcomp ▸ pv.reverse)
    have hcast_len : ∀ {c1 c2 : G.ConnectedComponent} (h : c1 = c2) (q : G.Walk v (rep c2)),
        (h ▸ q).length = q.length := by
      rintro c1 _ rfl q; rfl
    have hlen : p_loop.length = pu.length + 1 + pv.length := by
      simp only [p_loop, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]
      rw [hcast_len hcomp pv.reverse, SimpleGraph.Walk.length_reverse]
    have hne : ¬ Odd p_loop.length := hno_walk _ p_loop
    rw [hlen] at hne
    exact Nat.not_odd_iff_even.mp hne
  have hdiff : distParity u ≠ distParity v := by
    intro hsame
    simp only [distParity, decide_eq_decide] at hsame
    rcases Nat.even_or_odd pu.length with hu_ev | hu_od
    · have hv_ev : Even pv.length := hsame.mp hu_ev
      rcases hu_ev with ⟨a, ha⟩
      rcases hv_ev with ⟨b, hb⟩
      rcases hpu_pv with ⟨c, hc⟩
      omega
    · have hv_od : Odd pv.length := Nat.not_even_iff_odd.mp (fun h =>
        (Nat.not_even_iff_odd.mpr hu_od) (hsame.mpr h))
      rcases hu_od with ⟨a, ha⟩
      rcases hv_od with ⟨b, hb⟩
      rcases hpu_pv with ⟨c, hc⟩
      omega
  cases hdu : distParity u <;> cases hdv : distParity v <;> simp_all

private lemma not_colorable2_le_six_has_C5 {W : Type} [Fintype W] (H : SimpleGraph W)
    (hTF : H.CliqueFree 3) (hcard : Fintype.card W ≤ 6) (hnb : ¬ H.Colorable 2) :
    ∃ x : Fin 5 → W, Function.Injective x ∧ ∀ i : Fin 5, H.Adj (x i) (x (i + 1)) := by
  classical
  have hodd : ∃ L, Odd L ∧ ∃ f : ℕ → W, ∀ i < L, H.Adj (f i) (f ((i + 1) % L)) := by
    by_contra hno
    exact hnb (colorable2_of_no_odd_cycle H (fun L hL hf => hno ⟨L, hL, hf⟩))
  set L := Nat.find hodd
  have hL_spec : Odd L ∧ ∃ f : ℕ → W, ∀ i < L, H.Adj (f i) (f ((i + 1) % L)) :=
    Nat.find_spec hodd
  have hL_min : ∀ L' < L, Odd L' → ¬ ∃ f : ℕ → W, ∀ i < L', H.Adj (f i) (f ((i + 1) % L')) :=
    fun L' hlt ho hex => Nat.find_min hodd hlt ⟨ho, hex⟩
  obtain ⟨hL_odd, f, hf⟩ := hL_spec
  have hL_ne1 : L ≠ 1 := by
    intro h1; have h0 := hf 0 (by omega); rw [h1] at h0; norm_num at h0
  have hL_ne3 : L ≠ 3 := by
    intro h3
    have e0 := hf 0 (by omega); have e1 := hf 1 (by omega); have e2 := hf 2 (by omega)
    rw [h3] at e0 e1 e2; norm_num at e0 e1 e2
    exact hTF {f 0, f 1, f 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e0, e2.symm, e1⟩)
  have hL_ge5 : 5 ≤ L := by rcases hL_odd with ⟨m, hm⟩; omega
  have hinj : Function.Injective (fun a : Fin L => f a.1) := by
    have hlt_ne : ∀ i j, i < j → j < L → f i ≠ f j := by
      intro i j hij hjL heq
      rcases Nat.even_or_odd (j - i) with hev | hod
      · have hodd2 : Odd (L - (j - i)) := by
          rcases hL_odd with ⟨m, hm⟩; rcases hev with ⟨k, hk⟩
          exact ⟨m - k, by omega⟩
        apply hL_min (L - (j - i)) (by omega) hodd2
        refine ⟨fun t => f ((j + t) % L), fun t ht => ?_⟩
        by_cases hlast : t + 1 = L - (j - i)
        · have hmod0 : (t + 1) % (L - (j - i)) = 0 := by rw [hlast, Nat.mod_self]
          have hstep : (j + t + 1) % L = i := by
            have hsum : j + t + 1 = L + i := by omega
            rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hlt' : (j + t) % L < L := Nat.mod_lt _ (by omega)
          have hadj := hf ((j + t) % L) hlt'
          have hadd1 : ((j + t) % L + 1) % L = (j + t + 1) % L := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          dsimp only
          rw [hmod0, Nat.add_zero, Nat.mod_eq_of_lt hjL, ← heq, ← hstep, ← hadd1]
          exact hadj
        · have hmod1 : (t + 1) % (L - (j - i)) = t + 1 := Nat.mod_eq_of_lt (by omega)
          have hlt' : (j + t) % L < L := Nat.mod_lt _ (by omega)
          have hadj := hf ((j + t) % L) hlt'
          have hadd1 : ((j + t) % L + 1) % L = (j + (t + 1)) % L := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          dsimp only
          rw [hmod1, ← hadd1]
          exact hadj
      · apply hL_min (j - i) (by omega) hod
        refine ⟨fun t => f (i + t), fun t ht => ?_⟩
        by_cases hlast : t + 1 = j - i
        · have hmod0 : (t + 1) % (j - i) = 0 := by rw [hlast, Nat.mod_self]
          have hstep : (i + t + 1) % L = j := by
            have hsum : i + t + 1 = j := by omega
            rw [hsum, Nat.mod_eq_of_lt hjL]
          dsimp only
          rw [hmod0, Nat.add_zero, heq, ← hstep]
          exact hf (i + t) (by omega)
        · have hmod1 : (t + 1) % (j - i) = t + 1 := Nat.mod_eq_of_lt (by omega)
          have hstep : (i + t + 1) % L = i + (t + 1) := Nat.mod_eq_of_lt (by omega)
          dsimp only
          rw [hmod1, ← hstep]
          exact hf (i + t) (by omega)
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_ne a.1 b.1 hlt b.2 hab
    · exact hlt_ne b.1 a.1 hgt a.2 hab.symm
  have hL_le : L ≤ Fintype.card W := by
    have h := Fintype.card_le_of_injective (fun a : Fin L => f a.1) hinj
    simpa using h
  have hL5 : L = 5 := by rcases hL_odd with ⟨m, hm⟩; omega
  refine ⟨fun i => f i.1, ?_, fun i => ?_⟩
  · intro a b hab
    have hfin := @hinj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
    exact Fin.ext (congrArg (@Fin.val L) hfin)
  · have h := hf i.1 (by omega)
    rw [hL5] at h
    have hval : (i + 1 : Fin 5).1 = (i.1 + 1) % 5 := rfl
    rw [← hval] at h
    exact h

private lemma fin5_indep_forbid_card :
    ∀ S : Finset (Fin 5), (∀ i : Fin 5, ¬ (i ∈ S ∧ i + 1 ∈ S)) →
      #S ≤ 2 ∧ #(Finset.univ.filter (fun i : Fin 5 => i ∈ S ∧ i + 3 ∈ S)) ≤ 1 ∧
      (#S ≤ 1 → #(Finset.univ.filter (fun i : Fin 5 => i ∈ S ∧ i + 3 ∈ S)) = 0) := by
  decide

private lemma fin5_C5_no_chord {W : Type} {H : SimpleGraph W} (hTF : H.CliqueFree 3)
    (x : Fin 5 → W) (hx : ∀ i : Fin 5, H.Adj (x i) (x (i + 1))) (a b : Fin 5) :
    H.Adj (x a) (x b) → b = a + 1 ∨ a = b + 1 := by
  classical
  intro hab
  have hcheck : ∀ d : Fin 5, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by decide
  rcases hcheck (b - a) with hd | hd | hd | hd | hd
  · have hba : b = a := sub_eq_zero.mp hd
    subst hba; exact absurd hab (H.loopless.irrefl _)
  · left; exact eq_add_of_sub_eq' hd
  · exfalso
    have hba : b = a + 2 := by rw [← hd]; abel
    subst hba
    have h1 := hx a
    have h2 := hx (a + 1)
    have h12 : (a + 1 : Fin 5) + 1 = a + 2 := (by decide : ∀ k : Fin 5, k + 1 + 1 = k + 2) a
    rw [h12] at h2
    exact hTF {x a, x (a + 1), x (a + 2)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, hab, h2⟩)
  · exfalso
    have hba : a = b + 2 := by
      have h2 : a - b = 2 := by
        have hstep : ∀ x y : Fin 5, y - x = 3 → x - y = 2 := by decide
        exact hstep a b hd
      rw [← h2]; abel
    subst hba
    have h1 := hx b
    have h2 := hx (b + 1)
    have h12 : (b + 1 : Fin 5) + 1 = b + 2 := (by decide : ∀ k : Fin 5, k + 1 + 1 = k + 2) b
    rw [h12] at h2
    exact hTF {x b, x (b + 1), x (b + 2)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, hab.symm, h2⟩)
  · right
    have h2 : a - b = 1 := by
      have hstep : ∀ x y : Fin 5, y - x = 4 → x - y = 1 := by decide
      exact hstep a b hd
    exact eq_add_of_sub_eq' h2

private lemma fin5_C5_coloring_valid (i a b : Fin 5) (h : b = a + 1 ∨ a = b + 1) :
    (if a = i ∨ a = i + 2 then (0 : Fin 3) else if a = i + 1 ∨ a = i + 3 then 1 else 2) ≠
    (if b = i ∨ b = i + 2 then (0 : Fin 3) else if b = i + 1 ∨ b = i + 3 then 1 else 2) := by
  revert i a b h; decide

private lemma fin5_adj_pair_avoid (i a : Fin 5) :
    (a = i + 1 ∨ a = i + 3) → (a = i + 1 → (i : Fin 5) + 1 = a ∧ a + 1 = i + 2) ∧
    (a = i + 3 → (i + 2 : Fin 5) + 1 = a) := by
  revert i a; decide

/-- Every triangle-free graph on at most 10 vertices is 3-colorable. -/
private lemma tf_le_ten_colorable_three :
    ∀ k ≤ 10, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = k → G.CliqueFree 3 → G.Colorable 3 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk10 V _ G hcard hTF
    classical
    by_cases hk3 : k ≤ 3
    · let e := (Fintype.equivFin V).trans (finCongr hcard)
      refine ⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE hk3 (e v)) ?_⟩
      intro u v huv heq
      have hev : e u = e v := Fin.ext (by simpa using congrArg Fin.val heq)
      exact G.ne_of_adj huv (e.injective hev)
    · -- k ≥ 4
      by_cases hdeg2 : ∃ v : V, #((Finset.univ : Finset V).filter (G.Adj v)) ≤ 2
      · obtain ⟨v, hv⟩ := hdeg2
        let V' := {x : V // x ≠ v}
        have hcard' : Fintype.card V' = k - 1 := by
          have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hcard, h1]
        have hTF' : (G.induce {x : V | x ≠ v}).CliqueFree 3 := by
          intro s hs
          apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
          refine ⟨?_, by simp [hs.2]⟩
          intro a ha b hb hab
          rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
        obtain ⟨c'⟩ := ih (k - 1) (by omega) (by omega) V' (G.induce {x : V | x ≠ v}) hcard' hTF'
        let Nv : Finset V := Finset.univ.filter (G.Adj v)
        let used : Finset (Fin 3) := Nv.attach.image (fun y =>
          c' ⟨y.1, fun h => G.ne_of_adj (Finset.mem_filter.mp y.2).2 h.symm⟩)
        have hused_le : #used ≤ 2 := by
          calc #used ≤ #Nv.attach := Finset.card_image_le
            _ = #Nv := Finset.card_attach
            _ ≤ 2 := hv
        have hex_col : ∃ col : Fin 3, col ∉ used := by
          by_contra hall
          push_neg at hall
          have : (Finset.univ : Finset (Fin 3)) ⊆ used := fun x _ => hall x
          have hle := Finset.card_le_card this
          simp at hle; omega
        obtain ⟨col, hcol⟩ := hex_col
        refine ⟨SimpleGraph.Coloring.mk (fun x => if hx : x = v then col else c' ⟨x, hx⟩) ?_⟩
        intro a b hab
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := (G.ne_of_adj hab).symm
          simp only [↓reduceDIte, hb]
          intro heq
          apply hcol
          rw [heq]
          exact Finset.mem_image.mpr ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · by_cases hb : b = v
          · subst hb
            simp only [ha, ↓reduceDIte]
            intro heq
            apply hcol
            rw [← heq]
            exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          · simp only [ha, hb, ↓reduceDIte]
            exact c'.valid hab
      · -- Minimum degree ≥ 3
        push_neg at hdeg2
        have hne : (Finset.univ : Finset V).Nonempty := by
          rw [Finset.univ_nonempty_iff]
          have : 0 < Fintype.card V := by omega
          exact Fintype.card_pos_iff.mp this
        obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset V)
          (fun w => #((Finset.univ : Finset V).filter (G.Adj w))) hne
        let N : Finset V := Finset.univ.filter (G.Adj v)
        let U : Finset V := (Finset.univ \ N).erase v
        have hΔ_ge3 : 3 ≤ #N := by
          have := hdeg2 v; change 2 < #N at this; omega
        have hv_notN : v ∉ N := by simp [N]
        have hv_in_sdiff : v ∈ Finset.univ \ N := by simp [hv_notN]
        have hcard_U : #U = k - 1 - #N := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
          rw [Finset.card_univ, hcard] at h1
          rw [Finset.card_erase_of_mem hv_in_sdiff]; omega
        have hN_indep : ∀ a ∈ N, ∀ b ∈ N, ¬ G.Adj a b := by
          intro a ha b hb hab
          exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab
            (Finset.mem_filter.mp hb).2
        by_cases hUbip : (G.induce (U : Set V)).Colorable 2
        · obtain ⟨cU⟩ := hUbip
          refine ⟨SimpleGraph.Coloring.mk (fun w =>
            if w ∈ N then 2
            else if hw : w ∈ U then if cU ⟨w, hw⟩ = 0 then 0 else 1
            else 0) ?_⟩
          intro a b hab
          by_cases haN : a ∈ N
          · by_cases hbN : b ∈ N
            · exact absurd hab (hN_indep a haN b hbN)
            · simp only [haN, ↓reduceIte, hbN]
              split_ifs <;> decide
          · by_cases hbN : b ∈ N
            · simp only [haN, ↓reduceIte, hbN]
              split_ifs <;> decide
            · by_cases hav : a = v
              · subst hav; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩) hbN
              · by_cases hbv : b = v
                · subst hbv; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩) haN
                · have haU : a ∈ U := Finset.mem_erase.mpr ⟨hav, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haN⟩⟩
                  have hbU : b ∈ U := Finset.mem_erase.mpr ⟨hbv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbN⟩⟩
                  simp only [haN, hbN, ↓reduceIte, haU, hbU, ↓reduceDIte]
                  have hne' : cU ⟨a, haU⟩ ≠ cU ⟨b, hbU⟩ := cU.valid hab
                  revert hne'; generalize cU ⟨a, haU⟩ = x1; generalize cU ⟨b, hbU⟩ = x2; decide +revert
        · -- G[U] is not 2-colorable; hence #U ≤ 6 gives a C_5 in U!
          have hcard_U_le6 : Fintype.card (U : Set V) ≤ 6 := by
            have hEq : Fintype.card (U : Set V) = #U := by
              rw [Fintype.card_subtype]; congr 1; ext x; simp
            omega
          have hTF_U : (G.induce (U : Set V)).CliqueFree 3 := by
            intro s hs
            apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
            refine ⟨?_, by simp [hs.2]⟩
            intro a ha b hb hab
            rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
            rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
            exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
          obtain ⟨xU, hxU_inj, hxU_adj⟩ := not_colorable2_le_six_has_C5 (G.induce (U : Set V)) hTF_U hcard_U_le6 hUbip
          let x : Fin 5 → V := fun j => (xU j).1
          have hx_mem : ∀ j : Fin 5, x j ∈ U := fun j => (xU j).2
          have hx_inj : Function.Injective x := fun a b h => hxU_inj (Subtype.ext h)
          have hx_adj : ∀ j : Fin 5, G.Adj (x j) (x (j + 1)) := hxU_adj
          let C5 : Finset V := Finset.univ.image x
          have hC5_card : #C5 = 5 := by
            rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
          have hC5_sub : C5 ⊆ U := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
            exact hx_mem j
          have hU_ge5 : 5 ≤ #U := by
            calc 5 = #C5 := hC5_card.symm
              _ ≤ #U := Finset.card_le_card hC5_sub
          -- For any vertex y, define its C5-neighborhood S_y ⊆ Fin 5 and forbidden rotations forbid y
          let Sy : V → Finset (Fin 5) := fun y => Finset.univ.filter (fun j : Fin 5 => G.Adj y (x j))
          let forbid : V → Finset (Fin 5) := fun y =>
            Finset.univ.filter (fun i : Fin 5 => G.Adj y (x i) ∧ G.Adj y (x (i + 3)))
          have hSy_indep : ∀ y : V, ∀ j : Fin 5, ¬ (j ∈ Sy y ∧ j + 1 ∈ Sy y) := by
            intro y j ⟨h1, h2⟩
            exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp h1).2 (hx_adj j)
              (Finset.mem_filter.mp h2).2
          have hforbid_eq : ∀ y : V,
              forbid y = Finset.univ.filter (fun i : Fin 5 => i ∈ Sy y ∧ i + 3 ∈ Sy y) := by
            intro y; ext i; simp [forbid, Sy]
          have hforbid_le1 : ∀ y : V, #(forbid y) ≤ 1 := by
            intro y; rw [hforbid_eq]; exact (fin5_indep_forbid_card (Sy y) (hSy_indep y)).2.1
          have hSy_le2 : ∀ y : V, #(Sy y) ≤ 2 := by
            intro y; exact (fin5_indep_forbid_card (Sy y) (hSy_indep y)).1
          have hforbid_zero_of_le1 : ∀ y : V, #(Sy y) ≤ 1 → #(forbid y) = 0 := by
            intro y h1; rw [hforbid_eq]; exact (fin5_indep_forbid_card (Sy y) (hSy_indep y)).2.2 h1
          -- Helper: given i : Fin 5 such that no y ∈ N is in forbid, and any extra z ∈ U \ C5 is
          -- non-adjacent to x (i + 4), build a valid 3-coloring!
          have hbuild : ∀ i : Fin 5,
              (∀ y ∈ N, ¬ (G.Adj y (x i) ∧ G.Adj y (x (i + 3)))) →
              (∀ z ∈ U \ C5, ¬ G.Adj z (x (i + 4))) →
              (∀ z1 ∈ U \ C5, ∀ z2 ∈ U \ C5, ¬ G.Adj z1 z2) →
              G.Colorable 3 := by
            intro i hNi hz4 hzz
            -- Map each w ∈ C5 to its unique index j : Fin 5, or color directly:
            let col : V → Fin 3 := fun w =>
              if w ∈ N then
                if G.Adj w (x i) ∨ G.Adj w (x (i + 2)) then 1 else 0
              else if w = x i ∨ w = x (i + 2) then 0
              else if w = x (i + 1) ∨ w = x (i + 3) then 1
              else 2
            -- Notice: v ↦ 2, x (i+4) ↦ 2, every z ∈ U \ C5 ↦ 2!
            have hcol_x : ∀ j : Fin 5, col (x j) =
                (if j = i ∨ j = i + 2 then (0 : Fin 3) else if j = i + 1 ∨ j = i + 3 then 1 else 2) := by
              intro j
              have hxj_notN : x j ∉ N := by
                have hmem := hx_mem j
                exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hmem).2).2
              simp only [col, hxj_notN, ↓reduceIte, hx_inj.eq_iff]
            have hnot_adj_N_13 : ∀ y ∈ N, (G.Adj y (x i) ∨ G.Adj y (x (i + 2))) →
                ¬ G.Adj y (x (i + 1)) ∧ ¬ G.Adj y (x (i + 3)) := by
              intro y hyN hor
              rcases hor with hy0 | hy2
              · refine ⟨fun hy1 => not_adj_of_cliqueFree_three hTF hy0 (hx_adj i) hy1,
                  fun hy3 => hNi y hyN ⟨hy0, hy3⟩⟩
              · have h12 : (i + 1 : Fin 5) + 1 = i + 2 := (by decide : ∀ k : Fin 5, k + 1 + 1 = k + 2) i
                have h23 : (i + 2 : Fin 5) + 1 = i + 3 := (by decide : ∀ k : Fin 5, k + 2 + 1 = k + 3) i
                refine ⟨fun hy1 => not_adj_of_cliqueFree_three hTF hy1 (h12 ▸ hx_adj (i + 1)) hy2,
                  fun hy3 => not_adj_of_cliqueFree_three hTF hy2 (h23 ▸ hx_adj (i + 2)) hy3⟩
            have hclassify : ∀ w : V, w ∈ N ∨ w ∈ C5 ∨ w = v ∨ w ∈ U \ C5 := by
              intro w
              by_cases hwN : w ∈ N
              · exact Or.inl hwN
              · by_cases hwv : w = v
                · exact Or.inr (Or.inr (Or.inl hwv))
                · have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hwv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwN⟩⟩
                  by_cases hwC : w ∈ C5
                  · exact Or.inr (Or.inl hwC)
                  · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hwU, hwC⟩)))
            have hcol_v : col v = 2 := by
              have hvC : ∀ j : Fin 5, v ≠ x j := fun j h =>
                (Finset.mem_erase.mp (hx_mem j)).1 h.symm
              simp only [col, hv_notN, ↓reduceIte, hvC, or_self]
            have hcol_z : ∀ z ∈ U \ C5, col z = 2 := by
              intro z hz
              have hzU := (Finset.mem_sdiff.mp hz).1
              have hzC := (Finset.mem_sdiff.mp hz).2
              have hzN : z ∉ N := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzU).2).2
              have hzneq : ∀ j : Fin 5, z ≠ x j := fun j h =>
                hzC (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
              simp only [col, hzN, ↓reduceIte, hzneq, or_self]
            refine ⟨SimpleGraph.Coloring.mk col ?_⟩
            intro a b hab
            have hN_col_ne : ∀ y ∈ N, ∀ w : V, G.Adj y w → col y ≠ col w := by
              intro y hyN w hyw
              have hw_notN : w ∉ N := fun hwN => hN_indep y hyN w hwN hyw
              by_cases hor : G.Adj y (x i) ∨ G.Adj y (x (i + 2))
              · have hcy : col y = 1 := by simp [col, hyN, hor]
                rw [hcy]
                have ⟨hn1, hn3⟩ := hnot_adj_N_13 y hyN hor
                have hw1 : w ≠ x (i + 1) := fun h => hn1 (h ▸ hyw)
                have hw3 : w ≠ x (i + 3) := fun h => hn3 (h ▸ hyw)
                simp only [col, hw_notN, ↓reduceIte, hw1, hw3, or_self]
                split_ifs <;> decide
              · have hcy : col y = 0 := by simp [col, hyN, hor]
                rw [hcy]
                push_neg at hor
                have hw0 : w ≠ x i := fun h => hor.1 (h ▸ hyw)
                have hw2 : w ≠ x (i + 2) := fun h => hor.2 (h ▸ hyw)
                simp only [col, hw_notN, ↓reduceIte, hw0, hw2, or_self]
                split_ifs <;> decide
            have hz_C5_ne : ∀ z ∈ U \ C5, ∀ w ∈ C5, G.Adj z w → col z ≠ col w := by
              intro z hz w hw hzw
              rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
              rw [hcol_z z hz, hcol_x j]
              have hj4 : j ≠ i + 4 := fun h => hz4 z hz (h ▸ hzw)
              have hfin : ∀ j0 i0 : Fin 5, j0 ≠ i0 + 4 →
                  (2 : Fin 3) ≠ (if j0 = i0 ∨ j0 = i0 + 2 then 0 else if j0 = i0 + 1 ∨ j0 = i0 + 3 then 1 else 2) := by
                decide
              exact hfin j i hj4
            rcases hclassify a with ha | ha | ha | ha
            · exact hN_col_ne a ha b hab
            · rcases hclassify b with hb | hb | hb | hb
              · exact (hN_col_ne b hb a hab.symm).symm
              · rcases Finset.mem_image.mp ha with ⟨ja, _, rfl⟩
                rcases Finset.mem_image.mp hb with ⟨jb, _, rfl⟩
                rw [hcol_x ja, hcol_x jb]
                exact fin5_C5_coloring_valid i ja jb (fin5_C5_no_chord hTF x hx_adj ja jb hab)
              · subst hb
                have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
                exact absurd haN (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hC5_sub ha)).2).2
              · exact (hz_C5_ne b hb a ha hab.symm).symm
            · subst ha
              have hbN : b ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
              exact (hN_col_ne b hbN a hab.symm).symm
            · rcases hclassify b with hb | hb | hb | hb
              · exact (hN_col_ne b hb a hab.symm).symm
              · exact hz_C5_ne a ha b hb hab
              · subst hb
                have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
                exact absurd haN (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).2).2
              · exact absurd hab (hzz a ha b hb)
          -- Split on #U = 5 vs #U = 6
          by_cases hU5 : #U = 5
          · have hU_eq : U \ C5 = ∅ := by
              rw [Finset.sdiff_eq_empty_iff_subset]
              exact (Finset.eq_of_subset_of_card_le hC5_sub (by omega)).symm.subset
            have hN_le4 : #N ≤ 4 := by omega
            let bad : Finset (Fin 5) := N.biUnion forbid
            have hbad_lt5 : #bad < 5 := by
              calc #bad ≤ ∑ y ∈ N, #(forbid y) := Finset.card_biUnion_le
                _ ≤ ∑ _y ∈ N, 1 := Finset.sum_le_sum (fun y _ => hforbid_le1 y)
                _ = #N := by simp
                _ < 5 := by omega
            have hex_i : ∃ i : Fin 5, i ∉ bad := by
              by_contra hall; push_neg at hall
              have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 5)) ⊆ bad from fun j _ => hall j)
              simp at hle; omega
            obtain ⟨i, hi⟩ := hex_i
            refine hbuild i ?_ (by simp [hU_eq]) (by simp [hU_eq])
            intro y hyN hpair
            apply hi
            exact Finset.mem_biUnion.mpr ⟨y, hyN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair⟩⟩
          · -- #U = 6, hence k = 10 and #N = Δ = 3 (so 3-regular!)
            have hU6 : #U = 6 := by omega
            have hN3 : #N = 3 := by omega
            have hdiff1 : #(U \ C5) = 1 := by
              have h1 := Finset.card_sdiff_add_card_eq_card hC5_sub
              omega
            obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff1
            have hz_mem : z ∈ U \ C5 := by rw [hz_eq]; simp
            have hzU : z ∈ U := (Finset.mem_sdiff.mp hz_mem).1
            have hzC : z ∉ C5 := (Finset.mem_sdiff.mp hz_mem).2
            have hz_notN : z ∉ N := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzU).2).2
            have hzv : z ≠ v := (Finset.mem_erase.mp hzU).1
            -- Every vertex has degree = 3!
            have hdeg_eq3 : ∀ w : V, #((Finset.univ : Finset V).filter (G.Adj w)) = 3 := by
              intro w
              have hlo : 3 ≤ #((Finset.univ : Finset V).filter (G.Adj w)) := by have := hdeg2 w; omega
              have hhi : #((Finset.univ : Finset V).filter (G.Adj w)) ≤ #N := hv_max w (Finset.mem_univ w)
              omega
            -- Split N into neighbors of z (N_good) and non-neighbors of z (N_bad)
            let Ngood : Finset V := N.filter (fun y => G.Adj z y)
            let Nbad : Finset V := N.filter (fun y => ¬ G.Adj z y)
            let fz : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => G.Adj z (x (i + 4)))
            -- N(z) ⊆ C5 ∪ Ngood (since z ≁ v and z ≁ z and U = C5 ∪ {z})
            have hNz_sub : (Finset.univ.filter (G.Adj z)) ⊆ (C5.filter (G.Adj z)) ∪ Ngood := by
              intro w hw
              have hzw : G.Adj z w := (Finset.mem_filter.mp hw).2
              by_cases hwN : w ∈ N
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwN, hzw⟩)
              · have hwv : w ≠ v := fun h => hz_notN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h ▸ hzw).symm⟩)
                have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hwv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwN⟩⟩
                have hwC : w ∈ C5 := by
                  by_contra hnotC
                  have hmem : w ∈ U \ C5 := Finset.mem_sdiff.mpr ⟨hwU, hnotC⟩
                  rw [hz_eq, Finset.mem_singleton] at hmem
                  subst hmem; exact G.loopless.irrefl _ hzw
                exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwC, hzw⟩)
            have hdisj_z : Disjoint (C5.filter (G.Adj z)) Ngood := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              have hwU := hC5_sub (Finset.mem_filter.mp hw1).1
              exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hwU).2).2 (Finset.mem_filter.mp hw2).1
            have hCz_eq : #(C5.filter (G.Adj z)) = #(Sy z) := by
              have hbij : C5.filter (G.Adj z) = (Sy z).image x := by
                ext w; simp only [Finset.mem_filter, Finset.mem_image, C5, Sy, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨j, rfl⟩, hzw⟩; exact ⟨j, hzw, rfl⟩
                · rintro ⟨j, hzw, rfl⟩; exact ⟨⟨j, rfl⟩, hzw⟩
              rw [hbij, Finset.card_image_of_injective _ hx_inj]
            have hfz_eq : #fz = #(Sy z) := by
              let e4 : Fin 5 ≃ Fin 5 := Equiv.addRight (4 : Fin 5)
              have hbij : Sy z = fz.map e4.toEmbedding := by
                ext j; simp only [Sy, fz, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                  Equiv.toEmbedding_apply, e4, Equiv.coe_addRight]
                constructor
                · intro h
                  have hj4 : (j - 4 : Fin 5) + 4 = j := (by decide : ∀ k : Fin 5, k - 4 + 4 = k) j
                  exact ⟨j - 4, by rwa [hj4], hj4⟩
                · rintro ⟨i, hi, rfl⟩; exact hi
              rw [hbij, Finset.card_map]
            have h3_le : 3 ≤ #(Sy z) + #Ngood := by
              have hle := Finset.card_le_card hNz_sub
              rw [Finset.card_union_of_disjoint hdisj_z, hCz_eq, hdeg_eq3 z] at hle
              exact hle
            have hN_part : #Ngood + #Nbad = 3 := by
              dsimp only [Ngood, Nbad]; rw [Finset.card_filter_add_card_filter_not, hN3]
            have hNbad_le : #Nbad ≤ #(Sy z) := by omega
            -- For every y ∈ Ngood, y is adjacent to v and z (both ∉ C5), and d(y) = 3, so #(Sy y) ≤ 1!
            have hNgood_forbid : ∀ y ∈ Ngood, forbid y = ∅ := by
              intro y hy
              have hyN : y ∈ N := (Finset.mem_filter.mp hy).1
              have hyz : G.Adj y z := (Finset.mem_filter.mp hy).2.symm
              have hyv : G.Adj y v := (Finset.mem_filter.mp hyN).2.symm
              have hsub : ((Sy y).image x ∪ {v, z}) ⊆ Finset.univ.filter (G.Adj y) := by
                intro w hw
                rcases Finset.mem_union.mp hw with hw1 | hw2
                · rcases Finset.mem_image.mp hw1 with ⟨j, hj, rfl⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
                · rcases Finset.mem_insert.mp hw2 with rfl | hw3
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv⟩
                  · rw [Finset.mem_singleton.mp hw3]
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩
              have hdisj_y : Disjoint ((Sy y).image x) {v, z} := by
                rw [Finset.disjoint_left]
                intro w hw1 hw2
                rcases Finset.mem_image.mp hw1 with ⟨j, _, rfl⟩
                rcases Finset.mem_insert.mp hw2 with hvx | hzx
                · exact (Finset.mem_erase.mp (hx_mem j)).1 hvx
                · have hzx' : x j = z := Finset.mem_singleton.mp hzx
                  rw [← hzx'] at hzC
                  exact hzC (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
              have hle := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hdisj_y, Finset.card_image_of_injective _ hx_inj,
                Finset.card_pair hzv.symm, hdeg_eq3 y] at hle
              exact Finset.card_eq_zero.mp (hforbid_zero_of_le1 y (by omega))
            let bad : Finset (Fin 5) := fz ∪ Nbad.biUnion forbid
            have hbad_lt5 : #bad < 5 := by
              have h1 : #bad ≤ #fz + #(Nbad.biUnion forbid) := Finset.card_union_le _ _
              have h2 : #(Nbad.biUnion forbid) ≤ #Nbad := by
                calc #(Nbad.biUnion forbid) ≤ ∑ y ∈ Nbad, #(forbid y) := Finset.card_biUnion_le
                  _ ≤ ∑ _y ∈ Nbad, 1 := Finset.sum_le_sum (fun y _ => hforbid_le1 y)
                  _ = #Nbad := by simp
              have h3 : #(Sy z) ≤ 2 := hSy_le2 z
              omega
            have hex_i : ∃ i : Fin 5, i ∉ bad := by
              by_contra hall; push_neg at hall
              have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 5)) ⊆ bad from fun j _ => hall j)
              simp at hle; omega
            obtain ⟨i, hi⟩ := hex_i
            refine hbuild i ?_ ?_ ?_
            · intro y hyN hpair
              have hyf : i ∈ forbid y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair⟩
              by_cases hzy : G.Adj z y
              · have h0 := hNgood_forbid y (Finset.mem_filter.mpr ⟨hyN, hzy⟩)
                rw [h0] at hyf; simp at hyf
              · apply hi
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hyN, hzy⟩, hyf⟩)
            · intro z' hz' hbadz
              rw [hz_eq, Finset.mem_singleton] at hz'
              subst hz'
              apply hi
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadz⟩)
            · intro z1 hz1 z2 hz2 h12
              rw [hz_eq, Finset.mem_singleton] at hz1 hz2
              subst hz1; subst hz2
              exact G.loopless.irrefl _ h12


/-- Every non-3-colorable triangle-free induced subgraph `G[R]` has at least `17` edges. -/
private lemma non_three_colorable_induce_edges_ge_17 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (R : Finset V)
    (hnot3 : ¬ (G.induce (R : Set V)).Colorable 3) :
    17 ≤ (G.induce (R : Set V)).edgeSet.ncard := by
  classical
  have hex : ∃ k : ℕ, ∃ S : Finset V, S ⊆ R ∧ #S = k ∧ ¬ (G.induce (S : Set V)).Colorable 3 :=
    ⟨#R, R, Finset.Subset.rfl, rfl, hnot3⟩
  let kmin := Nat.find hex
  obtain ⟨S, hSR, hScard, hSnot3⟩ := Nat.find_spec hex
  have hmin : ∀ T : Finset V, T ⊆ R → #T < kmin → (G.induce (T : Set V)).Colorable 3 := by
    intro T hTR hTlt
    by_contra hTn
    exact Nat.find_min hex hTlt ⟨T, hTR, rfl, hTn⟩
  have hS11 : 11 ≤ #S := by
    by_contra hle
    have hle10 : Fintype.card {x : V // x ∈ (S : Set V)} ≤ 10 := by
      rw [Fintype.card_of_subtype (p := fun x : V => x ∈ (S : Set V)) S (fun _ => Iff.rfl)]
      omega
    have hTF_S : (G.induce (S : Set V)).CliqueFree 3 := by
      intro t ht; exact hTF (t.map ⟨Subtype.val, Subtype.val_injective⟩)
        (by
          rw [SimpleGraph.isNClique_iff] at ht ⊢
          refine ⟨fun a ha b hb hab => ?_, by simp [ht.2]⟩
          simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at ha hb
          rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
          exact ht.1 ha' hb' (fun h => hab (congrArg Subtype.val h)))
    exact hSnot3 (tf_le_ten_colorable_three _ hle10 _ (G.induce (S : Set V)) rfl hTF_S)
  have hdeg3 : ∀ x ∈ S, 3 ≤ #(S.filter (G.Adj x)) := by
    intro x hx
    by_contra hlt
    have hle2 : #(S.filter (G.Adj x)) ≤ 2 := by omega
    let T := S.erase x
    have hTR : T ⊆ R := (Finset.erase_subset x S).trans hSR
    have hTlt : #T < kmin := by
      change #T < Nat.find hex
      rw [← hScard]
      exact Finset.card_erase_lt_of_mem hx
    obtain ⟨cT⟩ := hmin T hTR hTlt
    let used : Finset (Fin 3) :=
      (S.filter (G.Adj x)).attach.image fun ⟨y, hy⟩ =>
        cT ⟨y, Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hy).2).symm,
          (Finset.mem_filter.mp hy).1⟩⟩
    have hused_le : #used ≤ 2 :=
      (Finset.card_image_le).trans (by rw [Finset.card_attach]; exact hle2)
    have hex_col : ∃ col : Fin 3, col ∉ used := by
      by_contra hall; push_neg at hall
      have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 3)) ⊆ used from fun j _ => hall j)
      simp at hle; omega
    obtain ⟨cx, hcx⟩ := hex_col
    apply hSnot3
    refine ⟨SimpleGraph.Coloring.mk (fun y =>
      if hy : y.1 = x then cx else cT ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩) ?_⟩
    intro a b hab
    change G.Adj a.1 b.1 at hab
    by_cases ha : a.1 = x
    · by_cases hb : b.1 = x
      · exact absurd (ha ▸ hb ▸ hab) (G.loopless.irrefl _)
      · simp only [ha, ↓reduceDIte, hb]
        intro heq; apply hcx
        rw [heq]; exact Finset.mem_image.mpr
          ⟨⟨b.1, Finset.mem_filter.mpr ⟨b.2, ha ▸ hab⟩⟩, Finset.mem_attach _ _, rfl⟩
    · by_cases hb : b.1 = x
      · simp only [ha, ↓reduceDIte, hb]
        intro heq; apply hcx
        rw [← heq]; exact Finset.mem_image.mpr
          ⟨⟨a.1, Finset.mem_filter.mpr ⟨a.2, (hb ▸ hab).symm⟩⟩, Finset.mem_attach _ _, rfl⟩
      · simp only [ha, hb, ↓reduceDIte]
        exact cT.valid hab
  have hsum : 33 ≤ crossEdges G S S := by
    have h1 : ∑ _x ∈ S, 3 ≤ ∑ x ∈ S, #(S.filter (G.Adj x)) :=
      Finset.sum_le_sum fun x hx => hdeg3 x hx
    simp only [Finset.sum_const, smul_eq_mul] at h1
    change 33 ≤ ∑ x ∈ S, #(S.filter (G.Adj x))
    omega
  have hmono : crossEdges G S S ≤ crossEdges G R R := by
    dsimp only [crossEdges]
    calc ∑ x ∈ S, #(S.filter (G.Adj x))
        ≤ ∑ x ∈ S, #(R.filter (G.Adj x)) :=
          Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ hSR)
      _ ≤ ∑ x ∈ R, #(R.filter (G.Adj x)) :=
          Finset.sum_le_sum_of_subset hSR
  have heR := crossEdges_self_eq_two_mul_induce G R
  omega

/-! ## Section 4: Unified exact finite-`n` 135-state asymmetric `R4` flag algebra engine -/


private inductive C3 where | a | b | r
  deriving DecidableEq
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
  deriving DecidableEq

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
    (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v) (f : Fin 4 → V) :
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
    apply ih (fun g => init g + eval a g)
    · simp only [Finset.sum_add_distrib]
      exact add_nonneg hi (hall a (by simp))
    · intro x hx; exact hall x (by simp [hx])

/-! ### 4.1: Compact `R4` linear terms and `O(1)` partitioned PSD blocks -/

private structure CertCfg where
  isHeavy : Bool
  isMaxEdge : Bool
  isQ0 : Bool
  isMindeg : Bool

private inductive TgtKind where
  | none
  | eGe (p q : ℤ)
  | abGe (p q : ℤ)
  | aLe (p q : ℤ)
  | aGe (p q : ℤ)
  | bGe (p q : ℤ)
  | eRLe (p q : ℤ)
  | eRGe (p q : ℤ)

private inductive Term where
  | target
  | eLoBoot
  | aleqb (t0 t1 t2 : C3) (a01 a02 a12 : Bool)
  | he (t0 t1 t2 : C3) (a01 a02 a12 : Bool)
  | subh (t0 t1 t2 : C3) (a01 a02 a12 : Bool)
  | av (t0 t1 t2 : C3) (a01 a02 a12 : Bool)
  | maxe01 (t0 t1 t2 : C3) (a02 a12 : Bool)
  | maxeu0 (t0 t1 t2 : C3) (a01 a02 a12 : Bool)
  | maxev0 (t0 t1 t2 : C3) (a01 a02 a12 : Bool)
  | mindeg0 (t0 t1 t2 : C3) (a01 a02 a12 : Bool)
  | maxnbr (t0 t1 t2 : C3) (a01 a02 a12 : Bool)
  | esumUV (t0 t1 t2 : C3) (a01 a02 a12 : Bool)
  | esum01 (t0 t1 t2 : C3) (a02 a12 : Bool)
  | esumV0 (t0 t1 t2 : C3) (a01 a02 a12 : Bool)
  | cb3_012 (t0 t1 t2 : C3)
  | cb3u01 (t0 t1 t2 : C3) (a02 a12 : Bool)
  | cb3v01 (t0 t1 t2 : C3) (a02 a12 : Bool)
  | r01 (t0 t1 : C3)
  | ru01 (t0 t1 : C3)
  | rv01 (t0 t1 : C3)
  | q0Ru01 (t0 t1 : C3)
  | q0Rv01 (t0 t1 : C3)
  | q0VAu0 (t0 t1 : C3) (a01 : Bool)
  | q0VBv0 (t0 t1 : C3) (a01 : Bool)
  | compLbB (t0 t1 : C3) (a01 : Bool)
  | compLbAB (t0 t1 : C3) (a01 : Bool)
  | hcutUV (t0 : C3)
  | hcutVU (t0 : C3)
  | fcutXR1A (t0 : C3)
  | fcutXR1B (t0 : C3)
  | fcutARx (t0 : C3)
  | fcutBRx (t0 : C3)

private inductive WKind where
  | a0 | aleqb | he | subh | cbu0 | cbv0 | maxeu0 | maxev0

private structure V6 where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ

private structure V10 where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
  v7 : ℤ
  v8 : ℤ
  v9 : ℤ

private structure V12 where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
  v7 : ℤ
  v8 : ℤ
  v9 : ℤ
  v10 : ℤ
  v11 : ℤ

private inductive Psd where
  | q0v (u : V10)
  | q2v (t0 t1 : C3) (a01 : Bool) (u : V12)
  | q1w (wk : WKind) (t0 : C3) (u : V6)

private def isA (c : C3) : ℤ := match c with | .a => 1 | _ => 0
private def isB (c : C3) : ℤ := match c with | .b => 1 | _ => 0
private def isR (c : C3) : ℤ := match c with | .r => 1 | _ => 0
private def isAB (c : C3) : ℤ := match c with | .r => 0 | _ => 1
private def nA (c : C3) : ℤ := match c with | .a => 0 | _ => 1
private def nB (c : C3) : ℤ := match c with | .b => 0 | _ => 1
private def b2z (b : Bool) : ℤ := if b then 1 else 0

private def match3 (g : R4) (t0 t1 t2 : C3) (a01 a02 a12 : Bool) : Bool :=
  C3.beq g.c0 t0 && C3.beq g.c1 t1 && C3.beq g.c2 t2 &&
  (g.e01 == a01) && (g.e02 == a02) && (g.e12 == a12)

private def match2 (g : R4) (t0 t1 : C3) (a01 : Bool) : Bool :=
  C3.beq g.c0 t0 && C3.beq g.c1 t1 && (g.e01 == a01)

private def evalTgt (tgt : TgtKind) (g : R4) : ℤ :=
  match tgt with
  | .none => 0
  | .eGe p q => p * b2z g.e01 - q
  | .abGe p q => p * isAB g.c0 - q
  | .aLe p q => q - p * isA g.c0
  | .aGe p q => p * isA g.c0 - q
  | .bGe p q => p * isB g.c0 - q
  | .eRLe p q => q - p * (isR g.c0 * isR g.c1 * b2z g.e01)
  | .eRGe p q => p * (isR g.c0 * isR g.c1 * b2z g.e01) - q

private def evalTerm (tgt : TgtKind) (t : Term) (g : R4) : ℤ :=
  match t with
  | .target => evalTgt tgt g
  | .eLoBoot => 5 * b2z g.e01 - 1
  | .aleqb t0 t1 t2 a01 a02 a12 =>
      if match3 g t0 t1 t2 a01 a02 a12 then isB g.c3 - isA g.c3 else 0
  | .he t0 t1 t2 a01 a02 a12 =>
      if match3 g t0 t1 t2 a01 a02 a12 then 2 * isAB g.c3 - 1 else 0
  | .subh t0 t1 t2 a01 a02 a12 =>
      if match3 g t0 t1 t2 a01 a02 a12 then 1 - 2 * isAB g.c3 else 0
  | .av t0 t1 t2 a01 a02 a12 =>
      if match3 g t0 t1 t2 a01 a02 a12 then 358 - 1000 * isB g.c3 else 0
  | .maxe01 t0 t1 t2 a02 a12 =>
      if match3 g t0 t1 t2 true a02 a12 then isAB g.c3 - b2z (g.e03 || g.e13) else 0
  | .maxeu0 t0 t1 t2 a01 a02 a12 =>
      if match3 g t0 t1 t2 a01 a02 a12 then isB g.c3 - b2z g.e03 else 0
  | .maxev0 t0 t1 t2 a01 a02 a12 =>
      if match3 g t0 t1 t2 a01 a02 a12 then isA g.c3 - b2z g.e03 else 0
  | .mindeg0 t0 t1 t2 a01 a02 a12 =>
      if match3 g t0 t1 t2 a01 a02 a12 then b2z g.e03 - isA g.c3 else 0
  | .maxnbr t0 t1 t2 a01 a02 a12 =>
      if match3 g t0 t1 t2 a01 a02 a12 then isB g.c3 - b2z g.e03 else 0
  | .esumUV t0 t1 t2 a01 a02 a12 =>
      if match3 g t0 t1 t2 a01 a02 a12 then 521 - 1000 * isAB g.c3 else 0
  | .esum01 t0 t1 t2 a02 a12 =>
      if match3 g t0 t1 t2 true a02 a12 then 521 - 1000 * (b2z g.e03 + b2z g.e13) else 0
  | .esumV0 t0 t1 t2 a01 a02 a12 =>
      if match3 g t0 t1 t2 a01 a02 a12 then 521 - 1000 * (isB g.c3 + b2z g.e03) else 0
  | .cb3_012 t0 t1 t2 =>
      if match3 g t0 t1 t2 false false false then 1 - 2 * b2z (g.e03 || g.e13 || g.e23) else 0
  | .cb3u01 t0 t1 t2 a02 a12 =>
      if match3 g t0 t1 t2 false a02 a12 then 1 - 2 * b2z (C3.beq g.c3 .a || g.e03 || g.e13) else 0
  | .cb3v01 t0 t1 t2 a02 a12 =>
      if match3 g t0 t1 t2 false a02 a12 then 1 - 2 * b2z (C3.beq g.c3 .b || g.e03 || g.e13) else 0
  | .r01 t0 t1 =>
      if match2 g t0 t1 false then
        let u2 := b2z (!g.e02 && !g.e12)
        let u3 := b2z (!g.e03 && !g.e13)
        25 * u2 * u3 * b2z g.e23 - 4 * u2 * u3
      else 0
  | .ru01 t0 t1 =>
      if match2 g t0 t1 false then
        let u2 := b2z (!C3.beq g.c2 .a && !g.e02 && !g.e12)
        let u3 := b2z (!C3.beq g.c3 .a && !g.e03 && !g.e13)
        25 * u2 * u3 * b2z g.e23 - 4 * u2 * u3
      else 0
  | .rv01 t0 t1 =>
      if match2 g t0 t1 false then
        let u2 := b2z (!C3.beq g.c2 .b && !g.e02 && !g.e12)
        let u3 := b2z (!C3.beq g.c3 .b && !g.e03 && !g.e13)
        25 * u2 * u3 * b2z g.e23 - 4 * u2 * u3
      else 0
  | .q0Ru01 t0 t1 =>
      if match2 g t0 t1 false then
        let u2 := b2z (!C3.beq g.c2 .a && !g.e02 && !g.e12)
        let u3 := b2z (!C3.beq g.c3 .a && !g.e03 && !g.e13)
        25 * u2 * u3 * b2z g.e23 - 8 * u2 * u3 + 4 * u2 - 1
      else 0
  | .q0Rv01 t0 t1 =>
      if match2 g t0 t1 false then
        let u2 := b2z (!C3.beq g.c2 .b && !g.e02 && !g.e12)
        let u3 := b2z (!C3.beq g.c3 .b && !g.e03 && !g.e13)
        25 * u2 * u3 * b2z g.e23 - 8 * u2 * u3 + 4 * u2 - 1
      else 0
  | .q0VAu0 t0 t1 a01 =>
      if match2 g t0 t1 a01 then
        let u2 := b2z (!C3.beq g.c2 .a && !g.e02)
        let u3 := b2z (!C3.beq g.c3 .a && !g.e03)
        25 * u2 * u3 * b2z g.e23 - 8 * u2 * u3 + 4 * u2 - 1
      else 0
  | .q0VBv0 t0 t1 a01 =>
      if match2 g t0 t1 a01 then
        let u2 := b2z (!C3.beq g.c2 .b && !g.e02)
        let u3 := b2z (!C3.beq g.c3 .b && !g.e03)
        25 * u2 * u3 * b2z g.e23 - 8 * u2 * u3 + 4 * u2 - 1
      else 0
  | .compLbB t0 t1 a01 =>
      if match2 g t0 t1 a01 then
        25 * nB g.c2 * nB g.c3 * b2z g.e23 - 4 * nB g.c2 * nB g.c3
      else 0
  | .compLbAB t0 t1 a01 =>
      if match2 g t0 t1 a01 then
        25 * isR g.c2 * isR g.c3 * b2z g.e23 - 4 * isR g.c2 * isR g.c3
      else 0
  | .hcutUV t0 =>
      if C3.beq g.c0 t0 then 25 * isA g.c2 * isB g.c3 * b2z g.e23 * (1 - 2 * isA g.c1) - isB g.c3 else 0
  | .hcutVU t0 =>
      if C3.beq g.c0 t0 then 25 * isB g.c2 * isA g.c3 * b2z g.e23 * (1 - 2 * isB g.c1) - isA g.c3 else 0
  | .fcutXR1A t0 =>
      if C3.beq g.c0 t0 then
        50 * isA g.c2 * isR g.c3 * b2z g.e23 * (2 * isAB g.c1 - 1) +
        50 * isR g.c2 * isR g.c3 * b2z g.e23 * isA g.c1 - 2 * isA g.c1
      else 0
  | .fcutXR1B t0 =>
      if C3.beq g.c0 t0 then
        50 * isB g.c2 * isR g.c3 * b2z g.e23 * (2 * isAB g.c1 - 1) +
        50 * isR g.c2 * isR g.c3 * b2z g.e23 * isB g.c1 - 2 * isB g.c1
      else 0
  | .fcutARx t0 =>
      if C3.beq g.c0 t0 then
        let a2 := isA g.c2 * b2z (!g.e02)
        let r2 := isR g.c2 * b2z (!g.e02)
        let r3 := isR g.c3 * b2z (!g.e03)
        let a1 := isA g.c1 * b2z (!g.e01)
        let r1 := isR g.c1 * b2z (!g.e01)
        50 * a2 * r3 * b2z g.e23 * (1 - 2 * r1) + 50 * r2 * r3 * b2z g.e23 * a1 - 2 * a1
      else 0
  | .fcutBRx t0 =>
      if C3.beq g.c0 t0 then
        let b2 := isB g.c2 * b2z (!g.e02)
        let r2 := isR g.c2 * b2z (!g.e02)
        let r3 := isR g.c3 * b2z (!g.e03)
        let b1 := isB g.c1 * b2z (!g.e01)
        let r1 := isR g.c1 * b2z (!g.e01)
        50 * b2 * r3 * b2z g.e23 * (1 - 2 * r1) + 50 * r2 * r3 * b2z g.e23 * b1 - 2 * b1
      else 0

private def termAllowed (cfg : CertCfg) (t : Term) : Bool :=
  match t with
  | .target => true
  | .eLoBoot => cfg.isMindeg
  | .aleqb .. | .av .. | .cb3_012 .. | .r01 .. | .compLbB .. => true
  | .he .. => cfg.isHeavy
  | .subh .. => !cfg.isHeavy
  | .maxe01 .. => cfg.isMaxEdge
  | .maxeu0 t0 .. => cfg.isMaxEdge && C3.beq t0 .a
  | .maxev0 t0 .. => cfg.isMaxEdge && C3.beq t0 .b
  | .mindeg0 .. => cfg.isMindeg
  | .maxnbr t0 .. => cfg.isMindeg && C3.beq t0 .a
  | .esumUV .. | .esum01 .. => cfg.isMindeg
  | .esumV0 t0 .. => cfg.isMindeg && C3.beq t0 .b
  | .cb3u01 t0 t1 .. => !C3.beq t0 .a && !C3.beq t1 .a
  | .cb3v01 t0 t1 .. => !C3.beq t0 .b && !C3.beq t1 .b
  | .ru01 t0 t1 => !C3.beq t0 .a && !C3.beq t1 .a
  | .rv01 t0 t1 => !C3.beq t0 .b && !C3.beq t1 .b
  | .q0Ru01 t0 t1 => cfg.isQ0 && !C3.beq t0 .a && !C3.beq t1 .a
  | .q0Rv01 t0 t1 => cfg.isQ0 && !C3.beq t0 .b && !C3.beq t1 .b
  | .q0VAu0 t0 .. => cfg.isQ0 && !C3.beq t0 .a
  | .q0VBv0 t0 .. => cfg.isQ0 && !C3.beq t0 .b
  | .compLbAB .. => !cfg.isHeavy
  | .hcutUV .. | .hcutVU .. | .fcutXR1A .. | .fcutXR1B .. => cfg.isHeavy
  | .fcutARx t0 => cfg.isHeavy && !C3.beq t0 .b
  | .fcutBRx t0 => cfg.isHeavy && !C3.beq t0 .a

private def getV10 (u : V10) (ca cb : C3) (e : Bool) : ℤ :=
  match ca, cb, e with
  | .a, .a, false => u.v0
  | .a, .b, false | .b, .a, false => u.v1
  | .a, .b, true  | .b, .a, true  => u.v2
  | .a, .r, false | .r, .a, false => u.v3
  | .a, .r, true  | .r, .a, true  => u.v4
  | .b, .b, false => u.v5
  | .b, .r, false | .r, .b, false => u.v6
  | .b, .r, true  | .r, .b, true  => u.v7
  | .r, .r, false => u.v8
  | .r, .r, true  => u.v9
  | _, _, _ => 0

private def getV12 (u : V12) (cx : C3) (e0 e1 : Bool) : ℤ :=
  match cx, e0, e1 with
  | .a, false, false => u.v0
  | .a, false, true  => u.v1
  | .a, true,  false => u.v2
  | .a, true,  true  => u.v3
  | .b, false, false => u.v4
  | .b, false, true  => u.v5
  | .b, true,  false => u.v6
  | .b, true,  true  => u.v7
  | .r, false, false => u.v8
  | .r, false, true  => u.v9
  | .r, true,  false => u.v10
  | .r, true,  true  => u.v11

private def getV6 (u : V6) (cx : C3) (e0 : Bool) : ℤ :=
  match cx, e0 with
  | .a, false => u.v0
  | .a, true  => u.v1
  | .b, false => u.v2
  | .b, true  => u.v3
  | .r, false => u.v4
  | .r, true  => u.v5

private def evalWKind (wk : WKind) (g : R4) : ℤ :=
  match wk with
  | .a0 => 358 - 1000 * b2z g.e03
  | .aleqb => isB g.c3 - isA g.c3
  | .he => 2 * isAB g.c3 - 1
  | .subh => 1 - 2 * isAB g.c3
  | .cbu0 => 1 - 2 * b2z (C3.beq g.c3 .a || g.e03)
  | .cbv0 => 1 - 2 * b2z (C3.beq g.c3 .b || g.e03)
  | .maxeu0 => isB g.c3 - b2z g.e03
  | .maxev0 => isA g.c3 - b2z g.e03

private def evalPsd (p : Psd) (g : R4) : ℤ :=
  match p with
  | .q0v u => getV10 u g.c0 g.c1 g.e01 * getV10 u g.c2 g.c3 g.e23
  | .q2v t0 t1 a01 u =>
      if match2 g t0 t1 a01 then
        getV12 u g.c2 g.e02 g.e12 * getV12 u g.c3 g.e03 g.e13
      else 0
  | .q1w wk t0 u =>
      if C3.beq g.c0 t0 then
        evalWKind wk g * (getV6 u g.c1 g.e01 * getV6 u g.c2 g.e02)
      else 0

private def psdAllowed (cfg : CertCfg) (p : Psd) : Bool :=
  match p with
  | .q0v _ | .q2v .. => true
  | .q1w wk t0 _ =>
      match wk with
      | .a0 | .aleqb => true
      | .he => cfg.isHeavy
      | .subh => !cfg.isHeavy
      | .cbu0 => !C3.beq t0 .a
      | .cbv0 => !C3.beq t0 .b
      | .maxeu0 => cfg.isMaxEdge && C3.beq t0 .a
      | .maxev0 => cfg.isMaxEdge && C3.beq t0 .b

private def evalCert (tgt : TgtKind) (terms : List (Term × ℤ)) (psds : List (Psd × ℤ)) (g : R4) : ℤ :=
  let s1 := terms.foldl (fun acc item => acc + item.2 * evalTerm tgt item.1 g) 0
  psds.foldl (fun acc item => acc + item.2 * evalPsd item.1 g) s1

private def certAllowed (cfg : CertCfg) (terms : List (Term × ℤ)) (psds : List (Psd × ℤ)) : Bool :=
  terms.all (fun item => decide (0 < item.2) && termAllowed cfg item.1) &&
  psds.all (fun item => decide (0 < item.2) && psdAllowed cfg item.1)

/-! ### 4.2: Soundness of `evalTerm` and `evalPsd` over `Fin 4 → V` -/

private structure R4Ctx {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (cfg : CertCfg) where
  hTF : G.CliqueFree 3
  hn : 0 < Fintype.card V
  hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2
  huv : G.Adj u v
  hle : (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard
  hα : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * Fintype.card V
  hB : ∀ x y : V, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V
  hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
    2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V
  hHeavy : cfg.isHeavy = true →
    Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)
  hSubh : cfg.isHeavy = false →
    2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ≤ Fintype.card V
  hMaxE : cfg.isMaxEdge = true → ∀ x y : V, G.Adj x y →
    (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
      (G.neighborSet u).ncard + (G.neighborSet v).ncard
  hQ0 : cfg.isQ0 = true →
    (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Colorable 3
  hMinDeg : cfg.isMindeg = true →
    (∀ x : V, (G.neighborSet u).ncard ≤ (G.neighborSet x).ncard) ∧
    (∀ x : V, G.Adj u x → (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) ∧
    (∀ x y : V, G.Adj x y → 1000 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 521 * Fintype.card V) ∧
    Fintype.card V ^ 2 < 10 * G.edgeSet.ncard

private lemma vcol_a_iff {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    C3.beq (vcol G u v x) .a = true ↔ G.Adj u x := by
  unfold vcol; split_ifs with h1 h2 <;> simp [C3.beq, h1]

private lemma vcol_b_iff {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) (x : V) :
    C3.beq (vcol G u v x) .b = true ↔ G.Adj v x := by
  by_cases hu : G.Adj u x
  · have hv : ¬ G.Adj v x := not_adj_of_common_nbr hTF huv hu
    simp [vcol, C3.beq, hu, hv]
  · by_cases hv : G.Adj v x <;> simp [vcol, C3.beq, hu, hv]

private lemma vcol_r_iff {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    C3.beq (vcol G u v x) .r = true ↔ ¬ G.Adj u x ∧ ¬ G.Adj v x := by
  by_cases hu : G.Adj u x <;> by_cases hv : G.Adj v x <;> simp [vcol, C3.beq, hu, hv]

private lemma isA_vcol {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    isA (vcol G u v x) = if G.Adj u x then 1 else 0 := by
  unfold vcol; split_ifs <;> rfl

private lemma isB_vcol {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) (x : V) :
    isB (vcol G u v x) = if G.Adj v x then 1 else 0 := by
  by_cases hu : G.Adj u x
  · have hv : ¬ G.Adj v x := not_adj_of_common_nbr hTF huv hu
    simp [vcol, isB, hu, hv]
  · by_cases hv : G.Adj v x <;> simp [vcol, isB, hu, hv]

private lemma isR_vcol {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    isR (vcol G u v x) = if ¬ G.Adj u x ∧ ¬ G.Adj v x then 1 else 0 := by
  by_cases hu : G.Adj u x <;> by_cases hv : G.Adj v x <;> simp [vcol, isR, hu, hv]

private lemma isAB_vcol {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    isAB (vcol G u v x) = if G.Adj u x ∨ G.Adj v x then 1 else 0 := by
  by_cases hu : G.Adj u x <;> by_cases hv : G.Adj v x <;> simp [vcol, isAB, hu, hv]

private lemma sum_isA_eq_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (∑ x : V, isA (vcol G u v x)) = ((G.neighborSet u).ncard : ℤ) := by
  simp_rw [isA_vcol, sum_ite_int_eq_card, ← ncard_neighborSet_eq_card_filter G u]

private lemma sum_isB_eq_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    (∑ x : V, isB (vcol G u v x)) = ((G.neighborSet v).ncard : ℤ) := by
  simp_rw [isB_vcol G hTF huv, sum_ite_int_eq_card, ← ncard_neighborSet_eq_card_filter G v]

private lemma sum_isAB_eq_deg_add {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    (∑ x : V, isAB (vcol G u v x)) =
      ((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ) := by
  have hpt : ∀ x : V, isAB (vcol G u v x) = isA (vcol G u v x) + isB (vcol G u v x) := by
    intro x; cases vcol G u v x <;> rfl
  simp_rw [hpt, Finset.sum_add_distrib, sum_isA_eq_deg, sum_isB_eq_deg G hTF huv]

private lemma sum_b2z_adj_eq_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (∑ y : V, b2z (decide (G.Adj x y))) = ((G.neighborSet x).ncard : ℤ) := by
  have h : ∀ y : V, b2z (decide (G.Adj x y)) = if G.Adj x y then 1 else 0 := fun y => by
    unfold b2z; by_cases hxy : G.Adj x y <;> simp [hxy]
  simp_rw [h, sum_ite_int_eq_card, ← ncard_neighborSet_eq_card_filter G x]

private lemma union_two_nbr_lt_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : ∀ x y : V, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V)
    {a b : V} (hab : ¬ G.Adj a b) :
    2 * #(Finset.univ.filter (fun z => G.Adj a z ∨ G.Adj b z)) < Fintype.card V := by
  have h1 := hB a b hab
  have hset : ((Finset.univ.filter (fun z => G.Adj a z ∨ G.Adj b z) : Finset V) : Set V) =
      G.neighborSet a ∪ G.neighborSet b := by
    ext z; simp [SimpleGraph.mem_neighborSet]
  rw [← hset, Set.ncard_coe_finset] at h1
  exact h1

private lemma union_three_nbr_lt_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    {a b c : V} (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c) (hbc : ¬ G.Adj b c) :
    2 * #(Finset.univ.filter (fun z => G.Adj a z ∨ G.Adj b z ∨ G.Adj c z)) < Fintype.card V := by
  have h1 := hB3 a b c hab hac hbc
  have hset : ((Finset.univ.filter (fun z => G.Adj a z ∨ G.Adj b z ∨ G.Adj c z) : Finset V) : Set V) =
      G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c := by
    ext z; simp [SimpleGraph.mem_neighborSet, or_assoc]
  rw [← hset, Set.ncard_coe_finset] at h1
  exact h1

private lemma sum_three_mask_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (P : V → V → V → Prop)
    (F : R4 → ℤ)
    (hF : ∀ x0 x1 x2 x3 : V, ¬ P x0 x1 x2 → F (mkR4 G u v x0 x1 x2 x3) = 0)
    (hpos : ∀ x0 x1 x2 : V, P x0 x1 x2 → 0 ≤ ∑ x3 : V, F (mkR4 G u v x0 x1 x2 x3)) :
    0 ≤ ∑ f : Fin 4 → V, F (ofVerts G u v f) := by
  classical
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => ?_
  by_cases h : P x0 x1 x2
  · exact hpos x0 x1 x2 h
  · simp [hF x0 x1 x2 _ h]

private lemma sum_two_mask_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (P : V → V → Prop) (F : R4 → ℤ)
    (hF : ∀ x0 x1 x2 x3 : V, ¬ P x0 x1 → F (mkR4 G u v x0 x1 x2 x3) = 0)
    (hpos : ∀ x0 x1 : V, P x0 x1 → 0 ≤ ∑ x2 : V, ∑ x3 : V, F (mkR4 G u v x0 x1 x2 x3)) :
    0 ≤ ∑ f : Fin 4 → V, F (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => ?_
  by_cases h : P x0 x1
  · exact hpos x0 x1 h
  · simp [hF x0 x1 _ _ h]

private lemma sum_one_mask_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (P : V → Prop) (F : R4 → ℤ)
    (hF : ∀ x0 x1 x2 x3 : V, ¬ P x0 → F (mkR4 G u v x0 x1 x2 x3) = 0)
    (hpos : ∀ x0 : V, P x0 → 0 ≤ ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, F (mkR4 G u v x0 x1 x2 x3)) :
    0 ≤ ∑ f : Fin 4 → V, F (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => ?_
  by_cases h : P x0
  · exact hpos x0 h
  · simp [hF x0 _ _ _ h]

private lemma sum_comp_lb_expr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (p : V → Bool) (hp : ∀ x : V, p x = true ↔ x ∈ W) :
    (∑ x2 : V, ∑ x3 : V,
      (25 * b2z (p x2) * b2z (p x3) * b2z (decide (G.Adj x2 x3)) - 4 * b2z (p x2) * b2z (p x3))) =
    25 * (crossEdges G W W : ℤ) - 4 * (#W : ℤ) ^ 2 := by
  have hpt : ∀ x : V, b2z (p x) = if x ∈ W then 1 else 0 := fun x => by
    by_cases hx : x ∈ W
    · simp [b2z, (hp x).mpr hx, hx]
    · have : p x = false := by cases hpx : p x; rfl; exact absurd ((hp x).mp hpx) hx
      simp [b2z, this, hx]
  have hsumW : (∑ x : V, b2z (p x)) = (#W : ℤ) := by simp_rw [hpt, sum_ite_mem_int_eq_card]
  simp_rw [Finset.sum_sub_distrib]
  have h1 : (∑ x2 : V, ∑ x3 : V, 25 * b2z (p x2) * b2z (p x3) * b2z (decide (G.Adj x2 x3))) =
      25 * (crossEdges G W W : ℤ) := by
    rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x3 _ => ?_
    rw [hpt x2, hpt x3]
    by_cases h2 : x2 ∈ W <;> by_cases h3 : x3 ∈ W <;> by_cases ha : G.Adj x2 x3 <;> simp [b2z, h2, h3, ha]
  have h2 : (∑ x2 : V, ∑ x3 : V, 4 * b2z (p x2) * b2z (p x3)) = 4 * (#W : ℤ) ^ 2 := by
    calc (∑ x2 : V, ∑ x3 : V, 4 * b2z (p x2) * b2z (p x3))
        = ∑ x2 : V, (4 * b2z (p x2)) * (∑ x3 : V, b2z (p x3)) :=
          Finset.sum_congr rfl fun x2 _ => by rw [Finset.mul_sum]
      _ = 4 * (∑ x2 : V, b2z (p x2)) * (∑ x3 : V, b2z (p x3)) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = 4 * (#W : ℤ) ^ 2 := by rw [hsumW]; ring
  rw [h1, h2]

private lemma sum_q0_expr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (p : V → Bool) (hp : ∀ x : V, p x = true ↔ x ∈ W) :
    (∑ x2 : V, ∑ x3 : V,
      (25 * b2z (p x2) * b2z (p x3) * b2z (decide (G.Adj x2 x3)) -
       8 * b2z (p x2) * b2z (p x3) + 4 * b2z (p x2) - 1)) =
    25 * (crossEdges G W W : ℤ) - 8 * (#W : ℤ) ^ 2 +
      4 * (#W : ℤ) * (Fintype.card V : ℤ) - (Fintype.card V : ℤ) ^ 2 := by
  have hpt : ∀ x : V, b2z (p x) = if x ∈ W then 1 else 0 := fun x => by
    by_cases hx : x ∈ W
    · simp [b2z, (hp x).mpr hx, hx]
    · have : p x = false := by cases hpx : p x; rfl; exact absurd ((hp x).mp hpx) hx
      simp [b2z, this, hx]
  have hsumW : (∑ x : V, b2z (p x)) = (#W : ℤ) := by simp_rw [hpt, sum_ite_mem_int_eq_card]
  have hA : (∑ x2 : V, ∑ x3 : V, 25 * b2z (p x2) * b2z (p x3) * b2z (decide (G.Adj x2 x3))) =
      25 * (crossEdges G W W : ℤ) := by
    rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x3 _ => ?_
    rw [hpt x2, hpt x3]
    by_cases h2 : x2 ∈ W <;> by_cases h3 : x3 ∈ W <;> by_cases ha : G.Adj x2 x3 <;> simp [b2z, h2, h3, ha]
  have hB : (∑ x2 : V, ∑ x3 : V, 8 * b2z (p x2) * b2z (p x3)) = 8 * (#W : ℤ) ^ 2 := by
    calc (∑ x2 : V, ∑ x3 : V, 8 * b2z (p x2) * b2z (p x3))
        = ∑ x2 : V, (8 * b2z (p x2)) * (∑ x3 : V, b2z (p x3)) :=
          Finset.sum_congr rfl fun x2 _ => by rw [Finset.mul_sum]
      _ = 8 * (∑ x2 : V, b2z (p x2)) * (∑ x3 : V, b2z (p x3)) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = 8 * (#W : ℤ) ^ 2 := by rw [hsumW]; ring
  have hC : (∑ x2 : V, ∑ _x3 : V, 4 * b2z (p x2)) = 4 * (#W : ℤ) * (Fintype.card V : ℤ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsumW]; ring
  have hD : (∑ _x2 : V, ∑ _x3 : V, (1 : ℤ)) = (Fintype.card V : ℤ) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; ring
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

private lemma four_color_compl_A {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v)
    (hR3 : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Colorable 3) :
    ∃ col : V → Fin 4, ∀ x y : V, ¬ G.Adj u x → ¬ G.Adj u y → G.Adj x y → col x ≠ col y := by
  obtain ⟨cR⟩ := hR3
  let col : V → Fin 4 := fun x =>
    if hvx : G.Adj v x then 3
    else if hux : G.Adj u x then 3
    else Fin.castSucc (cR ⟨x, by simp [SimpleGraph.mem_neighborSet, hux, hvx]⟩)
  refine ⟨col, fun x y hux huy hxy => ?_⟩
  dsimp only [col]
  by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
  · exact absurd hxy (not_adj_of_common_nbr hTF hvx hvy)
  · simp only [hvx, hvy, huy, ↓reduceDIte]
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  · simp only [hvx, hvy, hux, ↓reduceDIte]
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  · simp only [hvx, hvy, hux, huy, ↓reduceDIte]
    intro heq
    have hAdj : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Adj
        ⟨x, by simp [SimpleGraph.mem_neighborSet, hux, hvx]⟩
        ⟨y, by simp [SimpleGraph.mem_neighborSet, huy, hvy]⟩ := hxy
    exact cR.valid hAdj (Fin.castSucc_injective 3 heq)

private lemma four_color_compl_B {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v)
    (hR3 : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Colorable 3) :
    ∃ col : V → Fin 4, ∀ x y : V, ¬ G.Adj v x → ¬ G.Adj v y → G.Adj x y → col x ≠ col y := by
  have hR3' : (G.induce (Set.univ \ (G.neighborSet v ∪ G.neighborSet u))).Colorable 3 := by
    rw [Set.union_comm]; exact hR3
  exact four_color_compl_A G hTF huv.symm hR3'

private lemma evalTerm_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} {cfg : CertCfg}
    (ctx : R4Ctx G u v cfg) (tgt : TgtKind)
    (htgt : 0 ≤ ∑ f : Fin 4 → V, evalTgt tgt (ofVerts G u v f))
    (t : Term) (hall : termAllowed cfg t = true) :
    0 ≤ ∑ f : Fin 4 → V, evalTerm tgt t (ofVerts G u v f) := by
  set n := Fintype.card V
  have hAu_ind : ∀ x ∈ Finset.univ.filter (G.Adj u), ∀ y ∈ Finset.univ.filter (G.Adj u), ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr ctx.hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hBv_ind : ∀ x ∈ Finset.univ.filter (G.Adj v), ∀ y ∈ Finset.univ.filter (G.Adj v), ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr ctx.hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hAu_lt : 1000 * (G.neighborSet u).ncard < 358 * n :=
    ctx.hα (G.neighborSet u) (fun x hx y hy _ => not_adj_of_common_nbr ctx.hTF hx hy)
  have hBv_lt : 1000 * (G.neighborSet v).ncard < 358 * n :=
    ctx.hα (G.neighborSet v) (fun x hx y hy _ => not_adj_of_common_nbr ctx.hTF hx hy)
  cases t with
  | target => exact htgt
  | eLoBoot =>
    have hlo := (ctx.hMinDeg hall).2.2.2
    rw [sum_fin4_eq]
    have h01 : (∑ x0 : V, ∑ x1 : V, b2z (decide (G.Adj x0 x1))) = 2 * (G.edgeSet.ncard : ℤ) := by
      simp_rw [sum_b2z_adj_eq_deg]
      have := two_mul_edgeSet_ncard G
      exact_mod_cast this.symm
    change 0 ≤ ∑ x0 : V, ∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V, (5 * b2z (decide (G.Adj x0 x1)) - 1)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum : (∑ x0 : V, ∑ x1 : V, (n : ℤ) * ((n : ℤ) * (5 * b2z (decide (G.Adj x0 x1)) - 1))) =
        (n : ℤ) ^ 2 * (10 * (G.edgeSet.ncard : ℤ) - (n : ℤ) ^ 2) := by
      have hpt : ∀ x0 x1 : V, (n : ℤ) * ((n : ℤ) * (5 * b2z (decide (G.Adj x0 x1)) - 1)) =
          (n : ℤ) ^ 2 * 5 * b2z (decide (G.Adj x0 x1)) - (n : ℤ) ^ 2 := fun x0 x1 => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, h01,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hsum]
    have : (n : ℤ) ^ 2 < 10 * (G.edgeSet.ncard : ℤ) := by exact_mod_cast hlo
    nlinarith
  | aleqb t0 t1 t2 a01 a02 a12 =>
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 a01 a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hpt : ∀ x3 : V, evalTerm tgt (Term.aleqb t0 t1 t2 a01 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        isB (vcol G u v x3) - isA (vcol G u v x3) := fun x3 => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    simp_rw [hpt, Finset.sum_sub_distrib, sum_isB_eq_deg G ctx.hTF ctx.huv, sum_isA_eq_deg]
    have : ((G.neighborSet u).ncard : ℤ) ≤ ((G.neighborSet v).ncard : ℤ) := by exact_mod_cast ctx.hle
    linarith
  | he t0 t1 t2 a01 a02 a12 =>
    have hhe := ctx.hHeavy hall
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 a01 a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hpt : ∀ x3 : V, evalTerm tgt (Term.he t0 t1 t2 a01 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        2 * isAB (vcol G u v x3) - 1 := fun x3 => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isAB_eq_deg_add G ctx.hTF ctx.huv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : (n : ℤ) < 2 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by exact_mod_cast hhe
    linarith
  | subh t0 t1 t2 a01 a02 a12 =>
    have hsh := ctx.hSubh (by simpa [termAllowed] using hall)
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 a01 a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hpt : ∀ x3 : V, evalTerm tgt (Term.subh t0 t1 t2 a01 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        1 - 2 * isAB (vcol G u v x3) := fun x3 => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isAB_eq_deg_add G ctx.hTF ctx.huv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : 2 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) ≤ (n : ℤ) := by exact_mod_cast hsh
    linarith
  | av t0 t1 t2 a01 a02 a12 =>
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 a01 a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hpt : ∀ x3 : V, evalTerm tgt (Term.av t0 t1 t2 a01 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        358 - 1000 * isB (vcol G u v x3) := fun x3 => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isB_eq_deg G ctx.hTF ctx.huv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : 1000 * ((G.neighborSet v).ncard : ℤ) < 358 * (n : ℤ) := by exact_mod_cast hBv_lt
    linarith
  | maxe01 t0 t1 t2 a02 a12 =>
    have hmax := ctx.hMaxE hall
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 true a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hadj : G.Adj x0 x1 := by
      simp only [match3, mkR4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      exact hm.1.1.2
    have hdisj : ∀ x3 : V, b2z (decide (G.Adj x0 x3) || decide (G.Adj x1 x3)) =
        b2z (decide (G.Adj x0 x3)) + b2z (decide (G.Adj x1 x3)) := fun x3 => by
      by_cases h0 : G.Adj x0 x3
      · have h1 : ¬ G.Adj x1 x3 := not_adj_of_common_nbr ctx.hTF hadj h0
        simp [b2z, h0, h1]
      · by_cases h1 : G.Adj x1 x3 <;> simp [b2z, h0, h1]
    have hpt : ∀ x3 : V, evalTerm tgt (Term.maxe01 t0 t1 t2 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        isAB (vcol G u v x3) - (b2z (decide (G.Adj x0 x3)) + b2z (decide (G.Adj x1 x3))) := fun x3 => by
      dsimp only [evalTerm]
      erw [if_pos hm]
      dsimp only [mkR4]
      rw [hdisj]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_isAB_eq_deg_add G ctx.hTF ctx.huv, sum_b2z_adj_eq_deg]
    have : ((G.neighborSet x0).ncard : ℤ) + ((G.neighborSet x1).ncard : ℤ) ≤
        ((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ) := by exact_mod_cast hmax x0 x1 hadj
    linarith
  | maxeu0 t0 t1 t2 a01 a02 a12 =>
    simp only [termAllowed, Bool.and_eq_true, C3.beq_eq_true] at hall
    have hmax := ctx.hMaxE hall.1
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 a01 a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hux0 : G.Adj u x0 := by
      simp only [match3, mkR4, Bool.and_eq_true] at hm
      rw [hall.2] at hm; exact (vcol_a_iff G u v x0).mp hm.1.1.1.1.1
    have hpt : ∀ x3 : V, evalTerm tgt (Term.maxeu0 t0 t1 t2 a01 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        isB (vcol G u v x3) - b2z (decide (G.Adj x0 x3)) := fun x3 => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    simp_rw [hpt, Finset.sum_sub_distrib, sum_isB_eq_deg G ctx.hTF ctx.huv, sum_b2z_adj_eq_deg]
    have hle := hmax u x0 hux0
    have : ((G.neighborSet x0).ncard : ℤ) ≤ ((G.neighborSet v).ncard : ℤ) := by omega
    linarith
  | maxev0 t0 t1 t2 a01 a02 a12 =>
    simp only [termAllowed, Bool.and_eq_true, C3.beq_eq_true] at hall
    have hmax := ctx.hMaxE hall.1
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 a01 a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hvx0 : G.Adj v x0 := by
      simp only [match3, mkR4, Bool.and_eq_true] at hm
      rw [hall.2] at hm; exact (vcol_b_iff G ctx.hTF ctx.huv x0).mp hm.1.1.1.1.1
    have hpt : ∀ x3 : V, evalTerm tgt (Term.maxev0 t0 t1 t2 a01 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        isA (vcol G u v x3) - b2z (decide (G.Adj x0 x3)) := fun x3 => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    simp_rw [hpt, Finset.sum_sub_distrib, sum_isA_eq_deg, sum_b2z_adj_eq_deg]
    have hle := hmax v x0 hvx0
    have : ((G.neighborSet x0).ncard : ℤ) ≤ ((G.neighborSet u).ncard : ℤ) := by omega
    linarith
  | mindeg0 t0 t1 t2 a01 a02 a12 =>
    have hmd := (ctx.hMinDeg hall).1
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 a01 a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hpt : ∀ x3 : V, evalTerm tgt (Term.mindeg0 t0 t1 t2 a01 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        b2z (decide (G.Adj x0 x3)) - isA (vcol G u v x3) := fun x3 => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    simp_rw [hpt, Finset.sum_sub_distrib, sum_b2z_adj_eq_deg, sum_isA_eq_deg]
    have : ((G.neighborSet u).ncard : ℤ) ≤ ((G.neighborSet x0).ncard : ℤ) := by exact_mod_cast hmd x0
    linarith
  | maxnbr t0 t1 t2 a01 a02 a12 =>
    simp only [termAllowed, Bool.and_eq_true, C3.beq_eq_true] at hall
    have hmn := (ctx.hMinDeg hall.1).2.1
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 a01 a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hux0 : G.Adj u x0 := by
      simp only [match3, mkR4, Bool.and_eq_true] at hm
      rw [hall.2] at hm; exact (vcol_a_iff G u v x0).mp hm.1.1.1.1.1
    have hpt : ∀ x3 : V, evalTerm tgt (Term.maxnbr t0 t1 t2 a01 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        isB (vcol G u v x3) - b2z (decide (G.Adj x0 x3)) := fun x3 => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    simp_rw [hpt, Finset.sum_sub_distrib, sum_isB_eq_deg G ctx.hTF ctx.huv, sum_b2z_adj_eq_deg]
    have : ((G.neighborSet x0).ncard : ℤ) ≤ ((G.neighborSet v).ncard : ℤ) := by exact_mod_cast hmn x0 hux0
    linarith
  | esumUV t0 t1 t2 a01 a02 a12 =>
    have hes := (ctx.hMinDeg hall).2.2.1 u v ctx.huv
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 a01 a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hpt : ∀ x3 : V, evalTerm tgt (Term.esumUV t0 t1 t2 a01 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        521 - 1000 * isAB (vcol G u v x3) := fun x3 => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isAB_eq_deg_add G ctx.hTF ctx.huv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : 1000 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) < 521 * (n : ℤ) := by exact_mod_cast hes
    linarith
  | esum01 t0 t1 t2 a02 a12 =>
    have hes := (ctx.hMinDeg hall).2.2.1
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 true a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hadj : G.Adj x0 x1 := by
      simp only [match3, mkR4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      exact hm.1.1.2
    have hpt : ∀ x3 : V, evalTerm tgt (Term.esum01 t0 t1 t2 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        521 - 1000 * (b2z (decide (G.Adj x0 x3)) + b2z (decide (G.Adj x1 x3))) := fun x3 => by
      dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_b2z_adj_eq_deg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : 1000 * (((G.neighborSet x0).ncard : ℤ) + ((G.neighborSet x1).ncard : ℤ)) < 521 * (n : ℤ) := by
      exact_mod_cast hes x0 x1 hadj
    linarith
  | esumV0 t0 t1 t2 a01 a02 a12 =>
    simp only [termAllowed, Bool.and_eq_true, C3.beq_eq_true] at hall
    have hes := (ctx.hMinDeg hall.1).2.2.1
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 a01 a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hvx0 : G.Adj v x0 := by
      simp only [match3, mkR4, Bool.and_eq_true] at hm
      rw [hall.2] at hm; exact (vcol_b_iff G ctx.hTF ctx.huv x0).mp hm.1.1.1.1.1
    have hpt : ∀ x3 : V, evalTerm tgt (Term.esumV0 t0 t1 t2 a01 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        521 - 1000 * (isB (vcol G u v x3) + b2z (decide (G.Adj x0 x3))) := fun x3 => by
      dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_isB_eq_deg G ctx.hTF ctx.huv, sum_b2z_adj_eq_deg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : 1000 * (((G.neighborSet v).ncard : ℤ) + ((G.neighborSet x0).ncard : ℤ)) < 521 * (n : ℤ) := by
      exact_mod_cast hes v x0 hvx0
    linarith
  | cb3_012 t0 t1 t2 =>
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 false false false = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hna : ¬ G.Adj x0 x1 ∧ ¬ G.Adj x0 x2 ∧ ¬ G.Adj x1 x2 := by
      simp only [match3, mkR4, Bool.and_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm
      exact ⟨hm.1.1.2, hm.1.2, hm.2⟩
    have hlt := union_three_nbr_lt_half G ctx.hB3 hna.1 hna.2.1 hna.2.2
    have hpt : ∀ x3 : V, evalTerm tgt (Term.cb3_012 t0 t1 t2) (mkR4 G u v x0 x1 x2 x3) =
        1 - 2 * (if G.Adj x0 x3 ∨ G.Adj x1 x3 ∨ G.Adj x2 x3 then (1 : ℤ) else 0) := fun x3 => by
      dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
      by_cases h0 : G.Adj x0 x3 <;> by_cases h1 : G.Adj x1 x3 <;> by_cases h2 : G.Adj x2 x3 <;> simp [b2z, h0, h1, h2]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_int_eq_card,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : 2 * (#(Finset.univ.filter (fun z => G.Adj x0 z ∨ G.Adj x1 z ∨ G.Adj x2 z)) : ℤ) < (n : ℤ) := by
      exact_mod_cast hlt
    linarith
  | cb3u01 t0 t1 t2 a02 a12 =>
    simp only [termAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hall
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 false a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hm' := hm
    simp only [match3, mkR4, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm'
    have hux0 : ¬ G.Adj u x0 := fun h => by
      have ha := (vcol_a_iff G u v x0).mpr h
      rw [hm'.1.1.1.1.1] at ha; rw [hall.1] at ha; exact Bool.noConfusion ha
    have hux1 : ¬ G.Adj u x1 := fun h => by
      have ha := (vcol_a_iff G u v x1).mpr h
      rw [hm'.1.1.1.1.2] at ha; rw [hall.2] at ha; exact Bool.noConfusion ha
    have hlt := union_three_nbr_lt_half G ctx.hB3 hux0 hux1 hm'.1.1.2
    have hpt : ∀ x3 : V, evalTerm tgt (Term.cb3u01 t0 t1 t2 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        1 - 2 * (if G.Adj u x3 ∨ G.Adj x0 x3 ∨ G.Adj x1 x3 then (1 : ℤ) else 0) := fun x3 => by
      dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
      by_cases hu3 : G.Adj u x3 <;> by_cases h0 : G.Adj x0 x3 <;> by_cases h1 : G.Adj x1 x3 <;>
        simp [b2z, vcol_a_iff, hu3, h0, h1,
          show C3.beq (vcol G u v x3) .a = false ↔ ¬ G.Adj u x3 by rw [← Bool.not_eq_true, vcol_a_iff]]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_int_eq_card,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : 2 * (#(Finset.univ.filter (fun z => G.Adj u z ∨ G.Adj x0 z ∨ G.Adj x1 z)) : ℤ) < (n : ℤ) := by
      exact_mod_cast hlt
    linarith
  | cb3v01 t0 t1 t2 a02 a12 =>
    simp only [termAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hall
    refine sum_three_mask_nonneg G u v
      (fun x0 x1 x2 => match3 (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 false a02 a12 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 x2 hm => ?_)
    have hm' := hm
    simp only [match3, mkR4, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm'
    have hvx0 : ¬ G.Adj v x0 := fun h => by
      have hb := (vcol_b_iff G ctx.hTF ctx.huv x0).mpr h
      rw [hm'.1.1.1.1.1] at hb; rw [hall.1] at hb; exact Bool.noConfusion hb
    have hvx1 : ¬ G.Adj v x1 := fun h => by
      have hb := (vcol_b_iff G ctx.hTF ctx.huv x1).mpr h
      rw [hm'.1.1.1.1.2] at hb; rw [hall.2] at hb; exact Bool.noConfusion hb
    have hlt := union_three_nbr_lt_half G ctx.hB3 hvx0 hvx1 hm'.1.1.2
    have hpt : ∀ x3 : V, evalTerm tgt (Term.cb3v01 t0 t1 t2 a02 a12) (mkR4 G u v x0 x1 x2 x3) =
        1 - 2 * (if G.Adj v x3 ∨ G.Adj x0 x3 ∨ G.Adj x1 x3 then (1 : ℤ) else 0) := fun x3 => by
      dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
      by_cases hv3 : G.Adj v x3 <;> by_cases h0 : G.Adj x0 x3 <;> by_cases h1 : G.Adj x1 x3 <;>
        simp [b2z, vcol_b_iff G ctx.hTF ctx.huv, hv3, h0, h1,
          show C3.beq (vcol G u v x3) .b = false ↔ ¬ G.Adj v x3 by
            rw [← Bool.not_eq_true, vcol_b_iff G ctx.hTF ctx.huv]]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_int_eq_card,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : 2 * (#(Finset.univ.filter (fun z => G.Adj v z ∨ G.Adj x0 z ∨ G.Adj x1 z)) : ℤ) < (n : ℤ) := by
      exact_mod_cast hlt
    linarith
  | r01 t0 t1 =>
    refine sum_two_mask_nonneg G u v
      (fun x0 x1 => match2 (mkR4 G u v x0 x1 x0 x0) t0 t1 false = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 hm => ?_)
    have h01 : ¬ G.Adj x0 x1 := by
      simp only [match2, mkR4, Bool.and_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm; exact hm.2
    let W := Finset.univ.filter (fun z => ¬ G.Adj x0 z ∧ ¬ G.Adj x1 z)
    have hlt := union_two_nbr_lt_half G ctx.hB h01
    have hW : n ≤ 2 * #W := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj x0 z ∨ G.Adj x1 z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj x0 z ∨ G.Adj x1 z)) = W := by ext z; simp [W, not_or]
      rw [heq] at h; omega
    have hlb := comp_lb_W G ctx.hn ctx.hH W hW
    have hsum := sum_comp_lb_expr G W (fun z => !decide (G.Adj x0 z) && !decide (G.Adj x1 z)) (fun z => by simp [W])
    have hrew : (∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.r01 t0 t1) (mkR4 G u v x0 x1 x2 x3)) =
        25 * (crossEdges G W W : ℤ) - 4 * (#W : ℤ) ^ 2 := by
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    rw [hrew]; linarith
  | ru01 t0 t1 =>
    simp only [termAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hall
    refine sum_two_mask_nonneg G u v
      (fun x0 x1 => match2 (mkR4 G u v x0 x1 x0 x0) t0 t1 false = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 hm => ?_)
    have hm' := hm
    simp only [match2, mkR4, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm'
    have hux0 : ¬ G.Adj u x0 := fun h => by
      have ha := (vcol_a_iff G u v x0).mpr h
      rw [hm'.1.1] at ha; rw [hall.1] at ha; exact Bool.noConfusion ha
    have hux1 : ¬ G.Adj u x1 := fun h => by
      have ha := (vcol_a_iff G u v x1).mpr h
      rw [hm'.1.2] at ha; rw [hall.2] at ha; exact Bool.noConfusion ha
    have hlt := union_three_nbr_lt_half G ctx.hB3 hux0 hux1 hm'.2
    let W := Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj x0 z ∧ ¬ G.Adj x1 z)
    have hW : n ≤ 2 * #W := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj u z ∨ G.Adj x0 z ∨ G.Adj x1 z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj u z ∨ G.Adj x0 z ∨ G.Adj x1 z)) = W := by ext z; simp [W, not_or]
      rw [heq] at h; omega
    have hlb := comp_lb_W G ctx.hn ctx.hH W hW
    have hp : ∀ z : V, (!C3.beq (vcol G u v z) .a && !decide (G.Adj x0 z) && !decide (G.Adj x1 z)) = true ↔ z ∈ W := by
      intro z; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      rw [show C3.beq (vcol G u v z) .a = false ↔ ¬ G.Adj u z by rw [← Bool.not_eq_true, vcol_a_iff]]; tauto
    have hsum := sum_comp_lb_expr G W _ hp
    have hrew : (∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.ru01 t0 t1) (mkR4 G u v x0 x1 x2 x3)) =
        25 * (crossEdges G W W : ℤ) - 4 * (#W : ℤ) ^ 2 := by
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    rw [hrew]; linarith
  | rv01 t0 t1 =>
    simp only [termAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hall
    refine sum_two_mask_nonneg G u v
      (fun x0 x1 => match2 (mkR4 G u v x0 x1 x0 x0) t0 t1 false = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 hm => ?_)
    have hm' := hm
    simp only [match2, mkR4, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm'
    have hvx0 : ¬ G.Adj v x0 := fun h => by
      have hb := (vcol_b_iff G ctx.hTF ctx.huv x0).mpr h
      rw [hm'.1.1] at hb; rw [hall.1] at hb; exact Bool.noConfusion hb
    have hvx1 : ¬ G.Adj v x1 := fun h => by
      have hb := (vcol_b_iff G ctx.hTF ctx.huv x1).mpr h
      rw [hm'.1.2] at hb; rw [hall.2] at hb; exact Bool.noConfusion hb
    have hlt := union_three_nbr_lt_half G ctx.hB3 hvx0 hvx1 hm'.2
    let W := Finset.univ.filter (fun z => ¬ G.Adj v z ∧ ¬ G.Adj x0 z ∧ ¬ G.Adj x1 z)
    have hW : n ≤ 2 * #W := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj v z ∨ G.Adj x0 z ∨ G.Adj x1 z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj v z ∨ G.Adj x0 z ∨ G.Adj x1 z)) = W := by ext z; simp [W, not_or]
      rw [heq] at h; omega
    have hlb := comp_lb_W G ctx.hn ctx.hH W hW
    have hp : ∀ z : V, (!C3.beq (vcol G u v z) .b && !decide (G.Adj x0 z) && !decide (G.Adj x1 z)) = true ↔ z ∈ W := by
      intro z; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      rw [show C3.beq (vcol G u v z) .b = false ↔ ¬ G.Adj v z by
        rw [← Bool.not_eq_true, vcol_b_iff G ctx.hTF ctx.huv]]; tauto
    have hsum := sum_comp_lb_expr G W _ hp
    have hrew : (∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.rv01 t0 t1) (mkR4 G u v x0 x1 x2 x3)) =
        25 * (crossEdges G W W : ℤ) - 4 * (#W : ℤ) ^ 2 := by
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    rw [hrew]; linarith
  | q0Ru01 t0 t1 =>
    simp only [termAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hall
    obtain ⟨col, hcol⟩ := four_color_compl_A G ctx.hTF ctx.huv (ctx.hQ0 hall.1.1)
    refine sum_two_mask_nonneg G u v
      (fun x0 x1 => match2 (mkR4 G u v x0 x1 x0 x0) t0 t1 false = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 hm => ?_)
    have hm' := hm
    simp only [match2, mkR4, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm'
    have hux0 : ¬ G.Adj u x0 := fun h => by
      have ha := (vcol_a_iff G u v x0).mpr h
      rw [hm'.1.1] at ha; rw [hall.1.2] at ha; exact Bool.noConfusion ha
    have hux1 : ¬ G.Adj u x1 := fun h => by
      have ha := (vcol_a_iff G u v x1).mpr h
      rw [hm'.1.2] at ha; rw [hall.2] at ha; exact Bool.noConfusion ha
    have hlt := union_three_nbr_lt_half G ctx.hB3 hux0 hux1 hm'.2
    let W := Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj x0 z ∧ ¬ G.Adj x1 z)
    have hW : n ≤ 2 * #W := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj u z ∨ G.Adj x0 z ∨ G.Adj x1 z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj u z ∨ G.Adj x0 z ∨ G.Adj x1 z)) = W := by ext z; simp [W, not_or]
      rw [heq] at h; omega
    have hq := subset_four_color_Q0 G ctx.hn ctx.hH W col
      (fun a ha b hb hab => hcol a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 hab) hW
    have hp : ∀ z : V, (!C3.beq (vcol G u v z) .a && !decide (G.Adj x0 z) && !decide (G.Adj x1 z)) = true ↔ z ∈ W := by
      intro z; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      rw [show C3.beq (vcol G u v z) .a = false ↔ ¬ G.Adj u z by rw [← Bool.not_eq_true, vcol_a_iff]]; tauto
    have hsum := sum_q0_expr G W _ hp
    have hrew : (∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.q0Ru01 t0 t1) (mkR4 G u v x0 x1 x2 x3)) =
        25 * (crossEdges G W W : ℤ) - 8 * (#W : ℤ) ^ 2 +
        4 * (#W : ℤ) * (Fintype.card V : ℤ) - (Fintype.card V : ℤ) ^ 2 := by
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    rw [hrew]; linarith
  | q0Rv01 t0 t1 =>
    simp only [termAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hall
    obtain ⟨col, hcol⟩ := four_color_compl_B G ctx.hTF ctx.huv (ctx.hQ0 hall.1.1)
    refine sum_two_mask_nonneg G u v
      (fun x0 x1 => match2 (mkR4 G u v x0 x1 x0 x0) t0 t1 false = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 hm => ?_)
    have hm' := hm
    simp only [match2, mkR4, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm'
    have hvx0 : ¬ G.Adj v x0 := fun h => by
      have hb := (vcol_b_iff G ctx.hTF ctx.huv x0).mpr h
      rw [hm'.1.1] at hb; rw [hall.1.2] at hb; exact Bool.noConfusion hb
    have hvx1 : ¬ G.Adj v x1 := fun h => by
      have hb := (vcol_b_iff G ctx.hTF ctx.huv x1).mpr h
      rw [hm'.1.2] at hb; rw [hall.2] at hb; exact Bool.noConfusion hb
    have hlt := union_three_nbr_lt_half G ctx.hB3 hvx0 hvx1 hm'.2
    let W := Finset.univ.filter (fun z => ¬ G.Adj v z ∧ ¬ G.Adj x0 z ∧ ¬ G.Adj x1 z)
    have hW : n ≤ 2 * #W := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj v z ∨ G.Adj x0 z ∨ G.Adj x1 z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj v z ∨ G.Adj x0 z ∨ G.Adj x1 z)) = W := by ext z; simp [W, not_or]
      rw [heq] at h; omega
    have hq := subset_four_color_Q0 G ctx.hn ctx.hH W col
      (fun a ha b hb hab => hcol a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 hab) hW
    have hp : ∀ z : V, (!C3.beq (vcol G u v z) .b && !decide (G.Adj x0 z) && !decide (G.Adj x1 z)) = true ↔ z ∈ W := by
      intro z; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      rw [show C3.beq (vcol G u v z) .b = false ↔ ¬ G.Adj v z by
        rw [← Bool.not_eq_true, vcol_b_iff G ctx.hTF ctx.huv]]; tauto
    have hsum := sum_q0_expr G W _ hp
    have hrew : (∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.q0Rv01 t0 t1) (mkR4 G u v x0 x1 x2 x3)) =
        25 * (crossEdges G W W : ℤ) - 8 * (#W : ℤ) ^ 2 +
        4 * (#W : ℤ) * (Fintype.card V : ℤ) - (Fintype.card V : ℤ) ^ 2 := by
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    rw [hrew]; linarith
  | q0VAu0 t0 t1 a01 =>
    simp only [termAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hall
    obtain ⟨col, hcol⟩ := four_color_compl_A G ctx.hTF ctx.huv (ctx.hQ0 hall.1)
    refine sum_two_mask_nonneg G u v
      (fun x0 x1 => match2 (mkR4 G u v x0 x1 x0 x0) t0 t1 a01 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 hm => ?_)
    have hm' := hm
    simp only [match2, mkR4, Bool.and_eq_true, C3.beq_eq_true] at hm'
    have hux0 : ¬ G.Adj u x0 := fun h => by
      have ha := (vcol_a_iff G u v x0).mpr h
      rw [hm'.1.1] at ha; rw [hall.2] at ha; exact Bool.noConfusion ha
    have hlt := union_two_nbr_lt_half G ctx.hB hux0
    let W := Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj x0 z)
    have hW : n ≤ 2 * #W := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj u z ∨ G.Adj x0 z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj u z ∨ G.Adj x0 z)) = W := by ext z; simp [W, not_or]
      rw [heq] at h; omega
    have hq := subset_four_color_Q0 G ctx.hn ctx.hH W col
      (fun a ha b hb hab => hcol a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 hab) hW
    have hp : ∀ z : V, (!C3.beq (vcol G u v z) .a && !decide (G.Adj x0 z)) = true ↔ z ∈ W := by
      intro z; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      rw [show C3.beq (vcol G u v z) .a = false ↔ ¬ G.Adj u z by rw [← Bool.not_eq_true, vcol_a_iff]]
    have hsum := sum_q0_expr G W _ hp
    have hrew : (∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.q0VAu0 t0 t1 a01) (mkR4 G u v x0 x1 x2 x3)) =
        25 * (crossEdges G W W : ℤ) - 8 * (#W : ℤ) ^ 2 +
        4 * (#W : ℤ) * (Fintype.card V : ℤ) - (Fintype.card V : ℤ) ^ 2 := by
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    rw [hrew]; linarith
  | q0VBv0 t0 t1 a01 =>
    simp only [termAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hall
    obtain ⟨col, hcol⟩ := four_color_compl_B G ctx.hTF ctx.huv (ctx.hQ0 hall.1)
    refine sum_two_mask_nonneg G u v
      (fun x0 x1 => match2 (mkR4 G u v x0 x1 x0 x0) t0 t1 a01 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 hm => ?_)
    have hm' := hm
    simp only [match2, mkR4, Bool.and_eq_true, C3.beq_eq_true] at hm'
    have hvx0 : ¬ G.Adj v x0 := fun h => by
      have hb := (vcol_b_iff G ctx.hTF ctx.huv x0).mpr h
      rw [hm'.1.1] at hb; rw [hall.2] at hb; exact Bool.noConfusion hb
    have hlt := union_two_nbr_lt_half G ctx.hB hvx0
    let W := Finset.univ.filter (fun z => ¬ G.Adj v z ∧ ¬ G.Adj x0 z)
    have hW : n ≤ 2 * #W := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj v z ∨ G.Adj x0 z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj v z ∨ G.Adj x0 z)) = W := by ext z; simp [W, not_or]
      rw [heq] at h; omega
    have hq := subset_four_color_Q0 G ctx.hn ctx.hH W col
      (fun a ha b hb hab => hcol a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 hab) hW
    have hp : ∀ z : V, (!C3.beq (vcol G u v z) .b && !decide (G.Adj x0 z)) = true ↔ z ∈ W := by
      intro z; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      rw [show C3.beq (vcol G u v z) .b = false ↔ ¬ G.Adj v z by
        rw [← Bool.not_eq_true, vcol_b_iff G ctx.hTF ctx.huv]]
    have hsum := sum_q0_expr G W _ hp
    have hrew : (∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.q0VBv0 t0 t1 a01) (mkR4 G u v x0 x1 x2 x3)) =
        25 * (crossEdges G W W : ℤ) - 8 * (#W : ℤ) ^ 2 +
        4 * (#W : ℤ) * (Fintype.card V : ℤ) - (Fintype.card V : ℤ) ^ 2 := by
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
    rw [hrew]; linarith
  | compLbB t0 t1 a01 =>
    refine sum_two_mask_nonneg G u v
      (fun x0 x1 => match2 (mkR4 G u v x0 x1 x0 x0) t0 t1 a01 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 hm => ?_)
    let W := Finset.univ.filter (fun z => ¬ G.Adj v z)
    have hW : n ≤ 2 * #W := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (G.Adj v)
      rw [Finset.card_univ, ← ncard_neighborSet_eq_card_filter G v] at h
      change (G.neighborSet v).ncard + #W = n at h
      omega
    have hlb := comp_lb_W G ctx.hn ctx.hH W hW
    have hp : ∀ z : V, (!C3.beq (vcol G u v z) .b) = true ↔ z ∈ W := fun z => by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true']
      rw [← Bool.not_eq_true, vcol_b_iff G ctx.hTF ctx.huv]
    have hsum := sum_comp_lb_expr G W _ hp
    have hrew : (∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.compLbB t0 t1 a01) (mkR4 G u v x0 x1 x2 x3)) =
        25 * (crossEdges G W W : ℤ) - 4 * (#W : ℤ) ^ 2 := by
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by
        dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
        have hnb : ∀ c : C3, nB c = b2z (!C3.beq c .b) := fun c => by cases c <;> rfl
        rw [hnb, hnb]
    rw [hrew]; linarith
  | compLbAB t0 t1 a01 =>
    have hsh := ctx.hSubh (by simpa [termAllowed] using hall)
    refine sum_two_mask_nonneg G u v
      (fun x0 x1 => match2 (mkR4 G u v x0 x1 x0 x0) t0 t1 a01 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm]; exact if_neg h)
      (fun x0 x1 hm => ?_)
    let W := Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z)
    have hW : n ≤ 2 * #W := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj u z ∨ G.Adj v z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj u z ∨ G.Adj v z)) = W := by ext z; simp [W, not_or]
      have hun : #(Finset.univ.filter (fun z => G.Adj u z ∨ G.Adj v z)) =
          (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
        rw [ncard_neighborSet_eq_card_filter G u, ncard_neighborSet_eq_card_filter G v, ← Finset.card_union_of_disjoint]
        · congr 1; ext z; simp
        · rw [Finset.disjoint_filter]; intro z _ huz hvz; exact not_adj_of_common_nbr ctx.hTF ctx.huv huz hvz
      rw [heq, hun] at h; omega
    have hlb := comp_lb_W G ctx.hn ctx.hH W hW
    have hp : ∀ z : V, C3.beq (vcol G u v z) .r = true ↔ z ∈ W := fun z => by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, vcol_r_iff]
    have hsum := sum_comp_lb_expr G W _ hp
    have hrew : (∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.compLbAB t0 t1 a01) (mkR4 G u v x0 x1 x2 x3)) =
        25 * (crossEdges G W W : ℤ) - 4 * (#W : ℤ) ^ 2 := by
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by
        dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4]
        have hrr : ∀ c : C3, isR c = b2z (C3.beq c .r) := fun c => by cases c <;> rfl
        rw [hrr, hrr]
    rw [hrew]; linarith
  | hcutUV t0 =>
    have hhe := ctx.hHeavy hall
    refine sum_one_mask_nonneg G u v (fun x0 => C3.beq (vcol G u v x0) t0 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm, mkR4]; rw [if_neg h])
      (fun x0 hm => ?_)
    let A := Finset.univ.filter (G.Adj u)
    let B := Finset.univ.filter (G.Adj v)
    have hdisj : Disjoint B A := by
      rw [Finset.disjoint_filter]; intro z _ hvz huz; exact not_adj_of_common_nbr ctx.hTF ctx.huv huz hvz
    have hAcard : #A = (G.neighborSet u).ncard := (ncard_neighborSet_eq_card_filter G u).symm
    have hBcard : #B = (G.neighborSet v).ncard := (ncard_neighborSet_eq_card_filter G v).symm
    have hcut := indep_bipartite_cut G ctx.hH B A hdisj hBv_ind (by omega) (by omega)
    rw [crossEdges_indep_self G hAu_ind, crossEdges_comm G B A] at hcut
    have hrew : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.hcutUV t0) (mkR4 G u v x0 x1 x2 x3)) =
        25 * (crossEdges G A B : ℤ) * ((n : ℤ) - 2 * (#A : ℤ)) - (#B : ℤ) * (n : ℤ) ^ 2 := by
      have h1 : ∀ x1 x2 x3 : V, evalTerm tgt (Term.hcutUV t0) (mkR4 G u v x0 x1 x2 x3) =
          (25 * isA (vcol G u v x2) * isB (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
          (1 - 2 * isA (vcol G u v x1)) - isB (vcol G u v x3) := fun x1 x2 x3 => by
        dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4] <;> ring
      simp_rw [h1, Finset.sum_sub_distrib]
      have hAB : (∑ x2 : V, ∑ x3 : V, 25 * isA (vcol G u v x2) * isB (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) =
          25 * (crossEdges G A B : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        rw [isA_vcol, isB_vcol G ctx.hTF ctx.huv]
        by_cases h2 : G.Adj u x2 <;> by_cases h3 : G.Adj v x3 <;> by_cases ha : G.Adj x2 x3 <;> simp [A, B, b2z, h2, h3, ha]
      have hx1 : (∑ x1 : V, (1 - 2 * isA (vcol G u v x1))) = (n : ℤ) - 2 * (#A : ℤ) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isA_eq_deg, hAcard,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rfl
      have hL : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (25 * isA (vcol G u v x2) * isB (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
          (1 - 2 * isA (vcol G u v x1))) =
          25 * (crossEdges G A B : ℤ) * ((n : ℤ) - 2 * (#A : ℤ)) := by
        calc _ = ∑ x1 : V, (∑ x2 : V, ∑ x3 : V,
              25 * isA (vcol G u v x2) * isB (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
              (1 - 2 * isA (vcol G u v x1)) := by
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
          _ = (25 * (crossEdges G A B : ℤ)) * (∑ x1 : V, (1 - 2 * isA (vcol G u v x1))) := by rw [hAB, ← Finset.mul_sum]
          _ = _ := by rw [hx1]
      have hR : (∑ _x1 : V, ∑ _x2 : V, ∑ x3 : V, isB (vcol G u v x3)) = (#B : ℤ) * (n : ℤ) ^ 2 := by
        simp_rw [sum_isB_eq_deg G ctx.hTF ctx.huv, hBcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [hL, hR]
    rw [hrew]
    dsimp only [n]
    norm_num at hcut
    linarith
  | hcutVU t0 =>
    have hhe := ctx.hHeavy hall
    refine sum_one_mask_nonneg G u v (fun x0 => C3.beq (vcol G u v x0) t0 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm, mkR4]; rw [if_neg h])
      (fun x0 hm => ?_)
    let A := Finset.univ.filter (G.Adj u)
    let B := Finset.univ.filter (G.Adj v)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]; intro z _ huz hvz; exact not_adj_of_common_nbr ctx.hTF ctx.huv huz hvz
    have hAcard : #A = (G.neighborSet u).ncard := (ncard_neighborSet_eq_card_filter G u).symm
    have hBcard : #B = (G.neighborSet v).ncard := (ncard_neighborSet_eq_card_filter G v).symm
    have hcut := indep_bipartite_cut G ctx.hH A B hdisj hAu_ind (by omega) (by omega)
    rw [crossEdges_indep_self G hBv_ind, crossEdges_comm G A B] at hcut
    have hrew : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.hcutVU t0) (mkR4 G u v x0 x1 x2 x3)) =
        25 * (crossEdges G B A : ℤ) * ((n : ℤ) - 2 * (#B : ℤ)) - (#A : ℤ) * (n : ℤ) ^ 2 := by
      have h1 : ∀ x1 x2 x3 : V, evalTerm tgt (Term.hcutVU t0) (mkR4 G u v x0 x1 x2 x3) =
          (25 * isB (vcol G u v x2) * isA (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
          (1 - 2 * isB (vcol G u v x1)) - isA (vcol G u v x3) := fun x1 x2 x3 => by
        dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4] <;> ring
      simp_rw [h1, Finset.sum_sub_distrib]
      have hBA : (∑ x2 : V, ∑ x3 : V, 25 * isB (vcol G u v x2) * isA (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) =
          25 * (crossEdges G B A : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        rw [isA_vcol, isB_vcol G ctx.hTF ctx.huv]
        by_cases h2 : G.Adj v x2 <;> by_cases h3 : G.Adj u x3 <;> by_cases ha : G.Adj x2 x3 <;> simp [A, B, b2z, h2, h3, ha]
      have hx1 : (∑ x1 : V, (1 - 2 * isB (vcol G u v x1))) = (n : ℤ) - 2 * (#B : ℤ) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isB_eq_deg G ctx.hTF ctx.huv, hBcard,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rfl
      have hL : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (25 * isB (vcol G u v x2) * isA (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
          (1 - 2 * isB (vcol G u v x1))) =
          25 * (crossEdges G B A : ℤ) * ((n : ℤ) - 2 * (#B : ℤ)) := by
        calc _ = ∑ x1 : V, (∑ x2 : V, ∑ x3 : V,
              25 * isB (vcol G u v x2) * isA (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
              (1 - 2 * isB (vcol G u v x1)) := by
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
          _ = (25 * (crossEdges G B A : ℤ)) * (∑ x1 : V, (1 - 2 * isB (vcol G u v x1))) := by rw [hBA, ← Finset.mul_sum]
          _ = _ := by rw [hx1]
      have hR : (∑ _x1 : V, ∑ _x2 : V, ∑ x3 : V, isA (vcol G u v x3)) = (#A : ℤ) * (n : ℤ) ^ 2 := by
        simp_rw [sum_isA_eq_deg, hAcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [hL, hR]
    rw [hrew]
    dsimp only [n]
    norm_num at hcut
    linarith
  | fcutXR1A t0 =>
    have hhe := ctx.hHeavy hall
    refine sum_one_mask_nonneg G u v (fun x0 => C3.beq (vcol G u v x0) t0 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm, mkR4]; rw [if_neg h])
      (fun x0 hm => ?_)
    let A := Finset.univ.filter (G.Adj u)
    let R := Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z)
    have hdisj : Disjoint A R := by rw [Finset.disjoint_filter]; intro z _ h1 h2; exact h2.1 h1
    have hAcard : #A = (G.neighborSet u).ncard := (ncard_neighborSet_eq_card_filter G u).symm
    have hRcard : #R + (G.neighborSet u).ncard + (G.neighborSet v).ncard = n := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj u z ∨ G.Adj v z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj u z ∨ G.Adj v z)) = R := by ext z; simp [R, not_or]
      have hun : #(Finset.univ.filter (fun z => G.Adj u z ∨ G.Adj v z)) =
          (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
        rw [ncard_neighborSet_eq_card_filter G u, ncard_neighborSet_eq_card_filter G v, ← Finset.card_union_of_disjoint]
        · congr 1; ext z; simp
        · rw [Finset.disjoint_filter]; intro z _ huz hvz; exact not_adj_of_common_nbr ctx.hTF ctx.huv huz hvz
      rw [heq, hun] at h; omega
    have hcut := indep_bipartite_cut G ctx.hH A R hdisj hAu_ind (by omega) (by omega)
    have hrew : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.fcutXR1A t0) (mkR4 G u v x0 x1 x2 x3)) =
        50 * (crossEdges G A R : ℤ) * ((n : ℤ) - 2 * (#R : ℤ)) +
        50 * (crossEdges G R R : ℤ) * (#A : ℤ) - 2 * (#A : ℤ) * (n : ℤ) ^ 2 := by
      have h1 : ∀ x1 x2 x3 : V, evalTerm tgt (Term.fcutXR1A t0) (mkR4 G u v x0 x1 x2 x3) =
          (50 * isA (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
            (2 * isAB (vcol G u v x1) - 1) +
          (50 * isR (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
            isA (vcol G u v x1) -
          2 * isA (vcol G u v x1) := fun x1 x2 x3 => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4] <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hAR : (∑ x2 : V, ∑ x3 : V, 50 * isA (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) =
          50 * (crossEdges G A R : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        rw [isA_vcol, isR_vcol]
        by_cases h2 : G.Adj u x2 <;> by_cases h3 : ¬ G.Adj u x3 ∧ ¬ G.Adj v x3 <;> by_cases ha : G.Adj x2 x3 <;>
          simp [A, R, b2z, h2, h3, ha]
      have hRR : (∑ x2 : V, ∑ x3 : V, 50 * isR (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) =
          50 * (crossEdges G R R : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        rw [isR_vcol, isR_vcol]
        by_cases h2 : ¬ G.Adj u x2 ∧ ¬ G.Adj v x2 <;> by_cases h3 : ¬ G.Adj u x3 ∧ ¬ G.Adj v x3 <;> by_cases ha : G.Adj x2 x3 <;>
          simp [R, b2z, h2, h3, ha]
      have hx1 : (∑ x1 : V, (2 * isAB (vcol G u v x1) - 1)) = (n : ℤ) - 2 * (#R : ℤ) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isAB_eq_deg_add G ctx.hTF ctx.huv,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; omega
      have hP1 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (50 * isA (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
            (2 * isAB (vcol G u v x1) - 1)) =
          50 * (crossEdges G A R : ℤ) * ((n : ℤ) - 2 * (#R : ℤ)) := by
        calc _ = ∑ x1 : V, (50 * (crossEdges G A R : ℤ)) * (2 * isAB (vcol G u v x1) - 1) := by
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [← hAR, Finset.sum_mul]; refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
          _ = _ := by rw [← Finset.mul_sum, hx1]
      have hP2 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (50 * isR (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
            isA (vcol G u v x1)) =
          50 * (crossEdges G R R : ℤ) * (#A : ℤ) := by
        calc _ = ∑ x1 : V, (50 * (crossEdges G R R : ℤ)) * isA (vcol G u v x1) := by
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [← hRR, Finset.sum_mul]; refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
          _ = _ := by rw [← Finset.mul_sum, sum_isA_eq_deg, hAcard]
      have hP3 : (∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V, 2 * isA (vcol G u v x1)) = 2 * (#A : ℤ) * (n : ℤ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (∑ x1 : V, (n : ℤ) * ((n : ℤ) * (2 * isA (vcol G u v x1)))) =
            2 * (n : ℤ) ^ 2 * (∑ x1 : V, isA (vcol G u v x1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => by ring
        rw [this, sum_isA_eq_deg, hAcard]; ring
      rw [hP1, hP2, hP3]
    rw [hrew]; linarith
  | fcutXR1B t0 =>
    have hhe := ctx.hHeavy hall
    refine sum_one_mask_nonneg G u v (fun x0 => C3.beq (vcol G u v x0) t0 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm, mkR4]; rw [if_neg h])
      (fun x0 hm => ?_)
    let B := Finset.univ.filter (G.Adj v)
    let R := Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z)
    have hdisj : Disjoint B R := by rw [Finset.disjoint_filter]; intro z _ h1 h2; exact h2.2 h1
    have hBcard : #B = (G.neighborSet v).ncard := (ncard_neighborSet_eq_card_filter G v).symm
    have hRcard : #R + (G.neighborSet u).ncard + (G.neighborSet v).ncard = n := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj u z ∨ G.Adj v z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj u z ∨ G.Adj v z)) = R := by ext z; simp [R, not_or]
      have hun : #(Finset.univ.filter (fun z => G.Adj u z ∨ G.Adj v z)) =
          (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
        rw [ncard_neighborSet_eq_card_filter G u, ncard_neighborSet_eq_card_filter G v, ← Finset.card_union_of_disjoint]
        · congr 1; ext z; simp
        · rw [Finset.disjoint_filter]; intro z _ huz hvz; exact not_adj_of_common_nbr ctx.hTF ctx.huv huz hvz
      rw [heq, hun] at h; omega
    have hcut := indep_bipartite_cut G ctx.hH B R hdisj hBv_ind (by omega) (by omega)
    have hrew : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.fcutXR1B t0) (mkR4 G u v x0 x1 x2 x3)) =
        50 * (crossEdges G B R : ℤ) * ((n : ℤ) - 2 * (#R : ℤ)) +
        50 * (crossEdges G R R : ℤ) * (#B : ℤ) - 2 * (#B : ℤ) * (n : ℤ) ^ 2 := by
      have h1 : ∀ x1 x2 x3 : V, evalTerm tgt (Term.fcutXR1B t0) (mkR4 G u v x0 x1 x2 x3) =
          (50 * isB (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
            (2 * isAB (vcol G u v x1) - 1) +
          (50 * isR (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
            isB (vcol G u v x1) -
          2 * isB (vcol G u v x1) := fun x1 x2 x3 => by dsimp only [evalTerm]; erw [if_pos hm] <;> dsimp only [mkR4] <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hBR : (∑ x2 : V, ∑ x3 : V, 50 * isB (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) =
          50 * (crossEdges G B R : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        rw [isB_vcol G ctx.hTF ctx.huv, isR_vcol]
        by_cases h2 : G.Adj v x2 <;> by_cases h3 : ¬ G.Adj u x3 ∧ ¬ G.Adj v x3 <;> by_cases ha : G.Adj x2 x3 <;>
          simp [B, R, b2z, h2, h3, ha]
      have hRR : (∑ x2 : V, ∑ x3 : V, 50 * isR (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) =
          50 * (crossEdges G R R : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        rw [isR_vcol, isR_vcol]
        by_cases h2 : ¬ G.Adj u x2 ∧ ¬ G.Adj v x2 <;> by_cases h3 : ¬ G.Adj u x3 ∧ ¬ G.Adj v x3 <;> by_cases ha : G.Adj x2 x3 <;>
          simp [R, b2z, h2, h3, ha]
      have hx1 : (∑ x1 : V, (2 * isAB (vcol G u v x1) - 1)) = (n : ℤ) - 2 * (#R : ℤ) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isAB_eq_deg_add G ctx.hTF ctx.huv,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; omega
      have hP1 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (50 * isB (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
            (2 * isAB (vcol G u v x1) - 1)) =
          50 * (crossEdges G B R : ℤ) * ((n : ℤ) - 2 * (#R : ℤ)) := by
        calc _ = ∑ x1 : V, (50 * (crossEdges G B R : ℤ)) * (2 * isAB (vcol G u v x1) - 1) := by
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [← hBR, Finset.sum_mul]; refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
          _ = _ := by rw [← Finset.mul_sum, hx1]
      have hP2 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (50 * isR (vcol G u v x2) * isR (vcol G u v x3) * b2z (decide (G.Adj x2 x3))) *
            isB (vcol G u v x1)) =
          50 * (crossEdges G R R : ℤ) * (#B : ℤ) := by
        calc _ = ∑ x1 : V, (50 * (crossEdges G R R : ℤ)) * isB (vcol G u v x1) := by
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [← hRR, Finset.sum_mul]; refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
          _ = _ := by rw [← Finset.mul_sum, sum_isB_eq_deg G ctx.hTF ctx.huv, hBcard]
      have hP3 : (∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V, 2 * isB (vcol G u v x1)) = 2 * (#B : ℤ) * (n : ℤ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (∑ x1 : V, (n : ℤ) * ((n : ℤ) * (2 * isB (vcol G u v x1)))) =
            2 * (n : ℤ) ^ 2 * (∑ x1 : V, isB (vcol G u v x1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => by ring
        rw [this, sum_isB_eq_deg G ctx.hTF ctx.huv, hBcard]; ring
      rw [hP1, hP2, hP3]
    rw [hrew]; linarith
  | fcutARx t0 =>
    simp only [termAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hall
    have hhe := ctx.hHeavy hall.1
    refine sum_one_mask_nonneg G u v (fun x0 => C3.beq (vcol G u v x0) t0 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm, mkR4]; rw [if_neg h])
      (fun x0 hm => ?_)
    have hvx0 : ¬ G.Adj v x0 := fun h => by
      have hb := (vcol_b_iff G ctx.hTF ctx.huv x0).mpr h
      rw [(C3.beq_eq_true _ _).mp hm] at hb; rw [hall.2] at hb; exact Bool.noConfusion hb
    let Ax := Finset.univ.filter (fun z => G.Adj u z ∧ ¬ G.Adj x0 z)
    let Rx := Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z ∧ ¬ G.Adj x0 z)
    have hdisj : Disjoint Ax Rx := by rw [Finset.disjoint_filter]; intro z _ h1 h2; exact h2.1 h1.1
    have hAx_ind : ∀ a ∈ Ax, ∀ b ∈ Ax, ¬ G.Adj a b := fun a ha b hb =>
      not_adj_of_common_nbr ctx.hTF (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
    have hRx_le : 2 * #Rx ≤ n := by
      have hsub : Rx ⊆ Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z) :=
        Finset.monotone_filter_right _ (fun _ _ hz => ⟨hz.1, hz.2.1⟩)
      have hR := Finset.card_le_card hsub
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj u z ∨ G.Adj v z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj u z ∨ G.Adj v z)) =
          Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z) := by ext z; simp [not_or]
      have hun : #(Finset.univ.filter (fun z => G.Adj u z ∨ G.Adj v z)) =
          (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
        rw [ncard_neighborSet_eq_card_filter G u, ncard_neighborSet_eq_card_filter G v, ← Finset.card_union_of_disjoint]
        · congr 1; ext z; simp
        · rw [Finset.disjoint_filter]; intro z _ huz hvz; exact not_adj_of_common_nbr ctx.hTF ctx.huv huz hvz
      rw [heq, hun] at h; omega
    have hcov : n ≤ 2 * (#Ax + #Rx) := by
      have hlt := union_two_nbr_lt_half G ctx.hB hvx0
      have hunion : Ax ∪ Rx = Finset.univ.filter (fun z => ¬ G.Adj v z ∧ ¬ G.Adj x0 z) := by
        ext z; simp only [Ax, Rx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hu, hx⟩ | ⟨_, hv, hx⟩)
          · exact ⟨not_adj_of_common_nbr ctx.hTF ctx.huv hu, hx⟩
          · exact ⟨hv, hx⟩
        · rintro ⟨hv, hx⟩
          by_cases hu : G.Adj u z
          · exact Or.inl ⟨hu, hx⟩
          · exact Or.inr ⟨hu, hv, hx⟩
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj v z ∨ G.Adj x0 z)
      rw [Finset.card_univ] at hcomp
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj v z ∨ G.Adj x0 z)) = Ax ∪ Rx := by
        rw [hunion]; ext z; simp [not_or]
      rw [heq, Finset.card_union_of_disjoint hdisj] at hcomp; omega
    have hcut := indep_bipartite_cut G ctx.hH Ax Rx hdisj hAx_ind hRx_le hcov
    have ha_pt : ∀ z : V, isA (vcol G u v z) * b2z (!decide (G.Adj x0 z)) = if z ∈ Ax then 1 else 0 := fun z => by
      rw [isA_vcol]; by_cases hu : G.Adj u z <;> by_cases hx : G.Adj x0 z <;> simp [Ax, b2z, hu, hx]
    have hr_pt : ∀ z : V, isR (vcol G u v z) * b2z (!decide (G.Adj x0 z)) = if z ∈ Rx then 1 else 0 := fun z => by
      rw [isR_vcol]; by_cases hu : G.Adj u z <;> by_cases hv : G.Adj v z <;> by_cases hx : G.Adj x0 z <;>
        simp [Rx, b2z, hu, hv, hx]
    have hrew : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.fcutARx t0) (mkR4 G u v x0 x1 x2 x3)) =
        50 * (crossEdges G Ax Rx : ℤ) * ((n : ℤ) - 2 * (#Rx : ℤ)) +
        50 * (crossEdges G Rx Rx : ℤ) * (#Ax : ℤ) - 2 * (#Ax : ℤ) * (n : ℤ) ^ 2 := by
      have h1 : ∀ x1 x2 x3 : V, evalTerm tgt (Term.fcutARx t0) (mkR4 G u v x0 x1 x2 x3) =
          (50 * (if x2 ∈ Ax then (1 : ℤ) else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) *
            (1 - 2 * (if x1 ∈ Rx then 1 else 0)) +
          (50 * (if x2 ∈ Rx then 1 else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) *
            (if x1 ∈ Ax then 1 else 0) -
          2 * (if x1 ∈ Ax then 1 else 0) := fun x1 x2 x3 => by
        dsimp only [evalTerm, mkR4]; rw [if_pos hm, ha_pt x1, ha_pt x2, hr_pt x1, hr_pt x2, hr_pt x3] <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hAR : (∑ x2 : V, ∑ x3 : V, 50 * (if x2 ∈ Ax then (1 : ℤ) else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) =
          50 * (crossEdges G Ax Rx : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        by_cases h2 : x2 ∈ Ax <;> by_cases h3 : x3 ∈ Rx <;> by_cases ha : G.Adj x2 x3 <;> simp [b2z, h2, h3, ha]
      have hRR : (∑ x2 : V, ∑ x3 : V, 50 * (if x2 ∈ Rx then (1 : ℤ) else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) =
          50 * (crossEdges G Rx Rx : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        by_cases h2 : x2 ∈ Rx <;> by_cases h3 : x3 ∈ Rx <;> by_cases ha : G.Adj x2 x3 <;> simp [b2z, h2, h3, ha]
      have hx1R : (∑ x1 : V, (1 - 2 * (if x1 ∈ Rx then (1 : ℤ) else 0))) = (n : ℤ) - 2 * (#Rx : ℤ) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_mem_int_eq_card,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rfl
      have hx1A : (∑ x1 : V, if x1 ∈ Ax then (1 : ℤ) else 0) = (#Ax : ℤ) := sum_ite_mem_int_eq_card Ax
      have hP1 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (50 * (if x2 ∈ Ax then (1 : ℤ) else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) *
            (1 - 2 * (if x1 ∈ Rx then 1 else 0))) =
          50 * (crossEdges G Ax Rx : ℤ) * ((n : ℤ) - 2 * (#Rx : ℤ)) := by
        calc _ = ∑ x1 : V, (50 * (crossEdges G Ax Rx : ℤ)) * (1 - 2 * (if x1 ∈ Rx then (1 : ℤ) else 0)) := by
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [← hAR, Finset.sum_mul]; refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
          _ = _ := by rw [← Finset.mul_sum, hx1R]
      have hP2 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (50 * (if x2 ∈ Rx then (1 : ℤ) else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) *
            (if x1 ∈ Ax then 1 else 0)) =
          50 * (crossEdges G Rx Rx : ℤ) * (#Ax : ℤ) := by
        calc _ = ∑ x1 : V, (50 * (crossEdges G Rx Rx : ℤ)) * (if x1 ∈ Ax then (1 : ℤ) else 0) := by
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [← hRR, Finset.sum_mul]; refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
          _ = _ := by rw [← Finset.mul_sum, hx1A]
      have hP3 : (∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V, 2 * (if x1 ∈ Ax then (1 : ℤ) else 0)) =
          2 * (#Ax : ℤ) * (n : ℤ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (∑ x1 : V, (n : ℤ) * ((n : ℤ) * (2 * (if x1 ∈ Ax then (1 : ℤ) else 0)))) =
            2 * (n : ℤ) ^ 2 * (∑ x1 : V, if x1 ∈ Ax then (1 : ℤ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => by ring
        rw [this, hx1A]; ring
      rw [hP1, hP2, hP3]
    rw [hrew]; linarith
  | fcutBRx t0 =>
    simp only [termAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hall
    have hhe := ctx.hHeavy hall.1
    refine sum_one_mask_nonneg G u v (fun x0 => C3.beq (vcol G u v x0) t0 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalTerm, mkR4]; rw [if_neg h])
      (fun x0 hm => ?_)
    have hux0 : ¬ G.Adj u x0 := fun h => by
      have ha := (vcol_a_iff G u v x0).mpr h
      rw [(C3.beq_eq_true _ _).mp hm] at ha; rw [hall.2] at ha; exact Bool.noConfusion ha
    let Bx := Finset.univ.filter (fun z => G.Adj v z ∧ ¬ G.Adj x0 z)
    let Rx := Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z ∧ ¬ G.Adj x0 z)
    have hdisj : Disjoint Bx Rx := by rw [Finset.disjoint_filter]; intro z _ h1 h2; exact h2.2.1 h1.1
    have hBx_ind : ∀ a ∈ Bx, ∀ b ∈ Bx, ¬ G.Adj a b := fun a ha b hb =>
      not_adj_of_common_nbr ctx.hTF (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
    have hRx_le : 2 * #Rx ≤ n := by
      have hsub : Rx ⊆ Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z) :=
        Finset.monotone_filter_right _ (fun _ _ hz => ⟨hz.1, hz.2.1⟩)
      have hR := Finset.card_le_card hsub
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj u z ∨ G.Adj v z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj u z ∨ G.Adj v z)) =
          Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z) := by ext z; simp [not_or]
      have hun : #(Finset.univ.filter (fun z => G.Adj u z ∨ G.Adj v z)) =
          (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
        rw [ncard_neighborSet_eq_card_filter G u, ncard_neighborSet_eq_card_filter G v, ← Finset.card_union_of_disjoint]
        · congr 1; ext z; simp
        · rw [Finset.disjoint_filter]; intro z _ huz hvz; exact not_adj_of_common_nbr ctx.hTF ctx.huv huz hvz
      rw [heq, hun] at h; omega
    have hcov : n ≤ 2 * (#Bx + #Rx) := by
      have hlt := union_two_nbr_lt_half G ctx.hB hux0
      have hunion : Bx ∪ Rx = Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj x0 z) := by
        ext z; simp only [Bx, Rx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hv, hx⟩ | ⟨hu, _, hx⟩)
          · exact ⟨not_adj_of_common_nbr ctx.hTF ctx.huv.symm hv, hx⟩
          · exact ⟨hu, hx⟩
        · rintro ⟨hu, hx⟩
          by_cases hv : G.Adj v z
          · exact Or.inl ⟨hv, hx⟩
          · exact Or.inr ⟨hu, hv, hx⟩
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj u z ∨ G.Adj x0 z)
      rw [Finset.card_univ] at hcomp
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj u z ∨ G.Adj x0 z)) = Bx ∪ Rx := by
        rw [hunion]; ext z; simp [not_or]
      rw [heq, Finset.card_union_of_disjoint hdisj] at hcomp; omega
    have hcut := indep_bipartite_cut G ctx.hH Bx Rx hdisj hBx_ind hRx_le hcov
    have hb_pt : ∀ z : V, isB (vcol G u v z) * b2z (!decide (G.Adj x0 z)) = if z ∈ Bx then 1 else 0 := fun z => by
      rw [isB_vcol G ctx.hTF ctx.huv]
      by_cases hv : G.Adj v z <;> by_cases hx : G.Adj x0 z <;> simp [Bx, b2z, hv, hx]
    have hr_pt : ∀ z : V, isR (vcol G u v z) * b2z (!decide (G.Adj x0 z)) = if z ∈ Rx then 1 else 0 := fun z => by
      rw [isR_vcol]; by_cases hu : G.Adj u z <;> by_cases hv : G.Adj v z <;> by_cases hx : G.Adj x0 z <;>
        simp [Rx, b2z, hu, hv, hx]
    have hrew : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, evalTerm tgt (Term.fcutBRx t0) (mkR4 G u v x0 x1 x2 x3)) =
        50 * (crossEdges G Bx Rx : ℤ) * ((n : ℤ) - 2 * (#Rx : ℤ)) +
        50 * (crossEdges G Rx Rx : ℤ) * (#Bx : ℤ) - 2 * (#Bx : ℤ) * (n : ℤ) ^ 2 := by
      have h1 : ∀ x1 x2 x3 : V, evalTerm tgt (Term.fcutBRx t0) (mkR4 G u v x0 x1 x2 x3) =
          (50 * (if x2 ∈ Bx then (1 : ℤ) else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) *
            (1 - 2 * (if x1 ∈ Rx then 1 else 0)) +
          (50 * (if x2 ∈ Rx then 1 else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) *
            (if x1 ∈ Bx then 1 else 0) -
          2 * (if x1 ∈ Bx then 1 else 0) := fun x1 x2 x3 => by
        dsimp only [evalTerm, mkR4]; rw [if_pos hm, hb_pt x1, hb_pt x2, hr_pt x1, hr_pt x2, hr_pt x3] <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hBR : (∑ x2 : V, ∑ x3 : V, 50 * (if x2 ∈ Bx then (1 : ℤ) else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) =
          50 * (crossEdges G Bx Rx : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        by_cases h2 : x2 ∈ Bx <;> by_cases h3 : x3 ∈ Rx <;> by_cases ha : G.Adj x2 x3 <;> simp [b2z, h2, h3, ha]
      have hRR : (∑ x2 : V, ∑ x3 : V, 50 * (if x2 ∈ Rx then (1 : ℤ) else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) =
          50 * (crossEdges G Rx Rx : ℤ) := by
        rw [crossEdges_eq_sum_univ_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        by_cases h2 : x2 ∈ Rx <;> by_cases h3 : x3 ∈ Rx <;> by_cases ha : G.Adj x2 x3 <;> simp [b2z, h2, h3, ha]
      have hx1R : (∑ x1 : V, (1 - 2 * (if x1 ∈ Rx then (1 : ℤ) else 0))) = (n : ℤ) - 2 * (#Rx : ℤ) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_mem_int_eq_card,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rfl
      have hx1B : (∑ x1 : V, if x1 ∈ Bx then (1 : ℤ) else 0) = (#Bx : ℤ) := sum_ite_mem_int_eq_card Bx
      have hP1 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (50 * (if x2 ∈ Bx then (1 : ℤ) else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) *
            (1 - 2 * (if x1 ∈ Rx then 1 else 0))) =
          50 * (crossEdges G Bx Rx : ℤ) * ((n : ℤ) - 2 * (#Rx : ℤ)) := by
        calc _ = ∑ x1 : V, (50 * (crossEdges G Bx Rx : ℤ)) * (1 - 2 * (if x1 ∈ Rx then (1 : ℤ) else 0)) := by
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [← hBR, Finset.sum_mul]; refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
          _ = _ := by rw [← Finset.mul_sum, hx1R]
      have hP2 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
          (50 * (if x2 ∈ Rx then (1 : ℤ) else 0) * (if x3 ∈ Rx then 1 else 0) * b2z (decide (G.Adj x2 x3))) *
            (if x1 ∈ Bx then 1 else 0)) =
          50 * (crossEdges G Rx Rx : ℤ) * (#Bx : ℤ) := by
        calc _ = ∑ x1 : V, (50 * (crossEdges G Rx Rx : ℤ)) * (if x1 ∈ Bx then (1 : ℤ) else 0) := by
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [← hRR, Finset.sum_mul]; refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
          _ = _ := by rw [← Finset.mul_sum, hx1B]
      have hP3 : (∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V, 2 * (if x1 ∈ Bx then (1 : ℤ) else 0)) =
          2 * (#Bx : ℤ) * (n : ℤ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (∑ x1 : V, (n : ℤ) * ((n : ℤ) * (2 * (if x1 ∈ Bx then (1 : ℤ) else 0)))) =
            2 * (n : ℤ) ^ 2 * (∑ x1 : V, if x1 ∈ Bx then (1 : ℤ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => by ring
        rw [this, hx1B]; ring
      rw [hP1, hP2, hP3]
    rw [hrew]; linarith

private lemma evalPsd_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} {cfg : CertCfg}
    (ctx : R4Ctx G u v cfg) (p : Psd) (hall : psdAllowed cfg p = true) :
    0 ≤ ∑ f : Fin 4 → V, evalPsd p (ofVerts G u v f) := by
  set n := Fintype.card V
  cases p with
  | q0v uvec =>
    rw [sum_fin4_eq]
    have hfactor : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
        evalPsd (Psd.q0v uvec) (mkR4 G u v x0 x1 x2 x3)) =
        (∑ x0 : V, ∑ x1 : V, getV10 uvec (vcol G u v x0) (vcol G u v x1) (decide (G.Adj x0 x1))) ^ 2 := by
      dsimp only [evalPsd, mkR4]
      have h1 : ∀ x0 x1 : V,
          (∑ x2 : V, ∑ x3 : V, getV10 uvec (vcol G u v x0) (vcol G u v x1) (decide (G.Adj x0 x1)) *
            getV10 uvec (vcol G u v x2) (vcol G u v x3) (decide (G.Adj x2 x3))) =
          getV10 uvec (vcol G u v x0) (vcol G u v x1) (decide (G.Adj x0 x1)) *
            (∑ x2 : V, ∑ x3 : V, getV10 uvec (vcol G u v x2) (vcol G u v x3) (decide (G.Adj x2 x3))) := by
        intro x0 x1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.mul_sum]
      simp_rw [h1, ← Finset.sum_mul]; ring
    rw [hfactor]; exact sq_nonneg _
  | q2v t0 t1 a01 uvec =>
    refine sum_two_mask_nonneg G u v
      (fun x0 x1 => match2 (mkR4 G u v x0 x1 x0 x0) t0 t1 a01 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalPsd]; exact if_neg h)
      (fun x0 x1 hm => ?_)
    have hfactor : (∑ x2 : V, ∑ x3 : V, evalPsd (Psd.q2v t0 t1 a01 uvec) (mkR4 G u v x0 x1 x2 x3)) =
        (∑ x2 : V, getV12 uvec (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2))) ^ 2 := by
      have h1 : ∀ x2 x3 : V, evalPsd (Psd.q2v t0 t1 a01 uvec) (mkR4 G u v x0 x1 x2 x3) =
          getV12 uvec (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)) *
          getV12 uvec (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3)) := fun x2 x3 => by
        dsimp only [evalPsd]; erw [if_pos hm] <;> dsimp only [mkR4]
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hfactor]; exact sq_nonneg _
  | q1w wk t0 uvec =>
    refine sum_one_mask_nonneg G u v (fun x0 => C3.beq (vcol G u v x0) t0 = true) _
      (fun x0 x1 x2 x3 h => by dsimp only [evalPsd, mkR4]; rw [if_neg h])
      (fun x0 hm => ?_)
    have hfactor : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
        evalPsd (Psd.q1w wk t0 uvec) (mkR4 G u v x0 x1 x2 x3)) =
        (∑ x3 : V, evalWKind wk (mkR4 G u v x0 x0 x0 x3)) *
        (∑ x1 : V, getV6 uvec (vcol G u v x1) (decide (G.Adj x0 x1))) ^ 2 := by
      have hw_indep : ∀ x1 x2 x3 : V,
          evalWKind wk (mkR4 G u v x0 x1 x2 x3) = evalWKind wk (mkR4 G u v x0 x0 x0 x3) := fun x1 x2 x3 => by
        cases wk <;> rfl
      have h1 : ∀ x1 x2 x3 : V, evalPsd (Psd.q1w wk t0 uvec) (mkR4 G u v x0 x1 x2 x3) =
          (getV6 uvec (vcol G u v x1) (decide (G.Adj x0 x1)) *
           getV6 uvec (vcol G u v x2) (decide (G.Adj x0 x2))) *
          evalWKind wk (mkR4 G u v x0 x0 x0 x3) := fun x1 x2 x3 => by
        dsimp only [evalPsd]
        erw [if_pos hm]
        rw [hw_indep]
        dsimp only [mkR4]
        ring
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
      have hsq : (∑ x1 : V, ∑ x2 : V,
          getV6 uvec (vcol G u v x1) (decide (G.Adj x0 x1)) *
          getV6 uvec (vcol G u v x2) (decide (G.Adj x0 x2))) =
          (∑ x1 : V, getV6 uvec (vcol G u v x1) (decide (G.Adj x0 x1))) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      rw [hsq]; ring
    rw [hfactor]
    refine mul_nonneg ?_ (sq_nonneg _)
    cases wk with
    | a0 =>
      dsimp only [evalWKind, mkR4]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2z_adj_eq_deg,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hlt := ctx.hα (G.neighborSet x0) (fun a ha b hb _ => not_adj_of_common_nbr ctx.hTF ha hb)
      have : 1000 * ((G.neighborSet x0).ncard : ℤ) < 358 * (n : ℤ) := by exact_mod_cast hlt
      linarith
    | aleqb =>
      dsimp only [evalWKind, mkR4]
      simp_rw [Finset.sum_sub_distrib, sum_isB_eq_deg G ctx.hTF ctx.huv, sum_isA_eq_deg]
      have : ((G.neighborSet u).ncard : ℤ) ≤ ((G.neighborSet v).ncard : ℤ) := by exact_mod_cast ctx.hle
      linarith
    | he =>
      have hhe := ctx.hHeavy hall
      dsimp only [evalWKind, mkR4]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isAB_eq_deg_add G ctx.hTF ctx.huv,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have : (n : ℤ) < 2 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by exact_mod_cast hhe
      linarith
    | subh =>
      have hsh := ctx.hSubh (by simpa [psdAllowed] using hall)
      dsimp only [evalWKind, mkR4]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isAB_eq_deg_add G ctx.hTF ctx.huv,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have : 2 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) ≤ (n : ℤ) := by exact_mod_cast hsh
      linarith
    | cbu0 =>
      simp only [psdAllowed, Bool.not_eq_true'] at hall
      have hux0 : ¬ G.Adj u x0 := fun h => by
        have ha := (vcol_a_iff G u v x0).mpr h
        rw [(C3.beq_eq_true _ _).mp hm] at ha; rw [hall] at ha; exact Bool.noConfusion ha
      have hlt := union_two_nbr_lt_half G ctx.hB hux0
      have hpt : ∀ x3 : V, evalWKind WKind.cbu0 (mkR4 G u v x0 x0 x0 x3) =
          1 - 2 * (if G.Adj u x3 ∨ G.Adj x0 x3 then (1 : ℤ) else 0) := fun x3 => by
        dsimp only [evalWKind, mkR4]
        by_cases hu3 : G.Adj u x3 <;> by_cases h03 : G.Adj x0 x3 <;>
          simp [b2z, vcol_a_iff, hu3, h03,
            show C3.beq (vcol G u v x3) .a = false ↔ ¬ G.Adj u x3 by rw [← Bool.not_eq_true, vcol_a_iff]]
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_int_eq_card,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have : 2 * (#(Finset.univ.filter (fun z => G.Adj u z ∨ G.Adj x0 z)) : ℤ) < (n : ℤ) := by exact_mod_cast hlt
      linarith
    | cbv0 =>
      simp only [psdAllowed, Bool.not_eq_true'] at hall
      have hvx0 : ¬ G.Adj v x0 := fun h => by
        have hb := (vcol_b_iff G ctx.hTF ctx.huv x0).mpr h
        rw [(C3.beq_eq_true _ _).mp hm] at hb; rw [hall] at hb; exact Bool.noConfusion hb
      have hlt := union_two_nbr_lt_half G ctx.hB hvx0
      have hpt : ∀ x3 : V, evalWKind WKind.cbv0 (mkR4 G u v x0 x0 x0 x3) =
          1 - 2 * (if G.Adj v x3 ∨ G.Adj x0 x3 then (1 : ℤ) else 0) := fun x3 => by
        dsimp only [evalWKind, mkR4]
        by_cases hv3 : G.Adj v x3 <;> by_cases h03 : G.Adj x0 x3 <;>
          simp [b2z, vcol_b_iff G ctx.hTF ctx.huv, hv3, h03,
            show C3.beq (vcol G u v x3) .b = false ↔ ¬ G.Adj v x3 by
              rw [← Bool.not_eq_true, vcol_b_iff G ctx.hTF ctx.huv]]
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_int_eq_card,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have : 2 * (#(Finset.univ.filter (fun z => G.Adj v z ∨ G.Adj x0 z)) : ℤ) < (n : ℤ) := by exact_mod_cast hlt
      linarith
    | maxeu0 =>
      simp only [psdAllowed, Bool.and_eq_true, C3.beq_eq_true] at hall
      have hmax := ctx.hMaxE hall.1
      have hux0 : G.Adj u x0 := by rw [hall.2] at hm; exact (vcol_a_iff G u v x0).mp hm
      dsimp only [evalWKind, mkR4]
      simp_rw [Finset.sum_sub_distrib, sum_isB_eq_deg G ctx.hTF ctx.huv, sum_b2z_adj_eq_deg]
      have hle := hmax u x0 hux0; omega
    | maxev0 =>
      simp only [psdAllowed, Bool.and_eq_true, C3.beq_eq_true] at hall
      have hmax := ctx.hMaxE hall.1
      have hvx0 : G.Adj v x0 := by rw [hall.2] at hm; exact (vcol_b_iff G ctx.hTF ctx.huv x0).mp hm
      dsimp only [evalWKind, mkR4]
      simp_rw [Finset.sum_sub_distrib, sum_isA_eq_deg, sum_b2z_adj_eq_deg]
      have hle := hmax v x0 hvx0; omega

private theorem run_R4_cert {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} {cfg : CertCfg}
    (ctx : R4Ctx G u v cfg) (tgt : TgtKind)
    (terms : List (Term × ℤ)) (psds : List (Psd × ℤ))
    (hvalid : certAllowed cfg terms psds = true)
    (hneg : allCanons.all (fun g => isNegInt (symEval (evalCert tgt terms psds) g)) = true)
    (htgt : 0 ≤ ∑ f : Fin 4 → V, evalTgt tgt (ofVerts G u v f)) : False := by
  simp only [certAllowed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvalid
  apply flagR4_refute G ctx.hTF ctx.hn u v ctx.huv (evalCert tgt terms psds) _ hneg
  dsimp only [evalCert]
  refine sum_foldl_nonneg G u v (fun item g => item.2 * evalPsd item.1 g) psds
    (fun g => terms.foldl (fun acc item => acc + item.2 * evalTerm tgt item.1 g) 0) ?_ ?_
  · refine sum_foldl_nonneg G u v (fun item g => item.2 * evalTerm tgt item.1 g) terms (fun _ => 0)
      (by simp) ?_
    intro item hmem
    have h1 := hvalid.1 item hmem
    rw [← Finset.mul_sum]
    exact mul_nonneg (le_of_lt h1.1) (evalTerm_nonneg G ctx tgt htgt item.1 h1.2)
  · intro item hmem
    have h2 := hvalid.2 item hmem
    rw [← Finset.mul_sum]
    exact mul_nonneg (le_of_lt h2.1) (evalPsd_nonneg G ctx item.1 h2.2)

/-! ### 4.3: Target sum evaluation lemmas -/

private lemma sum_tgt_eGe {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (p q : ℤ)
    (h : q * (Fintype.card V : ℤ) ^ 2 ≤ 2 * p * (G.edgeSet.ncard : ℤ)) :
    0 ≤ ∑ f : Fin 4 → V, evalTgt (TgtKind.eGe p q) (ofVerts G u v f) := by
  set n := Fintype.card V
  rw [sum_fin4_eq]
  have h01 : (∑ x0 : V, ∑ x1 : V, b2z (decide (G.Adj x0 x1))) = 2 * (G.edgeSet.ncard : ℤ) := by
    simp_rw [sum_b2z_adj_eq_deg]
    have := two_mul_edgeSet_ncard G; exact_mod_cast this.symm
  change 0 ≤ ∑ x0 : V, ∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V, (p * b2z (decide (G.Adj x0 x1)) - q)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : (∑ x0 : V, ∑ x1 : V, (n : ℤ) * ((n : ℤ) * (p * b2z (decide (G.Adj x0 x1)) - q))) =
      (n : ℤ) ^ 2 * (2 * p * (G.edgeSet.ncard : ℤ) - q * (n : ℤ) ^ 2) := by
    have hpt : ∀ x0 x1 : V, (n : ℤ) * ((n : ℤ) * (p * b2z (decide (G.Adj x0 x1)) - q)) =
        (n : ℤ) ^ 2 * p * b2z (decide (G.Adj x0 x1)) - (n : ℤ) ^ 2 * q := fun x0 x1 => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, h01,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hsum]; nlinarith

private lemma sum_tgt_abGe {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v)
    (p q : ℤ) (h : q * (Fintype.card V : ℤ) ≤ p * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ))) :
    0 ≤ ∑ f : Fin 4 → V, evalTgt (TgtKind.abGe p q) (ofVerts G u v f) := by
  set n := Fintype.card V
  rw [sum_fin4_eq]
  change 0 ≤ ∑ x0 : V, ∑ _x1 : V, ∑ _x2 : V, ∑ _x3 : V, (p * isAB (vcol G u v x0) - q)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (∑ x0 : V, (n : ℤ) * ((n : ℤ) * ((n : ℤ) * (p * isAB (vcol G u v x0) - q)))) =
      (n : ℤ) ^ 3 * (p * (∑ x0 : V, isAB (vcol G u v x0)) - q * (n : ℤ)) := by
    have : ∀ x0 : V, (n : ℤ) * ((n : ℤ) * ((n : ℤ) * (p * isAB (vcol G u v x0) - q))) =
        (n : ℤ) ^ 3 * (p * isAB (vcol G u v x0)) - (n : ℤ) ^ 3 * q := fun x0 => by ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [h1, sum_isAB_eq_deg_add G hTF huv]
  exact mul_nonneg (by positivity) (by linarith)

private lemma sum_tgt_aLe {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (p q : ℤ) (h : p * ((G.neighborSet u).ncard : ℤ) ≤ q * (Fintype.card V : ℤ)) :
    0 ≤ ∑ f : Fin 4 → V, evalTgt (TgtKind.aLe p q) (ofVerts G u v f) := by
  set n := Fintype.card V
  rw [sum_fin4_eq]
  change 0 ≤ ∑ x0 : V, ∑ _x1 : V, ∑ _x2 : V, ∑ _x3 : V, (q - p * isA (vcol G u v x0))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (∑ x0 : V, (n : ℤ) * ((n : ℤ) * ((n : ℤ) * (q - p * isA (vcol G u v x0))))) =
      (n : ℤ) ^ 3 * (q * (n : ℤ) - p * (∑ x0 : V, isA (vcol G u v x0))) := by
    have : ∀ x0 : V, (n : ℤ) * ((n : ℤ) * ((n : ℤ) * (q - p * isA (vcol G u v x0)))) =
        (n : ℤ) ^ 3 * q - (n : ℤ) ^ 3 * (p * isA (vcol G u v x0)) := fun x0 => by ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [h1, sum_isA_eq_deg]
  exact mul_nonneg (by positivity) (by linarith)

private lemma sum_tgt_aGe {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (p q : ℤ) (h : q * (Fintype.card V : ℤ) ≤ p * ((G.neighborSet u).ncard : ℤ)) :
    0 ≤ ∑ f : Fin 4 → V, evalTgt (TgtKind.aGe p q) (ofVerts G u v f) := by
  set n := Fintype.card V
  rw [sum_fin4_eq]
  change 0 ≤ ∑ x0 : V, ∑ _x1 : V, ∑ _x2 : V, ∑ _x3 : V, (p * isA (vcol G u v x0) - q)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (∑ x0 : V, (n : ℤ) * ((n : ℤ) * ((n : ℤ) * (p * isA (vcol G u v x0) - q)))) =
      (n : ℤ) ^ 3 * (p * (∑ x0 : V, isA (vcol G u v x0)) - q * (n : ℤ)) := by
    have : ∀ x0 : V, (n : ℤ) * ((n : ℤ) * ((n : ℤ) * (p * isA (vcol G u v x0) - q))) =
        (n : ℤ) ^ 3 * (p * isA (vcol G u v x0)) - (n : ℤ) ^ 3 * q := fun x0 => by ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [h1, sum_isA_eq_deg]
  exact mul_nonneg (by positivity) (by linarith)

private lemma sum_tgt_bGe {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v)
    (p q : ℤ) (h : q * (Fintype.card V : ℤ) ≤ p * ((G.neighborSet v).ncard : ℤ)) :
    0 ≤ ∑ f : Fin 4 → V, evalTgt (TgtKind.bGe p q) (ofVerts G u v f) := by
  set n := Fintype.card V
  rw [sum_fin4_eq]
  change 0 ≤ ∑ x0 : V, ∑ _x1 : V, ∑ _x2 : V, ∑ _x3 : V, (p * isB (vcol G u v x0) - q)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (∑ x0 : V, (n : ℤ) * ((n : ℤ) * ((n : ℤ) * (p * isB (vcol G u v x0) - q)))) =
      (n : ℤ) ^ 3 * (p * (∑ x0 : V, isB (vcol G u v x0)) - q * (n : ℤ)) := by
    have : ∀ x0 : V, (n : ℤ) * ((n : ℤ) * ((n : ℤ) * (p * isB (vcol G u v x0) - q))) =
        (n : ℤ) ^ 3 * (p * isB (vcol G u v x0)) - (n : ℤ) ^ 3 * q := fun x0 => by ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [h1, sum_isB_eq_deg G hTF huv]
  exact mul_nonneg (by positivity) (by linarith)

private lemma sum_isR_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (∑ x0 : V, ∑ x1 : V, isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1))) =
      2 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) := by
  let R : Finset V := Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z)
  have hRset : (R : Set V) = Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by
    ext z; simp [R, SimpleGraph.mem_neighborSet]
  have hce := crossEdges_self_eq_two_mul_induce G R
  rw [hRset] at hce
  have h1 : (∑ x0 : V, ∑ x1 : V, isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1))) =
      (crossEdges G R R : ℤ) := by
    rw [crossEdges_eq_sum_univ_ite]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ => ?_
    rw [isR_vcol, isR_vcol]
    by_cases h0 : ¬ G.Adj u x0 ∧ ¬ G.Adj v x0 <;> by_cases h1 : ¬ G.Adj u x1 ∧ ¬ G.Adj v x1 <;>
      by_cases ha : G.Adj x0 x1 <;> simp [R, b2z, h0, h1, ha]
  rw [h1, hce]; push_cast; rfl

private lemma sum_tgt_eRLe {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (p q : ℤ)
    (h : 2 * p * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) ≤
      q * (Fintype.card V : ℤ) ^ 2) :
    0 ≤ ∑ f : Fin 4 → V, evalTgt (TgtKind.eRLe p q) (ofVerts G u v f) := by
  set n := Fintype.card V
  rw [sum_fin4_eq]
  change 0 ≤ ∑ x0 : V, ∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V,
    (q - p * (isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1))))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : (∑ x0 : V, ∑ x1 : V, (n : ℤ) * ((n : ℤ) *
      (q - p * (isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1)))))) =
      (n : ℤ) ^ 2 * (q * (n : ℤ) ^ 2 -
        p * (∑ x0 : V, ∑ x1 : V, isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1)))) := by
    have hpt : ∀ x0 x1 : V, (n : ℤ) * ((n : ℤ) *
        (q - p * (isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1))))) =
        (n : ℤ) ^ 2 * q - (n : ℤ) ^ 2 * p * (isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1))) :=
      fun x0 x1 => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hsum, sum_isR_edge G u v]
  exact mul_nonneg (by positivity) (by linarith)

private lemma sum_tgt_eRGe {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (p q : ℤ)
    (h : q * (Fintype.card V : ℤ) ^ 2 ≤
      2 * p * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ)) :
    0 ≤ ∑ f : Fin 4 → V, evalTgt (TgtKind.eRGe p q) (ofVerts G u v f) := by
  set n := Fintype.card V
  rw [sum_fin4_eq]
  change 0 ≤ ∑ x0 : V, ∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V,
    (p * (isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1))) - q)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : (∑ x0 : V, ∑ x1 : V, (n : ℤ) * ((n : ℤ) *
      (p * (isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1))) - q))) =
      (n : ℤ) ^ 2 * (p * (∑ x0 : V, ∑ x1 : V, isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1))) -
        q * (n : ℤ) ^ 2) := by
    have hpt : ∀ x0 x1 : V, (n : ℤ) * ((n : ℤ) *
        (p * (isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1))) - q)) =
        (n : ℤ) ^ 2 * p * (isR (vcol G u v x0) * isR (vcol G u v x1) * b2z (decide (G.Adj x0 x1))) - (n : ℤ) ^ 2 * q :=
      fun x0 x1 => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hsum, sum_isR_edge G u v]
  exact mul_nonneg (by positivity) (by linarith)

/-! ### 4.4: 17 exact integer `R4` certificates (`decide +kernel`) -/
private lemma all_take_drop_true {α : Type} (p : α → Bool) (xs : List α) (k : Nat)
    (hTake : (xs.take k).all p = true) (hDrop : (xs.drop k).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop k xs, List.all_append, hTake, hDrop]
  rfl

private structure PsdBuckets where
  q0 : List (V10 × ℤ)
  q1 : C3 → List (WKind × V6 × ℤ)
  q2 : C3 → C3 → Bool → List (V12 × ℤ)

private def PsdBuckets.toList (b : PsdBuckets) : List (Psd × ℤ) :=
  b.q0.map (fun x => (.q0v x.1, x.2)) ++
  allC3.flatMap (fun t => (b.q1 t).map (fun x => (.q1w x.1 t x.2.1, x.2.2))) ++
  allC3.flatMap (fun t₀ => allC3.flatMap (fun t₁ =>
    allBool.flatMap (fun e => (b.q2 t₀ t₁ e).map (fun x => (.q2v t₀ t₁ e x.1, x.2)))))

private def PsdBuckets.pick (b : PsdBuckets) (g : R4) : List (Psd × ℤ) :=
  b.q0.map (fun x => (.q0v x.1, x.2)) ++
  (b.q1 g.c0).map (fun x => (.q1w x.1 g.c0 x.2.1, x.2.2)) ++
  (b.q2 g.c0 g.c1 g.e01).map (fun x => (.q2v g.c0 g.c1 g.e01 x.1, x.2))

private def psdMatches (g : R4) : Psd → Bool
  | .q0v _ => true
  | .q1w _ t _ => C3.beq g.c0 t
  | .q2v t₀ t₁ e _ => match2 g t₀ t₁ e

private lemma evalPsd_eq_zero_of_not_matches (g : R4) (p : Psd)
    (h : psdMatches g p = false) : evalPsd p g = 0 := by
  cases p <;> simp_all [psdMatches, evalPsd]

private lemma foldl_psd_filter (g : R4) (psds : List (Psd × ℤ)) (init : ℤ) :
    psds.foldl (fun acc item => acc + item.2 * evalPsd item.1 g) init =
    (psds.filter (fun item => psdMatches g item.1)).foldl
      (fun acc item => acc + item.2 * evalPsd item.1 g) init := by
  induction psds generalizing init with
  | nil => rfl
  | cons p psds ih =>
    cases h : psdMatches g p.1
    · simp [h, evalPsd_eq_zero_of_not_matches g p.1 h, ih]
    · simp [h, ih]

private lemma PsdBuckets.filter_toList (b : PsdBuckets) (g : R4) :
    b.toList.filter (fun item => psdMatches g item.1) = b.pick g := by
  cases g with
  | mk c₀ c₁ c₂ c₃ e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ =>
    cases c₀ <;> cases c₁ <;> cases e₀₁ <;>
      simp [PsdBuckets.toList, PsdBuckets.pick, allC3, allBool, psdMatches, match2, C3.beq,
        List.filter_append, List.filter_map, Function.comp_def]

private def evalBucketCert (tgt : TgtKind) (terms : List (Term × ℤ)) (b : PsdBuckets) (g : R4) : ℤ :=
  let linear := terms.foldl (fun acc item => acc + item.2 * evalTerm tgt item.1 g) 0
  let q0 := b.q0.foldl (fun acc x =>
    acc + x.2 * (getV10 x.1 g.c0 g.c1 g.e01 * getV10 x.1 g.c2 g.c3 g.e23)) linear
  let q1 := (b.q1 g.c0).foldl (fun acc x =>
    acc + x.2.2 * (evalWKind x.1 g * (getV6 x.2.1 g.c1 g.e01 * getV6 x.2.1 g.c2 g.e02))) q0
  (b.q2 g.c0 g.c1 g.e01).foldl (fun acc x =>
    acc + x.2 * (getV12 x.1 g.c2 g.e02 g.e12 * getV12 x.1 g.c3 g.e03 g.e13)) q1

private lemma evalCert_eq_evalBucketCert (tgt : TgtKind) (terms : List (Term × ℤ)) (b : PsdBuckets) :
    evalCert tgt terms b.toList = evalBucketCert tgt terms b := by
  funext g
  unfold evalCert evalBucketCert
  rw [foldl_psd_filter, b.filter_toList]
  have hc₀ : C3.beq g.c0 g.c0 = true := by cases g.c0 <;> rfl
  have hc₁ : C3.beq g.c1 g.c1 = true := by cases g.c1 <;> rfl
  simp [PsdBuckets.pick, List.foldl_append, List.foldl_map, Function.comp_def, evalPsd, match2, hc₀, hc₁]

private def firstTermColor : Term → Option C3
  | .target | .eLoBoot => none
  | .aleqb t .. | .he t .. | .subh t .. | .av t .. | .maxe01 t .. | .maxeu0 t ..
  | .maxev0 t .. | .mindeg0 t .. | .maxnbr t .. | .esumUV t .. | .esum01 t ..
  | .esumV0 t .. | .cb3_012 t .. | .cb3u01 t .. | .cb3v01 t .. | .r01 t ..
  | .ru01 t .. | .rv01 t .. | .q0Ru01 t .. | .q0Rv01 t .. | .q0VAu0 t ..
  | .q0VBv0 t .. | .compLbB t .. | .compLbAB t .. | .hcutUV t | .hcutVU t
  | .fcutXR1A t | .fcutXR1B t | .fcutARx t | .fcutBRx t => some t

private def termMatchesColor (g : R4) (t : Term) : Bool :=
  match firstTermColor t with
  | none => true
  | some c => C3.beq g.c0 c

private lemma evalTerm_eq_zero_of_not_matches (tgt : TgtKind) (g : R4) (t : Term)
    (h : termMatchesColor g t = false) : evalTerm tgt t g = 0 := by
  cases t <;> simp_all [termMatchesColor, firstTermColor, evalTerm, match2, match3]

private structure TermColorBuckets where
  neutral : List (Term × ℤ)
  colors : C3 → List (Term × ℤ)
  neutral_key : neutral.all (fun item => decide (firstTermColor item.1 = none)) = true
  colors_key : ∀ c, (colors c).all (fun item => decide (firstTermColor item.1 = some c)) = true

private def TermColorBuckets.toList (b : TermColorBuckets) : List (Term × ℤ) :=
  b.neutral ++ allC3.flatMap b.colors

private def TermColorBuckets.pick (b : TermColorBuckets) (g : R4) : List (Term × ℤ) :=
  b.neutral ++ b.colors g.c0

private lemma TermColorBuckets.filter_toList (b : TermColorBuckets) (g : R4) :
    b.toList.filter (fun item => termMatchesColor g item.1) = b.pick g := by
  have hn : b.neutral.filter (fun item => termMatchesColor g item.1) = b.neutral := by
    apply List.filter_eq_self.mpr
    intro item hi
    have hk := of_decide_eq_true (List.all_eq_true.mp b.neutral_key item hi)
    simp [termMatchesColor, hk]
  have hc : ∀ c, (b.colors c).filter (fun item => termMatchesColor g item.1) =
      if C3.beq g.c0 c then b.colors c else [] := by
    intro c
    cases h : C3.beq g.c0 c
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_eq_nil_iff]
      intro item hi
      have hk := of_decide_eq_true (List.all_eq_true.mp (b.colors_key c) item hi)
      simp [termMatchesColor, hk, h]
    · simp only [h, ↓reduceIte, List.filter_eq_self]
      intro item hi
      have hk := of_decide_eq_true (List.all_eq_true.mp (b.colors_key c) item hi)
      simp [termMatchesColor, hk, h]
  cases g with
  | mk c₀ c₁ c₂ c₃ e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ =>
    cases c₀ <;>
      simp [TermColorBuckets.toList, TermColorBuckets.pick, allC3, List.filter_append, hn, hc, C3.beq]

private lemma foldl_term_filter (tgt : TgtKind) (g : R4) (terms : List (Term × ℤ)) (init : ℤ) :
    terms.foldl (fun acc item => acc + item.2 * evalTerm tgt item.1 g) init =
    (terms.filter (fun item => termMatchesColor g item.1)).foldl
      (fun acc item => acc + item.2 * evalTerm tgt item.1 g) init := by
  induction terms generalizing init with
  | nil => rfl
  | cons p terms ih =>
    cases h : termMatchesColor g p.1
    · simp [h, evalTerm_eq_zero_of_not_matches tgt g p.1 h, ih]
    · simp [h, ih]

private def evalGroupedCert (tgt : TgtKind) (t : TermColorBuckets) (p : PsdBuckets) (g : R4) : ℤ :=
  evalBucketCert tgt (t.pick g) p g

private lemma evalCert_eq_evalGroupedCert (tgt : TgtKind) (t : TermColorBuckets) (p : PsdBuckets) :
    evalCert tgt t.toList p.toList = evalGroupedCert tgt t p := by
  rw [evalCert_eq_evalBucketCert]
  funext g
  unfold evalGroupedCert evalBucketCert
  rw [foldl_term_filter, t.filter_toList]

private def symEvalCount (F : R4 → ℤ) (g : R4) : ℤ :=
  let gs := allPerms4.map (fun p => permR4 p g)
  ∑ r ∈ gs.toFinset, (gs.count r : ℤ) * F r

private lemma symEval_eq_symEvalCount (F : R4 → ℤ) : symEval F = symEvalCount F := by
  funext g
  simpa only [symEval, symEvalCount, List.map_map, Function.comp_def, nsmul_eq_mul] using
    (Finset.sum_list_map_count (allPerms4.map (fun p => permR4 p g)) F)

private def weightFlags (g : R4) : List (R4 × ℕ) :=
  let gs := allPerms4.map (fun p => permR4 p g)
  gs.dedup.map (fun r => (r, gs.count r))

private def evalWeighted (F : R4 → ℤ) (row : List (R4 × ℕ)) : ℤ :=
  (row.map (fun x => (x.2 : ℤ) * F x.1)).sum

private lemma evalWeighted_weightFlags (F : R4 → ℤ) (g : R4) :
    evalWeighted F (weightFlags g) = symEval F g := by
  rw [symEval_eq_symEvalCount]
  simp only [evalWeighted, weightFlags, symEvalCount, List.map_map, Function.comp_def,
    Finset.sum, List.toFinset_val, Multiset.map_coe, Multiset.sum_coe]

private def canonMasks : List Nat := [
  8388608, 8568832, 13365292, 11718592, 8568832, 8568832, 13365292, 11718592, 8568832, 11537536, 16777215, 16518322, 11718592, 16519104, 16777215,
  11537536, 11718592, 16777215, 16777215, 16777215, 11718592, 16777215, 16777215, 11718592, 16777215, 11718592, 11718592, 16777215, 16777215, 11718592,
  16777215, 11718592, 11537536, 16777215, 16518322, 11718592, 16519104, 16777215, 11537536, 11537536, 16777215, 11718592, 16519104, 13107232, 16518322,
  13365292, 13107232, 13365292, 16777215, 13365292, 13365292, 16777215, 13365292, 16777215, 16777215, 16777215, 16777215, 16777215, 16777215, 13365292,
  16777215, 13365292, 13365292, 16518322, 16518322, 16777215, 16777215, 16518322, 16518322, 16777215, 16777215, 16777215, 16777215, 16777215, 16777215,
  16518322, 16518322, 16777215, 16518322, 16518322, 16518322, 16777215, 16777215, 16777215, 16777215, 16777215, 16777215, 16777215, 13107232, 16518322,
  13365292, 13107232, 13365292, 16777215, 13365292, 16777215, 16518322, 16518322, 16777215, 16518322, 8388608, 8568832, 13365292, 11718592, 8568832,
  11537536, 16777215, 16518322, 11718592, 16519104, 16777215, 11537536, 11537536, 16777215, 11718592, 16519104, 13107232, 16518322, 13365292, 13107232,
  13365292, 16777215, 13365292, 16777215, 16518322, 16518322, 16777215, 16518322, 8388608, 11537536, 13365292, 13107232, 13107200, 16519104, 11534336]

private def weightedCanons : List (List (R4 × ℕ)) :=
  (allCanons.zip canonMasks).map fun (g, mask) =>
    let ps := allPerms4.zipIdx.filter fun p => mask.testBit p.2
    let count := 24 / ps.length
    ps.map fun p => (permR4 p.1 g, count)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem weightedCanons_eq : weightedCanons = allCanons.map weightFlags := by
  decide +kernel

private lemma allWeighted_eq (F : R4 → ℤ) :
    weightedCanons.all (fun row => isNegInt (evalWeighted F row)) =
      allCanons.all (fun g => isNegInt (symEval F g)) := by
  rw [weightedCanons_eq, List.all_map]
  simp only [Function.comp_def, evalWeighted_weightFlags]

private abbrev T : Bool := true
private abbrev F : Bool := false


private def cfg_e_lt_1153_10000 : CertCfg := ⟨true, true, false, false⟩
private def tgt_e_lt_1153_10000 : TgtKind := TgtKind.eGe 5000 1153
private def termBuckets_e_lt_1153_10000 : TermColorBuckets where
  neutral := [(.target,1120771)]
  colors
    | .a => [(.cb3_012 .a .a .b,3851865759), (.aleqb .a .a .b F F T,23308896175), (.cb3v01 .a .a .b F T,6884696920), (.maxeu0 .a .a .b F T T,17287747383), (.cb3_012 .a .b .b,2960139527), (.cb3_012 .a .b .r,53706321028), (.maxe01 .a .b .r F F,62053333133), (.cb3v01 .a .r .a F F,2238682358), (.cb3v01 .a .r .a F T,26762449115), (.cb3v01 .a .r .b F T,68576662966), (.cb3v01 .a .r .b T F,23619570257), (.cb3v01 .a .r .b T T,1642695822), (.he .a .r .r F F T,9370548590), (.aleqb .a .r .r F T T,21760848487), (.he .a .r .r F T T,29786285215), (.cb3v01 .a .r .r T T,106618170438), (.aleqb .a .r .r T T F,1521473199), (.rv01 .a .a,1343771456), (.r01 .a .b,1960790807), (.rv01 .a .r,4179469880), (.fcutXR1B .a,372238506)]
    | .b => [(.maxev0 .b .a .b T F T,8104652097), (.maxev0 .b .a .r T F F,12301127737), (.cb3u01 .b .b .a F T,14013318009), (.maxev0 .b .b .r F T T,11123253608), (.cb3u01 .b .r .a F F,4958590457), (.cb3u01 .b .r .a F T,46116340883), (.cb3u01 .b .r .a T F,16681151934), (.cb3u01 .b .r .a T T,2271337574), (.cb3u01 .b .r .b F F,462658027), (.cb3u01 .b .r .b F T,25610723057), (.he .b .r .r F T T,21057015537), (.cb3u01 .b .r .r T T,125367650288), (.ru01 .b .b,1595004633), (.ru01 .b .r,2741237760), (.fcutXR1A .b,751865819)]
    | .r => [(.cb3u01 .r .r .a F F,14859046926), (.cb3u01 .r .r .a F T,49686663423), (.cb3v01 .r .r .b F F,26826783697), (.cb3u01 .r .r .b F T,14379359991), (.cb3v01 .r .r .b F T,67964234876), (.he .r .r .r F F T,8978661119), (.cb3u01 .r .r .r T T,11731192314), (.cb3v01 .r .r .r T T,30950906594), (.ru01 .r .r,1101498821), (.rv01 .r .r,1149761548), (.fcutXR1A .r,247878730), (.fcutXR1B .r,210427597)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_e_lt_1153_10000 : List (Term × ℤ) := termBuckets_e_lt_1153_10000.toList
private def psdBuckets_e_lt_1153_10000 : PsdBuckets where
  q0 := [(⟨(-18),(-37),16,16,(-1),(-4),43,(-39),(-11),(-66)⟩, 605218), (⟨(-18),(-29),4,38,(-1),(-14),34,(-1),(-30),(-71)⟩, 602345), (⟨15,7,8,37,(-20),(-21),(-68),36,12,37⟩, 294288), (⟨(-17),(-34),7,29,(-18),(-2),35,(-9),(-18),(-76)⟩, 1196405), (⟨(-2),20,(-9),(-64),44,21,25,(-30),12,37⟩, 372605)]
  q1
    | .a => [(.aleqb, ⟨0,0,(-54),84,0,1⟩, 90815), (.a0, ⟨38,0,42,56,(-43),(-42)⟩, 277), (.he, ⟨41,0,(-13),(-70),49,(-29)⟩, 576334), (.cbv0, ⟨14,0,68,47,(-52),13⟩, 1271757), (.aleqb, ⟨(-25),0,(-63),(-1),48,(-56)⟩, 44909), (.cbv0, ⟨31,0,65,36,(-58),9⟩, 2671457), (.aleqb, ⟨(-40),0,(-36),(-58),49,(-37)⟩, 296418), (.maxeu0, ⟨(-21),0,49,(-4),(-33),78⟩, 3742222), (.aleqb, ⟨(-23),0,27,(-21),27,(-87)⟩, 814946), (.a0, ⟨(-36),0,(-45),(-55),42,43⟩, 3584), (.he, ⟨(-24),0,(-17),63,(-63),36⟩, 1337632), (.maxeu0, ⟨(-35),0,63,15,(-29),62⟩, 319610)]
    | .b => [(.aleqb, ⟨(-25),(-4),43,0,(-73),47⟩, 123757), (.aleqb, ⟨(-56),35,3,0,(-43),62⟩, 872026), (.aleqb, ⟨48,63,(-55),0,26,(-11)⟩, 459723), (.cbu0, ⟨47,11,61,0,(-63),7⟩, 560229), (.a0, ⟨45,59,32,0,(-40),(-44)⟩, 326), (.aleqb, ⟨68,47,(-12),0,14,(-54)⟩, 571432), (.he, ⟨(-2),67,(-34),0,(-57),34⟩, 427306), (.cbu0, ⟨(-68),(-40),(-25),0,56,(-7)⟩, 3074921), (.maxev0, ⟨47,(-5),(-12),0,(-34),80⟩, 931535), (.maxev0, ⟨0,48,(-22),0,28,(-80)⟩, 725485), (.maxev0, ⟨35,60,(-54),0,19,(-44)⟩, 3062643)]
    | .r => [(.aleqb, ⟨22,1,37,(-62),(-24),61⟩, 425657), (.he, ⟨(-45),(-62),38,3,33,40⟩, 1280734), (.he, ⟨67,20,(-64),(-31),4,0⟩, 2877677), (.he, ⟨30,(-39),(-26),(-66),51,3⟩, 626750), (.aleqb, ⟨(-30),7,28,42,(-32),74⟩, 644548), (.aleqb, ⟨14,62,50,(-53),(-21),(-15)⟩, 618399), (.cbu0, ⟨33,(-58),(-56),44,9,20⟩, 592297), (.cbv0, ⟨(-27),74,52,1,(-25),19⟩, 1967249), (.he, ⟨30,(-34),(-31),11,12,82⟩, 1139334), (.he, ⟨68,(-2),(-71),19,(-6),0⟩, 2440430), (.aleqb, ⟨(-4),(-65),(-15),54,4,(-51)⟩, 25188), (.a0, ⟨32,(-64),8,(-56),8,(-41)⟩, 3679), (.cbu0, ⟨(-31),(-31),(-6),(-80),36,(-18)⟩, 3445807), (.cbv0, ⟨1,(-56),(-49),(-53),39,(-7)⟩, 4633081), (.he, ⟨(-59),3,62,29,(-18),40⟩, 498990), (.cbu0, ⟨62,25,(-3),63,(-36),(-16)⟩, 688913), (.he, ⟨9,26,(-3),77,(-56),(-9)⟩, 1092349), (.cbv0, ⟨15,(-55),(-29),(-51),30,(-49)⟩, 423367), (.he, ⟨(-21),65,29,35,(-57),3⟩, 568446), (.aleqb, ⟨(-44),(-25),29,77,(-22),(-11)⟩, 715453), (.a0, ⟨(-7),66,(-27),60,(-10),34⟩, 3607), (.cbu0, ⟨(-55),(-23),38,(-61),24,(-25)⟩, 1893550)]
  q2
    | .r, .a, true => [(⟨(-3),0,59,0,22,(-6),29,0,0,(-65),30,0⟩, 3315007), (⟨6,0,46,0,12,(-15),45,0,0,(-67),32,0⟩, 2303596), (⟨2,0,57,0,20,(-7),30,0,(-1),(-66),31,0⟩, 12465967)]
    | .r, .a, false => [(⟨(-7),0,3,0,13,(-30),(-43),68,11,(-32),(-13),34⟩, 1319195), (⟨41,0,(-29),0,(-12),(-27),(-16),(-1),21,(-52),(-46),(-33)⟩, 10344285), (⟨(-24),0,25,0,19,(-16),(-42),65,(-1),(-9),14,44⟩, 858351), (⟨8,0,(-36),0,20,25,11,(-30),17,(-40),(-42),(-54)⟩, 3088399), (⟨20,0,(-4),0,(-13),15,42,(-69),(-2),6,(-9),(-51)⟩, 1237922)]
    | .r, .r, false => [(⟨(-47),32,32,(-32),44,(-28),(-28),34,(-1),3,3,4⟩, 7081083), (⟨16,(-10),(-10),(-49),15,(-27),(-27),(-11),17,(-42),(-42),(-39)⟩, 3197250), (⟨37,(-12),(-12),(-7),(-6),(-23),(-23),(-49),15,(-40),(-40),(-38)⟩, 7358827)]
    | .r, .r, true => [(⟨73,(-9),(-9),0,(-67),1,1,0,1,1,1,0⟩, 5704938), (⟨0,28,(-28),0,0,(-21),21,0,0,(-61),61,0⟩, 1146270), (⟨(-65),(-12),(-12),0,74,1,1,0,1,1,1,0⟩, 4552966), (⟨59,(-28),(-28),0,43,(-38),(-38),0,(-7),(-9),(-9),0⟩, 101842), (⟨0,17,(-17),0,0,2,(-2),0,0,(-69),69,0⟩, 641842)]
    | .b, .a, false => [(⟨(-10),0,(-12),0,9,25,0,0,(-26),70,51,(-30)⟩, 2101255), (⟨18,0,13,0,(-21),(-31),0,0,27,(-59),(-52),35⟩, 5029304), (⟨(-17),0,(-25),0,11,3,0,0,28,(-56),(-56),43⟩, 3564097)]
    | .b, .b, false => [(⟨53,(-27),(-27),21,(-20),0,0,0,(-22),46,46,(-15)⟩, 2289952)]
    | .a, .a, false => [(⟨18,0,0,0,(-53),27,27,(-21),23,(-46),(-46),18⟩, 1147975), (⟨(-6),0,0,0,44,(-37),(-37),10,(-25),46,46,(-19)⟩, 1721527)]
    | .r, .b, false => [(⟨(-4),10,24,17,(-27),0,22,0,(-24),56,50,41⟩, 11498672), (⟨(-13),13,32,(-55),32,0,(-34),0,6,(-11),(-22),(-53)⟩, 6113457), (⟨1,(-30),(-43),69,(-4),0,3,0,2,(-11),7,48⟩, 615279)]
    | .r, .b, true => [(⟨4,(-21),37,0,13,0,52,0,0,(-65),33,0⟩, 521020), (⟨9,(-22),31,0,16,0,56,0,(-1),(-66),28,0⟩, 681541), (⟨26,(-4),40,0,(-6),0,49,0,0,(-65),33,0⟩, 12496227), (⟨11,(-16),27,0,10,0,60,0,(-1),(-65),31,0⟩, 3460230)]
    | .b, .a, true => [(⟨11,0,53,0,9,(-53),0,0,2,(-56),33,0⟩, 1582959), (⟨17,0,(-42),0,(-26),43,0,0,(-1),57,(-46),0⟩, 1033844)]
    | _, _, _ => []
private def psds_e_lt_1153_10000 : List (Psd × ℤ) := psdBuckets_e_lt_1153_10000.toList
private theorem valid_e_lt_1153_10000 : certAllowed cfg_e_lt_1153_10000 terms_e_lt_1153_10000 psds_e_lt_1153_10000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_e_lt_1153_10000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_e_lt_1153_10000 terms_e_lt_1153_10000 psds_e_lt_1153_10000) g)) = true := by
  rewrite [terms_e_lt_1153_10000, psds_e_lt_1153_10000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_ab_lt_521_1000 : CertCfg := ⟨true, true, false, false⟩
private def tgt_ab_lt_521_1000 : TgtKind := TgtKind.abGe 1000 521
private def termBuckets_ab_lt_521_1000 : TermColorBuckets where
  neutral := [(.target,4112349)]
  colors
    | .a => [(.aleqb .a .b .b F T F,12904894629), (.aleqb .a .b .r F T F,11221894244), (.aleqb .a .b .r T T F,24818553399), (.cb3v01 .a .r .a F F,4990542269), (.cb3v01 .a .r .a F T,51796602352), (.cb3v01 .a .r .b F F,31255773959), (.cb3v01 .a .r .b F T,129720261636), (.cb3v01 .a .r .b T F,31909703189), (.cb3v01 .a .r .b T T,65738104802), (.aleqb .a .r .r F T T,45616772563), (.cb3v01 .a .r .r T T,27454004907), (.rv01 .a .a,7933009685), (.r01 .a .b,245353633), (.rv01 .a .r,4979418041), (.hcutVU .a,113109804), (.fcutXR1B .a,604314143)]
    | .b => [(.cb3u01 .b .r .a F F,31538926736), (.cb3u01 .b .r .a F T,67691883953), (.cb3u01 .b .r .a T F,30712598597), (.cb3u01 .b .r .b F T,17798608726), (.cb3u01 .b .r .r T T,105812177353), (.ru01 .b .b,5644009012), (.ru01 .b .r,3983679014), (.hcutUV .b,49183926), (.fcutXR1A .b,1110217649)]
    | .r => [(.cb3u01 .r .r .a F T,30276134464), (.cb3v01 .r .r .a F T,35966724111), (.cb3v01 .r .r .b F F,8608965865), (.cb3u01 .r .r .b F T,57384183568), (.cb3v01 .r .r .b F T,83287266556), (.cb3u01 .r .r .r T T,32368253244), (.cb3v01 .r .r .r T T,60340585988), (.ru01 .r .r,1280961697), (.rv01 .r .r,2686671077), (.hcutUV .r,244888174)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_ab_lt_521_1000 : List (Term × ℤ) := termBuckets_ab_lt_521_1000.toList
private def psdBuckets_ab_lt_521_1000 : PsdBuckets where
  q0 := [(⟨48,40,76,(-36),(-115),70,(-62),(-128),104,(-50)⟩, 88189), (⟨10,67,49,(-26),(-90),65,(-49),(-160),96,(-72)⟩, 243724), (⟨64,50,59,(-92),(-121),(-2),48,(-121),76,(-81)⟩, 298750), (⟨67,22,53,(-13),(-128),5,(-35),(-94),95,(-138)⟩, 389448)]
  q1
    | .r => [(.he, ⟨(-182),7,14,15,96,(-140)⟩, 243288), (.he, ⟨125,(-138),(-110),123,(-6),18⟩, 1271215), (.cbu0, ⟨(-46),198,69,(-55),(-52),103⟩, 112454), (.cbv0, ⟨76,(-168),(-85),(-23),58,(-132)⟩, 218769), (.he, ⟨55,1,(-136),126,25,(-156)⟩, 116340), (.aleqb, ⟨(-30),(-109),(-35),181,(-56),112⟩, 8466), (.cbv0, ⟨92,(-139),(-27),(-116),35,(-139)⟩, 2337107), (.aleqb, ⟨111,(-42),(-102),15,34,(-192)⟩, 1128060), (.aleqb, ⟨132,(-14),(-113),(-128),76,(-100)⟩, 396612), (.he, ⟨(-165),136,(-60),(-24),97,(-55)⟩, 97874), (.he, ⟨185,71,(-70),(-83),(-52),(-92)⟩, 118149), (.cbu0, ⟨(-45),102,(-5),182,(-44),122⟩, 172174), (.cbv0, ⟨60,(-228),(-5),11,23,(-79)⟩, 240746), (.aleqb, ⟨43,53,(-23),(-224),60,58⟩, 26515), (.he, ⟨73,(-94),(-96),(-38),29,192⟩, 37894), (.cbu0, ⟨24,44,(-44),205,(-51),116⟩, 571663), (.a0, ⟨140,(-110),(-140),106,0,2⟩, 1751), (.cbu0, ⟨20,109,(-74),167,(-41),124⟩, 1048234), (.he, ⟨(-86),51,(-121),32,77,175⟩, 167629), (.cbu0, ⟨(-76),17,175,(-156),(-18),(-29)⟩, 186777), (.he, ⟨168,(-121),(-41),91,(-54),(-81)⟩, 3751), (.cbv0, ⟨(-136),124,96,102,(-33),89⟩, 435433)]
    | .a => [(.aleqb, ⟨(-39),0,(-155),(-59),143,113⟩, 464660), (.aleqb, ⟨(-125),0,41,193,(-42),78⟩, 247657), (.maxeu0, ⟨(-32),0,(-145),160,33,117⟩, 16925), (.aleqb, ⟨111,0,25,(-73),(-13),(-210)⟩, 4814), (.aleqb, ⟨72,0,(-17),(-56),4,(-232)⟩, 611732), (.cbv0, ⟨(-52),0,75,81,(-83),202⟩, 254696), (.cbv0, ⟨(-62),0,108,113,(-87),163⟩, 914349), (.aleqb, ⟨(-20),0,17,47,(-59),237⟩, 213792), (.he, ⟨(-160),0,119,143,13,47⟩, 975630), (.he, ⟨(-138),0,(-25),86,55,180⟩, 45110), (.he, ⟨159,0,(-132),(-136),(-15),(-27)⟩, 64341), (.maxeu0, ⟨(-25),0,(-121),214,41,(-1)⟩, 8731)]
    | .b => [(.aleqb, ⟨(-181),(-44),94,0,(-110),84⟩, 132272), (.maxev0, ⟨(-149),(-137),145,0,(-7),24⟩, 997242), (.maxev0, ⟨(-202),(-69),127,0,24,17⟩, 75385), (.aleqb, ⟨(-139),(-66),157,0,(-107),(-53)⟩, 273089), (.cbu0, ⟨45,71,(-13),0,(-98),214⟩, 278543), (.maxev0, ⟨190,62,(-145),0,6,(-39)⟩, 280740), (.cbu0, ⟨65,75,(-18),0,(-102),205⟩, 74471), (.aleqb, ⟨(-213),(-67),106,0,(-6),(-34)⟩, 377848), (.he, ⟨(-144),(-153),135,0,12,3⟩, 318242), (.cbu0, ⟨(-5),8,39,0,(-99),226⟩, 304850)]
  q2
    | .b, .b, false => [(⟨0,(-106),106,0,0,0,0,0,0,(-141),141,0⟩, 59869), (⟨(-64),51,51,(-35),72,0,0,0,39,(-147),(-147),44⟩, 135386)]
    | .r, .b, true => [(⟨(-118),(-32),62,0,(-16),0,(-78),0,50,115,(-147),0⟩, 276413), (⟨(-21),(-75),137,0,27,0,98,0,18,(-162),27,0⟩, 273066), (⟨87,(-12),28,0,4,0,140,0,(-21),(-164),86,0⟩, 503644), (⟨(-14),(-40),62,0,6,0,165,0,(-2),(-143),95,0⟩, 3580648), (⟨33,(-61),110,0,28,0,92,0,(-5),(-174),76,0⟩, 1872404)]
    | .b, .a, true => [(⟨(-82),0,102,0,113,(-114),0,0,37,(-132),28,0⟩, 39728), (⟨(-122),0,58,0,14,(-37),0,0,(-72),140,134,0⟩, 145783), (⟨8,0,(-70),0,(-114),55,0,0,(-60),136,139,0⟩, 137564), (⟨(-40),0,6,0,(-71),(-1),0,0,(-82),167,146,0⟩, 278933)]
    | .r, .a, true => [(⟨4,0,65,0,14,(-36),123,0,(-26),(-123),161,0⟩, 345852), (⟨(-62),0,155,0,20,(-34),83,0,45,(-153),26,0⟩, 83760), (⟨(-40),0,184,0,1,(-17),26,0,7,(-120),109,0⟩, 2765789), (⟨(-13),0,(-129),0,(-44),25,(-77),0,6,180,(-69),0⟩, 1645827), (⟨71,0,83,0,(-77),(-125),102,0,16,(-126),49,0⟩, 889024), (⟨(-45),0,(-68),0,(-24),71,(-110),0,16,162,(-108),0⟩, 2236843)]
    | .r, .r, false => [(⟨(-73),84,84,(-122),55,(-85),(-85),97,15,(-21),(-21),14⟩, 1882422), (⟨(-44),33,33,142,(-32),75,75,44,(-38),82,82,97⟩, 53410), (⟨24,(-51),(-51),107,(-94),114,114,(-8),(-6),26,26,96⟩, 994357), (⟨20,(-55),(-55),(-110),86,(-76),(-76),(-37),23,(-55),(-55),(-131)⟩, 339839), (⟨43,(-65),(-65),(-64),28,(-61),(-61),(-111),44,(-77),(-77),(-118)⟩, 2761624)]
    | .r, .r, true => [(⟨0,(-25),25,0,0,156,(-156),0,0,78,(-78),0⟩, 2341939), (⟨149,(-76),(-76),0,63,(-32),(-32),0,10,(-107),(-107),0⟩, 495079), (⟨0,(-161),161,0,0,65,(-65),0,0,(-32),32,0⟩, 1207645), (⟨0,(-119),119,0,0,(-95),95,0,0,(-89),89,0⟩, 452698), (⟨108,(-60),(-60),0,(-165),84,84,0,(-3),32,32,0⟩, 710317), (⟨196,(-72),(-72),0,(-62),32,32,0,(-6),(-62),(-62),0⟩, 776740), (⟨0,(-145),145,0,0,(-36),36,0,0,(-94),94,0⟩, 4765413)]
    | .r, .b, false => [(⟨32,78,(-20),(-139),4,0,(-49),0,(-11),60,(-11),(-172)⟩, 1424085), (⟨(-24),(-34),68,61,(-80),0,100,0,(-27),115,145,(-31)⟩, 213982), (⟨40,38,(-98),(-100),71,0,(-58),0,26,(-110),(-122),(-62)⟩, 4232496), (⟨29,47,(-27),(-92),62,0,(-109),0,18,(-45),(-106),(-144)⟩, 248708)]
    | .b, .a, false => [(⟨39,0,21,0,9,0,0,0,27,(-147),(-161),111⟩, 1222752), (⟨45,0,(-15),0,22,(-51),0,0,46,(-155),(-154),85⟩, 103242), (⟨(-3),0,29,0,(-38),21,0,0,(-35),160,110,(-144)⟩, 1530764), (⟨33,0,25,0,(-18),(-31),0,0,36,(-141),(-116),158⟩, 1014272)]
    | .a, .a, false => [(⟨(-102),0,0,0,71,11,11,105,(-37),131,131,(-17)⟩, 265422), (⟨97,0,0,0,(-98),21,21,(-51),35,(-136),(-136),44⟩, 15017)]
    | .r, .a, false => [(⟨54,0,(-87),0,43,47,(-80),(-10),29,(-130),(-141),59⟩, 648960), (⟨1,0,(-43),0,54,91,(-45),(-147),(-8),38,(-41),(-151)⟩, 722106), (⟨(-73),0,93,0,(-40),(-26),47,60,(-34),140,131,51⟩, 4142875), (⟨(-15),0,37,0,10,(-34),9,99,13,(-100),(-13),199⟩, 485948), (⟨113,0,(-107),0,(-56),(-53),(-11),66,21,(-87),(-106),93⟩, 1325577)]
    | _, _, _ => []
private def psds_ab_lt_521_1000 : List (Psd × ℤ) := psdBuckets_ab_lt_521_1000.toList
private theorem valid_ab_lt_521_1000 : certAllowed cfg_ab_lt_521_1000 terms_ab_lt_521_1000 psds_ab_lt_521_1000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_ab_lt_521_1000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_ab_lt_521_1000 terms_ab_lt_521_1000 psds_ab_lt_521_1000) g)) = true := by
  rewrite [terms_ab_lt_521_1000, psds_ab_lt_521_1000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_a_gt_2385_10000 : CertCfg := ⟨true, true, false, false⟩
private def tgt_a_gt_2385_10000 : TgtKind := TgtKind.aLe 10000 2385
private def termBuckets_a_gt_2385_10000 : TermColorBuckets where
  neutral := [(.target,4750307)]
  colors
    | .a => [(.he .a .b .b F T F,101958570085), (.he .a .b .r T F T,99320282974), (.cb3v01 .a .r .b F T,428817163614), (.cb3v01 .a .r .b T F,82976502748), (.cb3v01 .a .r .r F T,1149632919949), (.cb3v01 .a .r .r T T,983240147958), (.rv01 .a .a,62063459054), (.r01 .a .b,1506398723), (.rv01 .a .r,76404792260), (.hcutUV .a,813982837), (.hcutVU .a,1365233213)]
    | .b => [(.he .b .r .r F F T,61727833257), (.cb3u01 .b .r .r T T,144021004492), (.ru01 .b .r,4388043271), (.hcutUV .b,589331826), (.fcutXR1A .b,18542408113), (.fcutXR1B .b,7308681998)]
    | .r => [(.cb3v01 .r .r .b F F,199092116660), (.cb3v01 .r .r .b F T,998664097911), (.he .r .r .r F F T,104269437088), (.cb3v01 .r .r .r F T,940180892420), (.cb3u01 .r .r .r T T,103652177275), (.cb3v01 .r .r .r T T,1161536343059), (.ru01 .r .r,1508638237), (.rv01 .r .r,28078477268), (.fcutXR1B .r,2578800466)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_a_gt_2385_10000 : List (Term × ℤ) := termBuckets_a_gt_2385_10000.toList
private def psdBuckets_a_gt_2385_10000 : PsdBuckets where
  q0 := [(⟨41,32,(-55),(-22),87,20,124,(-106),(-119),87⟩, 81348), (⟨4,105,72,(-22),95,(-6),89,(-62),(-137),79⟩, 123038), (⟨(-132),111,94,9,6,(-26),(-25),45,(-46),136⟩, 37988), (⟨164,(-128),(-122),(-3),(-21),37,23,32,1,(-28)⟩, 1327022), (⟨93,(-99),(-37),12,(-75),20,(-43),35,83,(-162)⟩, 1044912), (⟨1,(-84),(-38),(-14),8,(-14),(-49),129,21,185⟩, 249504), (⟨11,47,53,10,(-16),35,44,(-105),(-12),(-207)⟩, 1112888), (⟨(-1),29,(-4),(-17),93,(-11),37,25,(-98),202⟩, 1147531)]
  q1
    | .r => [(.he, ⟨(-90),(-187),(-23),(-21),132,(-35)⟩, 2286480), (.he, ⟨164,(-131),(-14),(-87),72,(-74)⟩, 11349181), (.he, ⟨(-130),(-58),6,(-133),124,95⟩, 1537977), (.cbv0, ⟨(-22),(-173),(-109),(-100),100,(-2)⟩, 7760722), (.he, ⟨(-20),63,87,125,(-120),(-143)⟩, 681444), (.cbu0, ⟨60,112,52,184,(-97),15⟩, 20460), (.cbv0, ⟨(-67),175,69,74,(-60),115⟩, 14627145), (.he, ⟨26,(-186),(-100),(-43),111,54⟩, 1006335), (.a0, ⟨(-68),(-143),(-96),(-125),106,38⟩, 7976), (.he, ⟨213,15,(-47),(-2),(-67),(-100)⟩, 1291294), (.he, ⟨(-86),175,(-52),(-9),(-27),144⟩, 5439710), (.he, ⟨(-111),177,66,34,(-86),76⟩, 7378313), (.a0, ⟨(-6),(-171),(-83),(-127),92,(-41)⟩, 6875), (.he, ⟨118,82,(-82),(-104),23,155⟩, 90516), (.he, ⟨(-124),132,72,119,(-99),(-18)⟩, 3867006), (.a0, ⟨6,(-173),(-70),(-126),86,(-65)⟩, 13218)]
    | .a => [(.he, ⟨(-23),0,105,80,(-210),25⟩, 8111113), (.he, ⟨(-97),0,38,(-138),(-100),150⟩, 688230), (.he, ⟨(-54),0,(-39),(-146),190,(-18)⟩, 710368), (.he, ⟨(-83),0,89,195,(-98),7⟩, 8124031), (.aleqb, ⟨94,0,(-1),(-69),27,(-219)⟩, 1203712), (.cbv0, ⟨78,0,139,136,(-128),(-49)⟩, 12248339), (.maxeu0, ⟨(-72),0,12,(-116),(-3),209⟩, 282965), (.aleqb, ⟨(-30),0,(-34),195,(-56),139⟩, 40168), (.maxeu0, ⟨72,0,14,84,0,(-224)⟩, 3937985), (.cbv0, ⟨96,0,125,133,(-139),(-25)⟩, 3515262), (.he, ⟨12,0,(-73),(-192),(-9),141⟩, 636412), (.cbv0, ⟨97,0,125,124,(-119),(-88)⟩, 5397220), (.he, ⟨(-21),0,137,104,(-142),(-110)⟩, 597513)]
    | .b => [(.maxev0, ⟨60,(-7),(-215),0,111,20⟩, 325366), (.he, ⟨(-90),(-186),(-3),0,129,55⟩, 2212669), (.maxev0, ⟨(-109),(-51),(-148),0,136,87⟩, 3104415), (.he, ⟨105,(-214),(-9),0,(-12),(-73)⟩, 34162), (.maxev0, ⟨24,(-85),(-191),0,135,2⟩, 1353409), (.maxev0, ⟨33,(-6),198,0,(-130),(-73)⟩, 1781109), (.maxev0, ⟨(-32),17,209,0,(-132),(-2)⟩, 1930454), (.maxev0, ⟨(-70),(-139),180,0,(-74),14⟩, 424524)]
  q2
    | .a, .a, false => [(⟨0,0,0,0,0,65,(-65),0,0,165,(-165),0⟩, 825709), (⟨0,0,0,0,0,(-26),26,0,0,(-175),175,0⟩, 6215045), (⟨0,0,0,0,0,6,(-6),0,0,177,(-177),0⟩, 9747884), (⟨(-77),0,0,0,74,(-6),(-6),65,(-43),133,133,(-97)⟩, 1776169), (⟨(-95),0,0,0,67,(-21),(-21),42,(-27),143,143,(-68)⟩, 1485279)]
    | .r, .r, true => [(⟨0,154,(-154),0,0,(-13),13,0,0,86,(-86),0⟩, 14433436), (⟨0,166,(-166),0,0,(-15),15,0,0,(-60),60,0⟩, 1056662), (⟨0,138,(-138),0,0,4,(-4),0,0,111,(-111),0⟩, 1565854), (⟨0,164,(-164),0,0,2,(-2),0,0,65,(-65),0⟩, 2633150), (⟨0,137,(-137),0,0,(-6),6,0,0,112,(-112),0⟩, 10744959)]
    | .r, .b, true => [(⟨(-37),(-98),155,0,33,0,14,0,(-1),(-101),126,0⟩, 2298894), (⟨32,(-30),143,0,78,0,87,0,(-48),(-148),47,0⟩, 7168358), (⟨(-34),(-131),71,0,(-22),0,75,0,39,(-105),143,0⟩, 1463111), (⟨7,67,(-147),0,(-26),0,(-72),0,17,125,(-120),0⟩, 15573498), (⟨33,134,(-50),0,(-17),0,(-100),0,(-25),121,(-124),0⟩, 4602748)]
    | .r, .a, false => [(⟨(-76),0,115,0,12,21,31,61,(-62),130,121,54⟩, 16837867), (⟨7,0,(-94),0,(-4),9,8,(-63),0,123,(-54),(-178)⟩, 1705672), (⟨93,0,(-141),0,(-27),(-24),14,(-35),23,(-8),(-126),(-122)⟩, 2996809), (⟨(-107),0,8,0,13,21,7,2,(-27),197,93,(-45)⟩, 4188218), (⟨(-7),0,73,0,3,(-14),0,30,29,(-178),34,150⟩, 1053892), (⟨14,0,75,0,17,23,16,76,(-7),(-143),(-3),171⟩, 2292540), (⟨92,0,(-117),0,(-18),(-17),(-23),(-80),34,(-46),(-129),(-113)⟩, 1913686), (⟨(-67),0,36,0,5,15,1,1,(-43),195,84,(-98)⟩, 1323980), (⟨(-28),0,128,0,5,4,(-13),36,(-6),(-91),66,177⟩, 12058059), (⟨(-95),0,47,0,2,(-3),9,4,(-34),189,115,(-33)⟩, 17868818)]
    | .r, .b, false => [(⟨83,(-16),(-151),(-7),(-43),0,11,0,52,(-112),(-77),97⟩, 2879914), (⟨85,8,(-143),(-96),(-18),0,16,0,46,(-105),(-107),15⟩, 4379975), (⟨(-34),(-40),82,177,5,0,34,0,(-45),26,101,88⟩, 13411642), (⟨(-97),(-17),106,40,29,0,(-14),0,(-43),135,107,(-85)⟩, 1132784), (⟨91,(-15),(-114),(-27),(-18),0,26,0,44,(-152),(-91),78⟩, 1537988), (⟨(-67),(-31),85,140,(-1),0,31,0,(-47),78,121,80⟩, 5270321)]
    | .b, .a, true => [(⟨11,0,83,0,(-51),6,0,0,(-34),(-124),191,0⟩, 73355), (⟨122,0,56,0,(-76),(-49),0,0,47,(-181),37,0⟩, 3117318), (⟨(-91),0,112,0,90,(-93),0,0,(-100),98,73,0⟩, 50503), (⟨(-20),0,(-113),0,9,96,0,0,32,120,(-157),0⟩, 616235), (⟨(-37),0,(-96),0,69,(-2),0,0,74,50,(-198),0⟩, 1126026), (⟨(-68),0,132,0,55,(-67),0,0,(-97),2,154,0⟩, 677996), (⟨(-13),0,120,0,(-66),(-16),0,0,(-94),56,177,0⟩, 119199), (⟨(-34),0,93,0,2,42,0,0,(-142),114,133,0⟩, 507556)]
    | .r, .r, false => [(⟨(-77),9,9,130,10,50,50,43,(-38),103,103,99⟩, 2197756), (⟨(-81),58,58,106,32,48,48,40,(-50),90,90,110⟩, 36579270), (⟨(-51),(-9),(-9),179,(-19),29,29,0,(-22),92,92,90⟩, 6924698), (⟨4,118,118,(-156),52,(-14),(-14),44,(-27),(-46),(-46),(-13)⟩, 5870705), (⟨(-36),104,104,(-185),33,(-25),(-25),50,(-14),0,0,25⟩, 1653463), (⟨107,(-70),(-70),13,(-5),2,2,(-27),19,(-105),(-105),(-135)⟩, 30046002)]
    | .b, .a, false => [(⟨0,0,25,0,31,97,0,0,(-69),138,40,(-162)⟩, 519118), (⟨(-36),0,13,0,18,35,0,0,(-40),147,98,(-163)⟩, 7213792), (⟨(-15),0,(-53),0,(-24),(-34),0,0,62,(-125),(-61),186⟩, 2788796), (⟨(-8),0,(-37),0,(-27),(-48),0,0,53,(-114),(-55),198⟩, 912747), (⟨(-4),0,50,0,20,48,0,0,(-61),137,74,(-171)⟩, 3584189)]
    | .r, .a, true => [(⟨3,0,147,0,29,10,68,0,(-24),(-155),104,0⟩, 6308756), (⟨(-4),0,144,0,22,(-7),45,0,(-10),(-158),119,0⟩, 16207944), (⟨(-10),0,(-161),0,(-24),3,(-45),0,24,147,(-108),0⟩, 11549441), (⟨26,0,159,0,29,(-6),52,0,(-26),(-158),86,0⟩, 1932013), (⟨(-29),0,132,0,(-28),(-35),36,0,8,(-120),163,0⟩, 5723926)]
    | _, _, _ => []
private def psds_a_gt_2385_10000 : List (Psd × ℤ) := psdBuckets_a_gt_2385_10000.toList
private theorem valid_a_gt_2385_10000 : certAllowed cfg_a_gt_2385_10000 terms_a_gt_2385_10000 psds_a_gt_2385_10000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_a_gt_2385_10000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_a_gt_2385_10000 terms_a_gt_2385_10000 psds_a_gt_2385_10000) g)) = true := by
  rewrite [terms_a_gt_2385_10000, psds_a_gt_2385_10000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_a_lt_2605_10000 : CertCfg := ⟨true, true, false, false⟩
private def tgt_a_lt_2605_10000 : TgtKind := TgtKind.aGe 10000 2605
private def termBuckets_a_lt_2605_10000 : TermColorBuckets where
  neutral := [(.target,3906473)]
  colors
    | .a => [(.aleqb .a .a .b F F F,72390997160), (.aleqb .a .a .b F F T,83492810589), (.aleqb .a .a .r F F T,290149918083), (.aleqb .a .b .b F T F,101778914477), (.aleqb .a .b .r F F F,151774802508), (.aleqb .a .b .r F F T,195299060197), (.aleqb .a .b .r F T F,95915641244), (.aleqb .a .b .r F T T,79930134119), (.aleqb .a .b .r T F F,58629453855), (.aleqb .a .b .r T T F,177320525339), (.cb3v01 .a .r .a F F,84404774971), (.cb3v01 .a .r .a F T,177748864119), (.cb3v01 .a .r .b F F,92946364471), (.cb3v01 .a .r .b F T,359217536275), (.cb3v01 .a .r .b T F,78518978335), (.cb3v01 .a .r .b T T,43241959746), (.aleqb .a .r .r F F F,176449508309), (.aleqb .a .r .r F T F,271001353055), (.aleqb .a .r .r F T T,14002881310), (.cb3v01 .a .r .r T T,257345818504), (.aleqb .a .r .r T T F,267986073191), (.rv01 .a .a,30368827801), (.r01 .a .b,1015258606), (.rv01 .a .r,24938283800), (.fcutXR1A .a,1852609487), (.fcutXR1B .a,5526481152)]
    | .b => [(.cb3u01 .b .r .a F F,97233089863), (.cb3u01 .b .r .a F T,367878018142), (.cb3u01 .b .r .a T F,111736927615), (.cb3u01 .b .r .a T T,60701943170), (.cb3u01 .b .r .b F F,37234530288), (.cb3u01 .b .r .b F T,362861952415), (.aleqb .b .r .r F F T,391931393906), (.cb3u01 .b .r .r T T,419248989474), (.ru01 .b .b,33995693504), (.ru01 .b .r,17000168872), (.hcutUV .b,965985456), (.fcutXR1A .b,223702239), (.fcutXR1B .b,694950369)]
    | .r => [(.cb3u01 .r .r .a F T,364557195684), (.cb3v01 .r .r .a F T,351849445871), (.cb3v01 .r .r .b F F,5331970654), (.cb3u01 .r .r .b F T,234555596388), (.cb3v01 .r .r .b F T,148151453347), (.cb3u01 .r .r .r T T,178131512744), (.cb3v01 .r .r .r T T,301727707341), (.ru01 .r .r,12498360476), (.rv01 .r .r,6532611492), (.hcutUV .r,1078057769)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_a_lt_2605_10000 : List (Term × ℤ) := termBuckets_a_lt_2605_10000.toList
private def psdBuckets_a_lt_2605_10000 : PsdBuckets where
  q0 := [(⟨67,59,42,(-45),(-139),48,(-35),(-128),95,(-52)⟩, 1666420), (⟨36,28,44,(-11),(-124),38,(-12),(-120),78,(-144)⟩, 2771455), (⟨44,33,57,(-10),(-92),48,(-52),(-152),96,(-102)⟩, 868604)]
  q1
    | .r => [(.he, ⟨(-140),60,(-141),64,123,(-4)⟩, 853630), (.aleqb, ⟨(-107),38,193,(-2),(-78),(-80)⟩, 223347), (.aleqb, ⟨(-2),0,(-161),(-84),18,170⟩, 149608), (.aleqb, ⟨(-37),(-68),(-9),(-193),136,26⟩, 1022787), (.a0, ⟨(-131),69,155,(-126),2,(-23)⟩, 7565), (.aleqb, ⟨(-170),(-4),(-46),(-47),38,167⟩, 729796), (.he, ⟨(-75),69,105,(-162),(-1),122⟩, 211384), (.cbu0, ⟨16,45,183,(-100),(-96),87⟩, 153556), (.cbv0, ⟨(-107),(-50),(-2),(-116),102,(-157)⟩, 577), (.he, ⟨80,(-158),(-108),31,38,130⟩, 788252), (.he, ⟨121,(-90),78,(-125),(-63),118⟩, 630704), (.he, ⟨161,(-168),(-77),37,(-15),32⟩, 1128820), (.cbu0, ⟨(-7),83,(-53),192,(-37),120⟩, 1129750), (.cbv0, ⟨(-85),64,42,183,(-40),119⟩, 1687064), (.cbv0, ⟨(-59),194,13,67,(-41),122⟩, 6572331), (.cbu0, ⟨34,176,(-89),85,(-37),118⟩, 39862), (.he, ⟨97,(-118),(-138),140,15,18⟩, 4239870), (.cbu0, ⟨56,98,(-107),152,(-37),117⟩, 9538618), (.cbv0, ⟨(-36),179,(-26),105,(-39),126⟩, 5742954), (.he, ⟨(-152),17,(-82),29,106,142⟩, 144261)]
    | .a => [(.aleqb, ⟨(-16),0,(-27),(-247),0,22⟩, 1891289), (.a0, ⟨145,0,(-144),(-144),0,0⟩, 2207), (.he, ⟨146,0,(-144),(-144),(-1),(-2)⟩, 2935409), (.cbv0, ⟨29,0,19,14,(-105),224⟩, 2453391), (.maxeu0, ⟨(-53),0,144,(-197),(-1),3⟩, 33737), (.maxeu0, ⟨(-32),0,154,(-186),(-40),39⟩, 61711)]
    | .b => [(.aleqb, ⟨178,48,108,0,(-125),(-39)⟩, 1509132), (.a0, ⟨(-146),(-143),144,0,0,5⟩, 2891), (.cbu0, ⟨(-4),3,40,0,(-101),225⟩, 204634), (.he, ⟨(-144),(-145),144,0,0,0⟩, 3734355), (.cbu0, ⟨(-43),(-26),70,0,(-93),215⟩, 4062736), (.cbu0, ⟨36,50,4,0,(-103),219⟩, 372162), (.maxev0, ⟨(-196),92,82,0,(-6),94⟩, 266585)]
  q2
    | .b, .a, true => [(⟨(-83),0,33,0,(-36),(-14),0,0,(-75),108,189,0⟩, 1372140), (⟨64,0,(-128),0,(-141),79,0,0,(-22),100,73,0⟩, 111029), (⟨(-116),0,140,0,97,(-89),0,0,(-66),84,29,0⟩, 72352), (⟨(-90),0,97,0,80,(-73),0,0,3,(-132),126,0⟩, 49434), (⟨(-11),0,(-33),0,(-103),59,0,0,(-74),124,162,0⟩, 759285)]
    | .r, .b, true => [(⟨(-43),(-1),(-65),0,4,0,(-132),0,27,148,(-128),0⟩, 6776722), (⟨23,67,(-155),0,29,0,(-99),0,(-27),132,(-70),0⟩, 738724), (⟨133,(-12),(-37),0,50,0,84,0,(-40),(-160),79,0⟩, 6391), (⟨(-12),28,(-110),0,16,0,(-125),0,(-2),155,(-98),0⟩, 22969068), (⟨(-9),79,(-121),0,(-80),0,(-31),0,24,156,(-95),0⟩, 8591078)]
    | .r, .r, true => [(⟨0,(-146),146,0,0,(-46),46,0,0,(-89),89,0⟩, 22691542), (⟨9,(-33),(-33),0,(-192),67,67,0,16,84,84,0⟩, 1762528), (⟨0,(-36),36,0,0,160,(-160),0,0,66,(-66),0⟩, 12191862), (⟨0,61,(-61),0,0,138,(-138),0,0,92,(-92),0⟩, 5178828), (⟨173,(-67),(-67),0,33,30,30,0,(-17),(-101),(-101),0⟩, 1322778), (⟨(-126),69,69,0,160,(-73),(-73),0,(-5),(-14),(-14),0⟩, 5298330)]
    | .r, .a, true => [(⟨40,0,(-142),0,(-29),(-5),(-73),0,14,126,(-136),0⟩, 1725250), (⟨43,0,53,0,30,(-58),124,0,(-12),(-173),90,0⟩, 8241667), (⟨(-31),0,(-56),0,(-24),59,(-121),0,24,143,(-137),0⟩, 3008165), (⟨(-40),0,150,0,49,(-10),75,0,1,(-149),90,0⟩, 17745716)]
    | .r, .b, false => [(⟨92,71,(-72),(-114),8,0,(-30),0,27,(-116),(-107),(-64)⟩, 3355326), (⟨28,47,8,(-68),(-95),0,102,0,(-28),121,108,(-93)⟩, 6843383), (⟨(-15),(-15),27,35,(-92),0,113,0,(-33),133,132,52⟩, 14057082), (⟨(-24),(-54),10,117,(-8),0,56,0,7,(-67),10,193⟩, 303646), (⟨45,70,(-47),(-114),26,0,(-70),0,12,(-13),(-74),(-170)⟩, 12056249), (⟨(-99),(-35),78,26,73,0,(-99),0,(-24),125,36,(-109)⟩, 695431)]
    | .b, .a, false => [(⟨18,0,(-2),0,39,(-22),0,0,31,(-170),(-122),124⟩, 4855245), (⟨(-22),0,13,0,(-9),(-1),0,0,(-34),112,165,(-144)⟩, 7311835), (⟨14,0,6,0,24,(-4),0,0,38,(-168),(-133),119⟩, 5096718), (⟨5,0,(-5),0,11,(-11),0,0,35,(-146),(-106),169⟩, 924264)]
    | .a, .a, false => [(⟨60,0,0,0,(-67),51,51,(-42),40,(-138),(-138),86⟩, 769134)]
    | .b, .b, false => [(⟨0,125,(-125),0,0,0,0,0,0,125,(-125),0⟩, 128708), (⟨(-46),61,61,(-36),54,0,0,0,44,(-148),(-148),52⟩, 660621)]
    | .r, .a, false => [(⟨(-113),0,158,0,13,8,2,15,(-23),90,121,31⟩, 8024916), (⟨62,0,(-67),0,39,9,(-49),(-4),41,(-180),(-125),8⟩, 5119869), (⟨7,0,(-43),0,72,79,(-66),(-120),19,(-52),(-81),(-144)⟩, 13188359), (⟨33,0,(-30),0,42,16,(-67),12,29,(-150),(-115),132⟩, 4576961), (⟨69,0,(-102),0,(-34),(-11),74,(-61),(-17),62,18,(-180)⟩, 1020903)]
    | .r, .r, false => [(⟨(-15),66,66,64,(-31),69,69,117,(-56),79,79,97⟩, 1238340), (⟨46,(-49),(-49),122,(-88),111,111,(-45),(-16),32,32,65⟩, 7125091), (⟨(-85),105,105,(-3),23,1,1,128,(-32),57,57,94⟩, 16374835), (⟨35,(-55),(-55),(-107),59,(-81),(-81),(-53),31,(-61),(-61),(-126)⟩, 4916254)]
    | _, _, _ => []
private def psds_a_lt_2605_10000 : List (Psd × ℤ) := psdBuckets_a_lt_2605_10000.toList
private theorem valid_a_lt_2605_10000 : certAllowed cfg_a_lt_2605_10000 terms_a_lt_2605_10000 psds_a_lt_2605_10000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_a_lt_2605_10000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_a_lt_2605_10000 terms_a_lt_2605_10000 psds_a_lt_2605_10000) g)) = true := by
  rewrite [terms_a_lt_2605_10000, psds_a_lt_2605_10000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_b_lt_2642_10000 : CertCfg := ⟨true, true, false, false⟩
private def tgt_b_lt_2642_10000 : TgtKind := TgtKind.bGe 10000 2642
private def termBuckets_b_lt_2642_10000 : TermColorBuckets where
  neutral := [(.target,77130)]
  colors
    | .a => [(.cb3v01 .a .r .b F F,4856864658), (.cb3v01 .a .r .b F T,21708821845), (.cb3v01 .a .r .b T F,8231728884), (.cb3v01 .a .r .b T T,8717348048), (.rv01 .a .a,816991503), (.r01 .a .b,34706257), (.rv01 .a .r,965562925)]
    | .b => [(.cb3u01 .b .r .a F F,1127793413), (.cb3u01 .b .r .r T T,9107712270), (.ru01 .b .b,197913484), (.ru01 .b .r,172265609), (.hcutUV .b,3651566), (.hcutVU .b,67301017), (.fcutXR1A .b,227252634)]
    | .r => [(.cb3v01 .r .r .a F T,3636277555), (.cb3v01 .r .r .a T T,2008328023), (.cb3v01 .r .r .b F F,4975836804), (.cb3v01 .r .r .b F T,27399160568), (.he .r .r .r F F T,394778348), (.cb3u01 .r .r .r T T,910810647), (.cb3v01 .r .r .r T T,12403820295), (.rv01 .r .r,741946677), (.fcutXR1A .r,79903478), (.fcutXR1B .r,25323734)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_b_lt_2642_10000 : List (Term × ℤ) := termBuckets_b_lt_2642_10000.toList
private def psdBuckets_b_lt_2642_10000 : PsdBuckets where
  q0 := [(⟨50,(-31),45,3,(-36),(-64),(-30),174,(-39),138⟩, 1434), (⟨(-17),17,(-39),13,20,11,(-67),110,(-29),206⟩, 10693), (⟨13,(-57),(-28),32,43,110,(-110),17,11,175⟩, 4934), (⟨(-55),5,(-12),66,6,(-10),15,72,(-113),191⟩, 2058), (⟨144,15,(-27),(-46),(-66),(-46),(-69),123,34,106⟩, 1105)]
  q1
    | .a => [(.aleqb, ⟨12,0,(-26),(-63),(-51),235⟩, 1416), (.he, ⟨171,0,(-36),(-83),(-94),(-128)⟩, 30969), (.he, ⟨(-170),0,38,52,96,143⟩, 1534), (.cbv0, ⟨(-44),0,(-61),(-91),133,(-176)⟩, 20920), (.he, ⟨(-170),0,58,115,47,122⟩, 617), (.cbv0, ⟨1,0,121,120,(-125),133⟩, 26863), (.aleqb, ⟨(-80),0,10,69,(-40),223⟩, 80415), (.he, ⟨(-169),0,35,87,66,144⟩, 45643), (.cbv0, ⟨(-14),0,117,110,(-117),151⟩, 130270), (.cbv0, ⟨116,0,(-52),(-16),(-107),186⟩, 23202), (.maxeu0, ⟨(-7),0,13,(-190),(-16),161⟩, 11685), (.aleqb, ⟨90,0,2,(-117),35,(-199)⟩, 10523), (.aleqb, ⟨41,0,(-22),(-183),(-20),163⟩, 13262), (.maxeu0, ⟨(-10),0,17,(-218),4,121⟩, 3063)]
    | .r => [(.cbv0, ⟨1,203,70,83,(-83),52⟩, 45436), (.aleqb, ⟨97,(-102),(-26),(-76),30,(-188)⟩, 59032), (.he, ⟨88,(-200),(-17),(-35),39,108⟩, 82892), (.aleqb, ⟨180,(-144),(-54),48,(-49),40⟩, 6234), (.he, ⟨(-130),115,132,51,(-79),(-78)⟩, 11570), (.aleqb, ⟨(-185),155,14,40,37,35⟩, 3748), (.aleqb, ⟨(-26),176,(-12),58,(-43),160⟩, 9743), (.aleqb, ⟨(-106),183,51,(-12),(-21),120⟩, 31753), (.cbu0, ⟨(-59),157,(-21),111,(-31),143⟩, 35245), (.aleqb, ⟨22,(-175),(-52),(-8),64,(-156)⟩, 65757), (.cbv0, ⟨66,(-169),(-98),(-89),69,(-86)⟩, 32673), (.he, ⟨183,(-89),(-103),88,(-44),28⟩, 4130), (.cbu0, ⟨67,(-19),(-161),170,8,55⟩, 12732), (.cbv0, ⟨(-39),172,62,124,(-71),84⟩, 346714), (.he, ⟨182,(-83),(-134),14,11,(-64)⟩, 53363), (.aleqb, ⟨(-11),22,(-39),134,(-39),203⟩, 13473), (.he, ⟨(-29),(-162),(-11),(-49),96,154⟩, 38365), (.he, ⟨115,(-192),(-78),(-17),58,53⟩, 18135), (.cbu0, ⟨43,(-40),(-146),180,10,73⟩, 14036), (.aleqb, ⟨(-88),170,74,13,(-45),135⟩, 24850), (.cbv0, ⟨(-23),209,38,58,(-63),97⟩, 92333)]
    | .b => [(.cbu0, ⟨93,136,9,0,(-124),142⟩, 14430), (.maxev0, ⟨113,123,(-159),0,59,(-76)⟩, 19751), (.he, ⟨(-74),129,106,0,(-155),(-73)⟩, 13965), (.maxev0, ⟨(-149),(-105),142,0,(-37),87⟩, 9555), (.cbu0, ⟨112,153,0,0,(-118),111⟩, 21144), (.cbu0, ⟨(-78),(-141),(-17),0,125,(-144)⟩, 661), (.maxev0, ⟨130,105,(-146),0,60,(-97)⟩, 37946)]
  q2
    | .r, .r, false => [(⟨95,(-79),(-79),41,(-37),(-39),(-39),(-93),46,(-96),(-96),(-74)⟩, 74894), (⟨1,71,71,(-187),26,(-69),(-69),40,(-8),24,24,(-66)⟩, 27865), (⟨(-56),(-35),(-35),183,(-15),56,56,28,(-13),58,58,96⟩, 62296), (⟨(-30),13,13,164,(-18),68,68,51,(-44),85,85,78⟩, 379854), (⟨103,(-53),(-53),(-21),15,(-50),(-50),(-87),17,(-71),(-71),(-150)⟩, 15168), (⟨10,88,88,(-194),(-2),(-52),(-52),57,(-8),11,11,(-17)⟩, 65746), (⟨89,(-80),(-80),73,(-11),(-13),(-13),(-97),30,(-89),(-89),(-99)⟩, 186818), (⟨(-73),(-54),(-54),141,31,79,79,44,(-29),79,79,50⟩, 68540)]
    | .r, .a, false => [(⟨129,0,(-48),0,(-25),(-32),(-31),(-48),26,(-126),(-134),(-64)⟩, 396634), (⟨(-18),0,1,0,(-32),(-29),21,(-27),(-38),210,50,(-106)⟩, 66307), (⟨(-74),0,20,0,(-15),(-32),55,37,(-28),171,120,(-80)⟩, 82182), (⟨120,0,(-90),0,(-19),(-19),(-20),(-43),21,(-96),(-101),(-131)⟩, 107312), (⟨(-102),0,84,0,(-9),(-6),41,61,(-28),140,137,(-16)⟩, 82481), (⟨57,0,25,0,27,14,(-66),(-84),39,(-199),(-68),(-20)⟩, 157830), (⟨102,0,(-2),0,(-38),(-57),(-25),11,32,(-180),(-75),86⟩, 252688), (⟨(-68),0,69,0,(-37),(-50),12,131,(-8),61,103,133⟩, 20942), (⟨121,0,(-102),0,(-19),25,(-28),(-97),10,(-59),(-125),(-84)⟩, 23767)]
    | .r, .b, true => [(⟨18,(-53),100,0,27,0,99,0,(-24),(-141),136,0⟩, 181092), (⟨7,107,(-105),0,(-57),0,(-84),0,3,149,(-87),0⟩, 228286), (⟨(-15),(-108),98,0,87,0,57,0,(-19),(-140),102,0⟩, 114522), (⟨(-7),(-77),77,0,54,0,114,0,(-12),(-155),102,0⟩, 64205), (⟨(-44),(-108),83,0,44,0,116,0,(-4),(-118),112,0⟩, 154000), (⟨(-60),59,(-40),0,(-63),0,(-100),0,27,171,(-99),0⟩, 24561)]
    | .r, .r, true => [(⟨0,160,(-160),0,0,(-8),8,0,0,74,(-74),0⟩, 503921), (⟨144,(-1),(-1),0,70,59,59,0,(-47),(-118),(-118),0⟩, 47791), (⟨173,41,41,0,35,(-14),(-14),0,(-31),(-115),(-115),0⟩, 54270), (⟨(-188),(-36),(-36),0,17,(-43),(-43),0,48,96,96,0⟩, 137933)]
    | .a, .a, false => [(⟨0,0,0,0,0,65,(-65),0,0,164,(-164),0⟩, 36893), (⟨(-73),0,0,0,95,(-22),(-22),25,(-65),145,145,(-22)⟩, 23088), (⟨108,0,0,0,(-70),(-17),(-17),(-69),43,(-135),(-135),(-50)⟩, 110147)]
    | .r, .a, true => [(⟨(-40),0,132,0,61,20,16,0,(-3),(-152),126,0⟩, 191447), (⟨4,0,(-139),0,(-17),(-11),(-15),0,(-6),176,(-108),0⟩, 8306), (⟨149,0,(-85),0,(-100),(-110),14,0,4,25,(-101),0⟩, 20906), (⟨(-29),0,143,0,12,(-5),44,0,8,(-156),121,0⟩, 705503), (⟨80,0,136,0,(-32),(-90),7,0,19,(-166),23,0⟩, 204813)]
    | .r, .b, false => [(⟨122,59,(-107),(-28),(-67),0,1,0,33,(-94),(-95),92⟩, 96250), (⟨13,(-55),(-25),159,(-31),0,48,0,4,(-57),23,162⟩, 69388), (⟨104,38,(-149),(-53),(-38),0,18,0,39,(-110),(-94),34⟩, 20001), (⟨108,73,(-97),(-125),(-40),0,(-7),0,34,(-71),(-102),(-48)⟩, 129217), (⟨63,49,(-96),(-124),24,0,(-66),0,36,(-75),(-120),(-74)⟩, 320430), (⟨(-34),5,78,(-83),77,0,(-101),0,6,11,(-49),(-173)⟩, 18366), (⟨21,(-37),(-44),97,(-56),0,91,0,2,(-36),22,190⟩, 75699)]
    | .b, .a, true => [(⟨(-47),0,(-139),0,111,72,0,0,66,(-59),(-125),0⟩, 30451), (⟨96,0,(-75),0,(-148),63,0,0,(-29),126,70,0⟩, 2284), (⟨65,0,165,0,(-1),(-119),0,0,(-20),(-124),35,0⟩, 28114), (⟨113,0,83,0,(-146),(-77),0,0,(-48),85,78,0⟩, 27161), (⟨35,0,0,0,93,(-8),0,0,53,(-211),(-72),0⟩, 43721), (⟨(-125),0,117,0,120,1,0,0,(-35),54,(-121),0⟩, 1236)]
    | .b, .a, false => [(⟨56,0,7,0,(-3),(-42),0,0,41,(-198),(-95),88⟩, 184561), (⟨(-26),0,24,0,5,(-1),0,0,(-36),126,130,(-165)⟩, 140716), (⟨(-25),0,(-4),0,(-1),62,0,0,(-39),166,78,(-151)⟩, 78014), (⟨60,0,29,0,(-17),(-50),0,0,34,(-172),(-99),121⟩, 22978)]
    | _, _, _ => []
private def psds_b_lt_2642_10000 : List (Psd × ℤ) := psdBuckets_b_lt_2642_10000.toList
private theorem valid_b_lt_2642_10000 : certAllowed cfg_b_lt_2642_10000 terms_b_lt_2642_10000 psds_b_lt_2642_10000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_b_lt_2642_10000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_b_lt_2642_10000 terms_b_lt_2642_10000 psds_b_lt_2642_10000) g)) = true := by
  rewrite [terms_b_lt_2642_10000, psds_b_lt_2642_10000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_eR_gt_1724_100000 : CertCfg := ⟨true, true, false, false⟩
private def tgt_eR_gt_1724_100000 : TgtKind := TgtKind.eRLe 100000 3448
private def termBuckets_eR_gt_1724_100000 : TermColorBuckets where
  neutral := [(.target,1227)]
  colors
    | .a => [(.aleqb .a .a .b F F T,39467634), (.aleqb .a .a .r F F T,92553993), (.cb3v01 .a .r .a F T,1261921578), (.cb3v01 .a .r .b F F,28478731), (.cb3v01 .a .r .b F T,726871185), (.cb3v01 .a .r .b T T,280170646), (.aleqb .a .r .r F T T,367023923), (.cb3v01 .a .r .r T T,861929970), (.rv01 .a .a,48946113), (.r01 .a .b,2254723), (.rv01 .a .r,26208134), (.hcutVU .a,629432), (.fcutXR1A .a,1984047), (.fcutXR1B .a,8231889)]
    | .b => [(.cb3u01 .b .r .a F F,25711148), (.cb3u01 .b .r .a F T,574801512), (.cb3u01 .b .r .b F T,350864480), (.cb3u01 .b .r .r T T,1169181983), (.ru01 .b .b,28037988), (.ru01 .b .r,37696314), (.hcutUV .b,801924), (.fcutXR1A .b,22851596), (.fcutXR1B .b,2154590)]
    | .r => [(.cb3u01 .r .r .a F T,665566169), (.cb3v01 .r .r .a F T,185854691), (.cb3u01 .r .r .b F T,171331793), (.cb3v01 .r .r .b F T,815846913), (.cb3u01 .r .r .r T T,418900174), (.cb3v01 .r .r .r T T,281996700), (.ru01 .r .r,8214050), (.rv01 .r .r,25031501), (.hcutUV .r,1790917), (.fcutXR1A .r,4986305), (.fcutXR1B .r,3855464)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_eR_gt_1724_100000 : List (Term × ℤ) := termBuckets_eR_gt_1724_100000.toList
private def psdBuckets_eR_gt_1724_100000 : PsdBuckets where
  q0 := [(⟨27,14,17,(-9),(-57),21,(-1),(-48),25,(-47)⟩, 74048), (⟨44,10,17,(-16),(-58),11,9,(-46),20,(-37)⟩, 1923)]
  q1
    | .r => [(.aleqb, ⟨(-28),(-61),49,40,(-33),18⟩, 9675), (.aleqb, ⟨(-30),(-56),(-59),45,22,(-3)⟩, 3322), (.aleqb, ⟨(-35),(-11),8,24,(-8),89⟩, 3223), (.cbu0, ⟨3,(-31),20,(-76),15,(-52)⟩, 34234), (.he, ⟨20,(-29),(-46),38,19,(-69)⟩, 4116), (.cbv0, ⟨(-31),73,17,28,(-18),48⟩, 21109), (.he, ⟨(-41),44,35,(-32),7,(-64)⟩, 5536), (.aleqb, ⟨48,39,(-19),(-70),22,(-22)⟩, 8012), (.cbv0, ⟨38,(-57),(-19),(-44),16,(-52)⟩, 70155), (.he, ⟨(-55),46,13,(-61),27,(-17)⟩, 16991), (.he, ⟨(-36),59,45,(-55),(-6),6⟩, 33874), (.cbu0, ⟨(-3),(-25),27,(-75),14,(-53)⟩, 14269), (.aleqb, ⟨(-28),13,22,45,(-32),75⟩, 41349), (.he, ⟨61,23,(-24),4,(-18),(-70)⟩, 6578), (.cbv0, ⟨(-40),70,17,30,(-13),47⟩, 58829), (.cbu0, ⟨4,21,(-27),79,(-14),48⟩, 35356), (.cbv0, ⟨24,(-73),(-5),(-31),17,(-53)⟩, 20970), (.he, ⟨(-78),18,52,(-24),15,3⟩, 14332), (.aleqb, ⟨(-38),(-7),65,(-5),(-38),53⟩, 12642), (.cbu0, ⟨11,39,(-30),69,(-17),50⟩, 37206)]
    | .a => [(.aleqb, ⟨17,0,7,(-50),24,(-81)⟩, 8225), (.he, ⟨67,0,(-50),(-53),(-10),(-11)⟩, 16714), (.cbv0, ⟨40,0,(-56),(-54),24,(-42)⟩, 2696), (.maxeu0, ⟨23,0,27,(-91),(-4),(-20)⟩, 49), (.aleqb, ⟨4,0,(-34),(-15),10,92⟩, 1632), (.cbv0, ⟨(-1),0,26,25,(-43),83⟩, 27593), (.aleqb, ⟨15,0,(-14),(-48),4,85⟩, 7542), (.cbv0, ⟨(-7),0,35,28,(-43),78⟩, 12423), (.maxeu0, ⟨(-29),0,(-7),92,(-4),27⟩, 4987), (.maxeu0, ⟨(-36),0,(-14),83,1,40⟩, 1528), (.he, ⟨62,0,(-56),(-54),(-5),(-5)⟩, 6558), (.cbv0, ⟨32,0,(-3),(-5),(-46),83⟩, 13599)]
    | .b => [(.maxev0, ⟨58,57,(-58),0,3,(-6)⟩, 52161), (.maxev0, ⟨86,(-11),(-36),0,(-5),(-34)⟩, 1924), (.aleqb, ⟨(-76),(-39),44,0,(-11),(-25)⟩, 16542), (.cbu0, ⟨22,19,3,0,(-44),85⟩, 1405), (.cbu0, ⟨24,24,1,0,(-44),83⟩, 28977), (.he, ⟨(-55),(-61),57,0,1,(-3)⟩, 6319), (.maxev0, ⟨(-74),51,21,0,(-3),39⟩, 537), (.aleqb, ⟨(-81),(-27),45,0,(-26),8⟩, 10629)]
  q2
    | .r, .r, true => [(⟨81,(-6),(-6),0,(-55),3,3,0,(-3),(-12),(-12),0⟩, 144258), (⟨0,53,(-53),0,0,20,(-20),0,0,43,(-43),0⟩, 57509), (⟨0,(-19),19,0,0,(-56),56,0,0,(-39),39,0⟩, 114609), (⟨68,2,2,0,29,(-8),(-8),0,(-13),(-46),(-46),0⟩, 6113), (⟨9,(-5),(-5),0,(-83),11,11,0,9,37,37,0⟩, 23565), (⟨0,(-64),64,0,0,13,(-13),0,0,(-26),26,0⟩, 34503), (⟨0,(-52),52,0,0,(-26),26,0,0,(-41),41,0⟩, 178534)]
    | .r, .b, false => [(⟨(-29),(-25),25,46,(-11),0,7,0,(-8),40,38,50⟩, 28943), (⟨4,5,(-7),(-23),37,0,(-37),0,8,(-36),(-41),(-60)⟩, 25841), (⟨19,23,(-27),(-33),25,0,(-21),0,9,(-45),(-46),(-46)⟩, 185559), (⟨20,31,4,(-35),(-11),0,(-7),0,0,10,3,(-84)⟩, 81788), (⟨16,18,(-10),(-54),2,0,7,0,0,(-2),(-3),(-79)⟩, 32311)]
    | .r, .r, false => [(⟨25,(-53),(-53),8,13,22,22,(-24),(-2),(-8),(-8),(-44)⟩, 34250), (⟨3,(-36),(-36),33,(-27),47,47,(-27),5,2,2,24⟩, 60758), (⟨(-4),10,10,44,(-26),35,35,12,(-16),37,37,41⟩, 74805), (⟨(-24),21,21,25,(-27),25,25,27,(-6),29,29,59⟩, 65166), (⟨(-38),20,20,(-10),(-37),(-3),(-3),(-15),32,(-24),(-24),62⟩, 6290), (⟨(-15),43,43,0,(-15),(-1),(-1),49,(-13),30,30,39⟩, 22734)]
    | .a, .a, false => [(⟨44,0,0,0,(-36),3,3,(-23),13,(-55),(-55),4⟩, 4420), (⟨44,0,0,0,(-47),(-7),(-7),(-33),13,(-45),(-45),20⟩, 7682)]
    | .b, .a, true => [(⟨33,0,3,0,18,(-1),0,0,26,(-49),(-75),0⟩, 8360), (⟨(-5),0,(-20),0,52,17,0,0,24,(-60),(-49),0⟩, 17257), (⟨(-16),0,(-33),0,(-32),27,0,0,(-18),74,33,0⟩, 15563), (⟨45,0,(-37),0,(-20),36,0,0,18,(-2),(-68),0⟩, 3849)]
    | .b, .b, false => [(⟨31,(-15),(-15),15,(-33),0,0,0,(-16),58,58,(-14)⟩, 4768), (⟨(-20),34,34,4,14,0,0,0,15,(-55),(-55),31⟩, 4228)]
    | .r, .a, true => [(⟨(-1),0,63,0,12,(-10),14,0,(-4),(-59),45,0⟩, 53666), (⟨(-18),0,(-42),0,(-10),14,(-26),0,13,62,(-54),0⟩, 8802), (⟨(-19),0,(-44),0,4,28,(-37),0,4,63,(-39),0⟩, 247705), (⟨(-12),0,(-58),0,(-3),16,(-17),0,8,60,(-47),0⟩, 116521), (⟨11,0,58,0,(-6),(-31),29,0,3,(-62),29,0⟩, 34182)]
    | .r, .b, true => [(⟨(-5),(-28),17,0,17,0,61,0,(-3),(-60),37,0⟩, 136264), (⟨(-19),1,(-33),0,2,0,(-45),0,11,59,(-54),0⟩, 66633), (⟨(-13),15,(-34),0,2,0,(-55),0,0,65,(-33),0⟩, 41444), (⟨8,(-14),39,0,2,0,49,0,(-3),(-63),43,0⟩, 89327)]
    | .r, .a, false => [(⟨17,0,(-15),0,10,20,(-6),(-43),1,(-9),(-17),(-82)⟩, 99165), (⟨(-33),0,55,0,(-9),(-8),0,(-4),(-11),50,54,14⟩, 211004), (⟨6,0,(-36),0,25,16,(-6),27,9,(-53),(-45),47⟩, 6424), (⟨33,0,(-44),0,17,7,(-4),(-4),10,(-58),(-50),(-26)⟩, 65422), (⟨18,0,(-27),0,(-19),(-25),20,52,2,(-16),(-10),67⟩, 50263)]
    | .b, .a, false => [(⟨(-24),0,(-22),0,5,19,0,0,(-15),69,51,(-30)⟩, 53090), (⟨1,0,3,0,(-27),(-10),0,0,(-14),74,56,(-20)⟩, 35400), (⟨17,0,(-1),0,9,(-5),0,0,17,(-65),(-67),22⟩, 69248), (⟨4,0,9,0,(-19),(-13),0,0,(-18),65,60,(-35)⟩, 35161)]
    | _, _, _ => []
private def psds_eR_gt_1724_100000 : List (Psd × ℤ) := psdBuckets_eR_gt_1724_100000.toList
private theorem valid_eR_gt_1724_100000 : certAllowed cfg_eR_gt_1724_100000 terms_eR_gt_1724_100000 psds_eR_gt_1724_100000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_eR_gt_1724_100000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_eR_gt_1724_100000 terms_eR_gt_1724_100000 psds_eR_gt_1724_100000) g)) = true := by
  rewrite [terms_eR_gt_1724_100000, psds_eR_gt_1724_100000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_eR_lt_2182_100000 : CertCfg := ⟨true, true, false, false⟩
private def tgt_eR_lt_2182_100000 : TgtKind := TgtKind.eRGe 100000 4364
private def termBuckets_eR_lt_2182_100000 : TermColorBuckets where
  neutral := [(.target,1643)]
  colors
    | .a => [(.he .a .b .r F F F,52819567), (.he .a .b .r T F F,24401294), (.cb3v01 .a .r .b F T,72474680), (.he .a .r .r F F F,31329060), (.cb3v01 .a .r .r F T,268273523), (.aleqb .a .r .r F T T,3921435), (.he .a .r .r F T T,638061531), (.cb3v01 .a .r .r T T,1275643543), (.rv01 .a .a,3869957), (.r01 .a .b,2915410), (.rv01 .a .r,88144711)]
    | .b => [(.cb3u01 .b .r .a F T,22454709), (.he .b .r .r F F F,126153792), (.cb3u01 .b .r .r F T,155122485), (.he .b .r .r F T T,335810580), (.cb3u01 .b .r .r T T,1101612590), (.ru01 .b .b,1449682), (.ru01 .b .r,75153838), (.hcutUV .b,4536488)]
    | .r => [(.cb3v01 .r .r .b F F,40758121), (.cb3v01 .r .r .b F T,32193717), (.he .r .r .r F F T,174297249), (.cb3u01 .r .r .r F T,1321392254), (.cb3v01 .r .r .r F T,1467617792), (.he .r .r .r F T T,224093550), (.cb3u01 .r .r .r T T,899652166), (.cb3v01 .r .r .r T T,990219164), (.ru01 .r .r,8387778), (.rv01 .r .r,9793927), (.hcutVU .r,63903)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_eR_lt_2182_100000 : List (Term × ℤ) := termBuckets_eR_lt_2182_100000.toList
private def psdBuckets_eR_lt_2182_100000 : PsdBuckets where
  q0 := [(⟨(-9),14,6,(-34),46,(-2),51,(-57),(-19),16⟩, 11528), (⟨(-2),(-11),19,43,(-28),1,(-14),37,(-41),60⟩, 4563), (⟨9,(-7),16,3,33,(-3),27,(-17),(-49),72⟩, 8609), (⟨22,(-27),(-20),(-38),30,7,1,(-14),48,(-59)⟩, 2803), (⟨14,(-11),11,(-5),42,8,38,(-43),(-45),48⟩, 271), (⟨(-2),32,(-29),25,(-6),(-1),25,(-11),(-59),57⟩, 558), (⟨0,1,(-13),49,(-52),4,(-28),45,(-24),37⟩, 8175), (⟨21,13,(-36),(-13),36,5,44,(-57),(-33),17⟩, 366)]
  q1
    | .r => [(.he, ⟨0,0,71,0,0,(-71)⟩, 1236), (.he, ⟨0,0,45,(-57),0,(-69)⟩, 3790), (.he, ⟨72,(-37),0,0,(-13),(-57)⟩, 21101), (.he, ⟨(-18),(-4),66,(-37),62,(-5)⟩, 2781), (.he, ⟨7,54,(-59),30,(-51),8⟩, 16634), (.he, ⟨(-42),(-58),27,59,(-19),(-16)⟩, 2661), (.he, ⟨(-49),41,(-18),50,(-44),35⟩, 36671), (.he, ⟨62,23,(-43),(-32),(-23),(-47)⟩, 14130), (.aleqb, ⟨40,58,(-40),(-33),6,48⟩, 7289), (.cbv0, ⟨30,(-75),(-7),(-2),12,(-57)⟩, 49608), (.cbu0, ⟨(-6),(-14),(-32),71,(-3),61⟩, 49592), (.he, ⟨25,(-38),(-52),(-55),48,0⟩, 25205), (.cbv0, ⟨52,(-50),(-12),(-14),4,(-66)⟩, 12053), (.cbu0, ⟨9,5,(-34),72,(-11),58⟩, 14614), (.cbv0, ⟨32,(-73),(-8),(-7),12,(-59)⟩, 10372), (.aleqb, ⟨64,(-64),7,(-29),(-5),(-30)⟩, 6563), (.he, ⟨(-23),(-48),12,(-46),69,10⟩, 569), (.aleqb, ⟨(-27),(-66),55,17,(-14),(-37)⟩, 24146), (.he, ⟨50,73,18,4,(-43),4⟩, 20858)]
    | .a => [(.he, ⟨(-1),0,6,56,(-83),0⟩, 1294), (.he, ⟨(-9),0,5,12,(-92),36⟩, 27066), (.cbv0, ⟨(-1),0,(-11),(-51),40,(-75)⟩, 18904), (.cbv0, ⟨16,0,29,56,(-52),55⟩, 1889), (.he, ⟨38,0,(-7),(-57),65,(-33)⟩, 7020), (.maxeu0, ⟨10,0,17,64,(-46),58⟩, 26056), (.cbv0, ⟨16,0,43,68,(-52),26⟩, 22965), (.maxeu0, ⟨(-41),0,22,56,(-15),67⟩, 7046), (.maxeu0, ⟨(-29),0,3,44,(-17),83⟩, 39510)]
    | .b => [(.he, ⟨1,1,(-2),0,(-75),66⟩, 3762), (.aleqb, ⟨(-79),(-18),22,0,(-21),51⟩, 15904), (.aleqb, ⟨(-70),(-54),12,0,(-3),45⟩, 38076), (.he, ⟨66,(-13),(-5),0,7,73⟩, 388), (.aleqb, ⟨75,12,(-4),0,10,(-64)⟩, 24096), (.he, ⟨(-32),70,(-6),0,(-59),24⟩, 2131), (.aleqb, ⟨(-75),(-35),20,0,21,(-49)⟩, 6711), (.he, ⟨46,(-48),10,0,67,(-32)⟩, 869), (.maxev0, ⟨9,(-47),0,0,31,(-82)⟩, 11138), (.aleqb, ⟨18,(-15),(-4),0,40,(-89)⟩, 11156), (.maxev0, ⟨46,69,(-37),0,(-21),35⟩, 76150), (.cbu0, ⟨10,51,(-4),0,(-37),77⟩, 15938), (.maxev0, ⟨66,42,(-33),0,0,(-53)⟩, 52370), (.maxev0, ⟨35,(-14),(-54),0,42,(-62)⟩, 27367)]
  q2
    | .b, .a, false => [(⟨7,0,1,0,7,13,0,0,(-30),65,51,(-46)⟩, 7055), (⟨6,0,(-8),0,(-14),(-23),0,0,35,(-57),(-61),31⟩, 86421), (⟨21,0,27,0,(-8),3,0,0,(-34),65,46,(-36)⟩, 6665), (⟨(-14),0,(-24),0,4,(-3),0,0,30,(-53),(-59),44⟩, 25397), (⟨(-5),0,(-15),0,(-6),(-21),0,0,35,(-64),(-51),36⟩, 55839)]
    | .b, .a, true => [(⟨4,0,20,0,(-5),17,0,0,(-54),29,74,0⟩, 14486), (⟨19,0,32,0,(-12),(-7),0,0,(-56),56,46,0⟩, 13002), (⟨(-6),0,(-22),0,7,26,0,0,(-13),77,(-51),0⟩, 157547), (⟨19,0,1,0,3,(-10),0,0,43,(-55),(-68),0⟩, 144562), (⟨(-12),0,36,0,12,(-45),0,0,4,(-58),55,0⟩, 717), (⟨(-10),0,24,0,11,(-30),0,0,9,(-73),54,0⟩, 30683), (⟨(-2),0,4,0,6,12,0,0,(-40),(-15),90,0⟩, 4231), (⟨(-1),0,(-37),0,3,12,0,0,37,14,(-83),0⟩, 42153)]
    | .r, .b, false => [(⟨(-11),26,(-2),(-34),7,0,(-15),0,(-9),59,(-17),(-63)⟩, 14804), (⟨4,(-4),7,(-5),1,0,(-7),0,20,(-69),(-20),65⟩, 15819), (⟨(-16),(-5),11,(-65),23,0,(-23),0,25,(-45),(-36),(-20)⟩, 25833), (⟨(-6),18,12,(-26),1,0,(-36),0,(-2),49,(-11),(-71)⟩, 29212), (⟨2,19,(-14),18,(-12),0,12,0,(-26),83,15,(-32)⟩, 17184), (⟨(-4),(-8),3,(-34),13,0,4,0,22,(-71),(-26),47⟩, 13198)]
    | .r, .a, true => [(⟨(-13),0,58,0,1,(-18),(-28),0,18,(-58),41,0⟩, 30387), (⟨(-17),0,57,0,0,(-10),(-18),0,15,(-59),48,0⟩, 908), (⟨(-33),0,38,0,10,(-4),(-9),0,22,(-62),54,0⟩, 35280), (⟨46,0,(-25),0,(-20),(-11),(-8),0,(-19),58,(-55),0⟩, 112056), (⟨(-24),0,46,0,8,(-9),(-6),0,18,(-65),51,0⟩, 50257)]
    | .r, .r, false => [(⟨(-2),5,5,(-33),27,(-37),(-37),(-14),17,(-40),(-40),(-41)⟩, 31385), (⟨33,(-36),(-36),(-10),(-9),4,4,(-33),16,(-39),(-39),(-41)⟩, 189539), (⟨(-17),16,16,17,(-8),23,23,39,(-20),43,43,45⟩, 89519), (⟨(-12),16,16,35,(-15),22,22,21,(-19),44,44,46⟩, 361181), (⟨26,(-42),(-42),24,(-33),44,44,(-13),(-2),8,8,8⟩, 56035), (⟨6,3,3,37,(-34),27,27,12,(-16),43,43,44⟩, 118384), (⟨(-43),39,39,(-12),23,(-22),(-22),36,(-8),26,26,28⟩, 66747)]
    | .r, .a, false => [(⟨(-15),0,35,0,9,(-13),(-10),54,(-11),(-5),29,65⟩, 35686), (⟨25,0,(-23),0,(-17),(-9),10,(-44),27,(-65),(-36),14⟩, 7904), (⟨(-13),0,9,0,(-1),11,(-13),17,(-23),82,23,(-37)⟩, 25646), (⟨(-2),0,(-2),0,(-1),12,(-8),(-17),(-15),65,6,(-70)⟩, 60054)]
    | .r, .r, true => [(⟨0,22,(-22),0,0,13,(-13),0,0,66,(-66),0⟩, 14712), (⟨64,(-23),(-23),0,(-63),21,21,0,0,0,0,0⟩, 49638), (⟨0,21,(-21),0,0,9,(-9),0,0,67,(-67),0⟩, 44305), (⟨70,(-5),(-5),0,(-71),4,4,0,0,0,0,0⟩, 9459)]
    | .r, .b, true => [(⟨(-19),(-5),0,0,39,0,(-37),0,(-18),61,(-52),0⟩, 180161), (⟨10,(-5),1,0,(-26),0,44,0,17,(-66),52,0⟩, 15770)]
    | .b, .b, false => [(⟨38,(-2),(-2),43,(-5),0,0,0,(-43),49,49,8⟩, 8247)]
    | .a, .a, false => [(⟨2,0,0,0,(-38),6,6,(-34),45,(-51),(-51),(-9)⟩, 8033), (⟨(-13),0,0,0,32,(-7),(-7),35,(-36),54,54,17⟩, 4025)]
    | _, _, _ => []
private def psds_eR_lt_2182_100000 : List (Psd × ℤ) := psdBuckets_eR_lt_2182_100000.toList
private theorem valid_eR_lt_2182_100000 : certAllowed cfg_eR_lt_2182_100000 terms_eR_lt_2182_100000 psds_eR_lt_2182_100000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_eR_lt_2182_100000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_eR_lt_2182_100000 terms_eR_lt_2182_100000 psds_eR_lt_2182_100000) g)) = true := by
  rewrite [terms_eR_lt_2182_100000, psds_eR_lt_2182_100000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_mindeg_not_heavy : CertCfg := ⟨true, false, false, true⟩
private def tgt_mindeg_not_heavy : TgtKind := TgtKind.none
private def termBuckets_mindeg_not_heavy : TermColorBuckets where
  neutral := []
  colors
    | .a => [(.he .a .a .a F F F,5127), (.cb3v01 .a .a .a F F,17331), (.he .a .a .b F F F,12117), (.he .a .a .b F F T,125799), (.mindeg0 .a .a .b F F T,56948), (.cb3v01 .a .a .b F T,85159), (.he .a .a .b F T T,84759), (.he .a .a .r F F F,118283), (.mindeg0 .a .a .r F F T,130358), (.mindeg0 .a .a .r F T F,178778), (.av .a .a .r F T T,123), (.esumUV .a .a .r F T T,32), (.cb3v01 .a .a .r T T,39111), (.he .a .b .b F F F,18828), (.cb3_012 .a .b .b,6766), (.he .a .b .b F T F,68379), (.mindeg0 .a .b .b F T F,10960), (.he .a .b .b T T F,25821), (.mindeg0 .a .b .b T T F,24492), (.he .a .b .r F F F,229528), (.mindeg0 .a .b .r F F F,309311), (.cb3_012 .a .b .r,18241), (.mindeg0 .a .b .r F F T,131470), (.mindeg0 .a .b .r F T T,550631), (.esumUV .a .b .r F T T,56), (.he .a .b .r T F F,511380), (.mindeg0 .a .b .r T F F,275384), (.he .a .b .r T T F,36875), (.mindeg0 .a .b .r T T F,88108), (.cb3v01 .a .r .a F F,28405), (.esum01 .a .r .a F T,114), (.cb3v01 .a .r .b F F,255869), (.cb3v01 .a .r .b F T,17088), (.cb3v01 .a .r .b T F,711278), (.cb3v01 .a .r .b T T,235175), (.he .a .r .r F F F,220976), (.cb3_012 .a .r .r,469), (.cb3v01 .a .r .r F F,236116), (.he .a .r .r F F T,75317), (.cb3v01 .a .r .r F T,54330), (.mindeg0 .a .r .r F T F,833218), (.cb3v01 .a .r .r T T,368482), (.esum01 .a .r .r F T,2), (.he .a .r .r T T F,8393), (.maxnbr .a .r .r T T F,232910), (.rv01 .a .a,1836), (.compLbB .a .b T,8353), (.rv01 .a .r,17769), (.compLbB .a .r F,2921), (.fcutXR1B .a,2994), (.fcutARx .a,7650)]
    | .b => [(.esumV0 .b .a .a F F F,75), (.esumV0 .b .a .a F T F,37), (.esumV0 .b .a .b F F F,60), (.esumV0 .b .a .b F F T,144), (.esumV0 .b .a .b T F F,125), (.esumV0 .b .a .b T F T,111), (.esumV0 .b .a .r F F T,182), (.esumV0 .b .a .r F T F,74), (.esumV0 .b .a .r F T T,386), (.esumV0 .b .a .r T F T,393), (.cb3u01 .b .b .a F T,67784), (.he .b .b .b F F F,11557), (.cb3_012 .b .b .r,42777), (.he .b .b .r F F T,60509), (.esumV0 .b .b .r F F T,481), (.cb3u01 .b .b .r F T,91807), (.esumV0 .b .b .r F T F,54), (.he .b .b .r F T T,16463), (.cb3u01 .b .r .a F F,11160), (.cb3u01 .b .r .a F T,75198), (.cb3u01 .b .r .b F T,78879), (.he .b .r .r F F F,127032), (.cb3_012 .b .r .r,54903), (.esumV0 .b .r .r F F T,170), (.he .b .r .r F T F,374005), (.esumV0 .b .r .r F T F,315), (.cb3u01 .b .r .r T F,7329), (.esumUV .b .r .r F T T,134), (.esumV0 .b .r .r F T T,179), (.cb3u01 .b .r .r T T,8212), (.esumV0 .b .r .r T T F,220), (.ru01 .b .b,2936), (.fcutXR1A .b,1653)]
    | .r => [(.mindeg0 .r .a .a F T F,31554), (.mindeg0 .r .a .b F F F,181555), (.mindeg0 .r .a .b F F T,766967), (.mindeg0 .r .a .b F T T,207398), (.mindeg0 .r .a .b T T F,44947), (.mindeg0 .r .a .r F T F,303290), (.mindeg0 .r .a .r F T T,234996), (.mindeg0 .r .a .r T F F,354547), (.mindeg0 .r .b .b F T F,219010), (.mindeg0 .r .b .r F F F,332946), (.mindeg0 .r .b .r F F T,803195), (.mindeg0 .r .b .r F T T,256973), (.mindeg0 .r .b .r T F F,414338), (.mindeg0 .r .b .r T F T,359884), (.mindeg0 .r .b .r T T F,85360), (.cb3u01 .r .r .a T T,89015), (.cb3v01 .r .r .a T T,268808), (.esum01 .r .r .a F T,130), (.cb3v01 .r .r .b F F,197130), (.cb3v01 .r .r .b F T,771333), (.cb3v01 .r .r .b T T,369103), (.esum01 .r .r .b F F,151), (.he .r .r .r F F F,107820), (.cb3v01 .r .r .r F F,225090), (.he .r .r .r F F T,69230), (.mindeg0 .r .r .r F F T,68667), (.mindeg0 .r .r .r F T F,645097), (.mindeg0 .r .r .r F T T,162531), (.cb3u01 .r .r .r T T,39509), (.cb3v01 .r .r .r T T,368179), (.esum01 .r .r .r F T,158), (.rv01 .r .r,29364), (.fcutXR1B .r,2828), (.fcutARx .r,15796), (.fcutBRx .r,1413)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_mindeg_not_heavy : List (Term × ℤ) := termBuckets_mindeg_not_heavy.toList
private def psdBuckets_mindeg_not_heavy : PsdBuckets where
  q0 := []
  q1
    | _ => []
  q2
    | _, _, _ => []
private def psds_mindeg_not_heavy : List (Psd × ℤ) := psdBuckets_mindeg_not_heavy.toList
private theorem valid_mindeg_not_heavy : certAllowed cfg_mindeg_not_heavy terms_mindeg_not_heavy psds_mindeg_not_heavy = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_mindeg_not_heavy : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_mindeg_not_heavy terms_mindeg_not_heavy psds_mindeg_not_heavy) g)) = true := by
  rewrite [terms_mindeg_not_heavy, psds_mindeg_not_heavy, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_mindeg_lt_228_1000 : CertCfg := ⟨false, false, false, true⟩
private def tgt_mindeg_lt_228_1000 : TgtKind := TgtKind.aGe 1000 228
private def termBuckets_mindeg_lt_228_1000 : TermColorBuckets where
  neutral := [(.target,617910)]
  colors
    | .a => [(.maxnbr .a .a .a F F F,508498025), (.maxnbr .a .a .b F F T,2380649046), (.cb3v01 .a .a .b F T,859835936), (.mindeg0 .a .a .b F T F,1143037282), (.aleqb .a .a .b F T T,374754117), (.maxnbr .a .a .b F T T,884153953), (.mindeg0 .a .a .r F F F,487742041), (.cb3_012 .a .a .r,380428288), (.mindeg0 .a .a .r F F T,1654658853), (.maxnbr .a .a .r F T F,748581995), (.maxnbr .a .a .r F T T,1909571709), (.aleqb .a .b .b F T F,601953764), (.mindeg0 .a .b .b F T F,287461625), (.aleqb .a .b .b T T F,972274185), (.subh .a .b .b T T F,754064603), (.mindeg0 .a .b .b T T F,614836861), (.mindeg0 .a .b .r F F F,2052478768), (.cb3_012 .a .b .r,796533341), (.aleqb .a .b .r F F T,3508215162), (.mindeg0 .a .b .r F F T,436494825), (.maxnbr .a .b .r F T F,1654426765), (.maxnbr .a .b .r F T T,821293633), (.aleqb .a .b .r T F F,212113328), (.maxnbr .a .b .r T F F,652262742), (.maxnbr .a .b .r T F T,2653354406), (.cb3v01 .a .r .a F T,2952230066), (.cb3v01 .a .r .b F F,434271774), (.cb3v01 .a .r .b F T,835815484), (.maxnbr .a .r .r F F F,520815804), (.mindeg0 .a .r .r F F T,986111059), (.cb3v01 .a .r .r F T,586182084), (.mindeg0 .a .r .r F T F,1027138741), (.aleqb .a .r .r F T T,2570844891), (.mindeg0 .a .r .r F T T,1184212098), (.cb3v01 .a .r .r T T,4092024837), (.aleqb .a .r .r T T F,697318799), (.mindeg0 .a .r .r T T F,33849637), (.r01 .a .b,4564297), (.rv01 .a .r,27389782)]
    | .b => [(.mindeg0 .b .a .a T T F,737863616), (.mindeg0 .b .a .b T F F,184326044), (.mindeg0 .b .a .b T F T,170934375), (.mindeg0 .b .a .r F F F,1566156181), (.mindeg0 .b .a .r F F T,653404266), (.mindeg0 .b .a .r T T F,554521193), (.cb3u01 .b .b .a F T,2193849622), (.cb3_012 .b .b .r,1168613111), (.mindeg0 .b .b .r F F T,2087981016), (.aleqb .b .b .r F T T,14079784), (.cb3u01 .b .b .r T T,1263782199), (.cb3u01 .b .r .a F T,1202412152), (.cb3u01 .b .r .a T T,209284838), (.cb3u01 .b .r .b F T,3001500440), (.mindeg0 .b .r .r F F F,145506297), (.mindeg0 .b .r .r F F T,1481720832), (.cb3u01 .b .r .r F T,327939900), (.mindeg0 .b .r .r F T F,466305008), (.cb3u01 .b .r .r T F,551663837), (.cb3u01 .b .r .r T T,4636857612), (.aleqb .b .r .r T T F,312424141), (.ru01 .b .b,20491773), (.ru01 .b .r,98059164)]
    | .r => [(.mindeg0 .r .a .a F F F,1077481566), (.mindeg0 .r .a .a F T F,5593736202), (.mindeg0 .r .a .b F F F,7314445599), (.mindeg0 .r .a .b F F T,2635611865), (.mindeg0 .r .a .b F T F,418104653), (.mindeg0 .r .a .b F T T,1237546375), (.mindeg0 .r .a .b T F T,908211464), (.mindeg0 .r .a .b T T F,989720078), (.mindeg0 .r .a .r F F F,324529594), (.mindeg0 .r .a .r F F T,2791576941), (.mindeg0 .r .a .r F T T,1940700357), (.mindeg0 .r .a .r T F F,1653619687), (.mindeg0 .r .a .r T F T,326479885), (.mindeg0 .r .b .b F T F,3361545119), (.mindeg0 .r .b .b T T F,279866053), (.mindeg0 .r .b .r F F F,674130866), (.mindeg0 .r .b .r F F T,5264113879), (.mindeg0 .r .b .r F T T,1901702917), (.mindeg0 .r .b .r T F F,1827729743), (.cb3u01 .r .r .a F F,811778043), (.cb3u01 .r .r .a F T,1915633526), (.cb3v01 .r .r .a T T,151275264), (.cb3v01 .r .r .b F F,866384985), (.cb3u01 .r .r .b F T,44969244), (.cb3v01 .r .r .b F T,2412463376), (.cb3u01 .r .r .b T T,117544507), (.mindeg0 .r .r .r F F T,1209225083), (.mindeg0 .r .r .r F T F,104146869), (.aleqb .r .r .r F T T,428009993), (.cb3u01 .r .r .r T T,886230289), (.cb3v01 .r .r .r T T,22345136), (.ru01 .r .r,9251818), (.rv01 .r .r,30621235)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_mindeg_lt_228_1000 : List (Term × ℤ) := termBuckets_mindeg_lt_228_1000.toList
private def psdBuckets_mindeg_lt_228_1000 : PsdBuckets where
  q0 := [(⟨5,(-3),23,(-4),(-15),2,(-19),18,11,2⟩, 244759), (⟨1,(-16),14,(-20),23,(-1),12,(-7),5,(-5)⟩, 289563)]
  q1
    | .r => [(.aleqb, ⟨18,(-26),15,18,(-6),0⟩, 114968), (.subh, ⟨(-22),(-12),(-20),(-13),18,(-9)⟩, 312988), (.subh, ⟨(-20),20,20,(-20),0,0⟩, 693236), (.aleqb, ⟨29,(-2),(-2),17,(-20),7⟩, 293221), (.a0, ⟨10,(-18),5,(-18),5,(-28)⟩, 938), (.cbu0, ⟨(-2),17,(-9),22,(-6),27⟩, 786635), (.aleqb, ⟨(-20),(-9),5,(-26),11,17⟩, 173020), (.subh, ⟨13,5,(-1),16,(-11),32⟩, 776858), (.aleqb, ⟨(-6),17,30,(-17),(-10),6⟩, 438319), (.subh, ⟨(-1),(-27),(-14),(-6),12,(-22)⟩, 214780)]
    | .a => [(.aleqb, ⟨(-9),0,33,(-9),(-19),0⟩, 1060022), (.aleqb, ⟨(-11),0,18,0,(-12),32⟩, 557158), (.subh, ⟨(-18),0,(-20),1,23,(-19)⟩, 714918), (.subh, ⟨9,0,(-6),(-17),(-12),32⟩, 591421), (.cbv0, ⟨(-21),0,24,18,4,(-15)⟩, 172039), (.subh, ⟨(-35),0,(-3),(-13),13,5⟩, 222914)]
    | .b => [(.subh, ⟨(-19),0,(-18),0,18,(-24)⟩, 513095), (.aleqb, ⟨(-11),0,(-21),0,30,(-12)⟩, 695773), (.subh, ⟨(-20),0,4,0,19,(-29)⟩, 383190), (.aleqb, ⟨30,6,(-10),0,(-17),17⟩, 998357), (.subh, ⟨(-10),7,6,0,(-10),36⟩, 599939), (.cbu0, ⟨9,12,5,0,(-18),32⟩, 348677)]
  q2
    | .r, .b, true => [(⟨13,5,(-26),0,(-2),0,(-7),0,5,(-14),21,0⟩, 293713)]
    | .r, .r, false => [(⟨(-4),(-6),(-6),6,(-4),(-6),(-6),6,(-1),18,18,(-27)⟩, 45068), (⟨(-9),17,17,(-20),8,(-1),(-1),(-3),2,(-12),(-12),13⟩, 64451)]
    | .r, .r, true => [(⟨(-23),12,12,0,23,(-12),(-12),0,0,0,0,0⟩, 264771), (⟨0,9,(-9),0,0,12,(-12),0,0,(-24),24,0⟩, 114563), (⟨22,(-3),(-3),0,26,(-6),(-6),0,(-4),(-13),(-13),0⟩, 682580), (⟨0,(-11),11,0,0,3,(-3),0,0,(-26),26,0⟩, 252840)]
    | .a, .a, false => [(⟨13,0,0,0,(-21),(-19),(-19),(-7),(-3),8,8,8⟩, 866174), (⟨(-1),0,0,0,(-14),15,15,(-21),9,(-9),(-9),15⟩, 33514)]
    | .b, .a, false => [(⟨(-19),0,17,0,(-8),4,0,0,4,12,19,(-19)⟩, 386803), (⟨(-16),0,(-1),0,(-8),8,0,0,6,23,10,(-24)⟩, 1132550)]
    | .r, .a, false => [(⟨2,0,5,0,6,(-19),(-15),29,0,4,0,(-11)⟩, 144008)]
    | _, _, _ => []
private def psds_mindeg_lt_228_1000 : List (Psd × ℤ) := psdBuckets_mindeg_lt_228_1000.toList
private theorem valid_mindeg_lt_228_1000 : certAllowed cfg_mindeg_lt_228_1000 terms_mindeg_lt_228_1000 psds_mindeg_lt_228_1000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_mindeg_lt_228_1000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_mindeg_lt_228_1000 terms_mindeg_lt_228_1000 psds_mindeg_lt_228_1000) g)) = true := by
  rewrite [terms_mindeg_lt_228_1000, psds_mindeg_lt_228_1000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_minnbr_lt_278_1000 : CertCfg := ⟨false, false, false, true⟩
private def tgt_minnbr_lt_278_1000 : TgtKind := TgtKind.bGe 1000 278
private def termBuckets_minnbr_lt_278_1000 : TermColorBuckets where
  neutral := [(.target,13174039), (.eLoBoot,235224300)]
  colors
    | .a => [(.cb3v01 .a .a .b F F,15657904819), (.cb3v01 .a .a .b F T,37700355010), (.maxnbr .a .b .b T T F,6059322056), (.cb3v01 .a .r .a F F,43947564643), (.cb3v01 .a .r .b F F,168550781440), (.cb3v01 .a .r .b F T,195190848769), (.cb3v01 .a .r .b T F,149588501771), (.cb3v01 .a .r .b T T,103746483310), (.rv01 .a .a,7325200538), (.compLbAB .a .a F,1016197053), (.r01 .a .b,142643537), (.compLbAB .a .b F,961675725), (.rv01 .a .r,19356073220)]
    | .b => [(.esumV0 .b .a .a F T F,6441483), (.esumV0 .b .a .b F F T,3725514), (.esumV0 .b .a .b T F F,7029205), (.esumV0 .b .b .b F F F,33714553), (.r01 .b .b,294411516), (.ru01 .b .b,349884061), (.compLbAB .b .b F,630779386), (.r01 .b .r,167966006), (.ru01 .b .r,156974842)]
    | .r => [(.cb3v01 .r .r .b F F,89612714211), (.cb3v01 .r .r .b F T,157864794552), (.cb3v01 .r .r .b T T,48565331410), (.rv01 .r .r,9867207855)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_minnbr_lt_278_1000 : List (Term × ℤ) := termBuckets_minnbr_lt_278_1000.toList
private def psdBuckets_minnbr_lt_278_1000 : PsdBuckets where
  q0 := [(⟨5,(-10),17,(-4),(-5),73,(-57),(-14),28,4⟩, 162949), (⟨(-3),(-5),(-3),14,(-29),(-50),57,(-22),(-32),41⟩, 86294), (⟨(-5),11,22,11,(-23),(-61),45,13,(-33),42⟩, 712990), (⟨3,31,(-37),(-16),5,(-50),29,45,(-28),35⟩, 512065), (⟨(-55),(-2),10,28,(-39),44,(-36),(-22),23,(-18)⟩, 405962), (⟨26,3,1,(-4),6,(-59),33,47,(-31),39⟩, 1595473), (⟨(-55),(-44),31,16,11,30,(-31),32,12,(-25)⟩, 235598)]
  q1
    | .a => [(.subh, ⟨17,0,(-62),(-59),34,(-35)⟩, 5889715), (.a0, ⟨48,0,(-25),34,(-20),74⟩, 262), (.aleqb, ⟨36,0,(-25),(-51),28,(-69)⟩, 1346737), (.subh, ⟨33,0,(-14),(-24),25,(-86)⟩, 3011265), (.cbv0, ⟨44,0,(-31),(-6),25,(-80)⟩, 2437839), (.a0, ⟨53,0,(-51),61,(-1),30⟩, 197), (.subh, ⟨21,0,52,45,(-6),(-70)⟩, 75473), (.cbv0, ⟨(-44),0,30,22,(-25),78⟩, 10133099), (.aleqb, ⟨6,0,8,47,(-29),83⟩, 50334), (.aleqb, ⟨(-33),0,24,22,(-26),85⟩, 9269463), (.a0, ⟨(-30),0,31,(-90),3,(-6)⟩, 236), (.subh, ⟨20,0,(-65),(-68),26,(-5)⟩, 29586)]
    | .b => [(.subh, ⟨(-39),27,(-46),0,(-3),75⟩, 760714), (.subh, ⟨(-13),52,(-35),0,(-11),76⟩, 417784)]
    | .r => [(.cbv0, ⟨(-24),47,32,22,(-27),71⟩, 3845524), (.cbv0, ⟨(-32),65,33,31,(-23),47⟩, 2741836), (.cbv0, ⟨(-40),49,31,27,(-23),62⟩, 2100970), (.a0, ⟨(-21),72,3,33,(-16),54⟩, 4228), (.cbv0, ⟨34,(-47),(-37),(-32),27,(-59)⟩, 1245781), (.aleqb, ⟨4,(-54),(-30),78,2,(-8)⟩, 610260), (.subh, ⟨(-2),(-2),43,52,(-34),66⟩, 368072), (.a0, ⟨(-3),11,(-5),51,(-22),82⟩, 1204), (.cbu0, ⟨(-24),42,16,21,(-24),80⟩, 1367297), (.cbv0, ⟨35,(-89),(-11),(-12),8,(-20)⟩, 2460453)]
  q2
    | .b, .a, false => [(⟨(-17),0,(-1),0,27,(-13),0,0,(-35),11,77,(-40)⟩, 387501), (⟨45,0,(-40),0,3,(-11),0,0,21,(-46),(-60),(-3)⟩, 3081612), (⟨(-19),0,63,0,(-16),36,0,0,(-7),60,11,(-18)⟩, 451120), (⟨(-36),0,21,0,26,1,0,0,(-25),77,(-7),31⟩, 3877642), (⟨23,0,(-12),0,(-8),(-48),0,0,38,(-37),(-63),17⟩, 1017552), (⟨(-29),0,(-13),0,(-6),33,0,0,(-16),80,27,(-21)⟩, 1306637)]
    | .r, .a, false => [(⟨(-23),0,14,0,25,14,20,(-6),(-35),72,39,13⟩, 15469371), (⟨(-1),0,(-54),0,(-22),8,51,(-19),16,(-36),(-34),29⟩, 235997), (⟨(-35),0,(-6),0,11,24,(-30),(-5),3,60,(-59),(-3)⟩, 2920391), (⟨26,0,(-2),0,(-17),(-13),(-21),(-5),7,(-59),68,(-17)⟩, 9639829), (⟨(-24),0,49,0,1,(-3),18,29,(-21),46,54,(-20)⟩, 18998869), (⟨(-36),0,(-10),0,4,15,(-2),7,(-11),81,(-7),(-40)⟩, 10787037), (⟨(-45),0,24,0,14,(-23),(-22),17,8,46,(-42),(-44)⟩, 718409), (⟨(-20),0,33,0,26,26,22,16,(-33),24,69,(-1)⟩, 32185789)]
    | .r, .a, true => [(⟨(-21),0,26,0,(-16),(-6),25,0,4,(-59),67,0⟩, 12123199), (⟨35,0,(-50),0,(-5),21,(-9),0,(-23),70,(-13),0⟩, 2155052), (⟨3,0,72,0,24,6,(-12),0,(-15),(-33),52,0⟩, 6183162), (⟨16,0,(-46),0,(-15),(-26),(-43),0,34,(-10),(-60),0⟩, 12728609), (⟨(-12),0,(-3),0,46,44,3,0,(-43),62,15,0⟩, 3050039), (⟨26,0,47,0,12,39,6,0,(-26),(-30),62,0⟩, 7968768), (⟨(-6),0,(-36),0,10,10,35,0,(-30),79,(-12),0⟩, 7134112)]
    | .r, .r, false => [(⟨0,(-33),33,0,0,(-8),8,0,0,(-62),62,0⟩, 1124630), (⟨(-20),37,37,34,18,20,20,5,(-24),28,28,49⟩, 7916846), (⟨0,(-53),53,0,0,10,(-10),0,0,(-46),46,0⟩, 9453821), (⟨28,(-41),(-41),3,(-14),(-12),(-12),(-20),23,(-43),(-43),29⟩, 5135532), (⟨0,(-56),56,0,0,(-7),7,0,0,(-43),43,0⟩, 16668722), (⟨33,(-56),(-56),8,(-17),(-12),(-12),(-7),16,(-18),(-18),(-33)⟩, 18627186), (⟨12,(-19),(-19),(-18),(-18),(-1),(-1),(-21),24,(-51),(-51),47⟩, 6667661), (⟨(-24),38,38,4,22,12,12,21,(-29),46,46,14⟩, 19098825)]
    | .r, .r, true => [(⟨0,46,(-46),0,0,(-13),13,0,0,52,(-52),0⟩, 10862707), (⟨(-20),53,53,0,17,33,33,0,(-29),20,20,0⟩, 328302), (⟨0,(-42),42,0,0,(-5),5,0,0,(-57),57,0⟩, 16850792), (⟨(-52),52,52,0,20,19,19,0,(-17),14,14,0⟩, 2794874)]
    | .a, .a, false => [(⟨(-5),0,0,0,23,(-3),(-3),2,(-34),59,59,(-36)⟩, 854964), (⟨(-31),0,0,0,11,(-1),(-1),2,(-22),64,64,15⟩, 15017387), (⟨0,0,0,0,0,(-21),21,0,0,(-67),67,0⟩, 9679982), (⟨(-13),0,0,0,(-20),(-6),(-6),(-5),(-3),47,47,(-70)⟩, 536785), (⟨66,0,0,0,12,11,11,(-51),(-26),(-7),(-7),44⟩, 753096), (⟨55,0,0,0,15,17,17,0,(-41),22,22,60⟩, 728009), (⟨77,0,0,0,(-15),5,5,(-21),(-3),(-35),(-35),31⟩, 364900)]
    | .r, .b, false => [(⟨27,2,(-15),28,(-28),0,48,0,15,(-45),(-19),50⟩, 485542), (⟨8,15,36,10,(-25),0,54,0,(-14),15,63,(-18)⟩, 2914943), (⟨29,(-30),(-76),31,(-17),0,26,0,10,(-19),(-3),5⟩, 330550), (⟨(-19),15,62,19,11,0,(-2),0,(-26),30,59,(-2)⟩, 3054508), (⟨(-1),16,21,(-23),10,0,3,0,(-23),16,86,(-23)⟩, 1777236), (⟨(-10),17,29,37,0,0,11,0,(-12),32,36,(-70)⟩, 3408716), (⟨3,(-33),(-48),54,26,0,(-52),0,1,1,(-16),(-8)⟩, 2284576), (⟨9,(-4),(-47),14,2,0,8,0,(-20),40,54,(-50)⟩, 820571), (⟨11,(-29),(-35),71,5,0,2,0,(-6),(-17),21,45⟩, 1432771), (⟨24,(-1),(-12),(-8),4,0,(-47),0,27,(-33),(-72),7⟩, 28607)]
    | .b, .a, true => [(⟨61,0,(-20),0,(-26),(-13),0,0,(-2),67,(-24),0⟩, 339557), (⟨(-10),0,(-1),0,21,40,0,0,(-21),66,(-56),0⟩, 330524), (⟨(-11),0,13,0,2,(-33),0,0,(-38),45,72,0⟩, 1421151), (⟨(-9),0,74,0,(-1),9,0,0,(-35),1,56,0⟩, 196871), (⟨(-24),0,62,0,(-6),(-33),0,0,(-9),(-24),62,0⟩, 3713646), (⟨(-34),0,17,0,5,80,0,0,(-9),(-43),14,0⟩, 257218)]
    | .r, .b, true => [(⟨24,(-44),(-20),0,11,0,23,0,29,(-75),(-7),0⟩, 275056), (⟨(-24),(-20),54,0,3,0,(-9),0,40,(-39),(-54),0⟩, 301034), (⟨3,34,22,0,(-13),0,(-62),0,4,54,(-37),0⟩, 306631), (⟨1,34,(-18),0,(-5),0,(-31),0,(-9),66,(-55),0⟩, 2868111), (⟨(-10),70,25,0,6,0,(-57),0,9,14,(-29),0⟩, 429420), (⟨2,12,(-13),0,(-15),0,(-33),0,21,38,(-80),0⟩, 7515346), (⟨(-21),34,75,0,14,0,(-44),0,(-12),11,21,0⟩, 643967), (⟨21,62,(-23),0,7,0,(-58),0,(-18),32,21,0⟩, 405059)]
    | _, _, _ => []
private def psds_minnbr_lt_278_1000 : List (Psd × ℤ) := psdBuckets_minnbr_lt_278_1000.toList
private theorem valid_minnbr_lt_278_1000 : certAllowed cfg_minnbr_lt_278_1000 terms_minnbr_lt_278_1000 psds_minnbr_lt_278_1000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_minnbr_lt_278_1000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_minnbr_lt_278_1000 terms_minnbr_lt_278_1000 psds_minnbr_lt_278_1000) g)) = true := by
  rewrite [terms_minnbr_lt_278_1000, psds_minnbr_lt_278_1000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_Q0_e_lt_1147_10000 : CertCfg := ⟨true, true, true, false⟩
private def tgt_Q0_e_lt_1147_10000 : TgtKind := TgtKind.eGe 5000 1147
private def termBuckets_Q0_e_lt_1147_10000 : TermColorBuckets where
  neutral := [(.target,23797927)]
  colors
    | .a => [(.cb3_012 .a .a .b,72158280639), (.maxeu0 .a .a .b F T T,565843138400), (.cb3_012 .a .a .r,235042510130), (.aleqb .a .a .r F T T,93934814680), (.maxeu0 .a .a .r F T T,4622349677), (.cb3_012 .a .b .r,923492239144), (.aleqb .a .b .r F T F,133290829760), (.maxe01 .a .b .r F F,815132264425), (.cb3v01 .a .r .a F F,285123086327), (.cb3v01 .a .r .b F T,870686220282), (.cb3v01 .a .r .b T F,39138137451), (.he .a .r .r F F T,290509376755), (.cb3v01 .a .r .r T F,282816543430), (.aleqb .a .r .r F T T,647995307591), (.cb3v01 .a .r .r T T,2674039371325), (.q0Rv01 .a .a,78126787796), (.r01 .a .b,37470361643), (.q0Rv01 .a .r,62784657012)]
    | .b => [(.maxev0 .b .a .b T F T,311863070143), (.maxev0 .b .a .r T F F,665219395771), (.cb3u01 .b .b .a F T,177755907087), (.maxev0 .b .b .r F T T,199376138273), (.cb3u01 .b .r .a F F,268860832388), (.cb3u01 .b .r .a F T,699443977367), (.cb3u01 .b .r .b F F,52544976359), (.cb3u01 .b .r .b F T,56926986476), (.he .b .r .r F F T,87410691684), (.cb3u01 .b .r .r T F,514896602852), (.cb3u01 .b .r .r T T,2109496708079), (.q0Ru01 .b .b,75445503528), (.q0Ru01 .b .r,50034674837), (.fcutXR1A .b,2701820374)]
    | .r => [(.cb3u01 .r .r .a F T,974105185569), (.cb3v01 .r .r .a F T,392330509249), (.cb3u01 .r .r .b F T,260664005694), (.cb3v01 .r .r .b F T,1376543050038), (.he .r .r .r F F T,385703909169), (.cb3u01 .r .r .r F T,1420331100979), (.cb3v01 .r .r .r F T,1348728056011), (.he .r .r .r F T T,72656895358), (.cb3u01 .r .r .r T T,1133189486059), (.cb3v01 .r .r .r T T,1422363153742), (.q0Rv01 .r .r,4864385044), (.q0VAu0 .r .r T,64965882410), (.q0VBv0 .r .r T,83891424046), (.fcutXR1A .r,16128500394), (.fcutXR1B .r,14985200310)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_Q0_e_lt_1147_10000 : List (Term × ℤ) := termBuckets_Q0_e_lt_1147_10000.toList
private def psdBuckets_Q0_e_lt_1147_10000 : PsdBuckets where
  q0 := [(⟨27,70,4,(-63),18,7,(-96),5,60,199⟩, 20004930), (⟨69,(-81),22,120,(-102),(-73),(-41),30,1,(-134)⟩, 709341)]
  q1
    | .a => [(.cbv0, ⟨89,0,155,85,(-149),30⟩, 14468606), (.he, ⟨95,0,(-24),(-170),123,(-94)⟩, 660697), (.aleqb, ⟨(-114),0,86,128,(-24),(-159)⟩, 1880282), (.a0, ⟨(-193),0,(-12),(-34),103,116⟩, 823), (.maxeu0, ⟨86,0,(-163),31,75,(-148)⟩, 4833445), (.he, ⟨114,0,(-6),(-168),84,(-119)⟩, 8562014), (.a0, ⟨116,0,94,115,(-103),(-128)⟩, 3633), (.he, ⟨(-37),0,(-77),122,(-143),141⟩, 1581704), (.cbv0, ⟨132,0,125,61,(-158),26⟩, 559110), (.maxeu0, ⟨(-50),0,98,(-49),(-74),207⟩, 8935299), (.he, ⟨(-133),0,61,173,(-64),84⟩, 4980229), (.cbv0, ⟨112,0,132,70,(-158),50⟩, 4741209)]
    | .r => [(.a0, ⟨(-155),139,65,74,(-11),96⟩, 10224), (.a0, ⟨(-63),210,(-47),(-14),(-1),109⟩, 3151), (.he, ⟨120,22,(-101),(-104),24,161⟩, 907599), (.aleqb, ⟨(-50),114,120,(-176),10,(-37)⟩, 2851296), (.he, ⟨(-153),9,160,(-86),32,69⟩, 634856), (.cbu0, ⟨(-60),(-27),71,(-148),52,(-169)⟩, 186041), (.he, ⟨54,(-171),(-60),(-63),108,106⟩, 2317782), (.he, ⟨(-166),(-39),176,44,(-11),(-23)⟩, 11848160), (.a0, ⟨(-132),51,150,(-140),7,(-10)⟩, 10958), (.aleqb, ⟨(-100),(-69),25,96,37,(-191)⟩, 534293), (.cbu0, ⟨55,(-74),(-61),(-122),64,(-177)⟩, 2431632), (.cbv0, ⟨(-39),(-8),22,186,(-47),154⟩, 824386), (.he, ⟨(-3),70,42,91,(-92),(-198)⟩, 10434533), (.cbu0, ⟨11,54,(-24),170,(-57),163⟩, 11678689), (.cbv0, ⟨67,(-79),(-56),(-142),57,(-159)⟩, 4940836), (.cbu0, ⟨86,137,(-91),68,(-54),143⟩, 2273660), (.cbv0, ⟨11,177,(-23),42,(-56),160⟩, 16054855), (.aleqb, ⟨(-141),(-153),(-24),101,50,77⟩, 4443670), (.a0, ⟨(-13),169,(-90),126,(-17),98⟩, 13560), (.he, ⟨(-68),(-129),33,(-98),135,111⟩, 4977769), (.cbu0, ⟨(-103),(-44),150,157,(-44),32⟩, 375025)]
    | .b => [(.aleqb, ⟨(-140),(-4),13,0,(-94),184⟩, 681213), (.maxev0, ⟨(-204),0,123,0,60,(-48)⟩, 532238), (.cbu0, ⟨(-166),(-113),(-43),0,135,(-43)⟩, 7300649), (.aleqb, ⟨(-187),(-101),116,0,(-53),33⟩, 15788704), (.he, ⟨(-9),166,(-110),0,(-82),127⟩, 3368853), (.cbu0, ⟨155,74,96,0,(-151),33⟩, 3614100), (.aleqb, ⟨(-196),(-47),(-36),0,40,137⟩, 7260969), (.he, ⟨(-43),149,(-75),0,(-116),139⟩, 1840140), (.cbu0, ⟨159,91,67,0,(-147),55⟩, 6630137), (.maxev0, ⟨145,83,(-162),0,(-12),92⟩, 21702712), (.maxev0, ⟨(-14),(-171),96,0,(-82),130⟩, 651488), (.he, ⟨(-8),164,(-97),0,(-108),121⟩, 1505771), (.maxev0, ⟨75,112,(-132),0,68,(-148)⟩, 10296178)]
  q2
    | .a, .a, false => [(⟨0,0,0,0,100,(-106),(-106),0,(-54),109,109,(-60)⟩, 5776442), (⟨(-28),0,0,0,139,(-77),(-77),26,(-59),110,110,(-46)⟩, 5867665)]
    | .r, .r, true => [(⟨0,(-148),148,0,0,(-50),50,0,0,(-83),83,0⟩, 15973945), (⟨48,(-45),(-45),0,(-212),26,26,0,36,65,65,0⟩, 12695454), (⟨(-206),13,13,0,133,11,11,0,5,29,29,0⟩, 26038845), (⟨0,(-50),50,0,0,(-137),137,0,0,(-100),100,0⟩, 31567623), (⟨0,(-134),134,0,0,8,(-8),0,0,(-115),115,0⟩, 792566)]
    | .b, .a, false => [(⟨25,0,33,0,(-5),36,0,0,(-81),158,132,(-102)⟩, 21283319), (⟨20,0,14,0,(-16),4,0,0,(-62),184,130,(-84)⟩, 3501540), (⟨39,0,45,0,(-14),17,0,0,(-77),184,93,(-101)⟩, 1810196), (⟨33,0,46,0,(-49),(-86),0,0,61,(-168),(-88),98⟩, 14728784)]
    | .b, .a, true => [(⟨83,0,(-54),0,133,51,0,0,17,(-100),(-149),0⟩, 5976265), (⟨(-87),0,(-87),0,(-87),87,0,0,(-15),177,28,0⟩, 7772841), (⟨(-56),0,125,0,3,(-123),0,0,(-7),(-82),148,0⟩, 672689)]
    | .b, .b, false => [(⟨152,(-16),(-16),85,(-85),0,0,0,(-45),103,103,(-34)⟩, 4970832), (⟨97,(-111),(-111),7,2,0,0,0,(-53),107,107,(-55)⟩, 2172468)]
    | .r, .b, false => [(⟨14,(-11),6,92,(-112),0,84,0,(-22),84,121,108⟩, 68060981), (⟨1,54,104,(-135),(-28),0,39,0,(-10),56,47,(-152)⟩, 7385635), (⟨96,63,(-114),6,(-33),0,(-35),0,42,(-119),(-123),51⟩, 6237187), (⟨16,(-45),(-89),64,2,0,45,0,16,(-88),(-47),190⟩, 4611141)]
    | .r, .a, false => [(⟨67,0,(-47),0,(-31),(-83),(-66),141,9,(-69),(-48),128⟩, 8907478), (⟨81,0,(-34),0,(-1),(-41),(-88),(-5),42,(-143),(-137),66⟩, 1228053), (⟨113,0,(-63),0,(-43),(-22),0,(-102),34,(-78),(-118),(-110)⟩, 51796202), (⟨24,0,(-50),0,(-3),49,70,(-106),(-5),40,2,(-198)⟩, 3858749)]
    | .r, .r, false => [(⟨71,(-95),(-95),(-22),5,12,12,(-121),32,(-84),(-84),(-94)⟩, 16151292), (⟨32,(-3),(-3),(-100),49,(-85),(-85),(-65),37,(-96),(-96),(-104)⟩, 32336708), (⟨(-57),81,81,(-114),71,(-100),(-100),85,7,(-15),(-15),(-18)⟩, 13181064), (⟨151,(-44),(-44),57,(-114),8,8,(-116),14,(-42),(-42),(-47)⟩, 4026072)]
    | .r, .a, true => [(⟨54,0,(-123),0,(-63),(-17),(-94),0,(-3),146,(-100),0⟩, 5024265), (⟨41,0,155,0,(-4),(-64),57,0,(-3),(-149),84,0⟩, 36296016), (⟨42,0,(-90),0,(-56),3,(-128),0,(-6),151,(-102),0⟩, 7485541), (⟨3,0,156,0,14,(-50),65,0,7,(-150),93,0⟩, 28256458)]
    | .r, .b, true => [(⟨41,(-17),105,0,(-19),0,126,0,3,(-158),91,0⟩, 41926571), (⟨(-42),(-103),54,0,57,0,138,0,4,(-129),92,0⟩, 27736171)]
    | _, _, _ => []
private def psds_Q0_e_lt_1147_10000 : List (Psd × ℤ) := psdBuckets_Q0_e_lt_1147_10000.toList
private theorem valid_Q0_e_lt_1147_10000 : certAllowed cfg_Q0_e_lt_1147_10000 terms_Q0_e_lt_1147_10000 psds_Q0_e_lt_1147_10000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_Q0_e_lt_1147_10000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_Q0_e_lt_1147_10000 terms_Q0_e_lt_1147_10000 psds_Q0_e_lt_1147_10000) g)) = true := by
  rewrite [terms_Q0_e_lt_1147_10000, psds_Q0_e_lt_1147_10000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_Q0_ab_lt_5191_10000 : CertCfg := ⟨true, true, true, false⟩
private def tgt_Q0_ab_lt_5191_10000 : TgtKind := TgtKind.abGe 10000 5191
private def termBuckets_Q0_ab_lt_5191_10000 : TermColorBuckets where
  neutral := [(.target,1829900)]
  colors
    | .a => [(.aleqb .a .a .b F F T,312739608), (.aleqb .a .b .b F T F,7441475401), (.cb3v01 .a .r .a F F,64403086727), (.cb3v01 .a .r .a F T,173524043441), (.cb3v01 .a .r .b F F,161605985157), (.cb3v01 .a .r .b F T,376834524587), (.cb3v01 .a .r .b T F,152576913397), (.cb3v01 .a .r .b T T,74921856051), (.cb3v01 .a .r .r T T,80759956727), (.q0Rv01 .a .a,42008834438), (.r01 .a .b,976324324), (.q0Rv01 .a .r,15342725086), (.fcutXR1B .a,1427384344)]
    | .b => [(.cb3u01 .b .r .a F F,189575521950), (.cb3u01 .b .r .a F T,275474698556), (.cb3u01 .b .r .a T F,162431306106), (.cb3u01 .b .r .b F F,112995829914), (.cb3u01 .b .r .r T T,226978590096), (.q0Ru01 .b .b,34162930396), (.q0Ru01 .b .r,17619377874), (.hcutVU .b,253552309), (.fcutXR1A .b,5238494430), (.fcutXR1B .b,749698141)]
    | .r => [(.cb3u01 .r .r .a F T,219722838148), (.cb3v01 .r .r .a F T,139470330204), (.cb3v01 .r .r .b F F,19800807428), (.cb3u01 .r .r .b F T,36819582425), (.cb3v01 .r .r .b F T,308761485974), (.cb3u01 .r .r .r F T,33261585711), (.cb3v01 .r .r .r F T,94286077987), (.cb3u01 .r .r .r T T,182942235181), (.cb3v01 .r .r .r T T,218951919228), (.q0Ru01 .r .r,3228309670), (.q0Rv01 .r .r,7711434028), (.q0VAu0 .r .r T,6738145199), (.q0VBv0 .r .r T,3780454240), (.hcutUV .r,1231483654)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_Q0_ab_lt_5191_10000 : List (Term × ℤ) := termBuckets_Q0_ab_lt_5191_10000.toList
private def psdBuckets_Q0_ab_lt_5191_10000 : PsdBuckets where
  q0 := [(⟨34,(-22),(-45),101,(-52),(-15),(-114),157,(-24),87⟩, 251246), (⟨41,53,80,(-60),(-103),63,(-62),(-118),117,(-46)⟩, 2454992), (⟨(-26),(-12),(-28),32,96,(-28),(-31),110,(-70),179⟩, 132518), (⟨(-52),(-57),(-30),(-55),147,(-10),45,117,(-43),115⟩, 78798), (⟨16,65,52,(-27),(-143),37,(-7),(-116),77,(-117)⟩, 1152799)]
  q1
    | .r => [(.he, ⟨29,38,144,(-189),(-56),23⟩, 961389), (.he, ⟨35,(-99),185,42,(-95),(-81)⟩, 776106), (.aleqb, ⟨104,6,(-101),(-103),63,(-165)⟩, 2256113), (.cbu0, ⟨(-57),(-103),104,(-133),40,(-136)⟩, 2849156), (.cbv0, ⟨86,74,(-73),148,(-65),134⟩, 236738), (.he, ⟨20,25,(-8),(-57),(-18),240⟩, 175478), (.he, ⟨210,(-52),48,(-53),(-102),(-2)⟩, 1188789), (.aleqb, ⟨115,80,77,(-121),(-23),(-147)⟩, 452697), (.he, ⟨(-177),76,134,(-59),10,64⟩, 5194727), (.cbu0, ⟨(-24),49,9,182,(-57),152⟩, 69466), (.cbu0, ⟨(-46),112,(-29),156,(-34),146⟩, 5293360), (.aleqb, ⟨16,(-68),56,(-219),46,(-66)⟩, 712138), (.a0, ⟨(-59),172,(-62),95,(-10),129⟩, 1012), (.aleqb, ⟨(-48),(-87),83,195,(-87),12⟩, 2451926), (.he, ⟨(-102),102,91,(-47),9,(-176)⟩, 1656613), (.cbv0, ⟨(-129),124,70,114,(-30),109⟩, 9053109), (.a0, ⟨(-138),81,153,(-115),2,(-18)⟩, 13322), (.he, ⟨(-123),37,(-78),3,75,185⟩, 262248), (.cbv0, ⟨52,182,(-54),46,(-59),135⟩, 3231585), (.aleqb, ⟨202,(-58),(-10),(-55),(-58),(-108)⟩, 1046601), (.he, ⟨146,(-114),117,(-12),(-110),49⟩, 461024), (.he, ⟨(-211),(-6),112,21,52,(-46)⟩, 88711), (.cbu0, ⟨(-73),35,151,(-173),(-4),(-57)⟩, 439404), (.cbv0, ⟨(-38),172,(-8),80,(-46),152⟩, 422977)]
    | .a => [(.he, ⟨(-138),0,75,170,(-10),94⟩, 201781), (.cbv0, ⟨138,0,(-147),(-136),21,(-56)⟩, 104069), (.aleqb, ⟨(-28),0,(-99),(-122),122,(-149)⟩, 197499), (.aleqb, ⟨(-65),0,(-44),16,27,235⟩, 232570), (.aleqb, ⟨76,0,(-17),(-114),32,(-206)⟩, 4372221), (.cbv0, ⟨60,0,(-82),(-98),81,(-190)⟩, 3917263), (.he, ⟨171,0,(-89),(-134),(-30),(-81)⟩, 1662420), (.he, ⟨160,0,(-136),(-133),(-16),(-21)⟩, 5552919), (.cbv0, ⟨(-60),0,57,96,(-73),203⟩, 355915), (.maxeu0, ⟨(-58),0,(-86),221,28,44⟩, 103339)]
    | .b => [(.cbu0, ⟨(-30),1,38,0,(-89),229⟩, 130020), (.cbu0, ⟨86,106,(-46),0,(-92),183⟩, 85241), (.maxev0, ⟨144,126,(-160),0,12,6⟩, 9840043), (.aleqb, ⟨(-204),(-70),124,0,(-14),(-20)⟩, 4630916), (.cbu0, ⟨44,47,5,0,(-106),217⟩, 1667382), (.maxev0, ⟨167,(-129),(-48),0,11,(-124)⟩, 167540), (.aleqb, ⟨(-122),(-32),176,0,(-113),(-54)⟩, 796145), (.aleqb, ⟨99,101,(-175),0,91,61⟩, 1464479), (.cbu0, ⟨65,56,(-37),0,(-87),215⟩, 778436)]
  q2
    | .r, .r, true => [(⟨0,(-24),24,0,0,(-152),152,0,0,(-88),88,0⟩, 11860144), (⟨0,(-156),156,0,0,50,(-50),0,0,(-65),65,0⟩, 5066675), (⟨(-98),25,25,0,204,(-46),(-46),0,(-7),(-54),(-54),0⟩, 269263), (⟨215,(-19),(-19),0,(-80),(-23),(-23),0,(-7),(-63),(-63),0⟩, 7439880), (⟨(-123),(-44),(-44),0,202,10,10,0,0,(-36),(-36),0⟩, 4154664), (⟨0,151,(-151),0,0,(-89),89,0,0,20,(-20),0⟩, 7432336), (⟨(-102),14,14,0,(-127),79,79,0,0,107,107,0⟩, 2454256), (⟨0,(-138),138,0,0,(-68),68,0,0,(-87),87,0⟩, 18263323)]
    | .r, .a, false => [(⟨(-13),0,3,0,(-38),16,36,(-21),(-25),138,73,(-184)⟩, 1953923), (⟨64,0,(-27),0,(-89),(-111),55,143,1,(-17),10,116⟩, 1344462), (⟨(-19),0,60,0,(-44),(-60),83,(-5),(-30),110,134,(-122)⟩, 24651), (⟨(-81),0,106,0,(-31),(-56),55,99,(-13),66,120,94⟩, 18709116), (⟨(-92),0,105,0,(-15),4,32,(-45),(-24),137,138,(-34)⟩, 11973159)]
    | .b, .a, false => [(⟨76,0,(-2),0,7,(-38),0,0,28,(-148),(-161),80⟩, 4601892), (⟨19,0,12,0,26,0,0,0,32,(-160),(-151),109⟩, 7930744), (⟨(-14),0,(-66),0,22,1,0,0,46,(-90),(-136),170⟩, 3561259), (⟨(-44),0,54,0,18,(-58),0,0,(-19),(-16),209,(-98)⟩, 469886)]
    | .r, .a, true => [(⟨(-64),0,212,0,23,30,(-10),0,22,(-107),(-2),0⟩, 2259412), (⟨73,0,69,0,114,15,15,0,(-57),(-174),74,0⟩, 4097002), (⟨(-1),0,(-149),0,(-12),32,(-87),0,5,156,(-86),0⟩, 21851984), (⟨(-135),0,131,0,(-21),45,(-96),0,54,87,(-71),0⟩, 502878), (⟨(-58),0,(-3),0,(-42),113,(-120),0,5,153,(-83),0⟩, 457531)]
    | .r, .b, false => [(⟨(-16),(-22),38,22,(-99),0,108,0,(-24),134,141,2⟩, 10161110), (⟨54,99,(-51),(-149),(-34),0,14,0,(-7),45,(-4),(-147)⟩, 3300195), (⟨(-56),20,32,1,(-66),0,11,0,(-17),190,101,(-83)⟩, 2057368)]
    | .r, .r, false => [(⟨(-1),(-11),(-11),118,(-117),73,73,32,1,52,52,133⟩, 703348), (⟨54,(-91),(-91),9,(-23),(-28),(-28),(-155),50,(-62),(-62),(-81)⟩, 4837315), (⟨(-28),(-75),(-75),159,(-8),86,86,(-94),1,18,18,30⟩, 4931036), (⟨47,(-62),(-62),(-101),60,(-52),(-52),(-48),19,(-53),(-53),(-159)⟩, 5154101), (⟨131,(-81),(-81),68,(-91),40,40,(-115),6,(-22),(-22),(-45)⟩, 5200856), (⟨21,(-40),(-40),(-139),59,(-69),(-69),(-56),36,(-75),(-75),(-105)⟩, 5247432)]
    | .b, .a, true => [(⟨(-82),0,46,0,(-31),(-16),0,0,(-86),136,163,0⟩, 1750718), (⟨37,0,(-7),0,87,(-58),0,0,83,(-172),(-118),0⟩, 179358), (⟨(-32),0,(-78),0,(-89),47,0,0,(-44),188,90,0⟩, 1027467), (⟨(-53),0,53,0,(-81),(-57),0,0,(-49),97,188,0⟩, 1038423), (⟨(-71),0,60,0,(-39),(-19),0,0,(-48),223,(-4),0⟩, 732852), (⟨(-109),0,157,0,121,(-103),0,0,(-20),(-4),(-15),0⟩, 14722)]
    | .r, .b, true => [(⟨40,(-55),88,0,37,0,107,0,(-4),(-185),57,0⟩, 7309673), (⟨(-9),44,(-54),0,18,0,(-170),0,(-7),141,(-92),0⟩, 15237318), (⟨(-93),1,(-7),0,(-115),0,(-19),0,81,143,(-114),0⟩, 1988346)]
    | .a, .a, false => [(⟨126,0,0,0,(-77),(-15),(-15),(-82),19,(-127),(-127),(-29)⟩, 670471), (⟨0,0,0,0,0,127,(-127),0,0,123,(-123),0⟩, 786542)]
    | .b, .b, false => [(⟨(-50),29,29,(-61),104,0,0,0,20,(-147),(-147),(-11)⟩, 676456), (⟨(-79),51,51,(-36),60,0,0,0,33,(-125),(-125),119⟩, 698088)]
    | _, _, _ => []
private def psds_Q0_ab_lt_5191_10000 : List (Psd × ℤ) := psdBuckets_Q0_ab_lt_5191_10000.toList
private theorem valid_Q0_ab_lt_5191_10000 : certAllowed cfg_Q0_ab_lt_5191_10000 terms_Q0_ab_lt_5191_10000 psds_Q0_ab_lt_5191_10000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_Q0_ab_lt_5191_10000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_Q0_ab_lt_5191_10000 terms_Q0_ab_lt_5191_10000 psds_Q0_ab_lt_5191_10000) g)) = true := by
  rewrite [terms_Q0_ab_lt_5191_10000, psds_Q0_ab_lt_5191_10000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_Q0_a_gt_2395_10000 : CertCfg := ⟨true, true, true, false⟩
private def tgt_Q0_a_gt_2395_10000 : TgtKind := TgtKind.aLe 10000 2395
private def termBuckets_Q0_a_gt_2395_10000 : TermColorBuckets where
  neutral := [(.target,1639039)]
  colors
    | .a => [(.he .a .a .b F F T,5574119307), (.he .a .b .b F T F,64921738474), (.he .a .b .r T F T,65747941323), (.cb3v01 .a .r .b F T,47610671206), (.cb3v01 .a .r .r F T,498496094794), (.cb3v01 .a .r .r T T,146729100769), (.q0Rv01 .a .a,32885796092), (.r01 .a .b,466973283), (.q0Rv01 .a .r,10934897392), (.hcutVU .a,232917969)]
    | .b => [(.he .b .r .r F F T,5644006921), (.cb3u01 .b .r .r T T,58804260344), (.q0Ru01 .b .b,429141390), (.q0Ru01 .b .r,1122001092), (.hcutUV .b,441611003), (.fcutXR1A .b,8049177742), (.fcutXR1B .b,4585916456)]
    | .r => [(.cb3v01 .r .r .a F F,41421572167), (.cb3v01 .r .r .b F F,75627307490), (.cb3v01 .r .r .b F T,320970185797), (.he .r .r .r F F T,18648952126), (.cb3v01 .r .r .r F T,361869626750), (.cb3u01 .r .r .r T T,25529387010), (.cb3v01 .r .r .r T T,389152109144), (.q0Ru01 .r .r,368619799), (.q0Rv01 .r .r,5761957760), (.q0VBv0 .r .r T,25404232674)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_Q0_a_gt_2395_10000 : List (Term × ℤ) := termBuckets_Q0_a_gt_2395_10000.toList
private def psdBuckets_Q0_a_gt_2395_10000 : PsdBuckets where
  q0 := [(⟨75,(-138),(-42),38,(-39),6,(-95),108,49,99⟩, 78259), (⟨126,(-124),(-68),26,(-25),87,(-31),(-21),42,(-120)⟩, 605603), (⟨(-30),(-41),(-66),44,(-12),(-14),(-45),102,(-24),200⟩, 55156), (⟨(-114),120,121,7,(-39),(-54),8,(-53),15,(-113)⟩, 919148), (⟨63,2,23,19,(-10),17,23,(-71),4,(-227)⟩, 349364), (⟨36,(-78),52,77,(-93),(-1),(-102),63,69,(-137)⟩, 19184)]
  q1
    | .r => [(.he, ⟨(-131),205,38,(-40),(-10),11⟩, 270237), (.cbu0, ⟨94,110,96,127,(-107),(-71)⟩, 3904530), (.cbv0, ⟨94,(-159),(-45),(-39),37,(-154)⟩, 2504847), (.he, ⟨142,10,18,(-181),75,(-59)⟩, 436768), (.he, ⟨197,(-100),(-56),(-90),37,30⟩, 2656403), (.cbv0, ⟨(-130),(-47),(-87),(-88),89,143⟩, 4636217), (.cbv0, ⟨49,(-162),(-99),(-96),80,(-92)⟩, 2546978), (.a0, ⟨(-68),162,65,99,(-61),117⟩, 1839), (.he, ⟨(-53),183,51,97,(-120),0⟩, 8829286), (.aleqb, ⟨(-131),69,56,33,(-23),190⟩, 939557), (.aleqb, ⟨(-109),139,(-12),20,0,175⟩, 4288001), (.he, ⟨(-199),17,86,(-72),101,3⟩, 260338), (.cbu0, ⟨17,138,14,170,(-77),91⟩, 423723), (.he, ⟨(-24),(-181),(-61),148,(-45),(-38)⟩, 242309), (.cbv0, ⟨59,(-168),(-66),(-82),65,(-125)⟩, 2611877), (.a0, ⟨(-13),180,99,103,(-89),41⟩, 3581), (.cbu0, ⟨(-30),39,(-8),202,(-46),131⟩, 115458), (.he, ⟨(-171),130,124,13,(-14),17⟩, 1391743), (.cbv0, ⟨(-1),(-179),(-99),(-94),95,(-53)⟩, 1777591), (.aleqb, ⟨101,(-142),(-79),(-60),50,(-141)⟩, 687863), (.cbv0, ⟨80,(-166),(-30),(-49),39,(-154)⟩, 4154180)]
    | .b => [(.maxev0, ⟨(-29),(-27),(-196),0,150,2⟩, 254089), (.maxev0, ⟨(-16),3,(-205),0,115,84⟩, 2494058), (.maxev0, ⟨(-52),(-122),(-157),0,137,38⟩, 2713623), (.maxev0, ⟨192,72,(-127),0,(-47),47⟩, 297012), (.cbu0, ⟨117,182,27,0,(-118),33⟩, 164905), (.maxev0, ⟨(-177),(-139),15,0,85,66⟩, 101439), (.aleqb, ⟨172,58,2,0,(-10),(-171)⟩, 809041), (.he, ⟨43,(-213),(-6),0,107,(-63)⟩, 601820), (.maxev0, ⟨(-144),(-159),118,0,34,(-38)⟩, 130978), (.he, ⟨(-83),(-179),(-10),0,148,41⟩, 699193), (.maxev0, ⟨(-61),(-15),217,0,(-89),(-58)⟩, 38543)]
    | .a => [(.he, ⟨97,0,(-133),(-145),118,16⟩, 3482328), (.aleqb, ⟨25,0,(-25),(-107),83,(-207)⟩, 93389), (.he, ⟨36,0,(-25),(-198),(-76),124⟩, 927374), (.he, ⟨10,0,73,66,(-209),96⟩, 117369), (.he, ⟨128,0,(-97),(-179),61,(-33)⟩, 2190978), (.cbv0, ⟨(-124),0,(-107),(-100),114,113⟩, 450030), (.cbv0, ⟨70,0,142,137,(-117),(-71)⟩, 1466946), (.he, ⟨33,0,(-77),(-187),133,(-53)⟩, 1392241), (.maxeu0, ⟨(-44),0,9,(-180),2,168⟩, 249441), (.aleqb, ⟨(-85),0,10,56,(-33),226⟩, 449381), (.aleqb, ⟨(-101),0,7,70,(-24),216⟩, 349548), (.he, ⟨11,0,(-33),(-138),(-66),195⟩, 628961), (.cbv0, ⟨79,0,137,137,(-130),(-42)⟩, 8709964)]
  q2
    | .a, .a, false => [(⟨0,0,0,0,0,(-4),4,0,0,(-177),177,0⟩, 2239710), (⟨0,0,0,0,0,43,(-43),0,0,171,(-171),0⟩, 1462976), (⟨97,0,0,0,(-28),14,14,(-63),27,(-154),(-154),(-8)⟩, 173826), (⟨114,0,0,0,(-51),(-24),(-24),(-87),22,(-136),(-136),30⟩, 301558), (⟨111,0,0,0,(-64),(-12),(-12),(-68),29,(-140),(-140),34⟩, 314729), (⟨113,0,0,0,(-46),2,2,(-58),11,(-142),(-142),62⟩, 874482)]
    | .r, .r, true => [(⟨0,141,(-141),0,0,47,(-47),0,0,96,(-96),0⟩, 1304265), (⟨0,150,(-150),0,0,(-5),5,0,0,94,(-94),0⟩, 17257957), (⟨188,1,1,0,(-50),(-47),(-47),0,13,(-100),(-100),0⟩, 3818246), (⟨(-182),50,50,0,132,16,16,0,(-26),52,52,0⟩, 789185), (⟨0,163,(-163),0,0,5,(-5),0,0,69,(-69),0⟩, 590421), (⟨(-164),(-34),(-34),0,(-31),(-46),(-46),0,49,114,114,0⟩, 1920711)]
    | .b, .a, true => [(⟨50,0,(-62),0,(-57),98,0,0,(-44),180,(-94),0⟩, 38474), (⟨(-48),0,78,0,34,24,0,0,(-145),132,119,0⟩, 719994), (⟨32,0,53,0,(-11),(-143),0,0,106,(-160),(-34),0⟩, 65451), (⟨(-83),0,27,0,(-10),28,0,0,(-92),205,61,0⟩, 24352), (⟨(-4),0,(-38),0,14,52,0,0,(-40),197,(-132),0⟩, 478121), (⟨67,0,119,0,(-85),(-1),0,0,(-114),58,142,0⟩, 216757), (⟨(-60),0,104,0,45,(-95),0,0,22,(-163),99,0⟩, 524602)]
    | .r, .a, false => [(⟨62,0,(-75),0,(-1),28,(-2),5,12,(-88),(-114),177⟩, 503196), (⟨106,0,(-94),0,(-13),5,(-29),(-95),23,(-62),(-137),(-96)⟩, 2873356), (⟨(-113),0,39,0,(-1),(-7),(-3),(-12),(-9),163,129,(-68)⟩, 9542933), (⟨116,0,(-112),0,(-36),(-47),(-19),(-59),40,(-94),(-138),(-2)⟩, 8365943), (⟨(-48),0,45,0,(-39),(-32),(-4),(-18),1,106,112,(-178)⟩, 2725673), (⟨29,0,(-82),0,(-16),(-23),(-4),(-85),12,68,(-18),(-204)⟩, 1652935), (⟨115,0,(-153),0,(-69),(-39),29,(-48),23,(-5),(-104),(-71)⟩, 105846)]
    | .r, .b, true => [(⟨(-45),(-125),105,0,13,0,54,0,5,(-85),154,0⟩, 989682), (⟨23,72,(-142),0,(-64),0,(-67),0,29,126,(-106),0⟩, 6453576), (⟨(-56),112,(-4),0,35,0,(-113),0,(-46),149,(-93),0⟩, 523687), (⟨69,48,(-142),0,(-27),0,(-37),0,30,66,(-167),0⟩, 1965647), (⟨(-1),104,(-24),0,39,0,(-112),0,(-27),107,(-158),0⟩, 756136)]
    | .r, .b, false => [(⟨(-6),68,56,(-159),14,0,(-91),0,24,12,(-48),(-134)⟩, 156810), (⟨29,93,52,(-137),11,0,(-27),0,(-12),35,(-54),(-162)⟩, 842380), (⟨(-16),19,96,(-78),40,0,(-124),0,5,36,(-6),(-168)⟩, 97052), (⟨76,52,(-78),(-133),(-14),0,(-24),0,47,(-84),(-120),(-75)⟩, 3531424), (⟨74,(-14),(-153),47,(-63),0,45,0,36,(-77),(-48),125⟩, 827223), (⟨(-18),81,18,34,(-88),0,45,0,(-39),180,96,(-37)⟩, 283253)]
    | .r, .r, false => [(⟨(-56),24,24,169,(-8),35,35,12,(-31),79,79,117⟩, 4639246), (⟨(-110),59,59,(-83),7,22,22,1,13,4,4,188⟩, 497832), (⟨(-29),96,96,(-191),15,(-27),(-27),17,8,(-41),(-41),38⟩, 1584947), (⟨(-54),(-42),(-42),176,32,57,57,22,(-36),86,86,28⟩, 5598407)]
    | .r, .a, true => [(⟨42,0,(-139),0,(-40),15,21,0,(-8),131,(-148),0⟩, 573317), (⟨(-52),0,131,0,(-2),1,18,0,3,(-112),172,0⟩, 15719648), (⟨51,0,(-135),0,(-36),(-24),(-24),0,25,94,(-172),0⟩, 5853613), (⟨(-69),0,129,0,45,9,6,0,(-5),(-103),168,0⟩, 2000532)]
    | .b, .a, false => [(⟨18,0,16,0,17,67,0,0,(-49),120,39,(-197)⟩, 248790), (⟨44,0,22,0,(-31),(-63),0,0,34,(-162),(-52),158⟩, 382714), (⟨(-13),0,48,0,8,9,0,0,(-44),127,101,(-177)⟩, 1381685), (⟨25,0,(-28),0,(-12),(-70),0,0,59,(-156),(-86),144⟩, 1966808)]
    | .b, .b, false => [(⟨(-35),9,9,(-166),43,0,0,0,72,(-114),(-114),(-24)⟩, 128018)]
    | _, _, _ => []
private def psds_Q0_a_gt_2395_10000 : List (Psd × ℤ) := psdBuckets_Q0_a_gt_2395_10000.toList
private theorem valid_Q0_a_gt_2395_10000 : certAllowed cfg_Q0_a_gt_2395_10000 terms_Q0_a_gt_2395_10000 psds_Q0_a_gt_2395_10000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_Q0_a_gt_2395_10000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_Q0_a_gt_2395_10000 terms_Q0_a_gt_2395_10000 psds_Q0_a_gt_2395_10000) g)) = true := by
  rewrite [terms_Q0_a_gt_2395_10000, psds_Q0_a_gt_2395_10000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_Q0_a_lt_2596_10000 : CertCfg := ⟨true, true, true, false⟩
private def tgt_Q0_a_lt_2596_10000 : TgtKind := TgtKind.aGe 10000 2596
private def termBuckets_Q0_a_lt_2596_10000 : TermColorBuckets where
  neutral := [(.target,1088669)]
  colors
    | .a => [(.aleqb .a .a .b F F T,22229508156), (.aleqb .a .a .r F F T,142660805515), (.aleqb .a .b .b F T F,12825786297), (.aleqb .a .b .r F F T,24749348394), (.aleqb .a .b .r F T F,62325383267), (.aleqb .a .b .r F T T,29707941974), (.aleqb .a .b .r T T F,97592226477), (.cb3v01 .a .r .a F F,8977162153), (.cb3v01 .a .r .a F T,53611641777), (.cb3v01 .a .r .b F F,58047730571), (.cb3v01 .a .r .b F T,98522797859), (.cb3v01 .a .r .b T F,64273033171), (.aleqb .a .r .r F F F,12298049675), (.aleqb .a .r .r F T T,52423691653), (.cb3v01 .a .r .r T T,42238812671), (.aleqb .a .r .r T T F,51277988330), (.q0Rv01 .a .a,10485068579), (.r01 .a .b,287504429), (.q0Rv01 .a .r,5085597713), (.fcutXR1A .a,881447040)]
    | .b => [(.aleqb .b .b .r F F F,24126444029), (.cb3u01 .b .r .a F F,90197412097), (.cb3u01 .b .r .a F T,76950688901), (.cb3u01 .b .r .a T F,74658744088), (.cb3u01 .b .r .b F T,15223662504), (.aleqb .b .r .r F T F,19029132992), (.cb3u01 .b .r .r T T,54354030728), (.q0Ru01 .b .b,12673946670), (.q0Ru01 .b .r,4444440109), (.hcutUV .b,31985352), (.fcutXR1A .b,472980001), (.fcutXR1B .b,900368183)]
    | .r => [(.cb3u01 .r .r .a F T,65879258404), (.cb3v01 .r .r .a F T,62467668231), (.cb3u01 .r .r .b F T,52757809339), (.cb3v01 .r .r .b F T,44109093296), (.aleqb .r .r .r F F T,27033204314), (.cb3u01 .r .r .r F T,6515011012), (.cb3v01 .r .r .r F T,35831010926), (.aleqb .r .r .r F T T,54450719072), (.cb3u01 .r .r .r T T,56541215835), (.cb3v01 .r .r .r T T,71347511248), (.q0Ru01 .r .r,1206634636), (.q0Rv01 .r .r,2148641258), (.q0VAu0 .r .r T,1764561162), (.q0VBv0 .r .r T,1466872259), (.hcutUV .r,390638664)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_Q0_a_lt_2596_10000 : List (Term × ℤ) := termBuckets_Q0_a_lt_2596_10000.toList
private def psdBuckets_Q0_a_lt_2596_10000 : PsdBuckets where
  q0 := [(⟨27,22,24,(-18),(-48),23,(-32),(-42),46,(-12)⟩, 5190325), (⟨15,5,22,(-31),(-32),16,14,(-53),36,(-53)⟩, 2028901), (⟨14,5,21,12,(-57),13,(-16),(-29),27,(-63)⟩, 530624)]
  q1
    | .r => [(.he, ⟨(-52),51,48,(-49),2,(-1)⟩, 16659380), (.cbv0, ⟨(-63),69,(-3),17,11,27⟩, 277), (.he, ⟨5,(-6),(-69),66,20,(-22)⟩, 3346512), (.cbu0, ⟨26,(-8),(-77),56,15,2⟩, 871085), (.he, ⟨28,(-7),(-6),22,(-8),(-93)⟩, 821853), (.cbu0, ⟨13,(-65),7,(-50),18,(-52)⟩, 1009439), (.aleqb, ⟨18,(-1),13,69,(-69),8⟩, 667400), (.aleqb, ⟨16,(-5),65,(-74),4,(-1)⟩, 7186777), (.he, ⟨12,(-64),31,1,(-11),69⟩, 949321), (.cbv0, ⟨57,(-42),(-28),(-46),8,(-46)⟩, 4841731), (.he, ⟨(-37),(-10),(-48),2,39,69⟩, 1637370), (.he, ⟨(-68),42,(-33),20,36,27⟩, 3445202), (.cbu0, ⟨7,13,(-27),84,(-14),43⟩, 18161142), (.aleqb, ⟨2,19,(-25),65,(-42),55⟩, 11536495), (.a0, ⟨37,26,(-68),46,(-3),34⟩, 4210), (.a0, ⟨52,(-53),(-50),43,1,(-5)⟩, 11210), (.he, ⟨32,6,74,(-36),(-47),1⟩, 740081), (.cbv0, ⟨27,(-70),(-13),(-31),19,(-54)⟩, 16913314), (.a0, ⟨30,(-58),23,(-52),3,(-50)⟩, 865)]
    | .b => [(.aleqb, ⟨10,65,57,0,(-43),(-22)⟩, 889194), (.aleqb, ⟨(-68),(-17),(-63),0,34,0⟩, 3091624), (.aleqb, ⟨(-62),(-10),65,0,(-20),(-37)⟩, 7043598), (.cbu0, ⟨13,9,(-27),0,39,(-86)⟩, 535104), (.he, ⟨41,2,44,0,(-37),(-71)⟩, 431508), (.aleqb, ⟨52,28,54,0,(-49),(-35)⟩, 1544349), (.aleqb, ⟨21,22,(-41),0,(-63),59⟩, 3006526), (.maxev0, ⟨58,57,(-58),0,0,(-1)⟩, 10862959), (.maxev0, ⟨61,(-77),(-8),0,(-14),7⟩, 233197), (.aleqb, ⟨41,22,(-64),0,(-46),39⟩, 1602403), (.cbu0, ⟨4,2,22,0,(-45),86⟩, 4157913), (.maxev0, ⟨41,(-69),(-28),0,(-9),51⟩, 78735)]
    | .a => [(.aleqb, ⟨17,0,(-20),(-91),15,(-28)⟩, 1117343), (.maxeu0, ⟨36,0,(-36),75,(-6),(-43)⟩, 360452), (.he, ⟨49,0,30,(-2),(-35),(-73)⟩, 331693), (.cbv0, ⟨(-45),0,37,36,27,(-68)⟩, 838047), (.cbv0, ⟨27,0,(-34),(-35),30,(-78)⟩, 4511142), (.a0, ⟨58,0,(-58),(-57),0,(-1)⟩, 2047), (.he, ⟨(-61),0,56,55,3,5⟩, 8805063), (.cbv0, ⟨(-8),0,0,(-10),38,(-92)⟩, 1924761), (.maxeu0, ⟨(-22),0,56,(-79),(-3),12⟩, 573034)]
  q2
    | .r, .r, true => [(⟨(-59),30,30,0,57,(-28),(-28),0,(-1),2,2,0⟩, 11707072), (⟨0,(-39),39,0,0,(-43),43,0,0,(-40),40,0⟩, 29482990), (⟨0,(-52),52,0,0,47,(-47),0,0,(-6),6,0⟩, 34664871), (⟨0,(-63),63,0,0,(-16),16,0,0,(-28),28,0⟩, 16562686), (⟨0,0,0,0,0,67,(-67),0,0,24,(-24),0⟩, 18652781), (⟨38,(-4),(-4),0,57,(-11),(-11),0,(-7),(-50),(-50),0⟩, 3702678), (⟨68,(-24),(-24),0,20,10,10,0,(-8),(-42),(-42),0⟩, 4518409)]
    | .b, .a, true => [(⟨(-53),0,38,0,28,(-43),0,0,(-4),(-2),56,0⟩, 305799), (⟨35,0,(-35),0,(-51),51,0,0,(-16),(-7),45,0⟩, 15902), (⟨26,0,(-1),0,36,(-12),0,0,24,(-67),(-53),0⟩, 4232669), (⟨51,0,(-38),0,(-23),41,0,0,20,(-52),(-25),0⟩, 1265353)]
    | .r, .a, true => [(⟨22,0,(-58),0,(-17),3,(-21),0,5,42,(-61),0⟩, 4125207), (⟨(-12),0,(-34),0,(-1),12,(-56),0,7,64,(-35),0⟩, 45118728), (⟨(-34),0,(-12),0,(-51),9,(-12),0,29,57,(-42),0⟩, 650293), (⟨16,0,(-56),0,(-21),16,(-35),0,(-14),66,(-1),0⟩, 5753211)]
    | .a, .a, false => [(⟨0,0,0,0,0,(-47),47,0,0,(-53),53,0⟩, 705626), (⟨(-27),0,0,0,15,(-25),(-25),13,(-13),61,61,(-7)⟩, 1332332)]
    | .r, .a, false => [(⟨(-23),0,13,0,(-20),(-3),11,2,(-11),73,49,(-29)⟩, 8855468), (⟨(-36),0,47,0,(-16),(-13),18,21,(-5),45,55,(-15)⟩, 1619836), (⟨(-35),0,48,0,9,(-10),1,24,1,(-10),25,71⟩, 2372811), (⟨19,0,(-5),0,(-21),(-34),13,55,4,(-28),(-8),63⟩, 8266992), (⟨(-32),0,41,0,(-17),(-19),20,26,(-8),45,52,27⟩, 27182299)]
    | .b, .a, false => [(⟨24,0,(-20),0,(-6),10,0,0,13,(-17),(-84),37⟩, 1118335), (⟨(-17),0,11,0,(-5),10,0,0,(-14),47,65,(-53)⟩, 9446096), (⟨(-10),0,0,0,(-8),(-2),0,0,(-13),57,64,(-48)⟩, 18933461)]
    | .r, .r, false => [(⟨0,37,37,26,11,22,22,45,(-35),31,31,20⟩, 1080030), (⟨34,(-29),(-29),36,(-52),35,35,(-19),3,4,4,19⟩, 15327562), (⟨34,(-31),(-31),(-34),2,(-12),(-12),(-40),12,(-29),(-29),(-45)⟩, 22219286), (⟨(-18),17,17,37,(-28),32,32,18,(-8),23,23,59⟩, 8803982), (⟨49,(-41),(-41),9,(-21),19,19,(-43),2,(-13),(-13),(-29)⟩, 5735345)]
    | .r, .b, true => [(⟨(-34),9,(-23),0,(-44),0,(-7),0,27,64,(-37),0⟩, 6197306), (⟨(-25),0,(-34),0,(-15),0,(-45),0,12,73,(-23),0⟩, 2081223), (⟨7,(-35),52,0,15,0,14,0,2,(-65),36,0⟩, 14890993), (⟨8,12,(-32),0,44,0,(-59),0,(-36),36,27,0⟩, 2040969), (⟨20,(-5),28,0,(-15),0,58,0,0,(-60),39,0⟩, 23263975)]
    | .r, .b, false => [(⟨8,8,(-15),(-3),40,0,(-42),0,9,(-55),(-56),(-4)⟩, 27502455), (⟨(-7),(-21),1,36,(-16),0,26,0,1,(-6),15,84⟩, 16630020)]
    | .b, .b, false => [(⟨(-10),24,24,(-19),22,0,0,0,18,(-61),(-61),11⟩, 730418), (⟨(-18),26,26,(-21),15,0,0,0,16,(-53),(-53),42⟩, 186240)]
    | _, _, _ => []
private def psds_Q0_a_lt_2596_10000 : List (Psd × ℤ) := psdBuckets_Q0_a_lt_2596_10000.toList
private theorem valid_Q0_a_lt_2596_10000 : certAllowed cfg_Q0_a_lt_2596_10000 terms_Q0_a_lt_2596_10000 psds_Q0_a_lt_2596_10000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_Q0_a_lt_2596_10000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_Q0_a_lt_2596_10000 terms_Q0_a_lt_2596_10000 psds_Q0_a_lt_2596_10000) g)) = true := by
  rewrite [terms_Q0_a_lt_2596_10000, psds_Q0_a_lt_2596_10000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_Q0_b_lt_2632_10000 : CertCfg := ⟨true, true, true, false⟩
private def tgt_Q0_b_lt_2632_10000 : TgtKind := TgtKind.bGe 10000 2632
private def termBuckets_Q0_b_lt_2632_10000 : TermColorBuckets where
  neutral := [(.target,31669)]
  colors
    | .a => [(.cb3v01 .a .r .b F F,2264933678), (.cb3v01 .a .r .b F T,7840764630), (.cb3v01 .a .r .b T F,3578034362), (.cb3v01 .a .r .b T T,1954522000), (.cb3v01 .a .r .r F T,1052179047), (.cb3v01 .a .r .r T T,673748037), (.q0Rv01 .a .a,464154022), (.r01 .a .b,14732749), (.q0Rv01 .a .r,345236178)]
    | .b => [(.cb3u01 .b .r .a F F,375202880), (.cb3u01 .b .r .r T T,3946600348), (.q0Ru01 .b .b,84772975), (.q0Ru01 .b .r,52510347), (.hcutUV .b,2615912), (.hcutVU .b,22942606), (.fcutXR1A .b,149283330)]
    | .r => [(.cb3v01 .r .r .a F T,2081406771), (.cb3v01 .r .r .b F F,2207157116), (.cb3v01 .r .r .b F T,10776410142), (.he .r .r .r F F T,340580645), (.cb3u01 .r .r .r T T,207043387), (.cb3v01 .r .r .r T T,6279772394), (.q0Ru01 .r .r,4312769), (.q0Rv01 .r .r,251882829), (.q0VBv0 .r .r T,134052751), (.hcutVU .r,1092053), (.fcutXR1A .r,5453651), (.fcutXR1B .r,16479728)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_Q0_b_lt_2632_10000 : List (Term × ℤ) := termBuckets_Q0_b_lt_2632_10000.toList
private def psdBuckets_Q0_b_lt_2632_10000 : PsdBuckets where
  q0 := [(⟨16,(-7),8,15,(-38),21,3,(-50),14,(-70)⟩, 76065), (⟨10,20,(-26),5,11,(-26),(-15),55,(-22),65⟩, 1247), (⟨76,(-43),(-31),(-1),(-15),11,(-7),26,(-2),17⟩, 42666), (⟨53,(-14),(-7),(-15),(-19),8,7,(-36),26,(-66)⟩, 10026), (⟨(-63),24,0,2,51,(-15),8,14,(-23),43⟩, 15407), (⟨(-67),12,13,17,47,(-6),(-8),26,(-23),37⟩, 84256)]
  q1
    | .a => [(.aleqb, ⟨33,0,1,(-91),7,(-25)⟩, 12132), (.aleqb, ⟨(-36),0,4,60,(-17),69⟩, 45905), (.cbv0, ⟨(-11),0,54,50,(-45),50⟩, 282307), (.he, ⟨(-66),0,29,54,6,43⟩, 130307), (.maxeu0, ⟨17,0,5,(-94),(-5),29⟩, 46792), (.he, ⟨71,0,(-18),(-28),(-38),(-50)⟩, 54122), (.cbv0, ⟨9,0,41,45,(-53),59⟩, 154462), (.cbv0, ⟨15,0,27,29,(-52),74⟩, 32564), (.aleqb, ⟨(-39),0,16,89,(-1),(-19)⟩, 13881), (.he, ⟨(-59),0,(-3),6,47,65⟩, 131457), (.cbv0, ⟨(-10),0,43,43,(-44),65⟩, 102803)]
    | .r => [(.aleqb, ⟨23,1,15,(-59),6,(-76)⟩, 72969), (.he, ⟨26,(-50),(-33),(-34),38,57⟩, 76998), (.he, ⟨(-53),82,14,12,(-11),(-1)⟩, 190546), (.cbv0, ⟨19,(-73),(-26),(-39),27,(-37)⟩, 768236), (.he, ⟨71,20,(-47),3,(-15),(-45)⟩, 73761), (.cbu0, ⟨(-14),63,5,50,(-23),52⟩, 97609), (.aleqb, ⟨40,(-32),(-27),(-21),17,(-77)⟩, 88685), (.he, ⟨70,(-32),(-58),1,7,25⟩, 8170), (.aleqb, ⟨(-34),76,38,(-9),(-17),35⟩, 99697), (.he, ⟨(-22),(-61),47,(-38),18,43⟩, 10508), (.he, ⟨(-49),(-19),32,(-27),26,69⟩, 63568), (.cbu0, ⟨(-21),65,3,51,(-19),49⟩, 75984), (.he, ⟨(-21),71,15,(-4),(-16),(-63)⟩, 4465), (.cbv0, ⟨11,(-78),(-25),(-32),29,(-36)⟩, 660152), (.he, ⟨50,(-64),(-53),17,19,(-4)⟩, 9664), (.he, ⟨(-72),17,61,11,(-7),24⟩, 71719), (.aleqb, ⟨3,51,25,16,(-34),73⟩, 117256), (.he, ⟨61,(-77),(-15),0,(-3),9⟩, 225764), (.cbu0, ⟨(-23),(-45),37,(-65),18,(-39)⟩, 83662), (.cbv0, ⟨7,75,5,50,(-29),30⟩, 53523)]
    | .b => [(.he, ⟨38,(-36),(-52),0,62,27⟩, 8087), (.he, ⟨(-14),29,48,0,(-68),(-45)⟩, 34249), (.cbu0, ⟨49,57,3,0,(-51),42⟩, 8761), (.maxev0, ⟨(-43),(-57),62,0,(-22),23⟩, 211537), (.he, ⟨53,(-27),25,0,(-31),(-70)⟩, 6298), (.maxev0, ⟨(-65),(-24),51,0,(-17),48⟩, 25268), (.maxev0, ⟨55,37,(-62),0,22,(-36)⟩, 13216), (.he, ⟨14,(-2),(-58),0,61,53⟩, 11056), (.cbu0, ⟨43,60,(-6),0,(-44),51⟩, 113459)]
  q2
    | .b, .b, false => [(⟨31,(-33),(-33),18,(-22),0,0,0,(-19),52,52,(-16)⟩, 753)]
    | .r, .a, false => [(⟨(-37),0,28,0,0,(-7),12,3,(-14),74,44,(-8)⟩, 131929), (⟨(-51),0,24,0,2,12,4,30,(-6),48,39,44⟩, 324177), (⟨24,0,23,0,0,(-9),(-8),(-8),11,(-78),(-27),42⟩, 166134), (⟨59,0,(-23),0,(-17),(-16),(-6),(-8),4,(-48),(-52),15⟩, 391406), (⟨(-44),0,8,0,15,25,4,(-6),(-15),76,30,(-13)⟩, 793942), (⟨(-4),0,9,0,20,10,(-8),10,11,(-67),(-21),65⟩, 250526), (⟨(-10),0,1,0,0,(-3),3,(-21),(-7),50,24,(-80)⟩, 141363), (⟨(-49),0,31,0,6,0,15,17,(-8),41,50,42⟩, 867187), (⟨(-54),0,42,0,22,19,1,(-1),(-11),45,47,(-4)⟩, 154734)]
    | .a, .a, false => [(⟨0,0,0,0,0,(-28),28,0,0,(-65),65,0⟩, 139020), (⟨12,0,0,0,(-9),27,27,(-2),24,(-62),(-62),0⟩, 27361), (⟨40,0,0,0,(-29),(-2),(-2),(-27),19,(-56),(-56),(-11)⟩, 248804)]
    | .r, .b, true => [(⟨(-27),(-25),57,0,(-33),0,56,0,16,(-21),21,0⟩, 17778), (⟨19,(-23),33,0,7,0,49,0,(-1),(-68),30,0⟩, 39479), (⟨(-17),(-38),36,0,21,0,44,0,(-4),(-51),45,0⟩, 373713), (⟨(-9),(-44),40,0,34,0,25,0,(-7),(-54),41,0⟩, 145632), (⟨(-24),8,(-18),0,24,0,(-27),0,(-33),38,72,0⟩, 4090), (⟨0,35,(-30),0,(-25),0,(-41),0,7,60,(-44),0⟩, 1362901)]
    | .b, .a, true => [(⟨6,0,(-48),0,29,35,0,0,29,(-47),(-51),0⟩, 39393), (⟨(-30),0,3,0,(-4),(-3),0,0,(-11),91,(-26),0⟩, 22168), (⟨(-36),0,77,0,31,(-39),0,0,(-14),(-9),(-2),0⟩, 4924), (⟨(-58),0,22,0,66,7,0,0,(-5),5,(-41),0⟩, 13090), (⟨0,0,12,0,(-49),(-6),0,0,(-24),61,56,0⟩, 241773), (⟨(-27),0,(-60),0,18,39,0,0,9,47,(-38),0⟩, 177950)]
    | .r, .b, false => [(⟨(-40),(-20),55,(-8),29,0,(-15),0,(-8),22,33,(-46)⟩, 71181), (⟨(-14),(-20),17,54,(-28),0,33,0,(-5),20,44,45⟩, 644185), (⟨43,19,(-48),(-37),(-24),0,21,0,16,(-42),(-33),2⟩, 97598), (⟨31,(-2),(-42),38,(-29),0,39,0,1,(-24),0,54⟩, 23994), (⟨43,25,(-47),(-39),(-8),0,(-7),0,12,(-33),(-48),(-12)⟩, 1038464), (⟨10,(-29),(-33),46,(-18),0,22,0,14,(-34),(-4),61⟩, 61101), (⟨(-14),(-27),(-13),64,2,0,14,0,(-3),(-6),11,66⟩, 87405)]
    | .r, .r, true => [(⟨0,(-63),63,0,0,(-3),3,0,0,(-33),33,0⟩, 1799792), (⟨79,13,13,0,(-39),(-13),(-13),0,(-2),(-28),(-28),0⟩, 281969), (⟨69,(-7),(-7),0,13,15,15,0,(-12),(-47),(-47),0⟩, 152216), (⟨(-29),(-14),(-14),0,(-62),12,12,0,11,47,47,0⟩, 75151), (⟨75,(-6),(-6),0,(-64),4,4,0,1,(-10),(-10),0⟩, 79406)]
    | .r, .a, true => [(⟨19,0,(-49),0,(-31),(-18),(-5),0,(-1),66,(-39),0⟩, 201619), (⟨26,0,(-60),0,(-8),6,(-19),0,(-3),47,(-54),0⟩, 646831), (⟨(-57),0,(-20),0,40,60,(-2),0,(-7),27,22,0⟩, 100072), (⟨(-20),0,(-60),0,17,19,(-10),0,0,62,(-36),0⟩, 2318733), (⟨48,0,(-29),0,(-34),(-45),(-4),0,11,13,(-58),0⟩, 380674), (⟨11,0,59,0,3,(-23),10,0,9,(-73),19,0⟩, 157619)]
    | .r, .r, false => [(⟨26,(-2),(-2),(-51),9,(-25),(-25),(-25),11,(-34),(-34),(-49)⟩, 517564), (⟨42,(-36),(-36),57,(-13),10,10,(-25),(-1),(-11),(-11),(-35)⟩, 433924), (⟨(-43),15,15,17,12,22,22,33,(-15),37,37,47⟩, 706017), (⟨6,(-33),(-33),79,(-8),24,24,(-4),(-5),9,9,9⟩, 343851)]
    | .b, .a, false => [(⟨(-11),0,5,0,(-3),13,0,0,(-18),63,50,(-54)⟩, 608133), (⟨14,0,(-22),0,4,0,0,0,18,(-54),(-61),47⟩, 167271), (⟨21,0,0,0,(-2),(-14),0,0,18,(-74),(-44),42⟩, 192284), (⟨15,0,(-28),0,9,(-18),0,0,13,(-31),(-62),60⟩, 14987)]
    | _, _, _ => []
private def psds_Q0_b_lt_2632_10000 : List (Psd × ℤ) := psdBuckets_Q0_b_lt_2632_10000.toList
private theorem valid_Q0_b_lt_2632_10000 : certAllowed cfg_Q0_b_lt_2632_10000 terms_Q0_b_lt_2632_10000 psds_Q0_b_lt_2632_10000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_Q0_b_lt_2632_10000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_Q0_b_lt_2632_10000 terms_Q0_b_lt_2632_10000 psds_Q0_b_lt_2632_10000) g)) = true := by
  rewrite [terms_Q0_b_lt_2632_10000, psds_Q0_b_lt_2632_10000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_Q0_eR_gt_1744_100000 : CertCfg := ⟨true, true, true, false⟩
private def tgt_Q0_eR_gt_1744_100000 : TgtKind := TgtKind.eRLe 100000 3488
private def termBuckets_Q0_eR_gt_1744_100000 : TermColorBuckets where
  neutral := [(.target,30263)]
  colors
    | .a => [(.aleqb .a .a .b F F T,1132314065), (.aleqb .a .b .r F T F,4928119799), (.cb3v01 .a .r .a F F,263718967), (.cb3v01 .a .r .a F T,26003049814), (.cb3v01 .a .r .b F F,1960447454), (.cb3v01 .a .r .b F T,19241409885), (.cb3v01 .a .r .b T F,548215959), (.cb3v01 .a .r .b T T,13922582452), (.aleqb .a .r .r F T T,23948823138), (.cb3v01 .a .r .r T T,22567328388), (.q0Rv01 .a .a,1786231439), (.r01 .a .b,32755730), (.q0Rv01 .a .r,667057708), (.fcutXR1A .a,241790765), (.fcutXR1B .a,179412727)]
    | .b => [(.cb3u01 .b .r .a F F,7434095434), (.cb3u01 .b .r .a F T,8592540994), (.cb3u01 .b .r .a T F,6696197478), (.cb3u01 .b .r .b F F,2041290896), (.cb3u01 .b .r .b F T,73504919), (.cb3u01 .b .r .r T T,18829553905), (.q0Ru01 .b .b,1204370788), (.q0Ru01 .b .r,624897055), (.hcutUV .b,50079089), (.hcutVU .b,18961769), (.fcutXR1A .b,502282037), (.fcutXR1B .b,112259238)]
    | .r => [(.cb3u01 .r .r .a F T,12296980841), (.cb3v01 .r .r .a F T,4540646852), (.cb3v01 .r .r .b F F,381740576), (.cb3v01 .r .r .b F T,16392232520), (.cb3u01 .r .r .r T T,2756384648), (.cb3v01 .r .r .r T T,10955445722), (.q0Ru01 .r .r,93584996), (.q0Rv01 .r .r,410290718), (.q0VAu0 .r .r T,285161316), (.q0VBv0 .r .r T,78679482), (.hcutUV .r,17018325), (.fcutXR1A .r,41828714), (.fcutXR1B .r,36523196)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_Q0_eR_gt_1744_100000 : List (Term × ℤ) := termBuckets_Q0_eR_gt_1744_100000.toList
private def psdBuckets_Q0_eR_gt_1744_100000 : PsdBuckets where
  q0 := [(⟨23,16,32,(-4),(-54),19,(-26),(-39),36,(-38)⟩, 98696), (⟨(-16),(-10),(-17),(-7),59,(-27),4,41,(-17),56⟩, 157256), (⟨24,21,16,(-19),(-58),26,9,(-48),22,(-39)⟩, 826260), (⟨15,21,32,6,(-63),26,(-26),(-34),26,(-34)⟩, 328898), (⟨46,11,23,(-23),(-64),9,(-2),(-29),30,(-26)⟩, 696702)]
  q1
    | .b => [(.aleqb, ⟨(-74),(-12),42,0,20,(-47)⟩, 96055), (.aleqb, ⟨79,12,(-57),0,9,17⟩, 138660), (.aleqb, ⟨19,(-2),62,0,(-40),(-65)⟩, 143641), (.maxev0, ⟨75,27,(-58),0,1,(-12)⟩, 562724), (.aleqb, ⟨(-89),(-30),35,0,(-4),(-2)⟩, 34446), (.cbu0, ⟨19,10,31,0,(-56),74⟩, 253545), (.cbu0, ⟨41,30,8,0,(-53),67⟩, 332523), (.aleqb, ⟨(-59),(-34),60,0,(-32),(-27)⟩, 710870), (.he, ⟨48,67,(-55),0,(-5),13⟩, 190808), (.maxev0, ⟨(-58),(-57),58,0,(-2),6⟩, 434441)]
    | .r => [(.aleqb, ⟨31,10,(-69),(-3),33,(-55)⟩, 84166), (.aleqb, ⟨51,7,(-39),19,1,(-74)⟩, 449703), (.cbv0, ⟨(-49),63,21,30,(-10),47⟩, 1338789), (.he, ⟨2,27,(-44),2,23,(-82)⟩, 35900), (.aleqb, ⟨38,8,22,(-1),(-15),(-88)⟩, 295863), (.aleqb, ⟨24,(-56),(-43),66,(-4),(-3)⟩, 148227), (.cbu0, ⟨48,(-63),(-48),8,15,(-34)⟩, 146166), (.cbv0, ⟨(-19),46,2,63,(-20),57⟩, 403099), (.aleqb, ⟨0,6,(-11),38,(-26),88⟩, 87993), (.he, ⟨58,(-33),(-56),46,(-3),(-13)⟩, 1123295), (.aleqb, ⟨32,26,(-22),(-51),20,(-69)⟩, 1103724), (.he, ⟨(-14),(-12),(-53),13,25,77⟩, 149387), (.cbu0, ⟨4,31,(-25),70,(-16),57⟩, 1869761), (.aleqb, ⟨35,(-14),(-85),(-15),31,10⟩, 53932), (.he, ⟨(-72),9,47,(-6),17,(-47)⟩, 276572), (.cbv0, ⟨(-38),73,22,30,(-16),39⟩, 1366372), (.he, ⟨(-73),40,(-22),(-25),42,13⟩, 196841), (.cbu0, ⟨21,33,(-51),63,(-9),42⟩, 815290), (.he, ⟨(-45),48,9,(-61),25,(-35)⟩, 178220), (.cbv0, ⟨(-16),74,3,28,(-20),56⟩, 978709), (.a0, ⟨(-66),23,67,(-25),0,(-1)⟩, 177)]
    | .a => [(.cbv0, ⟨37,0,(-13),0,(-46),80⟩, 67675), (.cbv0, ⟨12,0,33,31,(-54),70⟩, 497755), (.aleqb, ⟨(-5),0,(-29),6,(-3),95⟩, 527023), (.aleqb, ⟨(-12),0,(-7),1,(-14),98⟩, 711823), (.cbv0, ⟨10,0,22,26,(-49),80⟩, 636886), (.aleqb, ⟨33,0,6,(-22),9,(-91)⟩, 7020), (.he, ⟨(-64),0,49,58,5,12⟩, 1111513), (.maxeu0, ⟨1,0,1,(-94),6,33⟩, 140663)]
  q2
    | .r, .r, true => [(⟨0,(-47),47,0,0,(-41),41,0,0,(-34),34,0⟩, 2484368), (⟨74,(-5),(-5),0,1,(-22),(-22),0,0,(-41),(-41),0⟩, 158603), (⟨81,(-6),(-6),0,(-55),2,2,0,(-4),(-11),(-11),0⟩, 2482782), (⟨0,(-14),14,0,0,65,(-65),0,0,24,(-24),0⟩, 1241345), (⟨0,(-66),66,0,0,17,(-17),0,0,(-20),20,0⟩, 3370680), (⟨12,12,12,0,(-84),(-1),(-1),0,7,35,35,0⟩, 148001), (⟨0,(-41),41,0,0,(-40),40,0,0,(-42),42,0⟩, 5431706), (⟨(-75),2,2,0,(-16),12,12,0,8,44,44,0⟩, 489627), (⟨(-58),(-9),(-9),0,79,5,5,0,(-2),(-10),(-10),0⟩, 61176)]
    | .b, .a, true => [(⟨28,0,8,0,36,(-7),0,0,19,(-65),(-57),0⟩, 485645), (⟨(-42),0,12,0,(-1),(-8),0,0,(-23),16,85,0⟩, 661185), (⟨8,0,(-20),0,(-40),35,0,0,(-30),74,18,0⟩, 133883), (⟨(-48),0,18,0,(-7),(-16),0,0,(-20),44,69,0⟩, 336830), (⟨(-16),0,24,0,44,(-17),0,0,9,(-81),19,0⟩, 43757)]
    | .r, .b, true => [(⟨23,(-3),13,0,(-10),0,66,0,3,(-65),22,0⟩, 2125046), (⟨(-18),12,(-31),0,0,0,(-46),0,9,57,(-56),0⟩, 2674775), (⟨9,37,(-50),0,3,0,(-44),0,(-19),61,(-6),0⟩, 520731)]
    | .r, .r, false => [(⟨(-42),44,44,(-11),(-1),(-15),(-15),34,2,13,13,48⟩, 2203506), (⟨(-39),19,19,37,(-1),24,24,26,(-11),30,30,51⟩, 173441), (⟨21,(-33),(-33),47,(-28),38,38,(-38),(-1),3,3,7⟩, 652091), (⟨(-19),15,15,47,(-33),24,24,(-4),(-2),24,24,60⟩, 1925873)]
    | .b, .a, false => [(⟨16,0,(-4),0,6,(-22),0,0,18,(-59),(-58),45⟩, 72250), (⟨8,0,5,0,27,9,0,0,7,(-72),(-60),14⟩, 1979842), (⟨(-6),0,36,0,(-13),(-17),0,0,(-16),28,76,(-37)⟩, 1164982), (⟨17,0,(-2),0,9,1,0,0,14,(-56),(-74),31⟩, 1376191)]
    | .r, .a, true => [(⟨(-15),0,(-30),0,8,28,(-59),0,0,61,(-28),0⟩, 4194402), (⟨4,0,(-58),0,(-22),(-10),(-12),0,12,56,(-51),0⟩, 2574755), (⟨4,0,(-62),0,(-1),7,(-34),0,(-3),65,(-27),0⟩, 2333686), (⟨(-5),0,64,0,10,(-24),21,0,6,(-62),30,0⟩, 623834)]
    | .r, .a, false => [(⟨(-2),0,2,0,(-18),(-31),15,49,2,(-2),11,77⟩, 76763), (⟨43,0,(-38),0,3,9,(-9),(-25),3,(-29),(-45),(-55)⟩, 9658843), (⟨42,0,(-31),0,(-5),(-18),(-3),12,7,(-52),(-45),44⟩, 2548257), (⟨(-47),0,51,0,12,20,(-13),(-37),(-2),37,36,(-20)⟩, 543022), (⟨2,0,6,0,(-42),(-38),24,46,(-6),38,36,35⟩, 916942)]
    | .a, .a, false => [(⟨55,0,0,0,(-42),(-26),(-26),(-42),3,(-31),(-31),(-5)⟩, 838034), (⟨0,0,0,0,0,49,(-49),0,0,51,(-51),0⟩, 80662)]
    | .r, .b, false => [(⟨(-40),(-38),21,46,3,0,3,0,(-5),35,33,45⟩, 2095443), (⟨10,32,9,(-14),(-36),0,(-7),0,0,47,22,(-68)⟩, 985216), (⟨(-7),(-2),(-2),(-20),49,0,(-39),0,4,(-29),(-40),(-56)⟩, 2764867), (⟨(-9),(-1),30,14,(-36),0,14,0,(-7),59,53,(-32)⟩, 502900)]
    | .b, .b, false => [(⟨(-19),14,14,(-23),41,0,0,0,6,(-59),(-59),4⟩, 349600)]
    | _, _, _ => []
private def psds_Q0_eR_gt_1744_100000 : List (Psd × ℤ) := psdBuckets_Q0_eR_gt_1744_100000.toList
private theorem valid_Q0_eR_gt_1744_100000 : certAllowed cfg_Q0_eR_gt_1744_100000 terms_Q0_eR_gt_1744_100000 psds_Q0_eR_gt_1744_100000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_Q0_eR_gt_1744_100000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_Q0_eR_gt_1744_100000 terms_Q0_eR_gt_1744_100000 psds_Q0_eR_gt_1744_100000) g)) = true := by
  rewrite [terms_Q0_eR_gt_1744_100000, psds_Q0_eR_gt_1744_100000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

private def cfg_Q0_eR_lt_2146_100000 : CertCfg := ⟨true, true, true, false⟩
private def tgt_Q0_eR_lt_2146_100000 : TgtKind := TgtKind.eRGe 100000 4292
private def termBuckets_Q0_eR_lt_2146_100000 : TermColorBuckets where
  neutral := [(.target,362137)]
  colors
    | .a => [(.he .a .a .r F F F,3120509275), (.he .a .a .r F F T,2674726832), (.he .a .b .r F F T,27615712460), (.aleqb .a .b .r F T F,413935801), (.he .a .b .r F T F,29286151692), (.he .a .b .r T F F,12430005759), (.he .a .r .r F T F,72384133890), (.aleqb .a .r .r F T T,7614055941), (.he .a .r .r F T T,28284705856), (.cb3v01 .a .r .r T T,131183769861), (.aleqb .a .r .r T T F,12218981321), (.q0Rv01 .a .a,2025770252), (.r01 .a .b,725317312), (.q0Rv01 .a .r,9858366564)]
    | .b => [(.he .b .b .r F F F,13238593333), (.he .b .b .r F F T,32717857187), (.he .b .r .r F T F,69059050506), (.he .b .r .r F T T,23219737970), (.cb3u01 .b .r .r T T,186365337407), (.q0Ru01 .b .b,2141496022), (.q0Ru01 .b .r,9811690621), (.hcutVU .b,86093624)]
    | .r => [(.cb3u01 .r .r .a F T,78035167766), (.cb3v01 .r .r .b F T,114766226583), (.he .r .r .r F F T,81307269325), (.cb3u01 .r .r .r F T,243831272788), (.cb3v01 .r .r .r F T,269599860968), (.cb3u01 .r .r .r T T,212812878506), (.cb3v01 .r .r .r T T,223221874983), (.q0Ru01 .r .r,401462376), (.q0Rv01 .r .r,678426183), (.q0VAu0 .r .r T,8854117739), (.q0VBv0 .r .r T,10405935843), (.hcutUV .r,24152383), (.hcutVU .r,398310931)]
  neutral_key := by decide +kernel
  colors_key := by intro c; cases c <;> decide +kernel
private def terms_Q0_eR_lt_2146_100000 : List (Term × ℤ) := termBuckets_Q0_eR_lt_2146_100000.toList
private def psdBuckets_Q0_eR_lt_2146_100000 : PsdBuckets where
  q0 := [(⟨1,(-30),31,110,(-108),(-9),63,(-70),(-122),114⟩, 12365), (⟨(-61),(-50),60,(-91),19,5,40,(-66),118,(-156)⟩, 58738), (⟨(-3),3,(-32),(-4),(-35),4,(-127),101,132,(-129)⟩, 205713), (⟨0,20,5,139,(-115),(-3),(-98),118,(-58),51⟩, 134656), (⟨(-76),107,(-42),(-146),125,9,3,37,71,(-9)⟩, 12093), (⟨(-8),63,(-13),(-125),118,0,26,(-38),76,(-144)⟩, 203019), (⟨28,86,(-68),16,(-1),(-25),(-146),92,91,(-104)⟩, 37949)]
  q1
    | .r => [(.he, ⟨(-177),177,0,0,0,0⟩, 66778), (.he, ⟨178,(-1),(-129),(-58),0,(-104)⟩, 43092), (.he, ⟨(-150),63,(-149),115,0,28⟩, 370235), (.he, ⟨126,57,85,(-22),(-188),(-14)⟩, 62450), (.he, ⟨151,(-67),(-63),(-122),89,93⟩, 622221), (.cbu0, ⟨(-14),(-31),(-1),217,(-42),112⟩, 186587), (.aleqb, ⟨(-148),(-118),105,38,(-10),(-119)⟩, 184113), (.he, ⟨(-158),(-134),111,(-42),68,(-28)⟩, 167740), (.he, ⟨36,(-136),111,(-89),137,61⟩, 1052244), (.cbu0, ⟨44,79,(-82),145,(-46),157⟩, 126100), (.cbv0, ⟨(-32),164,26,99,(-64),141⟩, 1546297), (.he, ⟨(-107),(-79),(-53),(-102),170,52⟩, 117237), (.aleqb, ⟨74,(-129),(-93),(-28),54,(-168)⟩, 340773), (.cbu0, ⟨(-20),47,(-61),147,(-28),184⟩, 2077409), (.aleqb, ⟨152,(-161),(-98),2,21,(-57)⟩, 385614), (.cbu0, ⟨29,52,36,214,(-83),72⟩, 18334), (.cbv0, ⟨(-120),72,42,106,(-25),172⟩, 1000505), (.a0, ⟨(-94),(-93),(-109),(-111),102,102⟩, 167), (.cbv0, ⟨(-27),170,(-44),20,(-29),172⟩, 546346)]
    | .b => [(.aleqb, ⟨(-62),(-117),50,0,(-134),156⟩, 223403), (.cbu0, ⟨93,177,(-26),0,(-96),112⟩, 90590), (.a0, ⟨110,111,114,0,(-112),(-112)⟩, 847), (.maxev0, ⟨89,(-59),(-114),0,98,(-169)⟩, 7131), (.aleqb, ⟨(-100),(-13),40,0,(-92),205⟩, 314837), (.aleqb, ⟨116,105,(-74),0,(-102),148⟩, 363663), (.cbu0, ⟨99,149,103,0,(-141),(-7)⟩, 133651), (.maxev0, ⟨66,180,(-41),0,(-80),133⟩, 2238142), (.he, ⟨(-48),199,(-127),0,(-66),4⟩, 70363), (.maxev0, ⟨75,(-59),(-23),0,62,(-221)⟩, 1098675), (.maxev0, ⟨(-14),112,109,0,(-132),143⟩, 107191), (.aleqb, ⟨81,67,(-81),0,(-42),208⟩, 220087)]
    | .a => [(.he, ⟨105,0,(-209),(-88),(-2),(-5)⟩, 23420), (.he, ⟨(-154),0,98,95,(-103),(-98)⟩, 240765), (.aleqb, ⟨45,0,137,(-76),(-130),139⟩, 148867), (.maxeu0, ⟨90,0,(-63),(-157),49,(-154)⟩, 1684423), (.cbv0, ⟨6,0,99,181,(-112),85⟩, 644042), (.he, ⟨(-5),0,(-209),124,(-37),45⟩, 12702), (.cbv0, ⟨(-134),0,121,157,(-20),69⟩, 270201), (.maxeu0, ⟨(-4),0,33,166,(-95),157⟩, 1683156)]
  q2
    | .r, .r, true => [(⟨0,86,(-86),0,0,111,(-111),0,0,107,(-107),0⟩, 2206320), (⟨169,(-25),(-25),0,(-175),31,31,0,(-2),4,4,0⟩, 813505), (⟨0,113,(-113),0,0,89,(-89),0,0,103,(-103),0⟩, 518443), (⟨0,119,(-119),0,0,76,(-76),0,0,106,(-106),0⟩, 467903), (⟨(-171),(-2),(-2),0,181,16,16,0,(-6),(-5),(-5),0⟩, 2497503)]
    | .b, .a, true => [(⟨(-2),0,40,0,6,54,0,0,(-143),170,94,0⟩, 1204468), (⟨21,0,(-55),0,0,(-23),0,0,121,(-58),(-201),0⟩, 4207082), (⟨16,0,(-50),0,(-19),49,0,0,11,158,(-179),0⟩, 1131779), (⟨3,0,(-45),0,9,(-74),0,0,134,(-181),(-65),0⟩, 78764), (⟨19,0,81,0,(-14),(-110),0,0,37,(-176),103,0⟩, 1264901), (⟨(-25),0,(-30),0,74,(-5),0,0,93,(-209),(-57),0⟩, 928421), (⟨(-68),0,33,0,24,0,0,0,(-76),(-9),225,0⟩, 760103), (⟨1,0,(-57),0,5,80,0,0,(-41),192,(-119),0⟩, 3968422)]
    | .r, .a, true => [(⟨32,0,(-100),0,12,56,(-53),0,(-12),128,(-170),0⟩, 1951249), (⟨53,0,(-103),0,(-7),29,(-48),0,(-13),129,(-170),0⟩, 4881228), (⟨(-69),0,82,0,46,(-5),76,0,6,(-134),159,0⟩, 2444350), (⟨30,0,(-98),0,(-51),(-9),(-97),0,16,152,(-128),0⟩, 115632)]
    | .r, .r, false => [(⟨50,(-52),(-52),99,(-90),103,103,19,(-29),66,66,74⟩, 896278), (⟨(-20),36,36,103,(-51),34,34,71,(-41),105,105,123⟩, 10569364), (⟨99,(-76),(-76),100,(-92),85,85,(-89),(-4),(-3),(-3),(-2)⟩, 2273525), (⟨(-97),11,11,29,19,39,39,113,(-30),103,103,116⟩, 1810936), (⟨(-108),79,79,(-9),55,(-36),(-36),118,(-25),75,75,83⟩, 1334161)]
    | .r, .b, false => [(⟨40,(-1),(-21),(-7),10,0,34,0,5,(-101),(-62),212⟩, 523244), (⟨(-16),(-78),10,70,53,0,35,0,(-2),(-100),(-12),192⟩, 188324), (⟨38,(-1),13,(-90),29,0,(-103),0,53,(-127),(-127),80⟩, 398678), (⟨6,(-18),18,127,(-31),0,107,0,(-45),16,84,155⟩, 2023368), (⟨(-28),(-62),(-32),(-88),109,0,(-14),0,27,(-116),(-121),91⟩, 886808), (⟨(-30),(-2),24,(-53),6,0,(-89),0,29,31,16,(-219)⟩, 830431), (⟨33,(-20),(-9),22,17,0,11,0,8,(-104),(-62),213⟩, 787034), (⟨(-15),1,6,(-125),57,0,(-126),0,47,(-39),(-109),(-109)⟩, 2177244)]
    | .r, .b, true => [(⟨(-19),32,(-48),0,39,0,(-111),0,(-11),147,(-153),0⟩, 5901271), (⟨(-14),26,(-73),0,17,0,(-114),0,7,146,(-146),0⟩, 1922677)]
    | .r, .a, false => [(⟨41,0,(-53),0,(-36),2,(-14),(-122),22,28,(-33),(-198)⟩, 2044544), (⟨(-79),0,119,0,10,18,(-7),102,(-46),94,140,(-19)⟩, 1357593), (⟨(-63),0,110,0,36,32,5,97,(-47),37,64,164⟩, 405191), (⟨(-47),0,74,0,(-22),0,(-17),31,(-23),94,131,(-163)⟩, 1800911), (⟨55,0,(-87),0,11,24,(-39),(-147),42,(-64),(-146),(-30)⟩, 684713), (⟨(-40),0,101,0,36,(-7),(-7),83,(-25),(-35),42,197⟩, 1321641), (⟨49,0,(-93),0,25,(-7),5,(-82),43,(-113),(-139),100⟩, 284178)]
    | .a, .a, false => [(⟨(-38),0,0,0,52,(-10),(-10),86,(-82),139,139,75⟩, 336496), (⟨34,0,0,0,(-52),(-10),(-10),(-109),88,(-125),(-125),(-87)⟩, 134937), (⟨23,0,0,0,(-50),8,8,(-95),93,(-133),(-133),(-78)⟩, 309078)]
    | .b, .a, false => [(⟨26,0,70,0,(-15),21,0,0,(-86),136,163,(-63)⟩, 3916731), (⟨(-8),0,19,0,20,60,0,0,(-83),168,133,(-73)⟩, 1589057), (⟨20,0,66,0,2,58,0,0,(-104),154,136,(-36)⟩, 168002), (⟨18,0,50,0,(-8),39,0,0,(-87),163,141,(-64)⟩, 641028)]
    | .b, .b, false => [(⟨64,7,7,104,(-40),0,0,0,(-87),128,128,76⟩, 734218)]
    | _, _, _ => []
private def psds_Q0_eR_lt_2146_100000 : List (Psd × ℤ) := psdBuckets_Q0_eR_lt_2146_100000.toList
private theorem valid_Q0_eR_lt_2146_100000 : certAllowed cfg_Q0_eR_lt_2146_100000 terms_Q0_eR_lt_2146_100000 psds_Q0_eR_lt_2146_100000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem neg_Q0_eR_lt_2146_100000 : allCanons.all (fun g => isNegInt (symEval (evalCert tgt_Q0_eR_lt_2146_100000 terms_Q0_eR_lt_2146_100000 psds_Q0_eR_lt_2146_100000) g)) = true := by
  rewrite [terms_Q0_eR_lt_2146_100000, psds_Q0_eR_lt_2146_100000, evalCert_eq_evalGroupedCert]
  rewrite [← allWeighted_eq]
  iterate 8
    refine all_take_drop_true _ _ 15 ?_ ?_
    · decide +kernel
  decide +kernel

/-! ## Section 5: Exact integer degree-2 Handelman/SOS 5-partite verifier -/

private structure V5 where
  a : ℤ
  b : ℤ
  r1 : ℤ
  r2 : ℤ
  c : ℤ
  deriving DecidableEq

private structure V15 where
  c0 : ℤ
  ca : ℤ
  cb : ℤ
  cr1 : ℤ
  cr2 : ℤ
  caa : ℤ
  cab : ℤ
  car1 : ℤ
  car2 : ℤ
  cbb : ℤ
  cbr1 : ℤ
  cbr2 : ℤ
  cr11 : ℤ
  cr12 : ℤ
  cr22 : ℤ
  deriving DecidableEq

private def v5Zero : V5 := ⟨0, 0, 0, 0, 0⟩
private def v5One : V5 := ⟨0, 0, 0, 0, 10000⟩
private def v5Half : V5 := ⟨0, 0, 0, 0, 5000⟩
private def v5Add (u v : V5) : V5 := ⟨u.a + v.a, u.b + v.b, u.r1 + v.r1, u.r2 + v.r2, u.c + v.c⟩
private def v5Sub (u v : V5) : V5 := ⟨u.a - v.a, u.b - v.b, u.r1 - v.r1, u.r2 - v.r2, u.c - v.c⟩
private def v5Scale (k : ℤ) (u : V5) : V5 := ⟨k * u.a, k * u.b, k * u.r1, k * u.r2, k * u.c⟩

private def v5Part : Nat → V5
  | 0 => ⟨10000, 0, 0, 0, 0⟩
  | 1 => ⟨0, 10000, 0, 0, 0⟩
  | 2 => ⟨0, 0, 10000, 0, 0⟩
  | 3 => ⟨0, 0, 0, 10000, 0⟩
  | _ => ⟨-10000, -10000, -10000, -10000, 10000⟩

private def v15Zero : V15 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def v15Add (u v : V15) : V15 :=
  ⟨u.c0 + v.c0, u.ca + v.ca, u.cb + v.cb, u.cr1 + v.cr1, u.cr2 + v.cr2,
   u.caa + v.caa, u.cab + v.cab, u.car1 + v.car1, u.car2 + v.car2, u.cbb + v.cbb,
   u.cbr1 + v.cbr1, u.cbr2 + v.cbr2, u.cr11 + v.cr11, u.cr12 + v.cr12, u.cr22 + v.cr22⟩
private def v15Sub (u v : V15) : V15 :=
  ⟨u.c0 - v.c0, u.ca - v.ca, u.cb - v.cb, u.cr1 - v.cr1, u.cr2 - v.cr2,
   u.caa - v.caa, u.cab - v.cab, u.car1 - v.car1, u.car2 - v.car2, u.cbb - v.cbb,
   u.cbr1 - v.cbr1, u.cbr2 - v.cbr2, u.cr11 - v.cr11, u.cr12 - v.cr12, u.cr22 - v.cr22⟩
private def v15Scale (k : ℤ) (u : V15) : V15 :=
  ⟨k * u.c0, k * u.ca, k * u.cb, k * u.cr1, k * u.cr2,
   k * u.caa, k * u.cab, k * u.car1, k * u.car2, k * u.cbb,
   k * u.cbr1, k * u.cbr2, k * u.cr11, k * u.cr12, k * u.cr22⟩

private def mulV5 (u v : V5) : V15 :=
  ⟨u.c * v.c,
   u.a * v.c + u.c * v.a,
   u.b * v.c + u.c * v.b,
   u.r1 * v.c + u.c * v.r1,
   u.r2 * v.c + u.c * v.r2,
   u.a * v.a,
   u.a * v.b + u.b * v.a,
   u.a * v.r1 + u.r1 * v.a,
   u.a * v.r2 + u.r2 * v.a,
   u.b * v.b,
   u.b * v.r1 + u.r1 * v.b,
   u.b * v.r2 + u.r2 * v.b,
   u.r1 * v.r1,
   u.r1 * v.r2 + u.r2 * v.r1,
   u.r2 * v.r2⟩

private def evalV5 (a b r1 r2 n : ℤ) (u : V5) : ℤ :=
  u.a * a + u.b * b + u.r1 * r1 + u.r2 * r2 + u.c * n

private def evalV15 (a b r1 r2 n : ℤ) (p : V15) : ℤ :=
  p.c0 * n * n + p.ca * a * n + p.cb * b * n + p.cr1 * r1 * n + p.cr2 * r2 * n +
  p.caa * a * a + p.cab * a * b + p.car1 * a * r1 + p.car2 * a * r2 + p.cbb * b * b +
  p.cbr1 * b * r1 + p.cbr2 * b * r2 + p.cr11 * r1 * r1 + p.cr12 * r1 * r2 + p.cr22 * r2 * r2

private lemma evalV5_add (a b r1 r2 n : ℤ) (u v : V5) :
    evalV5 a b r1 r2 n (v5Add u v) = evalV5 a b r1 r2 n u + evalV5 a b r1 r2 n v := by
  dsimp only [evalV5, v5Add]; ring

private lemma evalV5_sub (a b r1 r2 n : ℤ) (u v : V5) :
    evalV5 a b r1 r2 n (v5Sub u v) = evalV5 a b r1 r2 n u - evalV5 a b r1 r2 n v := by
  dsimp only [evalV5, v5Sub]; ring

private lemma evalV5_scale (a b r1 r2 n k : ℤ) (u : V5) :
    evalV5 a b r1 r2 n (v5Scale k u) = k * evalV5 a b r1 r2 n u := by
  dsimp only [evalV5, v5Scale]; ring

private lemma evalV15_add (a b r1 r2 n : ℤ) (u v : V15) :
    evalV15 a b r1 r2 n (v15Add u v) = evalV15 a b r1 r2 n u + evalV15 a b r1 r2 n v := by
  dsimp only [evalV15, v15Add]; ring

private lemma evalV15_sub (a b r1 r2 n : ℤ) (u v : V15) :
    evalV15 a b r1 r2 n (v15Sub u v) = evalV15 a b r1 r2 n u - evalV15 a b r1 r2 n v := by
  dsimp only [evalV15, v15Sub]; ring

private lemma evalV15_scale (a b r1 r2 n k : ℤ) (u : V15) :
    evalV15 a b r1 r2 n (v15Scale k u) = k * evalV15 a b r1 r2 n u := by
  dsimp only [evalV15, v15Scale]; ring

private lemma evalV15_mulV5 (a b r1 r2 n : ℤ) (u v : V5) :
    evalV15 a b r1 r2 n (mulV5 u v) = evalV5 a b r1 r2 n u * evalV5 a b r1 r2 n v := by
  dsimp only [evalV15, evalV5, mulV5]; ring

private def sqVec : Nat → V5
  | 0  => ⟨10000, -10000, 0, 0, 0⟩
  | 1  => ⟨0, 0, 10000, -10000, 0⟩
  | 2  => ⟨10000, 10000, 10000, 20000, -10000⟩
  | 3  => ⟨10000, 10000, 20000, 10000, -10000⟩
  | 4  => ⟨10000, 0, 0, 0, -2500⟩
  | 5  => ⟨0, 10000, 0, 0, -2500⟩
  | 6  => ⟨0, 0, 30000, 0, -5000⟩
  | 7  => ⟨0, 0, 0, 30000, -5000⟩
  | 8  => ⟨-30000, -30000, -30000, -30000, 25000⟩
  | 9  => ⟨10000, 10000, 30000, 0, -10000⟩
  | 10 => ⟨-10000, -10000, 0, -30000, 10000⟩
  | 11 => ⟨10000, -10000, 10000, -10000, 0⟩
  | 12 => ⟨10000, -10000, -10000, 10000, 0⟩
  | 13 => ⟨20000, 0, 10000, 20000, -10000⟩
  | 14 => ⟨0, -20000, -10000, -20000, 10000⟩
  | 15 => ⟨10000, 0, 10000, 0, -4200⟩
  | 16 => ⟨0, 10000, 10000, 0, -4200⟩
  | 17 => ⟨10000, 10000, 30000, 0, -10000⟩
  | _  => ⟨10000, 10000, 0, 30000, -10000⟩

private structure FkProof where
  denom : ℤ
  terms : List (Nat × ℤ)

private inductive HTerm where
  | gProd (i j : Nat) (c : ℤ)
  | sqTerm (s : Nat) (c : ℤ)

private structure V15Proof where
  denom : ℤ
  terms : List HTerm

private inductive CutKind where
  | pureS | fracF | eRLo | eRHi
  deriving DecidableEq

private structure CutSpec where
  kind : CutKind
  mask : Nat
  k : Nat
  fk1 : FkProof
  fk2 : FkProof

private structure CellCert where
  tnum : ℤ
  tden : ℤ
  G : List V5
  D : ℤ
  M : V15
  cuts : List CutSpec
  aAct : List (Nat × Nat × ℤ)
  decM : V15Proof
  decE : List V15Proof
  decRhs : V15Proof

private def hasBit (mask i : Nat) : Bool := ((mask >>> i) &&& 1) == 1

private def maskSumV5 (mask : Nat) : V5 :=
  v5Add (v5Add (v5Add (v5Add
    (if hasBit mask 0 then v5Part 0 else v5Zero)
    (if hasBit mask 1 then v5Part 1 else v5Zero))
    (if hasBit mask 2 then v5Part 2 else v5Zero))
    (if hasBit mask 3 then v5Part 3 else v5Zero))
    (if hasBit mask 4 then v5Part 4 else v5Zero)

private def checkFk (G1 : List V5) (fk : FkProof) (target : V5) : Bool :=
  decide (0 < fk.denom) &&
  fk.terms.all (fun p => decide (0 < p.2) && decide (p.1 < G1.length)) &&
  (fk.terms.foldl (fun acc p => v5Add acc (v5Scale p.2 (G1.getD p.1 v5Zero))) v5Zero == v5Scale fk.denom target)

private def checkV15 (G1 : List V5) (pr : V15Proof) (target : V15) : Bool :=
  decide (0 < pr.denom) &&
  pr.terms.all (fun t => match t with
    | .gProd i j c => decide (0 < c) && decide (i < G1.length) && decide (j < G1.length)
    | .sqTerm _ c => decide (0 < c)) &&
  (pr.terms.foldl (fun acc t => match t with
    | .gProd i j c => v15Add acc (v15Scale c (mulV5 (G1.getD i v5Zero) (G1.getD j v5Zero)))
    | .sqTerm s c => v15Add acc (v15Scale c (mulV5 (sqVec s) (sqVec s)))) v15Zero == v15Scale pr.denom target)

private def pairs5 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

private def cutEdgeV5 (cut : CutSpec) (i j : Nat) : V5 :=
  match cut.kind with
  | .pureS => if hasBit cut.mask i && hasBit cut.mask j then v5Scale 50 v5One else v5Zero
  | .fracF =>
      if hasBit cut.mask i && hasBit cut.mask j then v5Scale 50 (v5Part cut.k)
      else if (i == cut.k && hasBit cut.mask j) || (j == cut.k && hasBit cut.mask i) then
        v5Scale 50 (v5Sub v5Half (maskSumV5 cut.mask))
      else v5Zero
  | .eRLo => if decide (2 ≤ i) && decide (2 ≤ j) then v5Scale 6250 v5One else v5Zero
  | .eRHi => if decide (2 ≤ i) && decide (2 ≤ j) then v5Scale (-50000) v5One else v5Zero

private def cutRhsV5 (cut : CutSpec) : V5 :=
  match cut.kind with
  | .pureS => v5One
  | .fracF => v5Part cut.k
  | .eRLo => v5Scale 109 v5One
  | .eRHi => v5Scale (-1073) v5One

private def isStrictCut (cut : CutSpec) : Bool :=
  match cut.kind with
  | .pureS | .eRLo | .eRHi => true
  | .fracF => false

private def isStrictGIdx (i : Nat) : Bool :=
  i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 6 || i == 7 || i == 11

private def checkCutValid (G1 : List V5) (cut : CutSpec) : Bool :=
  let sVec := maskSumV5 cut.mask
  match cut.kind with
  | .pureS => checkFk G1 cut.fk1 (v5Sub sVec v5Half)
  | .fracF =>
      decide (cut.k < 5) && !hasBit cut.mask cut.k &&
      checkFk G1 cut.fk1 (v5Sub v5Half sVec) &&
      checkFk G1 cut.fk2 (v5Sub (v5Add sVec (v5Part cut.k)) v5Half)
  | .eRLo | .eRHi => true

private def accumEdgeV15 (G1 : List V5) (cuts : List CutSpec) (aAct : List (Nat × Nat × ℤ)) (i j : Nat) : V15 :=
  aAct.foldl (fun acc item =>
    let ci := item.1; let gi := item.2.1; let wi := item.2.2
    let cut := cuts.getD ci ⟨.eRLo, 0, 0, ⟨1, []⟩, ⟨1, []⟩⟩
    let ev := cutEdgeV5 cut i j
    if ev == v5Zero then acc else v15Add acc (v15Scale wi (mulV5 (G1.getD gi v5Zero) ev))) v15Zero

private def accumRhsV15 (G1 : List V5) (cuts : List CutSpec) (aAct : List (Nat × Nat × ℤ)) : V15 :=
  aAct.foldl (fun acc item =>
    let ci := item.1; let gi := item.2.1; let wi := item.2.2
    let cut := cuts.getD ci ⟨.eRLo, 0, 0, ⟨1, []⟩, ⟨1, []⟩⟩
    v15Add acc (v15Scale wi (mulV5 (G1.getD gi v5Zero) (cutRhsV5 cut)))) v15Zero

private def checkCell (cert : CellCert) : Bool :=
  let G1 := v5One :: cert.G
  decide (0 < cert.D) &&
  decide (0 < cert.tden) &&
  cert.cuts.all (checkCutValid G1) &&
  cert.aAct.all (fun item =>
    decide (item.1 < cert.cuts.length) && decide (item.2.1 < G1.length) && decide (0 < item.2.2)) &&
  cert.aAct.any (fun item =>
    isStrictGIdx item.2.1 &&
    isStrictCut (cert.cuts.getD item.1 ⟨.fracF, 0, 0, ⟨1, []⟩, ⟨1, []⟩⟩)) &&
  checkV15 G1 cert.decM ⟨cert.M.c0 - cert.D, cert.M.ca, cert.M.cb, cert.M.cr1, cert.M.cr2,
    cert.M.caa, cert.M.cab, cert.M.car1, cert.M.car2, cert.M.cbb,
    cert.M.cbr1, cert.M.cbr2, cert.M.cr11, cert.M.cr12, cert.M.cr22⟩ &&
  (decide (cert.decE.length == 10)) &&
  ((List.zip pairs5 cert.decE).all (fun p =>
    checkV15 G1 p.2 (v15Sub cert.M (accumEdgeV15 G1 cert.cuts cert.aAct p.1.1 p.1.2)))) &&
  checkV15 G1 cert.decRhs
    (v15Sub (v15Scale cert.tden (accumRhsV15 G1 cert.cuts cert.aAct)) (v15Scale cert.tnum cert.M))

private lemma checkFk_sound {G1 : List V5} {fk : FkProof} {target : V5} {a b r1 r2 n : ℤ}
    (hG : ∀ g ∈ G1, 0 ≤ evalV5 a b r1 r2 n g)
    (hchk : checkFk G1 fk target = true) :
    0 ≤ evalV5 a b r1 r2 n target := by
  simp only [checkFk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hden, hall⟩, heq⟩
  have hfold : ∀ (ts : List (Nat × ℤ)) (init : V5),
      0 ≤ evalV5 a b r1 r2 n init →
      (∀ p ∈ ts, 0 < p.2 ∧ p.1 < G1.length) →
      0 ≤ evalV5 a b r1 r2 n (ts.foldl (fun acc p => v5Add acc (v5Scale p.2 (G1.getD p.1 v5Zero))) init) := by
    intro ts
    induction ts with
    | nil => intro init hi _; exact hi
    | cons p tl ih =>
      intro init hi hp
      apply ih
      · rw [evalV5_add, evalV5_scale]
        have hp0 := hp p (by simp)
        have hmem : G1.getD p.1 v5Zero ∈ G1 := by
          rw [List.getD_eq_getElem _ _ hp0.2]; exact List.getElem_mem hp0.2
        exact add_nonneg hi (mul_nonneg (le_of_lt hp0.1) (hG _ hmem))
      · intro q hq; exact hp q (by simp [hq])
  have hnn := hfold fk.terms v5Zero (by simp [evalV5, v5Zero]) hall
  rw [heq, evalV5_scale] at hnn
  exact nonneg_of_mul_nonneg_right hnn hden

private lemma checkV15_sound {G1 : List V5} {pr : V15Proof} {target : V15} {a b r1 r2 n : ℤ}
    (hG : ∀ g ∈ G1, 0 ≤ evalV5 a b r1 r2 n g)
    (hchk : checkV15 G1 pr target = true) :
    0 ≤ evalV15 a b r1 r2 n target := by
  simp only [checkV15, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hden, hall⟩, heq⟩
  have hfold : ∀ (ts : List HTerm) (init : V15),
      0 ≤ evalV15 a b r1 r2 n init →
      (∀ t ∈ ts, match t with
        | .gProd i j c => (0 < c ∧ i < G1.length) ∧ j < G1.length
        | .sqTerm _ c => 0 < c) →
      0 ≤ evalV15 a b r1 r2 n (ts.foldl (fun acc t => match t with
        | .gProd i j c => v15Add acc (v15Scale c (mulV5 (G1.getD i v5Zero) (G1.getD j v5Zero)))
        | .sqTerm s c => v15Add acc (v15Scale c (mulV5 (sqVec s) (sqVec s)))) init) := by
    intro ts
    induction ts with
    | nil => intro init hi _; exact hi
    | cons t tl ih =>
      intro init hi ht
      apply ih
      · cases t with
        | gProd i j c =>
          have ht0 := ht (.gProd i j c) (by simp)
          rw [evalV15_add, evalV15_scale, evalV15_mulV5]
          have hmi : G1.getD i v5Zero ∈ G1 := by rw [List.getD_eq_getElem _ _ ht0.1.2]; exact List.getElem_mem ht0.1.2
          have hmj : G1.getD j v5Zero ∈ G1 := by rw [List.getD_eq_getElem _ _ ht0.2]; exact List.getElem_mem ht0.2
          exact add_nonneg hi (mul_nonneg (le_of_lt ht0.1.1) (mul_nonneg (hG _ hmi) (hG _ hmj)))
        | sqTerm s c =>
          have ht0 := ht (.sqTerm s c) (by simp)
          rw [evalV15_add, evalV15_scale, evalV15_mulV5]
          exact add_nonneg hi (mul_nonneg (le_of_lt ht0) (mul_self_nonneg _))
      · intro q hq; exact ht q (by simp [hq])
  have hall' : ∀ t ∈ pr.terms, match t with
      | .gProd i j c => (0 < c ∧ i < G1.length) ∧ j < G1.length
      | .sqTerm _ c => 0 < c := by
    intro t ht; have := hall t ht; cases t <;> simpa [Bool.and_eq_true] using this
  have hnn := hfold pr.terms v15Zero (by simp [evalV15, v15Zero]) hall'
  rw [heq, evalV15_scale] at hnn
  exact nonneg_of_mul_nonneg_right hnn hden

private def Pnat {V : Type} (P : Fin 5 → Finset V) (i : Nat) : Finset V :=
  if h : i < 5 then P ⟨i, h⟩ else ∅

private def maskFinset {V : Type} [DecidableEq V] (P : Fin 5 → Finset V) (mask : Nat) : Finset V :=
  (if hasBit mask 0 then P 0 else ∅) ∪
  (if hasBit mask 1 then P 1 else ∅) ∪
  (if hasBit mask 2 then P 2 else ∅) ∪
  (if hasBit mask 3 then P 3 else ∅) ∪
  (if hasBit mask 4 then P 4 else ∅)

private lemma five_part_disj_union {V : Type} [DecidableEq V]
    (P : Fin 5 → Finset V) (hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j))
    (mask : Nat) :
    let S := fun i : Fin 5 => if hasBit mask i.val then P i else ∅
    Disjoint (S 0) (S 1) ∧ Disjoint (S 0 ∪ S 1) (S 2) ∧
    Disjoint (S 0 ∪ S 1 ∪ S 2) (S 3) ∧ Disjoint (S 0 ∪ S 1 ∪ S 2 ∪ S 3) (S 4) := by
  intro S
  have hd : ∀ i j : Fin 5, i ≠ j → Disjoint (S i) (S j) := fun i j hij => by
    dsimp only [S]; split_ifs <;> simp [hdisj i j hij]
  refine ⟨hd 0 1 (by decide), ?_, ?_, ?_⟩
  · rw [Finset.disjoint_union_left]; exact ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨hd 0 3 (by decide), hd 1 3 (by decide)⟩, hd 2 3 (by decide)⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨⟨hd 0 4 (by decide), hd 1 4 (by decide)⟩, hd 2 4 (by decide)⟩, hd 3 4 (by decide)⟩

private lemma five_part_card_sum {V : Type} [Fintype V] [DecidableEq V]
    (P : Fin 5 → Finset V)
    (hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j))
    (hcov : P 0 ∪ P 1 ∪ P 2 ∪ P 3 ∪ P 4 = Finset.univ) :
    (#(P 0) : ℤ) + (#(P 1) : ℤ) + (#(P 2) : ℤ) + (#(P 3) : ℤ) + (#(P 4) : ℤ) = (Fintype.card V : ℤ) := by
  have hd := five_part_disj_union P hdisj 31
  have hbit : ∀ i : Fin 5, hasBit 31 i.val = true := fun i => by fin_cases i <;> rfl
  simp only [hbit, ↓reduceIte] at hd
  have h1 : #(P 0 ∪ P 1 ∪ P 2 ∪ P 3 ∪ P 4) = #(P 0) + #(P 1) + #(P 2) + #(P 3) + #(P 4) := by
    erw [Finset.card_union_of_disjoint hd.2.2.2, Finset.card_union_of_disjoint hd.2.2.1,
      Finset.card_union_of_disjoint hd.2.1, Finset.card_union_of_disjoint hd.1]
  rw [hcov, Finset.card_univ] at h1
  omega

private lemma evalV5_v5Part {V : Type} [Fintype V] [DecidableEq V]
    (P : Fin 5 → Finset V)
    (hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j))
    (hcov : P 0 ∪ P 1 ∪ P 2 ∪ P 3 ∪ P 4 = Finset.univ) (i : Nat) (hi : i < 5) :
    evalV5 (#(P 0)) (#(P 1)) (#(P 2)) (#(P 3)) (Fintype.card V) (v5Part i) =
      10000 * (#(Pnat P i) : ℤ) := by
  have hsum := five_part_card_sum P hdisj hcov
  interval_cases i <;> simp [v5Part, evalV5, Pnat] <;> linarith

private lemma evalV5_maskSumV5 {V : Type} [Fintype V] [DecidableEq V]
    (P : Fin 5 → Finset V)
    (hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j))
    (hcov : P 0 ∪ P 1 ∪ P 2 ∪ P 3 ∪ P 4 = Finset.univ) (mask : Nat) :
    evalV5 (#(P 0)) (#(P 1)) (#(P 2)) (#(P 3)) (Fintype.card V) (maskSumV5 mask) =
      10000 * (#(maskFinset P mask) : ℤ) := by
  have hd := five_part_disj_union P hdisj mask
  dsimp only [maskFinset, maskSumV5]
  erw [Finset.card_union_of_disjoint hd.2.2.2, Finset.card_union_of_disjoint hd.2.2.1,
    Finset.card_union_of_disjoint hd.2.1, Finset.card_union_of_disjoint hd.1]
  push_cast
  rw [evalV5_add, evalV5_add, evalV5_add, evalV5_add]
  have hstep : ∀ (i : Fin 5),
      evalV5 (#(P 0)) (#(P 1)) (#(P 2)) (#(P 3)) (Fintype.card V)
        (if hasBit mask i.val then v5Part i.val else v5Zero) =
      10000 * (#(if hasBit mask i.val then P i else ∅) : ℤ) := by
    intro i
    cases hasBit mask i.val
    · simp [evalV5, v5Zero]
    · simp only [↓reduceIte, evalV5_v5Part P hdisj hcov i.val i.isLt, Pnat, i.isLt, ↓reduceDIte]
  erw [hstep 0, hstep 1, hstep 2, hstep 3, hstep 4]
  ring

private lemma crossEdges_maskFinset_self {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 5 → Finset V)
    (hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j))
    (hind : ∀ i : Fin 5, ∀ x ∈ P i, ∀ y ∈ P i, ¬ G.Adj x y)
    (mask : Nat) :
    (crossEdges G (maskFinset P mask) (maskFinset P mask) : ℤ) =
      2 * (pairs5.map (fun pr =>
        if hasBit mask pr.1 && hasBit mask pr.2 then
          (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ)
        else 0)).sum := by
  let S : Fin 5 → Finset V := fun i => if hasBit mask i.val then P i else ∅
  have hS_ind : ∀ i : Fin 5, crossEdges G (S i) (S i) = 0 := fun i => by
    dsimp only [S]; split_ifs
    · exact crossEdges_indep_self G (hind i)
    · simp [crossEdges]
  have hd := five_part_disj_union P hdisj mask
  change Disjoint (S 0) (S 1) ∧ Disjoint (S 0 ∪ S 1) (S 2) ∧
    Disjoint (S 0 ∪ S 1 ∪ S 2) (S 3) ∧ Disjoint (S 0 ∪ S 1 ∪ S 2 ∪ S 3) (S 4) at hd
  have hce : crossEdges G (maskFinset P mask) (maskFinset P mask) =
      2 * (crossEdges G (S 0) (S 1) + crossEdges G (S 0) (S 2) + crossEdges G (S 0) (S 3) +
           crossEdges G (S 0) (S 4) + crossEdges G (S 1) (S 2) + crossEdges G (S 1) (S 3) +
           crossEdges G (S 1) (S 4) + crossEdges G (S 2) (S 3) + crossEdges G (S 2) (S 4) +
           crossEdges G (S 3) (S 4)) := by
    change crossEdges G (S 0 ∪ S 1 ∪ S 2 ∪ S 3 ∪ S 4) (S 0 ∪ S 1 ∪ S 2 ∪ S 3 ∪ S 4) = _
    simp only [crossEdges_union_left G hd.2.2.2, crossEdges_union_left G hd.2.2.1,
      crossEdges_union_left G hd.2.1, crossEdges_union_left G hd.1,
      crossEdges_union_right G hd.2.2.2, crossEdges_union_right G hd.2.2.1,
      crossEdges_union_right G hd.2.1, crossEdges_union_right G hd.1,
      hS_ind 0, hS_ind 1, hS_ind 2, hS_ind 3, hS_ind 4]
    have c10 := crossEdges_comm G (S 1) (S 0)
    have c20 := crossEdges_comm G (S 2) (S 0)
    have c21 := crossEdges_comm G (S 2) (S 1)
    have c30 := crossEdges_comm G (S 3) (S 0)
    have c31 := crossEdges_comm G (S 3) (S 1)
    have c32 := crossEdges_comm G (S 3) (S 2)
    have c40 := crossEdges_comm G (S 4) (S 0)
    have c41 := crossEdges_comm G (S 4) (S 1)
    have c42 := crossEdges_comm G (S 4) (S 2)
    have c43 := crossEdges_comm G (S 4) (S 3)
    omega
  rw [hce]; push_cast
  have hpair : ∀ i j : Fin 5, (crossEdges G (S i) (S j) : ℤ) =
      if hasBit mask i.val && hasBit mask j.val then (crossEdges G (Pnat P i.val) (Pnat P j.val) : ℤ) else 0 := by
    intro i j; dsimp only [S, Pnat]
    cases hasBit mask i.val <;> cases hasBit mask j.val <;> simp [crossEdges]
  simp only [pairs5, List.map, List.sum_cons, List.sum_nil, add_zero]
  rw [hpair 0 1, hpair 0 2, hpair 0 3, hpair 0 4, hpair 1 2, hpair 1 3, hpair 1 4, hpair 2 3, hpair 2 4, hpair 3 4]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 5).val = 2 from rfl,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
  ring

private lemma crossEdges_part_maskFinset {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 5 → Finset V)
    (hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j))
    (mask : Nat) (k : Nat) (hk : k < 5) (hnot : hasBit mask k = false) :
    (crossEdges G (Pnat P k) (maskFinset P mask) : ℤ) =
      (pairs5.map (fun pr =>
        if (pr.1 == k && hasBit mask pr.2) || (pr.2 == k && hasBit mask pr.1) then
          (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ)
        else 0)).sum := by
  let S : Fin 5 → Finset V := fun i => if hasBit mask i.val then P i else ∅
  have hd := five_part_disj_union P hdisj mask
  change Disjoint (S 0) (S 1) ∧ Disjoint (S 0 ∪ S 1) (S 2) ∧
    Disjoint (S 0 ∪ S 1 ∪ S 2) (S 3) ∧ Disjoint (S 0 ∪ S 1 ∪ S 2 ∪ S 3) (S 4) at hd
  have hce : crossEdges G (Pnat P k) (maskFinset P mask) =
      crossEdges G (Pnat P k) (S 0) + crossEdges G (Pnat P k) (S 1) +
      crossEdges G (Pnat P k) (S 2) + crossEdges G (Pnat P k) (S 3) +
      crossEdges G (Pnat P k) (S 4) := by
    change crossEdges G (Pnat P k) (S 0 ∪ S 1 ∪ S 2 ∪ S 3 ∪ S 4) = _
    simp only [crossEdges_union_right G hd.2.2.2, crossEdges_union_right G hd.2.2.1,
      crossEdges_union_right G hd.2.1, crossEdges_union_right G hd.1]
  rw [hce]; push_cast
  have hS : ∀ i : Fin 5, (crossEdges G (Pnat P k) (S i) : ℤ) =
      if hasBit mask i.val then (crossEdges G (Pnat P k) (Pnat P i.val) : ℤ) else 0 := by
    intro i; dsimp only [S, Pnat]
    cases hasBit mask i.val <;> simp [crossEdges]
  simp only [hS, pairs5, List.map, List.sum_cons, List.sum_nil, add_zero]
  interval_cases k <;>
    simp [hnot, crossEdges_comm G (Pnat P 1) (Pnat P 0),
      crossEdges_comm G (Pnat P 2) (Pnat P 0), crossEdges_comm G (Pnat P 2) (Pnat P 1),
      crossEdges_comm G (Pnat P 3) (Pnat P 0), crossEdges_comm G (Pnat P 3) (Pnat P 1),
      crossEdges_comm G (Pnat P 3) (Pnat P 2), crossEdges_comm G (Pnat P 4) (Pnat P 0),
      crossEdges_comm G (Pnat P 4) (Pnat P 1), crossEdges_comm G (Pnat P 4) (Pnat P 2),
      crossEdges_comm G (Pnat P 4) (Pnat P 3)] <;>
    ring

private lemma five_part_total_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 5 → Finset V)
    (hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j))
    (hind : ∀ i : Fin 5, ∀ x ∈ P i, ∀ y ∈ P i, ¬ G.Adj x y)
    (hcov : P 0 ∪ P 1 ∪ P 2 ∪ P 3 ∪ P 4 = Finset.univ) :
    (pairs5.map (fun pr => (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum =
      (G.edgeSet.ncard : ℤ) := by
  have h := crossEdges_maskFinset_self G P hdisj hind 31
  have hbit : ∀ i : Nat, i < 5 → hasBit 31 i = true := by intro i hi; interval_cases i <;> rfl
  have hmf : maskFinset P 31 = Finset.univ := by
    dsimp only [maskFinset]
    simp only [hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega),
      hbit 4 (by omega), ↓reduceIte, hcov]
  rw [hmf, crossEdges_univ_eq_two_mul] at h
  push_cast at h
  have hmap : (pairs5.map (fun pr =>
      if hasBit 31 pr.1 && hasBit 31 pr.2 then (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) else 0)) =
      pairs5.map (fun pr => (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ)) := by
    simp [pairs5, hasBit]
  rw [hmap] at h; omega

private lemma five_part_R_edges {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 5 → Finset V)
    (hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j))
    (hind : ∀ i : Fin 5, ∀ x ∈ P i, ∀ y ∈ P i, ¬ G.Adj x y) :
    (crossEdges G (Pnat P 2) (Pnat P 3) : ℤ) +
    (crossEdges G (Pnat P 2) (Pnat P 4) : ℤ) +
    (crossEdges G (Pnat P 3) (Pnat P 4) : ℤ) =
      ((G.induce ((P 2 ∪ P 3 ∪ P 4 : Finset V) : Set V)).edgeSet.ncard : ℤ) := by
  have h := crossEdges_maskFinset_self G P hdisj hind 28
  have hmf : maskFinset P 28 = P 2 ∪ P 3 ∪ P 4 := by
    dsimp only [maskFinset]; simp [hasBit]
  rw [hmf, crossEdges_self_eq_two_mul_induce] at h
  push_cast at h
  simp [pairs5, hasBit] at h
  omega

private lemma five_part_cut_sound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (P : Fin 5 → Finset V)
    (hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j))
    (hind : ∀ i : Fin 5, ∀ x ∈ P i, ∀ y ∈ P i, ¬ G.Adj x y)
    (hcov : P 0 ∪ P 1 ∪ P 2 ∪ P 3 ∪ P 4 = Finset.univ)
    (heRLo : 1744 * Fintype.card V ^ 2 < 100000 * (G.induce ((P 2 ∪ P 3 ∪ P 4 : Finset V) : Set V)).edgeSet.ncard)
    (heRHi : 100000 * (G.induce ((P 2 ∪ P 3 ∪ P 4 : Finset V) : Set V)).edgeSet.ncard < 2146 * Fintype.card V ^ 2)
    (G1 : List V5)
    (hG : ∀ g ∈ G1, 0 ≤ evalV5 (#(P 0)) (#(P 1)) (#(P 2)) (#(P 3)) (Fintype.card V) g)
    (cut : CutSpec) (hvalid : checkCutValid G1 cut = true) :
    let a := (#(P 0) : ℤ); let b := (#(P 1) : ℤ); let r1 := (#(P 2) : ℤ); let r2 := (#(P 3) : ℤ)
    let n := (Fintype.card V : ℤ)
    let lhs := evalV5 a b r1 r2 n (cutRhsV5 cut) * n ^ 2
    let rhs := (pairs5.map (fun pr =>
      evalV5 a b r1 r2 n (cutEdgeV5 cut pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum
    lhs ≤ rhs ∧ (isStrictCut cut = true → lhs < rhs) := by
  intro a b r1 r2 n lhs rhs
  have hn_pos : (0 : ℤ) < n := by dsimp only [n]; exact_mod_cast hn
  rcases cut with ⟨kind, mask, k, fk1, fk2⟩
  cases kind with
  | pureS =>
    have hfk := checkFk_sound hG hvalid
    rw [evalV5_sub, evalV5_maskSumV5 P hdisj hcov mask] at hfk
    have hhalf : evalV5 a b r1 r2 n v5Half = 5000 * n := by simp [evalV5, v5Half]
    rw [hhalf] at hfk
    have hge : Fintype.card V ≤ 2 * #(maskFinset P mask) := by omega
    have hgt := hH (maskFinset P mask : Set V) (by rw [Set.ncard_coe_finset]; omega)
    have hce := crossEdges_self_eq_two_mul_induce G (maskFinset P mask)
    have hself := crossEdges_maskFinset_self G P hdisj hind mask
    have hrhs_eq : rhs = 50 * (10000 * n) * (pairs5.map (fun pr =>
        if hasBit mask pr.1 && hasBit mask pr.2 then (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) else 0)).sum := by
      have h50 : evalV5 a b r1 r2 n (v5Scale 50 v5One) = 50 * (10000 * n) := by simp [evalV5, v5Scale, v5One]; ring
      have h0 : evalV5 a b r1 r2 n v5Zero = 0 := by simp [evalV5, v5Zero]
      have hterm : ∀ pr : Nat × Nat,
          evalV5 a b r1 r2 n (if hasBit mask pr.1 && hasBit mask pr.2 then v5Scale 50 v5One else v5Zero) *
            (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) =
          50 * (10000 * n) *
            (if hasBit mask pr.1 && hasBit mask pr.2 then (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) else 0) := by
        intro pr
        by_cases h : hasBit mask pr.1 && hasBit mask pr.2
        · rw [if_pos h, if_pos h, h50]
        · rw [if_neg h, if_neg h, h0]; ring
      dsimp only [rhs, cutEdgeV5]
      simp only [hterm, pairs5, List.map, List.sum_cons, List.sum_nil, add_zero]
      ring
    have hlhs_eq : lhs = (10000 * n) * n ^ 2 := by dsimp only [lhs, cutRhsV5, evalV5, v5One]; ring
    have hlt : lhs < rhs := by
      rw [hlhs_eq, hrhs_eq]
      have hedge : (Fintype.card V : ℤ) ^ 2 < 50 * ((G.induce (maskFinset P mask : Set V)).edgeSet.ncard : ℤ) := by
        exact_mod_cast hgt
      have hce_z : (crossEdges G (maskFinset P mask) (maskFinset P mask) : ℤ) =
          2 * ((G.induce (maskFinset P mask : Set V)).edgeSet.ncard : ℤ) := by exact_mod_cast hce
      nlinarith [hself, hce_z, hedge, hn_pos]
    exact ⟨le_of_lt hlt, fun _ => hlt⟩
  | fracF =>
    simp only [checkCutValid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hvalid
    rcases hvalid with ⟨⟨⟨hk, hnot⟩, hfk1_c⟩, hfk2_c⟩
    have h1 := checkFk_sound hG hfk1_c
    have h2 := checkFk_sound hG hfk2_c
    rw [evalV5_sub, evalV5_maskSumV5 P hdisj hcov mask] at h1
    rw [evalV5_sub, evalV5_add, evalV5_maskSumV5 P hdisj hcov mask, evalV5_v5Part P hdisj hcov k hk] at h2
    have hhalf : evalV5 a b r1 r2 n v5Half = 5000 * n := by simp [evalV5, v5Half]
    rw [hhalf] at h1 h2
    have hS_le : 2 * #(maskFinset P mask) ≤ Fintype.card V := by omega
    have hcov_k : Fintype.card V ≤ 2 * (#(Pnat P k) + #(maskFinset P mask)) := by omega
    have hdisj_k : Disjoint (Pnat P k) (maskFinset P mask) := by
      dsimp only [Pnat, maskFinset]; simp only [hk, ↓reduceDIte]
      have hd : ∀ i : Fin 5, Disjoint (P ⟨k, hk⟩) (if hasBit mask i.val then P i else ∅) := fun i => by
        by_cases hik : (⟨k, hk⟩ : Fin 5) = i
        · subst hik; simp [hnot]
        · split_ifs; exact hdisj _ _ hik; simp
      rw [Finset.disjoint_union_right, Finset.disjoint_union_right, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨⟨⟨hd 0, hd 1⟩, hd 2⟩, hd 3⟩, hd 4⟩
    have hI_k : ∀ x ∈ Pnat P k, ∀ y ∈ Pnat P k, ¬ G.Adj x y := by
      dsimp only [Pnat]; simp only [hk, ↓reduceDIte]; exact hind ⟨k, hk⟩
    have hcut := indep_bipartite_cut G hH (Pnat P k) (maskFinset P mask) hdisj_k hI_k hS_le hcov_k
    have hself := crossEdges_maskFinset_self G P hdisj hind mask
    have hpart := crossEdges_part_maskFinset G P hdisj mask k hk hnot
    have hpk : evalV5 a b r1 r2 n (v5Part k) = 10000 * (#(Pnat P k) : ℤ) := evalV5_v5Part P hdisj hcov k hk
    have hrem : evalV5 a b r1 r2 n (v5Sub v5Half (maskSumV5 mask)) =
        5000 * (n - 2 * (#(maskFinset P mask) : ℤ)) := by
      rw [evalV5_sub, hhalf, evalV5_maskSumV5 P hdisj hcov mask]; ring
    have hrhs_eq : rhs =
        50 * (10000 * (#(Pnat P k) : ℤ)) * (pairs5.map (fun pr =>
          if hasBit mask pr.1 && hasBit mask pr.2 then (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) else 0)).sum +
        50 * (5000 * (n - 2 * (#(maskFinset P mask) : ℤ))) * (pairs5.map (fun pr =>
          if (pr.1 == k && hasBit mask pr.2) || (pr.2 == k && hasBit mask pr.1) then
            (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) else 0)).sum := by
      have hterm : ∀ pr ∈ pairs5,
          evalV5 a b r1 r2 n (cutEdgeV5 ⟨.fracF, mask, k, fk1, fk2⟩ pr.1 pr.2) *
            (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) =
          50 * (10000 * (#(Pnat P k) : ℤ)) *
            (if hasBit mask pr.1 && hasBit mask pr.2 then (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) else 0) +
          50 * (5000 * (n - 2 * (#(maskFinset P mask) : ℤ))) *
            (if (pr.1 == k && hasBit mask pr.2) || (pr.2 == k && hasBit mask pr.1) then
              (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) else 0) := by
        intro pr _
        dsimp only [cutEdgeV5]
        by_cases h11 : hasBit mask pr.1 && hasBit mask pr.2
        · have hnot2 : ((pr.1 == k && hasBit mask pr.2) || (pr.2 == k && hasBit mask pr.1)) = false := by
            simp only [Bool.and_eq_true] at h11
            have hne1 : (pr.1 == k) = false := by
              cases he : (pr.1 == k); rfl
              rw [beq_iff_eq.mp he] at h11; rw [hnot] at h11; exact absurd h11.1 (by decide)
            have hne2 : (pr.2 == k) = false := by
              cases he : (pr.2 == k); rfl
              rw [beq_iff_eq.mp he] at h11; rw [hnot] at h11; exact absurd h11.2 (by decide)
            simp [hne1, hne2]
          rw [if_pos h11, if_pos h11, hnot2, if_neg (by decide), evalV5_scale, hpk]; ring
        · rw [if_neg h11, if_neg h11]
          by_cases h22 : (pr.1 == k && hasBit mask pr.2) || (pr.2 == k && hasBit mask pr.1)
          · rw [if_pos h22, if_pos h22, evalV5_scale, hrem]; ring
          · rw [if_neg h22, if_neg h22]; simp [evalV5, v5Zero]
      dsimp only [rhs]
      simp only [pairs5, List.map, List.sum_cons, List.sum_nil, add_zero] at hterm ⊢
      have ht := fun p (hp : p ∈ pairs5) => hterm p hp
      rw [ht (0,1) (by decide), ht (0,2) (by decide), ht (0,3) (by decide), ht (0,4) (by decide),
          ht (1,2) (by decide), ht (1,3) (by decide), ht (1,4) (by decide), ht (2,3) (by decide),
          ht (2,4) (by decide), ht (3,4) (by decide)]
      ring
    have hlhs_eq : lhs = 10000 * (#(Pnat P k) : ℤ) * n ^ 2 := by
      dsimp only [lhs, cutRhsV5]; rw [hpk]
    have hle : lhs ≤ rhs := by
      rw [hlhs_eq, hrhs_eq, ← hpart]
      nlinarith [hcut, hself]
    exact ⟨hle, by simp [isStrictCut]⟩
  | eRLo =>
    have hR := five_part_R_edges G P hdisj hind
    have hlo : 1744 * n ^ 2 < 100000 * ((G.induce ((P 2 ∪ P 3 ∪ P 4 : Finset V) : Set V)).edgeSet.ncard : ℤ) := by
      dsimp only [n]
      exact_mod_cast heRLo
    have hlhs_eq : lhs = 109 * (10000 * n) * n ^ 2 := by
      dsimp only [lhs, cutRhsV5, evalV5, v5Scale, v5One]; ring
    have hrhs_eq : rhs = 6250 * (10000 * n) *
        ((crossEdges G (Pnat P 2) (Pnat P 3) : ℤ) +
         (crossEdges G (Pnat P 2) (Pnat P 4) : ℤ) +
         (crossEdges G (Pnat P 3) (Pnat P 4) : ℤ)) := by
      norm_num [rhs, pairs5, cutEdgeV5, evalV5, v5Scale, v5One, v5Zero] <;> ring
    have hlt : lhs < rhs := by
      rw [hlhs_eq, hrhs_eq, hR]
      have hscaled := mul_lt_mul_of_pos_left hlo hn_pos
      nlinarith only [hscaled]
    exact ⟨le_of_lt hlt, fun _ => hlt⟩
  | eRHi =>
    have hR := five_part_R_edges G P hdisj hind
    have hhi : 100000 * ((G.induce ((P 2 ∪ P 3 ∪ P 4 : Finset V) : Set V)).edgeSet.ncard : ℤ) < 2146 * n ^ 2 := by
      dsimp only [n]
      exact_mod_cast heRHi
    have hlhs_eq : lhs = (-1073) * (10000 * n) * n ^ 2 := by
      dsimp only [lhs, cutRhsV5, evalV5, v5Scale, v5One]; ring
    have hrhs_eq : rhs = (-50000) * (10000 * n) *
        ((crossEdges G (Pnat P 2) (Pnat P 3) : ℤ) +
         (crossEdges G (Pnat P 2) (Pnat P 4) : ℤ) +
         (crossEdges G (Pnat P 3) (Pnat P 4) : ℤ)) := by
      norm_num [rhs, pairs5, cutEdgeV5, evalV5, v5Scale, v5One, v5Zero] <;> ring
    have hlt : lhs < rhs := by
      rw [hlhs_eq, hrhs_eq, hR]
      have hscaled := mul_lt_mul_of_pos_left hhi hn_pos
      nlinarith only [hscaled]
    exact ⟨le_of_lt hlt, fun _ => hlt⟩

private lemma checkCell_sound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (P : Fin 5 → Finset V)
    (hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j))
    (hind : ∀ i : Fin 5, ∀ x ∈ P i, ∀ y ∈ P i, ¬ G.Adj x y)
    (hcov : P 0 ∪ P 1 ∪ P 2 ∪ P 3 ∪ P 4 = Finset.univ)
    (heRLo : 1744 * Fintype.card V ^ 2 < 100000 * (G.induce ((P 2 ∪ P 3 ∪ P 4 : Finset V) : Set V)).edgeSet.ncard)
    (heRHi : 100000 * (G.induce ((P 2 ∪ P 3 ∪ P 4 : Finset V) : Set V)).edgeSet.ncard < 2146 * Fintype.card V ^ 2)
    (cert : CellCert)
    (hG : ∀ g ∈ cert.G, 0 ≤ evalV5 (#(P 0)) (#(P 1)) (#(P 2)) (#(P 3)) (Fintype.card V) g)
    (hGs : ∀ i : Nat, isStrictGIdx i = true →
      0 < evalV5 (#(P 0)) (#(P 1)) (#(P 2)) (#(P 3)) (Fintype.card V)
        ((v5One :: cert.G).getD i v5Zero))
    (hchk : checkCell cert = true) :
    cert.tnum * (Fintype.card V : ℤ) ^ 2 < cert.tden * (G.edgeSet.ncard : ℤ) := by
  set a := (#(P 0) : ℤ); set b := (#(P 1) : ℤ); set r1 := (#(P 2) : ℤ); set r2 := (#(P 3) : ℤ)
  set n := (Fintype.card V : ℤ)
  set G1 := v5One :: cert.G
  have hn_pos : (0 : ℤ) < n := by dsimp only [n]; exact_mod_cast hn
  have hG1 : ∀ g ∈ G1, 0 ≤ evalV5 a b r1 r2 n g := by
    intro g hg; simp only [G1, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp only [evalV5, v5One]; linarith
    · exact hG g hg
  simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hD, htden⟩, hcuts⟩, haAct⟩, hstrict⟩, hdecM⟩, hlenE⟩, hdecE⟩, hdecRhs⟩
  -- 1. M(z) ≥ D * n^2 > 0
  have hM_nn := checkV15_sound hG1 hdecM
  have hM_pos : 0 < evalV15 a b r1 r2 n cert.M := by
    dsimp only [evalV15] at hM_nn ⊢
    nlinarith [hM_nn, hD, hn_pos]
  -- 2. For every edge pair e, evalV15 (accumEdgeV15 e) ≤ evalV15 M
  have hE_le : ∀ pr ∈ pairs5,
      evalV15 a b r1 r2 n (accumEdgeV15 G1 cert.cuts cert.aAct pr.1 pr.2) ≤ evalV15 a b r1 r2 n cert.M := by
    intro pr hpr
    have hidx : ∃ k < 10, pairs5.getD k (0, 0) = pr := by
      simp only [pairs5, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
      · exact ⟨5, by omega, rfl⟩
      · exact ⟨6, by omega, rfl⟩
      · exact ⟨7, by omega, rfl⟩
      · exact ⟨8, by omega, rfl⟩
      · exact ⟨9, by omega, rfl⟩
    obtain ⟨k, hk, hget⟩ := hidx
    have hlen : cert.decE.length = 10 := beq_iff_eq.mp hlenE
    have hkE : k < cert.decE.length := by simpa [hlen] using hk
    have hmem : (pr, cert.decE[k]'hkE) ∈ List.zip pairs5 cert.decE := by
      rw [List.mem_iff_getElem]
      refine ⟨k, by simpa [pairs5, hlen] using hk, ?_⟩
      simp only [List.getElem_zip]
      congr 1
      rw [← hget, List.getD_eq_getElem _ _ (by simp [pairs5, hk])]
    have hchk_e := hdecE _ hmem
    have hnn := checkV15_sound hG1 hchk_e
    rw [evalV15_sub] at hnn; linarith
  -- 3. Active cuts foldl gives accumRhs * n^2 < ∑_{pairs5} accumEdge * e_{ij}
  have hfold_strict :
      ∀ (xs : List (Nat × Nat × ℤ)) (initR : V15) (initE : Nat → Nat → V15),
        evalV15 a b r1 r2 n initR * n ^ 2 ≤
          (pairs5.map (fun pr => evalV15 a b r1 r2 n (initE pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum →
        (∀ item ∈ xs, (item.1 < cert.cuts.length ∧ item.2.1 < G1.length) ∧ 0 < item.2.2) →
        let finalR := xs.foldl (fun acc item =>
          let cut := cert.cuts.getD item.1 ⟨.eRLo, 0, 0, ⟨1, []⟩, ⟨1, []⟩⟩
          v15Add acc (v15Scale item.2.2 (mulV5 (G1.getD item.2.1 v5Zero) (cutRhsV5 cut)))) initR
        let finalE := fun i j => xs.foldl (fun acc item =>
          let cut := cert.cuts.getD item.1 ⟨.eRLo, 0, 0, ⟨1, []⟩, ⟨1, []⟩⟩
          let ev := cutEdgeV5 cut i j
          if ev == v5Zero then acc else v15Add acc (v15Scale item.2.2 (mulV5 (G1.getD item.2.1 v5Zero) ev))) (initE i j)
        evalV15 a b r1 r2 n finalR * n ^ 2 ≤
          (pairs5.map (fun pr => evalV15 a b r1 r2 n (finalE pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum ∧
        ((evalV15 a b r1 r2 n initR * n ^ 2 <
            (pairs5.map (fun pr => evalV15 a b r1 r2 n (initE pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum ∨
          ∃ item ∈ xs, isStrictGIdx item.2.1 = true ∧
            isStrictCut (cert.cuts.getD item.1 ⟨.fracF, 0, 0, ⟨1, []⟩, ⟨1, []⟩⟩) = true) →
          evalV15 a b r1 r2 n finalR * n ^ 2 <
            (pairs5.map (fun pr => evalV15 a b r1 r2 n (finalE pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum) := by
    intro xs
    induction xs with
    | nil =>
      intro initR initE hinit _
      refine ⟨hinit, fun h => ?_⟩
      rcases h with hlt | ⟨_, hmem, _⟩
      · exact hlt
      · simp at hmem
    | cons item tl ih =>
      intro initR initE hinit hxs
      have hitem := hxs item (by simp)
      have hcut_mem : cert.cuts.getD item.1 ⟨.eRLo, 0, 0, ⟨1, []⟩, ⟨1, []⟩⟩ ∈ cert.cuts := by
        rw [List.getD_eq_getElem _ _ hitem.1.1]; exact List.getElem_mem hitem.1.1
      have hcut_eq : cert.cuts.getD item.1 ⟨.fracF, 0, 0, ⟨1, []⟩, ⟨1, []⟩⟩ =
          cert.cuts.getD item.1 ⟨.eRLo, 0, 0, ⟨1, []⟩, ⟨1, []⟩⟩ := by
        rw [List.getD_eq_getElem _ _ hitem.1.1, List.getD_eq_getElem _ _ hitem.1.1]
      set cut := cert.cuts.getD item.1 ⟨.eRLo, 0, 0, ⟨1, []⟩, ⟨1, []⟩⟩
      have hg_mem : G1.getD item.2.1 v5Zero ∈ G1 := by
        rw [List.getD_eq_getElem _ _ hitem.1.2]; exact List.getElem_mem hitem.1.2
      have hg_nn : 0 ≤ evalV5 a b r1 r2 n (G1.getD item.2.1 v5Zero) := hG1 _ hg_mem
      have hcs := five_part_cut_sound G hn hH P hdisj hind hcov heRLo heRHi G1 hG1 cut (hcuts cut hcut_mem)
      let nextR := v15Add initR (v15Scale item.2.2 (mulV5 (G1.getD item.2.1 v5Zero) (cutRhsV5 cut)))
      let nextE : Nat → Nat → V15 := fun i j =>
        let ev := cutEdgeV5 cut i j
        if ev == v5Zero then initE i j else v15Add (initE i j) (v15Scale item.2.2 (mulV5 (G1.getD item.2.1 v5Zero) ev))
      have hnext_rhs : (pairs5.map (fun pr => evalV15 a b r1 r2 n (nextE pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum =
          (pairs5.map (fun pr => evalV15 a b r1 r2 n (initE pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum +
          item.2.2 * evalV5 a b r1 r2 n (G1.getD item.2.1 v5Zero) *
          (pairs5.map (fun pr => evalV5 a b r1 r2 n (cutEdgeV5 cut pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum := by
        have hstep_e : ∀ pr : Nat × Nat,
            evalV15 a b r1 r2 n (nextE pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) =
            evalV15 a b r1 r2 n (initE pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) +
            item.2.2 * evalV5 a b r1 r2 n (G1.getD item.2.1 v5Zero) *
              (evalV5 a b r1 r2 n (cutEdgeV5 cut pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ)) := fun pr => by
          dsimp only [nextE]
          split_ifs with hz
          · have : cutEdgeV5 cut pr.1 pr.2 = v5Zero := beq_iff_eq.mp hz
            rw [this]; simp [evalV5, v5Zero]
          · rw [evalV15_add, evalV15_scale, evalV15_mulV5]; ring
        simp only [pairs5, List.map, List.sum_cons, List.sum_nil, add_zero, hstep_e]; ring
      have hnext_lhs : evalV15 a b r1 r2 n nextR * n ^ 2 =
          evalV15 a b r1 r2 n initR * n ^ 2 +
          item.2.2 * evalV5 a b r1 r2 n (G1.getD item.2.1 v5Zero) *
          (evalV5 a b r1 r2 n (cutRhsV5 cut) * n ^ 2) := by
        dsimp only [nextR]; rw [evalV15_add, evalV15_scale, evalV15_mulV5]; ring
      have hnext_le : evalV15 a b r1 r2 n nextR * n ^ 2 ≤
          (pairs5.map (fun pr => evalV15 a b r1 r2 n (nextE pr.1 pr.2) * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum := by
        rw [hnext_lhs, hnext_rhs]
        have hwt : 0 ≤ item.2.2 * evalV5 a b r1 r2 n (G1.getD item.2.1 v5Zero) := mul_nonneg (le_of_lt hitem.2) hg_nn
        have := mul_le_mul_of_nonneg_left hcs.1 hwt
        linarith
      have hrec := ih nextR nextE hnext_le (fun q hq => hxs q (by simp [hq]))
      refine ⟨hrec.1, fun hcond => hrec.2 ?_⟩
      rcases hcond with hlt0 | ⟨q, hqmem, hqs1, hqs2⟩
      · left; rw [hnext_lhs, hnext_rhs]
        have hwt : 0 ≤ item.2.2 * evalV5 a b r1 r2 n (G1.getD item.2.1 v5Zero) := mul_nonneg (le_of_lt hitem.2) hg_nn
        have := mul_le_mul_of_nonneg_left hcs.1 hwt
        linarith
      · simp only [List.mem_cons] at hqmem
        rcases hqmem with rfl | hqtl
        · left; rw [hnext_lhs, hnext_rhs]
          have hgi_pos : 0 < evalV5 a b r1 r2 n (G1.getD q.2.1 v5Zero) :=
            hGs q.2.1 hqs1
          have hwt_pos : 0 < q.2.2 * evalV5 a b r1 r2 n (G1.getD q.2.1 v5Zero) :=
            mul_pos hitem.2 hgi_pos
          rw [hcut_eq] at hqs2
          have := mul_lt_mul_of_pos_left (hcs.2 hqs2) hwt_pos
          linarith
        · right; exact ⟨q, hqtl, hqs1, hqs2⟩
  have hact := hfold_strict cert.aAct v15Zero (fun _ _ => v15Zero)
    (by simp [evalV15, v15Zero, pairs5]) haAct
  have hlt_cuts : evalV15 a b r1 r2 n (accumRhsV15 G1 cert.cuts cert.aAct) * n ^ 2 <
      (pairs5.map (fun pr => evalV15 a b r1 r2 n (accumEdgeV15 G1 cert.cuts cert.aAct pr.1 pr.2) *
        (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum :=
    hact.2 (Or.inr hstrict)
  -- 4. Bound edge sum by evalV15 M * e
  have hsum_le : (pairs5.map (fun pr => evalV15 a b r1 r2 n (accumEdgeV15 G1 cert.cuts cert.aAct pr.1 pr.2) *
        (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ))).sum ≤
      evalV15 a b r1 r2 n cert.M * (G.edgeSet.ncard : ℤ) := by
    rw [← five_part_total_edges G P hdisj hind hcov]
    have hterm : ∀ pr ∈ pairs5,
        evalV15 a b r1 r2 n (accumEdgeV15 G1 cert.cuts cert.aAct pr.1 pr.2) *
          (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) ≤
        evalV15 a b r1 r2 n cert.M * (crossEdges G (Pnat P pr.1) (Pnat P pr.2) : ℤ) := fun pr hpr =>
      mul_le_mul_of_nonneg_right (hE_le pr hpr) (Nat.cast_nonneg _)
    simp only [pairs5, List.map, List.sum_cons, List.sum_nil, add_zero] at hterm ⊢
    have h0 := hterm (0,1) (by decide); have h1 := hterm (0,2) (by decide)
    have h2 := hterm (0,3) (by decide); have h3 := hterm (0,4) (by decide)
    have h4 := hterm (1,2) (by decide); have h5 := hterm (1,3) (by decide)
    have h6 := hterm (1,4) (by decide); have h7 := hterm (2,3) (by decide)
    have h8 := hterm (2,4) (by decide); have h9 := hterm (3,4) (by decide)
    linarith
  -- 5. Combine with decRhs: tnum * M ≤ tden * accumRhs
  have hrhs_nn := checkV15_sound hG1 hdecRhs
  rw [evalV15_sub, evalV15_scale, evalV15_scale] at hrhs_nn
  have hmul_lt : cert.tden * (evalV15 a b r1 r2 n (accumRhsV15 G1 cert.cuts cert.aAct) * n ^ 2) <
      cert.tden * (evalV15 a b r1 r2 n cert.M * (G.edgeSet.ncard : ℤ)) :=
    mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt_cuts hsum_le) htden
  have hM_mul : cert.tnum * evalV15 a b r1 r2 n cert.M * n ^ 2 <
      cert.tden * evalV15 a b r1 r2 n cert.M * (G.edgeSet.ncard : ℤ) := by
    have h1 : cert.tnum * evalV15 a b r1 r2 n cert.M * n ^ 2 ≤
        cert.tden * evalV15 a b r1 r2 n (accumRhsV15 G1 cert.cuts cert.aAct) * n ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg n)
    linarith
  nlinarith [hM_pos, hM_mul]

/-! ### 5.1: 7 exact integer 5-partite degree-2 Handelman/SOS certificates (`decide +kernel`) -/
private abbrev gp := HTerm.gProd
private abbrev sq := HTerm.sqTerm


private def cell_C0a_e106 : CellCert :=
  ⟨53,500,[⟨10000,0,0,0,(-2385)⟩,⟨(-10000),0,0,0,2605⟩,⟨0,10000,0,0,(-2500)⟩,⟨0,(-10000),0,0,2642⟩,⟨(-10000),10000,0,0,0⟩,⟨10000,10000,0,0,(-5000)⟩,⟨(-10000),(-10000),0,0,5191⟩,⟨0,0,10000,(-10000),0⟩,⟨10000,10000,10000,20000,(-10000)⟩,⟨(-10000),(-10000),(-10000),(-10000),10000⟩,⟨0,0,(-10000),0,3550⟩,⟨0,(-10000),(-10000),0,5000⟩,⟨0,0,(-10000),0,2050⟩],25000000000000,⟨304870550591487,(-491991141220416),(-527125008908665),(-641453652228596),(-603548276369628),137571876439662,602427097458913,736515601134727,460906472334056,213833080941288,727628711024879,530318454674574,540088013140980,527904164034851,639020536829039⟩,[⟨.pureS,3,5,⟨1,[(6,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,25,5,⟨1,[(12,1)]⟩,⟨1,[]⟩⟩,⟨.fracF,2,0,⟨5000,[(0,1179),(4,5000)]⟩,⟨1,[(6,1)]⟩⟩,⟨.fracF,6,0,⟨1,[(12,1)]⟩,⟨6,[(0,1),(6,4),(8,4),(9,2)]⟩⟩,⟨.fracF,10,0,⟨1,[(8,1),(12,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,12,0,⟨1,[(6,1),(10,1)]⟩,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩⟩,⟨.fracF,18,0,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩,⟨1,[(6,1),(10,1)]⟩⟩,⟨.fracF,20,0,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩,⟨1,[(8,1),(12,1)]⟩⟩,⟨.fracF,28,0,⟨1,[(6,1)]⟩,⟨5000,[(0,1179),(4,5000)]⟩⟩,⟨.fracF,1,1,⟨2000,[(0,479),(2,2000)]⟩,⟨1,[(6,1)]⟩⟩,⟨.fracF,5,1,⟨1,[(5,1),(12,1)]⟩,⟨6,[(0,1),(6,4),(8,4),(9,2)]⟩⟩,⟨.fracF,9,1,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,17,1,⟨6000,[(0,479),(2,2000),(5,2000),(8,2000),(9,4000)]⟩,⟨1,[(6,1),(10,1)]⟩⟩,⟨.fracF,20,1,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩,⟨2,[(5,1),(8,1),(10,1)]⟩⟩,⟨.fracF,28,1,⟨1,[(6,1)]⟩,⟨2000,[(0,479),(2,2000)]⟩⟩,⟨.fracF,9,2,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩⟩,⟨.fracF,10,2,⟨1,[(8,1),(12,1)]⟩,⟨6000,[(0,479),(2,2000),(5,2000),(8,2000),(9,4000)]⟩⟩,⟨.fracF,17,2,⟨6000,[(0,479),(2,2000),(5,2000),(8,2000),(9,4000)]⟩,⟨1,[(8,1),(12,1)]⟩⟩,⟨.fracF,18,2,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩,⟨2,[(5,1),(8,1),(10,1)]⟩⟩,⟨.fracF,5,3,⟨1,[(5,1),(12,1)]⟩,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩⟩,⟨.fracF,6,3,⟨1,[(12,1)]⟩,⟨6000,[(0,479),(2,2000),(5,2000),(8,2000),(9,4000)]⟩⟩,⟨.fracF,17,3,⟨6000,[(0,479),(2,2000),(5,2000),(8,2000),(9,4000)]⟩,⟨1,[(12,1)]⟩⟩,⟨.fracF,18,3,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩,⟨1,[(5,1),(12,1)]⟩⟩,⟨.fracF,5,4,⟨1,[(5,1),(12,1)]⟩,⟨1,[(8,1),(12,1)]⟩⟩,⟨.fracF,6,4,⟨1,[(12,1)]⟩,⟨2,[(5,1),(8,1),(10,1)]⟩⟩,⟨.fracF,9,4,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨1,[(12,1)]⟩⟩,⟨.fracF,10,4,⟨1,[(8,1),(12,1)]⟩,⟨1,[(5,1),(12,1)]⟩⟩,⟨.eRHi,0,5,⟨1,[]⟩,⟨1,[]⟩⟩],[(0,6,11947),(0,13,1011),(1,6,5878),(2,0,16124),(2,10,18004),(2,11,24006),(3,13,856),(4,5,1890),(4,8,39108),(5,0,6584),(5,4,4016),(5,8,2110),(5,10,18797),(6,5,88544),(6,8,41769),(6,9,55678),(7,8,67141),(8,0,41),(9,0,13339),(9,8,8541),(9,10,23520),(10,13,6476),(11,6,9996),(11,8,22346),(12,1,40791),(12,4,48514),(12,8,3238),(13,8,3973),(14,0,11442),(14,8,14404),(14,10,1651),(15,0,19313),(15,1,28376),(15,4,16931),(15,8,27486),(15,9,28689),(16,0,22123),(16,5,49180),(16,9,15260),(17,0,16886),(17,1,65060),(17,8,50483),(18,0,10130),(18,5,26440),(18,8,93142),(19,0,1173),(19,4,3418),(19,9,112488),(19,12,77947),(20,0,10304),(20,5,53454),(20,9,100809),(21,0,13722),(21,9,14367),(21,12,86587),(22,0,20569),(22,2,35426),(22,5,14163),(22,10,4198),(23,0,21164),(23,1,30701),(23,4,43373),(23,10,12483),(23,12,17511),(24,0,34290),(24,5,12700),(24,10,7660),(24,11,739),(25,0,158),(25,10,96623),(25,12,24814),(26,5,9003),(26,10,109656),(26,11,17071),(26,13,71037),(27,6,7)],⟨450000000000000000,[gp 1 5 375899137583284125000000,gp 6 7 232637629708222575000000,sq 7 189366376790999800000000,gp 0 7 148127123359572620745000,gp 0 10 139849606810218750000000,sq 17 134403666791391150000000,sq 8 128311742238326650000000,gp 6 8 112333963453937100000000,gp 0 8 106530665698701750000000,gp 5 12 98083982880240750000000,gp 0 0 94717730819033077029583,gp 4 5 90816694711891875000000,gp 5 9 78088480133082750000000,gp 0 2 31306919930267110875000,sq 3 16489344466737450000000]⟩,[⟨68760000000000,[sq 0 149044046328058151800,gp 6 8 132845138601670765600,gp 3 5 65069246594400758000,sq 5 29934304209150715600,gp 6 9 12044364788206223000,gp 7 12 2328182272497000000,gp 0 6 178214806414899600,gp 0 3 44358334858481100,gp 0 8 29273505697614200,gp 0 9 14647086489190603,gp 9 11 891642361541400,sq 13 281215182609000,sq 11 252211284801900,sq 8 246837227493200,sq 12 208516584539700]⟩,⟨823265772000000000,[gp 3 13 3768386942702285730600900,gp 4 6 2902139925453725588376825,gp 6 9 1428465060808387245533820,gp 1 6 1409521877160980876209140,sq 4 855640266654964473884880,gp 6 13 433461758946764834055675,sq 11 405212261714368008072690,gp 6 12 148504690526565613862535,gp 4 8 75196451802015064626000,gp 5 7 75164531404847224252500,sq 18 32519394748862692828710,gp 1 9 24954633807258957708900,gp 13 13 8422753425026856374452,gp 9 13 6362320460200774827450,gp 11 13 4261507613356355745908]⟩,⟨13480377372000000000,[gp 5 8 38388733055089574659206320,gp 8 9 32940000734515277872042112,gp 6 13 28520545800301443785110686,gp 8 13 25947904868788710225007821,sq 0 13708430241147319291082084,gp 6 7 11428971189163029147338000,gp 4 6 9118817645751907407525375,sq 13 6769538902011513856284826,gp 3 7 1360980919949244774950000,gp 6 12 1224161714206798030455705,gp 1 13 690178741519408056993000,gp 7 8 524643962477417811567000,gp 4 9 267678911890957685860896,gp 7 9 119097207883350087600748,gp 10 13 42003825096172875726483]⟩,⟨186878220000000000,[gp 6 13 1375190292379014318867700,gp 9 13 653190637101002743562000,gp 3 5 645267370288902543979200,gp 6 8 520101908380232281231650,sq 0 454273135810095235039950,gp 6 7 423957994765375652115000,gp 5 9 188035536258647997939000,gp 6 10 6625865090414559775350,gp 7 9 4084575941169831900000,gp 0 13 233730653800209074440,gp 0 8 150810613839796657431,gp 1 13 45520235146402440000,gp 8 11 18865399320268187800,sq 11 8636964536561330850,sq 12 1710163015964974950]⟩,⟨15478540000000000,[gp 3 5 38054821901704045645900,gp 6 9 37122608006524203557700,gp 5 8 32099211805844451083200,gp 6 8 18151560827526029988700,gp 5 6 11407858770221204004250,sq 7 2983694856225300149650,sq 18 871281512031911352450,gp 8 13 353883988241853840000,sq 12 350663145195675952100,gp 7 13 179841421050385210000,gp 9 13 166281986918714860000,sq 13 85163416733267919200,sq 14 84805803463470520700,gp 0 13 16799147650605094989,gp 4 12 1983854198717000000]⟩,⟨747512880000000000,[gp 3 5 1832940756328340268400000,gp 6 13 1444317794995349143879200,gp 3 9 1423214008272854416173600,gp 5 9 678706189000947729822400,gp 6 7 455975227398795396450000,sq 0 244370227303902004738000,gp 6 12 59432757439591962403200,gp 7 8 36721386213446523180000,gp 0 13 1018474435732941773883,gp 0 9 352234090881315800769,gp 0 5 9150558106242479600,gp 8 9 9037943542936195200,gp 11 13 7963485051127625400,sq 14 5522188323994403400,gp 5 8 5279234697099072800]⟩,⟨30431249344800000000,[gp 4 6 97031739960322162307021880,gp 6 13 94675879482158495353604435,sq 0 93305239350482941887167136,gp 6 8 82811101698680970235661370,gp 3 13 55777631142538449232999200,sq 11 5442100007193734701161258,sq 7 4392320577866928742497246,gp 6 7 2709389891295883676329740,gp 6 10 1081604339407379344577130,gp 3 10 801968047542531700544376,gp 8 13 801799603727009345425441,gp 4 9 630797389744255762087296,gp 7 9 571732697576625625086948,gp 10 13 228507478175292238053323,gp 13 13 58928323725836556509900]⟩,⟨8450775000000000000,[gp 8 9 56999604351941882141890400,gp 6 9 19927058384685828293392600,sq 2 18766615834925425409486350,sq 14 15706094743972853928421875,sq 13 13627552874986990176609375,gp 3 6 5401583081947134114071300,gp 6 8 3939453918752890117636000,gp 8 13 3394378825369405839368400,gp 5 6 3119576040422274806776850,sq 8 125194847172989641995600,gp 0 6 13025270964698816182939,gp 4 4 11877464611108195875000,gp 0 13 10471225625673337464033,gp 0 9 3616835364485680379561,gp 4 12 812856376037670750000]⟩,⟨47610000000000,[gp 8 13 201942334300439580000,sq 0 108292346599214045925,sq 18 69145642819201136835,gp 5 8 67909527710962468800,gp 6 12 54072498673783190400,gp 6 13 42477210972438842713,gp 6 11 27397266051434043377,gp 13 13 22719612729672750000,gp 6 10 7820476943058980910,sq 7 2282074407699603315,gp 10 13 1425291824181000000,sq 12 1090133389942275150,sq 14 274677036157982550,sq 13 274673376906150300,gp 0 5 55807095192450]⟩,⟨238050000000000000,[gp 13 13 2839532158394173833900000,gp 6 8 1479450975697083119000000,gp 9 13 1264666858939424300000000,gp 8 9 613772903528639235070000,sq 0 422211219976887193125000,gp 2 6 373127057049789867930000,gp 6 7 233858435588756020660000,gp 11 13 3295872894755393100000,sq 11 1685393222034308508750,sq 12 1482585062180767991250,gp 12 13 1311257966590173000000,gp 9 10 854660402704633430000,gp 9 12 313891444141888140000,gp 0 6 143556382134707749629,gp 5 10 95316644763643395000]⟩],⟨450000000000000000,[gp 0 7 11460691692651100515000,gp 1 5 5483208085941375000000,gp 6 7 3453125464203525000000,sq 7 2815780077010600000000,sq 17 2025660056269050000000,gp 0 10 2010721558406250000000,sq 8 1922661368687550000000,gp 6 8 1779936941333700000000,gp 0 0 1752059821771917432101,gp 5 12 1580157347240250000000,gp 0 8 1535097968807250000000,gp 5 9 1366802946614250000000,gp 4 5 1208930269730625000000,gp 0 2 562406195843123625000,sq 3 155993262915150000000]⟩⟩
private theorem chk_C0a_e106 : checkCell cell_C0a_e106 = true := by decide +kernel

private def cell_C0b_e106 : CellCert :=
  ⟨53,500,[⟨10000,0,0,0,(-2385)⟩,⟨(-10000),0,0,0,2605⟩,⟨0,10000,0,0,(-2500)⟩,⟨0,(-10000),0,0,2642⟩,⟨(-10000),10000,0,0,0⟩,⟨10000,10000,0,0,(-5000)⟩,⟨(-10000),(-10000),0,0,5191⟩,⟨0,0,10000,(-10000),0⟩,⟨10000,10000,10000,20000,(-10000)⟩,⟨(-10000),(-10000),(-10000),(-10000),10000⟩,⟨0,0,(-10000),0,3550⟩,⟨0,(-10000),(-10000),0,5000⟩,⟨0,0,10000,0,(-2050)⟩],25000000000000,⟨178560550048182,(-208154394106840),(-311936655533132),(-323236304906716),(-429435952318186),338972446589,319943257839015,320163434950577,371687132576640,158499712030361,421100747726872,475165069780292,285491196522116,268603307952416,545169982372563⟩,[⟨.pureS,3,5,⟨1,[(6,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,11,5,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩,⟨1,[]⟩⟩,⟨.pureS,14,5,⟨400,[(0,41),(5,200),(9,200),(13,200)]⟩,⟨1,[]⟩⟩,⟨.pureS,25,5,⟨1,[(12,1)]⟩,⟨1,[]⟩⟩,⟨.fracF,2,0,⟨5000,[(0,1179),(4,5000)]⟩,⟨1,[(6,1)]⟩⟩,⟨.fracF,6,0,⟨1,[(12,1)]⟩,⟨6,[(0,1),(6,4),(8,4),(9,2)]⟩⟩,⟨.fracF,10,0,⟨1,[(8,1),(12,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,12,0,⟨1,[(6,1),(10,1)]⟩,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩⟩,⟨.fracF,18,0,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩,⟨1,[(6,1),(10,1)]⟩⟩,⟨.fracF,20,0,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩,⟨1,[(8,1),(12,1)]⟩⟩,⟨.fracF,24,0,⟨6,[(0,1),(6,4),(8,4),(9,2)]⟩,⟨1,[(12,1)]⟩⟩,⟨.fracF,28,0,⟨1,[(6,1)]⟩,⟨5000,[(0,1179),(4,5000)]⟩⟩,⟨.fracF,1,1,⟨2000,[(0,479),(2,2000)]⟩,⟨1,[(6,1)]⟩⟩,⟨.fracF,5,1,⟨1,[(5,1),(12,1)]⟩,⟨6,[(0,1),(6,4),(8,4),(9,2)]⟩⟩,⟨.fracF,9,1,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,12,1,⟨1,[(6,1),(10,1)]⟩,⟨400,[(0,41),(5,200),(9,200),(13,200)]⟩⟩,⟨.fracF,17,1,⟨400,[(0,41),(5,200),(9,200),(13,200)]⟩,⟨1,[(6,1),(10,1)]⟩⟩,⟨.fracF,28,1,⟨1,[(6,1)]⟩,⟨2000,[(0,479),(2,2000)]⟩⟩,⟨.fracF,9,2,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩⟩,⟨.fracF,10,2,⟨1,[(8,1),(12,1)]⟩,⟨400,[(0,41),(5,200),(9,200),(13,200)]⟩⟩,⟨.fracF,17,2,⟨400,[(0,41),(5,200),(9,200),(13,200)]⟩,⟨1,[(8,1),(12,1)]⟩⟩,⟨.fracF,18,2,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩,⟨2,[(5,1),(8,1),(10,1)]⟩⟩,⟨.fracF,5,3,⟨1,[(5,1),(12,1)]⟩,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩⟩,⟨.fracF,6,3,⟨1,[(12,1)]⟩,⟨400,[(0,41),(5,200),(9,200),(13,200)]⟩⟩,⟨.fracF,17,3,⟨400,[(0,41),(5,200),(9,200),(13,200)]⟩,⟨1,[(12,1)]⟩⟩,⟨.fracF,18,3,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩,⟨1,[(5,1),(12,1)]⟩⟩,⟨.fracF,5,4,⟨1,[(5,1),(12,1)]⟩,⟨1,[(8,1),(12,1)]⟩⟩,⟨.fracF,6,4,⟨1,[(12,1)]⟩,⟨2,[(5,1),(8,1),(10,1)]⟩⟩,⟨.fracF,9,4,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨1,[(12,1)]⟩⟩,⟨.fracF,10,4,⟨1,[(8,1),(12,1)]⟩,⟨1,[(5,1),(12,1)]⟩⟩,⟨.eRHi,0,5,⟨1,[]⟩,⟨1,[]⟩⟩],[(0,6,17364),(0,10,4698),(0,12,77),(1,6,540),(2,6,1716),(3,6,5587),(4,0,19835),(4,11,8849),(5,5,49465),(5,12,8965),(6,8,12710),(7,0,6385),(7,9,28117),(8,0,4744),(8,5,51647),(8,9,32356),(9,8,31651),(10,12,16698),(11,10,1675),(12,0,12914),(13,9,508),(13,12,14295),(14,8,31612),(15,5,9962),(15,9,44594),(16,13,1991),(17,0,10153),(17,8,6346),(17,10,13817),(18,0,15173),(18,1,11516),(18,8,4567),(18,10,27310),(19,0,22112),(19,5,11939),(19,10,18211),(20,0,12506),(20,1,107716),(20,8,69388),(21,0,16219),(21,5,35930),(21,8,50065),(21,10,4887),(22,0,2461),(22,9,115798),(22,11,12549),(22,12,29267),(23,0,7495),(23,9,87151),(23,11,10458),(24,0,16538),(24,9,6605),(24,12,34236),(25,0,6317),(25,5,33740),(25,9,36479),(25,11,15761),(26,0,24647),(26,1,97367),(26,4,33636),(26,10,2835),(26,12,4028),(27,0,18775),(27,5,40770),(27,8,8966),(27,10,51694),(28,0,11301),(28,12,88806),(29,0,8516),(29,10,22865),(29,11,68034),(30,6,1)],⟨5760000000000000000,[gp 1 5 5022224970031393200000000,gp 6 7 3301914972207854700000000,gp 5 9 1661503557793015800000000,sq 18 1486298814970080000000000,gp 0 0 1395716315424504125628313,sq 7 1127944929918193800000000,sq 17 920916240591713100000000,sq 8 844217028599333000000000,gp 5 8 618486547392021600000000,gp 0 2 505576682544429356400000,gp 12 12 489182491136674800000000,gp 0 7 483224778372856446570000,gp 0 9 252508139154355200000000,sq 14 68911005817791900000000,gp 0 11 55161926468664600000000]⟩,[⟨6325920000000000,[gp 3 5 14615491905290070080800,sq 0 6144580514808222671800,gp 6 13 5035653808434721567000,sq 5 1647847686961426903200,gp 6 8 809646325937821690000,gp 7 12 289500728040913700000,gp 6 9 139141869561671496200,gp 0 13 5569226583338481700,gp 0 5 2835347106250404929,gp 11 13 133567391633760000,gp 10 13 107595125307108000,gp 1 9 55524032076420000,gp 5 11 47512403569177200,gp 5 10 9721391292280800,gp 8 9 557548781335200]⟩,⟨182896000000000,[sq 4 548480873444292055560,sq 0 315245336463674608220,gp 5 9 199830198130106167120,gp 6 12 138731719646759473500,gp 3 9 107197130900241858000,gp 5 12 63498741059017064780,gp 2 5 33327923233847150000,gp 1 6 27518600962469750000,gp 6 6 11250440719208077900,gp 4 8 4807666796949100000,gp 0 12 97471336169871181,gp 0 9 35996084408091010,gp 9 10 12207247472057120,sq 14 3809363766734680,gp 11 12 1441474794601800]⟩,⟨5527272600000000000,[gp 9 13 29011664629941954187338000,gp 1 5 11219467902186827853150000,sq 13 8955039156619111396415000,gp 6 9 8704748061213646586922000,gp 6 12 8583521767488644755743000,gp 5 13 3920257540646226391251000,gp 4 5 2367995083500553709275000,gp 0 6 1299512494739968404270219,gp 6 7 1132071803964568092060000,sq 18 289603777198878042822000,gp 5 8 76495918782222816664000,sq 2 21031879414289161420000,gp 0 1 20765645529047749138950,gp 7 8 8860303911464656200000,gp 13 13 2104139753715863043000]⟩,⟨541672714800000000,[sq 0 1956315246666800839520899,gp 9 12 941827068040996395230448,gp 5 13 894042643060291950296946,gp 1 6 762186156480721946894340,gp 6 11 191639760045442350979858,sq 18 188865117286569672453540,gp 6 9 142398987323809089092856,gp 2 5 67420142933572633021660,gp 1 12 27071975642859856674000,gp 6 6 12692152373432034956413,gp 7 8 11055507985985357160000,gp 6 12 2287103053556611852832,gp 9 11 990914192183785254000,gp 5 8 909341801286707838840,sq 13 16019721869100089616]⟩,⟨252641430000000000,[sq 0 470594504667193823267025,gp 5 13 401150313251130846799700,gp 6 10 311339267161339926161375,gp 6 8 250530448546577733934825,sq 5 132031817885641460760000,gp 3 5 43142739164048921788700,gp 0 6 26746117499235988400674,gp 4 12 18676823037165309065000,gp 5 8 9662082048007724614100,gp 5 9 4826580136580968562950,gp 0 13 262639112342569359362,gp 7 9 181028308404492720000,gp 11 13 13787790059622315600,gp 9 13 4178629143750974400,sq 7 1398615254565650100]⟩,⟨4063857672000000000,[gp 9 13 13750485329334649107828000,gp 5 12 9179364729212799497208040,gp 3 9 7708197433487387108603520,gp 3 5 4224795337092327398518360,sq 14 3494059366829144733396000,sq 5 3097296537735218423668560,gp 5 9 1273257515635792095072720,gp 5 6 1153243475327698077780240,gp 6 11 309698234153270263311400,gp 3 11 194745611272130233780000,gp 4 8 150208109863087025400000,gp 0 6 51677983030886440406703,sq 18 45241829746963351661040,gp 10 12 12271628125366576115520,gp 13 13 10360356111047825400000]⟩,⟨600000000000,[gp 9 12 984555779341215000,sq 0 967034341047422000,gp 3 5 935592604038486000,gp 5 12 588760277504557000,sq 7 23124002279440000,sq 18 19999544959466000,gp 5 11 9544265780900000,sq 11 2790857828280000,gp 12 13 2148666372063000,gp 8 12 1406010796542000,sq 13 1356777814236000,gp 0 12 416108014221915,gp 5 10 263018845716000,gp 2 6 241039258294000,gp 0 6 111857448888413]⟩,⟨101478300000000000,[gp 9 13 912579169149528064800000,gp 6 9 267283152801591378667500,gp 6 13 97216299852710490675000,gp 13 13 65946063237158355000000,sq 2 57977965085910910077750,gp 5 6 17021929609285558019250,gp 3 6 16754677876089198406500,gp 6 8 16597854235815930585000,sq 13 15878795852883286958250,gp 7 12 3630273820606957500000,sq 8 204640242202424888000,sq 7 202018862997554077000,gp 0 5 36874184414292597189,gp 1 5 4815163304777364000,gp 5 8 1131203800058409000]⟩,⟨3949311393000000000000,[gp 12 13 21139296067526349491419500000,sq 0 16268577075418400912804650000,gp 5 13 8587554681548127752836335000,gp 6 12 7764826813340891361109065000,sq 4 5193184615135034209923710000,gp 4 6 3771939157658044133125945000,sq 18 3056558841709482133253970000,sq 7 2063618291838763212447180000,gp 1 1 1593643879495321800000000000,gp 5 7 958179508167148572366750000,gp 0 6 201213876464302639997729081,gp 10 13 1311897568240141668000000,gp 9 12 244940031141952684680000,sq 14 242395038507891314137500,sq 13 191343312120647133922500]⟩,⟨44281440000000000,[gp 13 13 317541592588704628620000,gp 9 12 226616078032647577326400,gp 6 13 162779004757335243694200,gp 3 9 119846194579041733434000,sq 5 63081861373835012116800,gp 12 12 50136740310305492776800,gp 3 5 48698266567050937188800,gp 5 9 27931192040662600839800,sq 0 25725521313215440921400,gp 6 8 8687940743029502704400,gp 7 12 2524150441116386740000,gp 8 13 836698354873244936800,gp 9 11 174012158592171063600,gp 0 5 23868445420883337967,sq 14 551566579265326800]⟩],⟨173124000000000000000,[gp 5 6 1887847095143686070480000000,gp 0 7 15423098486549191922640000,gp 1 5 10534755504601208430000000,gp 1 7 8384142194015269070000000,gp 0 0 3568410719432155737115207,sq 18 2179228908294417920000000,gp 12 12 1661730207556163940000000,sq 7 1466422683997925640000000,sq 17 1382307914485335140000000,sq 14 1222262891238760440000000,sq 8 1044997086793451400000000,gp 7 11 1032838070341800000000000,gp 0 2 938732802454769015347000,gp 0 9 390219597021310560000000,sq 12 142267341446493240000000]⟩⟩
private theorem chk_C0b_e106 : checkCell cell_C0b_e106 = true := by decide +kernel

private def cell_C1_e106 : CellCert :=
  ⟨53,500,[⟨10000,0,0,0,(-2385)⟩,⟨(-10000),0,0,0,2605⟩,⟨0,10000,0,0,(-2500)⟩,⟨0,(-10000),0,0,2642⟩,⟨(-10000),10000,0,0,0⟩,⟨10000,10000,0,0,(-5000)⟩,⟨(-10000),(-10000),0,0,5191⟩,⟨0,0,10000,(-10000),0⟩,⟨10000,10000,10000,20000,(-10000)⟩,⟨(-10000),(-10000),(-10000),(-10000),10000⟩,⟨0,0,(-10000),0,3550⟩,⟨(-10000),0,(-10000),0,5000⟩,⟨0,10000,10000,0,(-5000)⟩,⟨0,(-10000),0,(-10000),5000⟩],25000000000000,⟨32004133331555,(-43860858488823),84213498852085,25892412884867,1794722708316,48100988120539,(-39923171496442),67135832880393,31695486058512,(-27600798652611),(-36432808818456),(-27600798652611),9334112928548,(-4994580757889),0⟩,[⟨.pureS,3,5,⟨1,[(6,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,6,5,⟨1,[(13,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,13,5,⟨1,[(9,1),(14,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,26,5,⟨1,[(12,1)]⟩,⟨1,[]⟩⟩,⟨.fracF,2,0,⟨5000,[(0,1179),(4,5000)]⟩,⟨1,[(6,1)]⟩⟩,⟨.fracF,10,0,⟨1,[(14,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,12,0,⟨1,[(6,1),(10,1)]⟩,⟨1,[(9,1),(14,1)]⟩⟩,⟨.fracF,18,0,⟨1,[(9,1),(14,1)]⟩,⟨1,[(6,1),(10,1)]⟩⟩,⟨.fracF,20,0,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩,⟨1,[(14,1)]⟩⟩,⟨.fracF,28,0,⟨1,[(6,1)]⟩,⟨5000,[(0,1179),(4,5000)]⟩⟩,⟨.fracF,1,1,⟨2000,[(0,479),(2,2000)]⟩,⟨1,[(6,1)]⟩⟩,⟨.fracF,4,1,⟨200,[(0,29),(11,200)]⟩,⟨1,[(13,1)]⟩⟩,⟨.fracF,5,1,⟨1,[(12,1)]⟩,⟨6,[(0,1),(6,4),(8,4),(9,2)]⟩⟩,⟨.fracF,9,1,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,17,1,⟨4000,[(0,479),(2,2000),(9,2000),(13,2000)]⟩,⟨1,[(6,1),(10,1)]⟩⟩,⟨.fracF,20,1,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩,⟨2,[(5,1),(8,1),(10,1)]⟩⟩,⟨.fracF,25,1,⟨1,[(13,1)]⟩,⟨200,[(0,29),(11,200)]⟩⟩,⟨.fracF,28,1,⟨1,[(6,1)]⟩,⟨2000,[(0,479),(2,2000)]⟩⟩,⟨.fracF,2,2,⟨5000,[(0,1179),(4,5000)]⟩,⟨1,[(13,1)]⟩⟩,⟨.fracF,9,2,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨1,[(9,1),(14,1)]⟩⟩,⟨.fracF,10,2,⟨1,[(14,1)]⟩,⟨4000,[(0,479),(2,2000),(9,2000),(13,2000)]⟩⟩,⟨.fracF,17,2,⟨4000,[(0,479),(2,2000),(9,2000),(13,2000)]⟩,⟨1,[(14,1)]⟩⟩,⟨.fracF,18,2,⟨1,[(9,1),(14,1)]⟩,⟨2,[(5,1),(8,1),(10,1)]⟩⟩,⟨.fracF,25,2,⟨1,[(13,1)]⟩,⟨5000,[(0,1179),(4,5000)]⟩⟩,⟨.fracF,5,3,⟨1,[(12,1)]⟩,⟨1,[(9,1),(14,1)]⟩⟩,⟨.fracF,18,3,⟨1,[(9,1),(14,1)]⟩,⟨1,[(12,1)]⟩⟩,⟨.fracF,5,4,⟨1,[(12,1)]⟩,⟨1,[(14,1)]⟩⟩,⟨.fracF,10,4,⟨1,[(14,1)]⟩,⟨1,[(12,1)]⟩⟩,⟨.eRHi,0,5,⟨1,[]⟩,⟨1,[]⟩⟩],[(0,6,12649),(0,11,10969),(1,0,758),(1,5,28481),(1,9,1014),(2,4,4100),(3,5,3226),(3,12,13782),(4,0,5059),(5,0,8870),(6,0,10739),(6,9,60980),(7,0,6499),(7,10,9849),(8,8,13233),(8,14,65186),(9,0,1969),(10,0,19932),(11,0,5393),(12,1,956),(13,0,420),(14,0,3105),(14,10,5430),(15,0,333),(15,10,23909),(16,0,8794),(17,0,10556),(18,0,14117),(19,0,16074),(19,9,6120),(20,0,16933),(20,9,881),(21,0,11567),(21,8,2921),(21,14,16389),(22,0,14665),(23,0,4676),(24,0,13795),(25,0,14048),(26,0,14039),(27,0,13925),(28,6,1)],⟨12000000000000000,[gp 0 13 4204302940988510753800,gp 0 0 2995519269210846322871,gp 5 10 1966686246798204000000,gp 2 12 1345441795131608000000,gp 6 7 1220314927461522000000,gp 0 5 1213226693028886201100,gp 9 14 1095220263407928000000,gp 5 12 935755054144592000000,sq 11 564856651451536000000,sq 13 406395968841080000000,gp 6 9 405268947902798000000,gp 7 11 350168861136278000000,sq 15 148840931133144000000,gp 0 6 71396973507358664900,gp 0 9 27889510724591000000]⟩,[⟨484594102817600000000000,[gp 9 13 164014980119202511012271185500,gp 12 12 127156523999756049827105631968,sq 13 85922111784739439682656438000,gp 6 7 73958204128245880033524299000,gp 4 5 70731600991116834601964209500,gp 1 8 44633646365345673880568786000,gp 5 10 44124517578030033742329192000,gp 4 13 18713821969345402104616242500,gp 6 9 15540621541950452196035394500,gp 1 13 14339435675806534793441209000,gp 10 12 11827392037338547751360944532,sq 11 5093087237494624257139506883,gp 0 4 4356462210289973406380871250,sq 8 2380458941228126334692749013,gp 3 4 729218389096678782214421000]⟩,⟨204026726725860000000000,[sq 2 549373208676458896618815116550,gp 6 12 380588841305293182888540927400,gp 4 8 267143019191261557954472566000,gp 1 8 190543190603131370243184559200,gp 8 13 144535079711882981197057416200,gp 1 14 116560380864041863099074168000,gp 9 12 114025649219460642657689967200,gp 6 6 99971373310268750450393464150,gp 4 4 57898274414451976589278125000,gp 0 1 41774601240729265373021994250,gp 7 9 25652110667894603603053000000,sq 14 23567564964674740257216022425,gp 0 13 8476949102072858453864080532,sq 13 7873267292291107426239924825,sq 7 4747730156266691087879527200]⟩,⟨176333552509122000000000000,[gp 7 9 368475223973262749666041800000000,gp 9 13 205956983501281726249598355330000,sq 2 200926489879087304445621200070000,sq 13 63947762356438840673192483490000,gp 1 13 62652674033822244078303368850000,gp 4 13 50640827360759340656305787640000,gp 4 5 20817850963708857854572500000000,gp 6 7 20770066989120413622933600000000,gp 0 13 9214918886828372054637849531237,gp 10 12 6510092850906556206742822800000,gp 12 12 5684812830127636982404053930000,sq 3 3988312971786012781905092040000,gp 1 8 1618979362807273457162340000000,sq 7 1181551904119766619886367660000,sq 8 129190461073051462651429420000]⟩,⟨5554718400000000,[gp 6 9 9616575189079626387800,gp 9 12 8699494362583130120248,sq 2 5285575186022039024760,gp 6 12 5246096949951873693584,gp 11 12 5126695994628102959400,gp 3 11 1814688363991070568000,gp 4 8 1519187721796197600000,gp 6 6 1437039385546632108056,gp 3 6 1393935975931863860632,gp 0 12 778279195308562714137,sq 13 752964658278759352268,gp 9 11 109225563334746713600,sq 14 86122229067810106252,gp 6 11 47199765613524194800,sq 18 1838432565062896320]⟩,⟨3268636767000000000000,[gp 6 9 1991453839389115136995410000,gp 2 12 1531587491767965072285075000,sq 2 790133398492193803946085000,gp 11 13 595059658934070024224675000,gp 6 6 349525338505255416480515000,gp 1 13 307537594499529556722250000,sq 13 217797384057151941097770000,gp 4 8 92165808097149412188750000,gp 7 12 83896795622800947384345000,gp 9 11 71751280255375043612025000,gp 0 1 52122830975582846176370750,gp 0 12 36637264576244467439616598,gp 0 4 36126287708612112952606875,gp 12 13 36021596304080309963995000,sq 18 18192843565051891091620000]⟩,⟨1633552000000000000,[gp 0 12 402023540615346574268380,gp 5 12 341452247506908758820000,gp 1 9 304190771763108200000000,gp 6 7 183110607903429028570000,gp 5 10 174173361965004043280000,gp 12 12 156184098570925543320000,gp 9 10 77152897915373556160000,gp 0 1 49515648559209395000000,gp 6 14 42416780101979773660000,gp 2 12 38083741311587174440000,sq 0 25980249480086358950000,sq 7 16483567460748595680000,gp 0 6 13397794068143033214313,gp 6 8 2824562592595557300000,sq 13 1488422171002437800000]⟩,⟨191610498325600000000,[gp 6 9 135025800235017880811166952,gp 1 13 58679475297371441758406870,gp 9 13 50938142823552967659216883,gp 7 12 48134929611419108998020000,sq 13 35255336045687987011039744,gp 11 13 34374262763358411761359069,gp 1 6 32452962430076635348996000,gp 5 12 16717817081762458288418307,sq 2 16364821024597972866879333,gp 4 8 14646106259874607784440570,gp 1 8 13476553191017347359404644,gp 6 6 12571201526684220448767972,sq 18 7663170646102828723754531,gp 10 10 5633856422669621974532913,gp 8 12 3910502961084659085917516]⟩,⟨3125001326000000000000,[gp 7 9 3125455501468852199868100000,gp 2 9 2477196758915865037607020000,gp 5 9 1190989076689360258057170000,gp 4 13 829839993449633651910920000,gp 9 12 624993714539236049804070000,sq 14 546953357083150000000000000,gp 12 12 369731510243548482350550000,gp 7 11 356107463259695853216180000,gp 1 8 222096097432427773458160000,gp 6 7 148376025573858289900010000,gp 5 12 128557446311569581232960000,gp 1 13 96589006399325105359350000,gp 5 11 26932762777859561183860000,gp 0 7 26922526130095846658251100,gp 0 12 12938755244443040099664311]⟩,⟨45585663200000000000,[gp 1 12 70069596201561182978378000,gp 6 9 54972101374701376673324000,gp 6 6 20122102495245328207608000,gp 12 14 19085375797941310058982000,gp 0 12 18447157608298232927332153,gp 1 5 9264912624448869740000000,sq 13 6001751678304553179800000,gp 0 6 5384062123711428626777000,gp 9 11 4153848141553258568832000,gp 8 12 2931672482745066916966000,sq 18 2222883456264643031200000,gp 3 6 1951458341179263621716000,gp 9 12 1318999882050679763666000,gp 1 9 1256569109132090415360000,gp 0 1 355346723022383290000000]⟩,⟨5219015628608400000000,[gp 5 12 1210249335207833663354406468,gp 1 9 649260520622987394078990544,gp 0 13 597315515600291727706352193,gp 6 7 500577631745089970972555656,gp 12 12 334807981458140007449393076,gp 4 9 278780761043863960473621320,gp 7 12 253438016350193133733350000,gp 13 14 211165324111819110664710756,gp 5 10 189979400249886975384610908,gp 9 14 186620232691024548266041968,gp 0 4 182154832505446944524617500,gp 4 6 152074265097786953229774012,gp 6 8 79338290055930607138373708,sq 11 78707619638966739941749296,sq 13 73633211435770589147583660]⟩],⟨36000000000000000,[gp 0 6 6482719987329972280900,gp 0 13 1917858732826790145800,gp 0 0 1750283783725434663511,gp 5 10 871886759085564000000,gp 2 12 596754574074328000000,gp 6 7 545426533618002000000,gp 0 5 532258133407094025100,gp 9 14 483978118139448000000,gp 5 12 444946391009872000000,sq 11 243792419205776000000,sq 13 181040954268280000000,gp 6 9 178737283455118000000,gp 7 11 161651079331798000000,sq 15 76291949830104000000,gp 0 9 8817794790031000000]⟩⟩
private theorem chk_C1_e106 : checkCell cell_C1_e106 = true := by decide +kernel

private def cell_C2_e106 : CellCert :=
  ⟨53,500,[⟨10000,0,0,0,(-2385)⟩,⟨(-10000),0,0,0,2605⟩,⟨0,10000,0,0,(-2500)⟩,⟨0,(-10000),0,0,2642⟩,⟨(-10000),10000,0,0,0⟩,⟨10000,10000,0,0,(-5000)⟩,⟨(-10000),(-10000),0,0,5191⟩,⟨0,0,10000,(-10000),0⟩,⟨10000,10000,10000,20000,(-10000)⟩,⟨(-10000),(-10000),(-10000),(-10000),10000⟩,⟨0,0,(-10000),0,3550⟩,⟨(-10000),0,(-10000),0,5000⟩,⟨0,10000,10000,0,(-5000)⟩,⟨0,10000,0,10000,(-5000)⟩],250000000000000,⟨332966326968354,0,335067346063292,184930731498068,150136614565224,0,0,0,0,0,0,0,0,0,0⟩,[⟨.pureS,3,5,⟨1,[(6,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,6,5,⟨1,[(13,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,10,5,⟨1,[(14,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,13,5,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩,⟨1,[]⟩⟩,⟨.fracF,5,1,⟨1,[(12,1)]⟩,⟨6,[(0,1),(6,4),(8,4),(9,2)]⟩⟩,⟨.fracF,9,1,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,21,1,⟨1,[(14,1)]⟩,⟨4,[(0,1),(6,2),(8,2),(10,2)]⟩⟩,⟨.fracF,25,1,⟨1,[(13,1)]⟩,⟨200,[(0,29),(11,200)]⟩⟩,⟨.fracF,9,2,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩⟩,⟨.fracF,25,2,⟨1,[(13,1)]⟩,⟨5000,[(0,1179),(4,5000)]⟩⟩,⟨.fracF,5,3,⟨1,[(12,1)]⟩,⟨30000,[(0,2101),(1,10000),(4,20000),(8,10000),(9,20000)]⟩⟩,⟨.eRLo,0,5,⟨1,[]⟩,⟨1,[]⟩⟩],[(0,0,97403),(1,0,98702),(2,0,97917),(3,0,18358),(4,0,50521),(5,0,50521),(6,0,100533),(7,0,67522),(8,0,159595),(9,0,36986),(10,0,159595),(11,0,588)],⟨100000000,[gp 0 0 231732923179347,gp 0 5 112602460923918,gp 0 13 109862424215456,gp 0 9 75068307282612,gp 0 6 37534153641306]⟩,[⟨750000000000,[gp 0 1 3789069134841770000,gp 0 4 3789063269683540000,gp 0 8 749437121077280000,gp 0 0 3757040230255877,gp 0 9 5865158230000]⟩,⟨82325000000,[gp 0 1 655689692013575736,gp 0 4 620532198557791255,gp 0 14 121113514467972130,gp 0 9 1243226736424264,gp 0 11 1242624530639783]⟩,⟨82325000000,[gp 0 1 655687099513575736,gp 0 4 332404454807791255,gp 0 14 121108329467972130,gp 0 9 1245819236424264,gp 0 11 1245217030639783]⟩,⟨250000000000,[gp 0 4 1263019134841770000,gp 0 0 522354560917426843,gp 0 7 187670768206530000,gp 0 9 187670768206530000,gp 0 11 187668939461360000]⟩,⟨52525000000,[gp 0 8 187655791949616094,gp 0 1 131435647500000000,gp 0 4 130190518750000000,gp 0 13 40914722269744123,gp 0 9 1245128750000000]⟩,⟨23375000000,[gp 0 4 94735197762326605,gp 0 14 94140852404621110,gp 0 1 93487212013575736,gp 0 12 34440793263575736,gp 0 11 1247985748750869]⟩,⟨500000000000,[gp 0 0 2470040408234566511,gp 0 1 1263019134841770000,gp 0 4 1263019134841770000,gp 0 10 1263019134841770000,gp 0 8 499622792332110000]⟩,⟨52525000000,[gp 0 1 837787525000000000,gp 0 4 837302312500000000,gp 0 14 497025200550383906,gp 0 13 418651540469360217,gp 0 9 485212500000000]⟩,⟨58950000000,[gp 0 4 295830370556447747,gp 0 14 87525965271539386,gp 0 9 489784507330081,gp 0 12 489353289218995,gp 0 7 431218111086]⟩,⟨6550000000,[gp 0 4 9945735617383083,gp 0 14 9724531141282154,gp 0 9 54708556370009,gp 0 12 54660643246555,gp 0 7 47913123454]⟩],⟨150000000000,[gp 0 4 6455579012031714000,gp 0 0 71090992908394407,gp 0 7 25115329322762000,gp 0 9 25115329322762000,gp 0 8 16466516580832000]⟩⟩
private theorem chk_C2_e106 : checkCell cell_C2_e106 = true := by decide +kernel

private def cell_C3_e106 : CellCert :=
  ⟨53,500,[⟨10000,0,0,0,(-2385)⟩,⟨(-10000),0,0,0,2605⟩,⟨0,10000,0,0,(-2500)⟩,⟨0,(-10000),0,0,2642⟩,⟨(-10000),10000,0,0,0⟩,⟨10000,10000,0,0,(-5000)⟩,⟨(-10000),(-10000),0,0,5191⟩,⟨0,0,10000,(-10000),0⟩,⟨10000,10000,10000,20000,(-10000)⟩,⟨(-10000),(-10000),(-10000),(-10000),10000⟩,⟨0,0,(-10000),0,3550⟩,⟨10000,0,10000,0,(-5000)⟩,⟨0,(-10000),0,(-10000),5000⟩],2500000000000,⟨(-2353285667384),11082901559217,8917481487752,9995285959275,155761904804,(-2485072680960),(-2775924073572),(-1520302241404),(-1844020904780),998000945602,2076544775283,3592514697372,458112669393,(-454470894160),0⟩,[⟨.pureS,3,5,⟨1,[(6,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,5,5,⟨1,[(12,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,6,5,⟨1,[(5,1),(12,1)]⟩,⟨1,[]⟩⟩,⟨.fracF,2,0,⟨5000,[(0,1179),(4,5000)]⟩,⟨1,[(6,1)]⟩⟩,⟨.fracF,4,0,⟨200,[(0,29),(11,200)]⟩,⟨1,[(12,1)]⟩⟩,⟨.fracF,10,0,⟨1,[(13,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,12,0,⟨1,[(6,1),(10,1)]⟩,⟨10000,[(0,1179),(4,5000),(9,5000),(12,5000)]⟩⟩,⟨.fracF,18,0,⟨10000,[(0,1179),(4,5000),(9,5000),(12,5000)]⟩,⟨1,[(6,1),(10,1)]⟩⟩,⟨.fracF,20,0,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩,⟨1,[(13,1)]⟩⟩,⟨.fracF,28,0,⟨1,[(6,1)]⟩,⟨5000,[(0,1179),(4,5000)]⟩⟩,⟨.fracF,1,1,⟨2000,[(0,479),(2,2000)]⟩,⟨1,[(6,1)]⟩⟩,⟨.fracF,9,1,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,12,1,⟨1,[(6,1),(10,1)]⟩,⟨6000,[(0,479),(2,2000),(5,2000),(8,2000),(9,4000)]⟩⟩,⟨.fracF,17,1,⟨6000,[(0,479),(2,2000),(5,2000),(8,2000),(9,4000)]⟩,⟨1,[(6,1),(10,1)]⟩⟩,⟨.fracF,20,1,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩,⟨2,[(5,1),(8,1),(10,1)]⟩⟩,⟨.fracF,25,1,⟨1,[(5,1),(12,1)]⟩,⟨200,[(0,29),(11,200)]⟩⟩,⟨.fracF,28,1,⟨1,[(6,1)]⟩,⟨2000,[(0,479),(2,2000)]⟩⟩,⟨.fracF,1,2,⟨2000,[(0,479),(2,2000)]⟩,⟨1,[(12,1)]⟩⟩,⟨.fracF,2,2,⟨5000,[(0,1179),(4,5000)]⟩,⟨1,[(5,1),(12,1)]⟩⟩,⟨.fracF,9,2,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨10000,[(0,1179),(4,5000),(9,5000),(12,5000)]⟩⟩,⟨.fracF,10,2,⟨1,[(13,1)]⟩,⟨6000,[(0,479),(2,2000),(5,2000),(8,2000),(9,4000)]⟩⟩,⟨.fracF,18,2,⟨10000,[(0,1179),(4,5000),(9,5000),(12,5000)]⟩,⟨2,[(5,1),(8,1),(10,1)]⟩⟩,⟨.fracF,25,2,⟨1,[(5,1),(12,1)]⟩,⟨5000,[(0,1179),(4,5000)]⟩⟩,⟨.fracF,26,2,⟨1,[(12,1)]⟩,⟨2000,[(0,479),(2,2000)]⟩⟩],[(0,6,2136),(0,11,1209),(1,4,511),(1,9,81),(1,12,2499),(2,3,992),(2,5,2555),(2,9,2),(2,12,840),(3,0,103),(3,11,15),(4,0,1376),(5,0,1674),(5,9,1792),(6,0,434),(6,9,1794),(7,0,635),(7,8,1039),(7,10,5231),(7,13,393),(8,0,64),(8,10,998),(8,13,1473),(9,0,912),(10,0,84),(10,11,35),(11,0,1597),(11,9,2321),(12,0,256),(12,9,894),(13,0,1703),(13,8,192),(13,10,567),(13,13,496),(14,0,173),(14,8,401),(14,10,1318),(15,8,91),(15,9,227),(16,0,1706),(17,0,2119),(18,0,2466),(18,8,394),(19,0,145),(19,9,1),(20,0,1137),(21,0,1188),(22,0,1167),(22,8,91),(23,0,193)],⟨28800000000000,[gp 0 8 1910369972065923800,gp 0 6 1430411574968263958,gp 0 9 1026835262315122900,gp 0 0 480553057258777525,gp 6 7 375409965376260000,gp 0 3 312356871935682300,gp 3 9 306683964304956000,gp 5 9 280260383551794000,gp 2 6 92313950088312000,sq 0 50625566002080000,gp 7 12 43606522953000000,sq 12 42171802349328000,gp 9 10 16907478498522000,sq 6 11388189139804000,gp 8 9 4178422676142000]⟩,[⟨24268091838026400000000000,[sq 2 4131518477937748013434478694000,gp 4 5 1425315736415674235126760000000,gp 6 9 1423747496057652109436538956000,gp 6 7 753841735305740349470038090000,sq 13 736921658081633040886632186000,gp 6 12 392192319557981384385628752000,gp 12 12 340705382564976412697599752000,gp 7 11 270561478916800753443000000000,gp 6 8 111766170910412899200701368000,gp 1 8 30722074673265067642296000000,gp 0 6 12369692797349224346982858481,gp 5 10 11814316588396315398255192000,sq 8 6737730876526653601810480000,sq 18 6089289965405108922140240000,gp 9 11 2853782154461170546945200000]⟩,⟨88984766790232500000000,[sq 2 5229238551399612825991962525,gp 1 5 2649963826931025054837486360,sq 14 1496323796327826003593842875,gp 7 12 1363825598224376027656725000,gp 4 8 1176451350108783281895360000,gp 3 6 805496680363314443628887967,gp 9 12 694382795359685571440365407,gp 12 12 461514715980932628116548770,gp 3 11 370992922167619952415020064,gp 7 9 308487044261786836248660000,gp 6 11 182365257846822548779220718,gp 6 6 106009193258831934369984258,gp 8 12 29122683348057448830431214,sq 8 7176020541133756295197600,sq 6 1059628377538773434567726]⟩,⟨45000000000000000,[gp 7 9 4623920791226625000000,sq 2 3889234270481925000000,gp 0 2 664062606847451655000,gp 6 7 608336212031925000000,gp 7 12 212375739127050000000,sq 13 115747019921306250000,gp 0 7 92421300158168730000,gp 5 8 29411882341650000000,sq 14 29248868127768750000,gp 6 10 25951680089550000000,gp 0 10 358182458457075000,gp 0 0 336969348872110667,sq 6 122564354650000000,gp 0 11 115031189210617500,sq 3 79365876000000000]⟩,⟨71607443082000000000000,[gp 9 12 12351679906815297158334540000,gp 6 9 4304511499444419717218280000,gp 5 11 3637895540972511313804620000,gp 4 5 2949109289382768867918210000,sq 2 2570433245266603205444250000,sq 14 1821339547355021728381590000,sq 18 1681780898340322251632960000,gp 11 12 1564224688892371296251760000,gp 6 7 338040870400189287650000000,gp 8 11 168079037593427486016360000,gp 1 5 47723537142316496167230000,gp 4 8 44254309973579856741000000,gp 0 12 36551515360274774636095200,gp 0 5 9681460695374803754248173,gp 0 7 4217901964718089775000000]⟩,⟨177579855804800000000,[sq 2 5422759437370308493786408,gp 5 12 3285013227405844925035216,gp 6 9 1611430143127835009285988,sq 14 1476257292121058122628629,sq 13 618914931678250137102307,gp 12 12 478079683351671218792960,gp 5 8 300369117707855422569072,gp 4 11 292690002012883011095600,gp 11 11 216964203249291690249088,sq 18 64400789828801235749080,sq 8 53314849168578075655604,gp 9 12 51065862201588016676568,gp 0 4 24567761824073010290406,gp 6 7 16152363378287006220000,gp 10 10 7460319716799183288468]⟩,⟨140208714000000000000,[sq 2 10751666302099757634210000,gp 7 9 9331099116690992302110000,gp 9 11 6399422366708891887020000,gp 0 7 6384871763976712518895300,gp 6 7 1900385328795091303930000,gp 0 5 1044440014460709524280237,gp 7 12 620479568632493458140000,sq 13 370946177385199330822500,gp 10 12 123689911956063833160000,sq 14 80824644806995661167500,gp 5 8 71025063550479475320000,gp 6 10 64826498631051747360000,gp 0 9 33971827697368442032599,sq 18 29261450425798832800000,gp 0 11 27650259833013554610474]⟩,⟨11849642292000000000000,[gp 6 9 956930934807172634994780000,gp 7 10 920318311570434089893050000,gp 4 5 513188856726474530193960000,gp 4 8 351594857986527300636240000,sq 13 310031940751796520463200000,gp 11 12 214366175787111314561880000,gp 5 10 176236232277457441403400000,gp 7 7 149496918043991777159210000,gp 2 7 85438043863835607545400000,sq 18 57144941555347975548160000,gp 7 8 23352828968289113948070000,gp 0 7 19198727183459821275842361,gp 8 10 7609571815082138213760000,gp 0 12 632634948038287027567110,gp 0 4 371282468297630571671094]⟩,⟨35964216000000000000,[gp 7 9 2744079057246341483890000,gp 4 10 1696132763066911090050000,gp 4 6 815940204544930481170000,gp 0 7 754841433861892117380690,gp 5 9 545577213313614832280000,gp 4 8 524044008381857921560000,gp 1 10 483539370079148494230000,gp 4 13 411888302011296695130000,gp 6 7 345852677642204872080000,gp 0 4 275726492768875066370005,gp 1 13 48909967648338612630000,gp 10 13 2476974456135591120000,gp 0 12 2082997746118817033904,sq 11 681842294174548620000,gp 10 10 437604849689860260000]⟩,⟨602548464000000000000,[gp 7 10 31110459340218698616942500,gp 7 13 28208182734424003868435000,gp 4 5 11151286060042752307682500,gp 6 7 8478541225256030800000000,gp 3 9 5637660739740228619520000,gp 5 12 5042425980826386409845000,gp 7 8 4796242264564814269672500,gp 0 7 2731485844667491800000000,gp 1 5 2112155162362590265992500,gp 5 9 389421751763985075785000,gp 0 10 79331334196535042202143,gp 0 13 40471861905608971061402,gp 8 12 10526543843629403100000,gp 10 10 5485865182193480280000,gp 8 9 2742932591096740140000]⟩,⟨117000000000000,[gp 0 12 3311586602608328799,gp 6 7 1607460757847550000,gp 5 9 951103586469555000,gp 0 6 838214472713721795,gp 7 12 496311796951110000,sq 0 307437193365840000,gp 10 12 167595374337660000,gp 8 9 85930602016995000,gp 0 9 71667648643500000,sq 14 45282949712415000,gp 0 1 30335081081970000,sq 12 24269165849340000,gp 9 10 16769880332505000,sq 6 3613817809025000,gp 0 0 874202237951095]⟩],⟨66000000000000,[gp 0 8 679827092111867936,gp 0 6 462409707994887831,gp 0 9 365331964637793968,gp 0 0 318633899240954008,gp 6 7 130162462395050000,gp 5 9 127683787714230000,gp 3 9 75910600716560000,gp 0 3 52217475038278096,gp 7 12 38306258914560000,sq 12 16948111963840000,gp 2 6 16279375513300000,sq 0 14538190354730000,gp 10 12 8220732288360000,gp 8 9 6482750469650000,gp 9 10 1991305512270000]⟩⟩
private theorem chk_C3_e106 : checkCell cell_C3_e106 = true := by decide +kernel

private def cell_C4_e106 : CellCert :=
  ⟨53,500,[⟨10000,0,0,0,(-2385)⟩,⟨(-10000),0,0,0,2605⟩,⟨0,10000,0,0,(-2500)⟩,⟨0,(-10000),0,0,2642⟩,⟨(-10000),10000,0,0,0⟩,⟨10000,10000,0,0,(-5000)⟩,⟨(-10000),(-10000),0,0,5191⟩,⟨0,0,10000,(-10000),0⟩,⟨10000,10000,10000,20000,(-10000)⟩,⟨(-10000),(-10000),(-10000),(-10000),10000⟩,⟨0,0,(-10000),0,3550⟩,⟨10000,0,10000,0,(-5000)⟩,⟨0,10000,0,10000,(-5000)⟩],25000000000000,⟨50005000000000,(-7736291767449),7736291767449,2204857419272,(-2204857419272),0,0,0,0,0,0,0,0,0,0⟩,[⟨.pureS,3,5,⟨1,[(6,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,5,5,⟨1,[(12,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,6,5,⟨1,[(8,1),(13,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,10,5,⟨1,[(13,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,22,5,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨1,[]⟩⟩,⟨.fracF,9,1,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,25,1,⟨1,[(8,1),(13,1)]⟩,⟨200,[(0,29),(11,200)]⟩⟩,⟨.fracF,9,2,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨10000,[(0,1179),(4,5000),(9,5000),(12,5000)]⟩⟩,⟨.fracF,25,2,⟨1,[(8,1),(13,1)]⟩,⟨5000,[(0,1179),(4,5000)]⟩⟩,⟨.eRLo,0,5,⟨1,[]⟩,⟨1,[]⟩⟩],[(0,0,9780),(1,0,9780),(2,0,9780),(3,0,9780),(4,0,220),(5,0,10126),(6,0,441),(7,0,10126),(8,0,441),(9,0,78)],⟨100000000,[gp 0 0 25005000000000,gp 0 5 7736291767449,gp 0 8 2204857419272]⟩,[⟨329300000000,[gp 0 13 159411700462324070,gp 0 4 141223303700121130,gp 0 1 141222834181783826,gp 0 11 26616546343921,gp 0 9 26147028006617]⟩,⟨329300000000,[gp 0 13 159411700462324070,gp 0 4 141223303700121130,gp 0 1 141222834181783826,gp 0 11 26616546343921,gp 0 9 26147028006617]⟩,⟨1000000000000,[gp 0 11 484252851614560000,gp 0 4 373624164651020000,gp 0 0 178666483481924909,gp 0 7 55314343481770000,gp 0 10 22048574192720000]⟩,⟨100000000,[gp 0 0 48902500000000,gp 0 5 6633791767449,gp 0 10 1102500000000,gp 0 8 1102357419272]⟩,⟨100000000,[gp 0 5 7736291767449,gp 0 8 2204857419272,gp 0 0 5000000000]⟩,⟨329300000000,[gp 0 13 159411700462324070,gp 0 4 141223303700121130,gp 0 1 141222834181783826,gp 0 11 26616546343921,gp 0 9 26147028006617]⟩,⟨100000000,[gp 0 0 48905000000000,gp 0 5 6633791767449,gp 0 10 1102500000000,gp 0 8 1102357419272]⟩,⟨329300000000,[gp 0 13 156411700462324070,gp 0 4 139723303700121130,gp 0 1 139722834181783826,gp 0 11 1526616546343921,gp 0 9 1526147028006617]⟩,⟨100000000,[gp 0 5 6633791767449,gp 0 10 1102500000000,gp 0 8 1102357419272,gp 0 0 155000000000]⟩,⟨100000000,[gp 0 5 6633791767449,gp 0 10 1102500000000,gp 0 8 1102357419272,gp 0 0 152500000000]⟩],⟨100000000,[gp 0 12 387452556778584,gp 0 13 68777443221416,gp 0 3 24040000000000,gp 0 9 24040000000000,gp 0 5 1469093103787]⟩⟩
private theorem chk_C4_e106 : checkCell cell_C4_e106 = true := by decide +kernel

private def cell_C3_r1_332 : CellCert :=
  ⟨1147,10000,[⟨10000,0,0,0,(-2385)⟩,⟨(-10000),0,0,0,2605⟩,⟨0,10000,0,0,(-2500)⟩,⟨0,(-10000),0,0,2642⟩,⟨(-10000),10000,0,0,0⟩,⟨10000,10000,0,0,(-5000)⟩,⟨(-10000),(-10000),0,0,5191⟩,⟨0,0,10000,(-10000),0⟩,⟨10000,10000,10000,20000,(-10000)⟩,⟨(-10000),(-10000),(-10000),(-10000),10000⟩,⟨0,0,(-10000),0,3550⟩,⟨10000,0,10000,0,(-5000)⟩,⟨0,(-10000),0,(-10000),5000⟩,⟨0,0,10000,0,(-3320)⟩],2500000000000,⟨(-218994971126),10316165209551,10316165209551,817518542646,(-149464625845),149464625845,298929251690,(-1478132206439),298929251690,149464625845,(-1478132206439),298929251690,0,0,0⟩,[⟨.pureS,3,5,⟨1,[(6,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,5,5,⟨1,[(12,1)]⟩,⟨1,[]⟩⟩,⟨.pureS,11,5,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩,⟨1,[]⟩⟩,⟨.fracF,2,0,⟨5000,[(0,1179),(4,5000)]⟩,⟨1,[(6,1)]⟩⟩,⟨.fracF,4,0,⟨200,[(0,29),(11,200)]⟩,⟨1,[(12,1)]⟩⟩,⟨.fracF,10,0,⟨1,[(13,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,12,0,⟨1,[(6,1),(10,1)]⟩,⟨10000,[(0,1179),(4,5000),(9,5000),(12,5000)]⟩⟩,⟨.fracF,18,0,⟨10000,[(0,1179),(4,5000),(9,5000),(12,5000)]⟩,⟨1,[(6,1),(10,1)]⟩⟩,⟨.fracF,20,0,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩,⟨1,[(13,1)]⟩⟩,⟨.fracF,26,0,⟨1,[(12,1)]⟩,⟨200,[(0,29),(11,200)]⟩⟩,⟨.fracF,28,0,⟨1,[(6,1)]⟩,⟨5000,[(0,1179),(4,5000)]⟩⟩,⟨.fracF,4,1,⟨200,[(0,29),(11,200)]⟩,⟨248,[(3,166),(5,41),(8,82),(9,41),(14,125)]⟩⟩,⟨.fracF,9,1,⟨2,[(5,1),(8,1),(10,1)]⟩,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩⟩,⟨.fracF,12,1,⟨1,[(6,1),(10,1)]⟩,⟨500,[(0,83),(5,250),(9,250),(14,250)]⟩⟩,⟨.fracF,17,1,⟨500,[(0,83),(5,250),(9,250),(14,250)]⟩,⟨1,[(6,1),(10,1)]⟩⟩,⟨.fracF,20,1,⟨400,[(0,29),(6,200),(9,200),(11,200)]⟩,⟨2,[(5,1),(8,1),(10,1)]⟩⟩,⟨.fracF,25,1,⟨248,[(3,166),(5,41),(8,82),(9,41),(14,125)]⟩,⟨200,[(0,29),(11,200)]⟩⟩,⟨.fracF,28,1,⟨1,[(6,1)]⟩,⟨2000,[(0,479),(2,2000)]⟩⟩],[(0,0,44),(0,6,1357),(0,10,172),(0,11,2754),(1,14,4995),(2,11,1129),(3,0,645),(4,0,3954),(5,0,290),(5,9,2061),(6,0,1999),(7,8,9),(7,10,3770),(8,0,1999),(9,0,1999),(10,0,1),(11,0,4599),(12,0,935),(12,9,2061),(13,0,1353),(14,0,645),(14,8,9),(14,10,3770),(15,0,1353),(16,0,1353),(17,0,647)],⟨300000000000,[gp 0 6 30062585919953815,gp 0 0 7468587590045500,gp 6 11 3537608864247000,gp 7 8 896787755070000,gp 6 6 448393877535000,gp 0 8 139776232731163,gp 0 9 78452439426500]⟩,[⟨120033550000000000,[sq 2 23683403833598762921875,gp 6 9 11398204115297208075625,gp 14 14 10091039555708171875000,gp 9 14 9738867522156847609375,gp 6 14 8599793654352622843000,gp 10 11 1025802245216209500000,gp 8 14 377207508622482250000,gp 9 12 124775000000000000000,gp 12 14 62387500000000000000,gp 5 12 31193750000000000000,sq 14 31193750000000000000,gp 4 5 31193750000000000000,gp 0 6 10752433935240880376,gp 8 9 9941239697525843750]⟩,⟨3100000000000,[gp 0 14 150550775622156250,gp 6 11 36555291597219000,gp 7 8 9266806802390000,gp 6 6 4633403401195000,gp 0 6 1333646380241505,gp 0 9 123750000021750,gp 0 8 70503990117851]⟩,⟨1146617000000000000,[gp 0 7 65615219420410460187000,sq 2 58395464248502594880000,gp 9 11 57711487572005189760000,gp 7 9 56852671608701782510000,gp 7 14 18491307801305481000000,gp 0 9 14330979077587602309259,gp 8 10 683976676497405120000,gp 0 11 513257315750334462100,sq 18 170994169124351280000,sq 7 56998056374783760000,gp 0 5 28665425000000000000]⟩,⟨12500000000000,[gp 10 10 2348943646944405902,gp 6 11 147400369343625000,gp 0 10 70159257430121491,gp 7 8 37366156461250000,gp 6 6 18683078230625000,gp 8 10 5625000000000000,gp 0 14 2754167751492750,gp 0 6 2662904719103250,sq 8 811817006177122,gp 0 5 312500000000000]⟩,⟨3100000000000,[gp 0 14 924463275622156250,gp 6 11 36555291597219000,gp 7 8 9266806802390000,gp 6 6 4633403401195000,gp 0 6 1281146380241505,gp 0 9 176250000021750,gp 0 8 175503990117851]⟩,⟨1146617000000000000,[gp 0 7 65639749525410460187000,sq 2 58493924248502594880000,gp 9 11 57908407572005189760000,gp 7 9 56926516608701782510000,gp 7 14 18515922801305481000000,gp 0 9 14255611613087602309259,gp 8 10 585516676497405120000,gp 0 11 460447037250334462100,sq 18 146379169124351280000,sq 7 48793056374783760000,gp 0 5 28665425000000000000]⟩,⟨12500000000000,[gp 10 10 2348943646944405902,gp 6 11 147400369343625000,gp 0 10 69534257430121491,gp 7 8 37366156461250000,gp 6 6 18683078230625000,gp 8 10 5625000000000000,gp 0 14 2754167751492750,gp 0 6 2037904719103250,sq 8 811817006177122,gp 0 5 312500000000000]⟩,⟨3100000000000,[gp 6 11 36555291597219000,gp 7 8 9266806802390000,gp 6 6 4633403401195000,gp 0 14 1963275622156250,gp 0 6 1301146380241505,gp 0 9 156250000021750,gp 0 8 135503990117851]⟩,⟨3100000000000,[gp 6 11 36555291597219000,gp 7 8 9266806802390000,gp 6 6 4633403401195000,gp 0 14 1963275622156250,gp 0 6 1301146380241505,gp 0 9 156250000021750,gp 0 8 135503990117851]⟩,⟨3100000000000,[gp 6 11 36555291597219000,gp 7 8 9266806802390000,gp 6 6 4633403401195000,gp 0 14 1963275622156250,gp 0 6 1301146380241505,gp 0 9 156250000021750,gp 0 8 135503990117851]⟩],⟨4000000000000000,[gp 6 7 75128352815710660000000,gp 0 6 1175610090347530260000,gp 0 0 489614216087182675389,gp 7 8 94210150520740000000,gp 6 10 89084218057940000000,gp 0 1 61799413874946134000,gp 0 13 18200586125053866000,gp 0 11 1197334762766134000]⟩⟩
private theorem chk_C3_r1_332 : checkCell cell_C3_r1_332 = true := by decide +kernel

/-! ## Section 6: Sorted 3-coloring helper, min-degree helper, and `theorem main` -/

private lemma exists_sorted_three_coloring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V)
    (hR3 : (G.induce (R : Set V)).Colorable 3) :
    ∃ R1 R2 R3 : Finset V,
      (∀ x ∈ R1, ∀ y ∈ R1, ¬ G.Adj x y) ∧
      (∀ x ∈ R2, ∀ y ∈ R2, ¬ G.Adj x y) ∧
      (∀ x ∈ R3, ∀ y ∈ R3, ¬ G.Adj x y) ∧
      Disjoint R1 R2 ∧ Disjoint R1 R3 ∧ Disjoint R2 R3 ∧
      R1 ∪ R2 ∪ R3 = R ∧ #R3 ≤ #R2 ∧ #R2 ≤ #R1 := by
  classical
  obtain ⟨c⟩ := hR3
  let C : Fin 3 → Finset V := fun i =>
    R.filter (fun x => ∃ hx : x ∈ R, c ⟨x, hx⟩ = i)
  have hC_ind : ∀ i : Fin 3, ∀ x ∈ C i, ∀ y ∈ C i, ¬ G.Adj x y := by
    intro i x hx y hy hxy
    obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
    have hAdj : (G.induce (R : Set V)).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ := hxy
    exact c.valid hAdj (hcx.trans hcy.symm)
  have hC_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨_, hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨_, hcy⟩ := (Finset.mem_filter.mp hy).2
    exact hij (hcx.symm.trans hcy)
  have hC_cov : C 0 ∪ C 1 ∪ C 2 = R := by
    ext x
    simp only [C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      match hc : c ⟨x, hx⟩ with
      | ⟨0, _⟩ => exact Or.inl (Or.inl ⟨hx, hx, hc⟩)
      | ⟨1, _⟩ => exact Or.inl (Or.inr ⟨hx, hx, hc⟩)
      | ⟨2, _⟩ => exact Or.inr ⟨hx, hx, hc⟩
  -- Sort the 3 sets by descending cardinality
  let A := C 0; let B := C 1; let D := C 2
  have hAB := hC_disj 0 1 (by decide); have hAD := hC_disj 0 2 (by decide); have hBD := hC_disj 1 2 (by decide)
  by_cases h1 : #B ≤ #A
  · by_cases h2 : #D ≤ #B
    · exact ⟨A, B, D, hC_ind 0, hC_ind 1, hC_ind 2, hAB, hAD, hBD, hC_cov, h2, h1⟩
    · by_cases h3 : #D ≤ #A
      · exact ⟨A, D, B, hC_ind 0, hC_ind 2, hC_ind 1, hAD, hAB, hBD.symm,
          by rw [← hC_cov]; ext x; simp only [A, B, D, Finset.mem_union]; tauto, by omega, h3⟩
      · exact ⟨D, A, B, hC_ind 2, hC_ind 0, hC_ind 1, hAD.symm, hBD.symm, hAB,
          by rw [← hC_cov]; ext x; simp only [A, B, D, Finset.mem_union]; tauto, h1, by omega⟩
  · by_cases h2 : #D ≤ #A
    · exact ⟨B, A, D, hC_ind 1, hC_ind 0, hC_ind 2, hAB.symm, hBD, hAD,
        by rw [← hC_cov]; ext x; simp only [A, B, D, Finset.mem_union]; tauto, h2, by omega⟩
    · by_cases h3 : #D ≤ #B
      · exact ⟨B, D, A, hC_ind 1, hC_ind 2, hC_ind 0, hBD, hAB.symm, hAD.symm,
          by rw [← hC_cov]; ext x; simp only [A, B, D, Finset.mem_union]; tauto, by omega, h3⟩
      · exact ⟨D, B, A, hC_ind 2, hC_ind 1, hC_ind 0, hBD.symm, hAD.symm, hAB.symm,
          by rw [← hC_cov]; ext x; simp only [A, B, D, Finset.mem_union]; tauto, by omega, by omega⟩

private lemma five_part_apply_cell {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (P : Fin 5 → Finset V)
    (hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j))
    (hind : ∀ i : Fin 5, ∀ x ∈ P i, ∀ y ∈ P i, ¬ G.Adj x y)
    (hcov : P 0 ∪ P 1 ∪ P 2 ∪ P 3 ∪ P 4 = Finset.univ)
    (heRLo : 1744 * Fintype.card V ^ 2 < 100000 * (G.induce ((P 2 ∪ P 3 ∪ P 4 : Finset V) : Set V)).edgeSet.ncard)
    (heRHi : 100000 * (G.induce ((P 2 ∪ P 3 ∪ P 4 : Finset V) : Set V)).edgeSet.ncard < 2146 * Fintype.card V ^ 2)
    (haLo : 2385 * Fintype.card V < 10000 * #(P 0))
    (haHi : 10000 * #(P 0) < 2605 * Fintype.card V)
    (hbLo : Fintype.card V < 4 * #(P 1))
    (hbHi : 10000 * #(P 1) < 2642 * Fintype.card V)
    (hab_le : #(P 0) ≤ #(P 1))
    (habLo : Fintype.card V < 2 * (#(P 0) + #(P 1)))
    (habHi : 10000 * (#(P 0) + #(P 1)) < 5191 * Fintype.card V)
    (hr12 : #(P 3) ≤ #(P 2))
    (hr23 : #(P 4) ≤ #(P 3))
    (hr1Hi : 1000 * #(P 2) < 355 * Fintype.card V) :
    53 * Fintype.card V ^ 2 < 500 * G.edgeSet.ncard ∧
    (10000 * G.edgeSet.ncard < 1147 * Fintype.card V ^ 2 → 1000 * #(P 2) < 332 * Fintype.card V) := by
  set n := Fintype.card V
  set a := (#(P 0) : ℤ); set b := (#(P 1) : ℤ); set r1 := (#(P 2) : ℤ); set r2 := (#(P 3) : ℤ)
  have hsum := five_part_card_sum P hdisj hcov
  have hr4_nn : (0 : ℤ) ≤ (#(P 4) : ℤ) := Nat.cast_nonneg _
  let base : List V5 := [
        ⟨10000, 0, 0, 0, -2385⟩, ⟨-10000, 0, 0, 0, 2605⟩,
        ⟨0, 10000, 0, 0, -2500⟩, ⟨0, -10000, 0, 0, 2642⟩,
        ⟨-10000, 10000, 0, 0, 0⟩, ⟨10000, 10000, 0, 0, -5000⟩,
        ⟨-10000, -10000, 0, 0, 5191⟩, ⟨0, 0, 10000, -10000, 0⟩,
        ⟨10000, 10000, 10000, 20000, -10000⟩, ⟨-10000, -10000, -10000, -10000, 10000⟩,
        ⟨0, 0, -10000, 0, 3550⟩]
  have hbase_strict : ∀ (extra : List V5) (i : Nat), isStrictGIdx i = true →
      0 < evalV5 a b r1 r2 (n : ℤ) ((v5One :: (base ++ extra)).getD i v5Zero) := by
    intro extra i hi
    simp only [isStrictGIdx, Bool.or_eq_true, beq_iff_eq] at hi
    rcases hi with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
      simp [base, evalV5, v5One] <;> omega
  have hbase_nn : ∀ g ∈ base, 0 ≤ evalV5 a b r1 r2 (n : ℤ) g := by
    intro g hg
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [evalV5] <;> omega
  have h53 : 53 * n ^ 2 < 500 * G.edgeSet.ncard := by
    have h53z : (53 : ℤ) * (n : ℤ) ^ 2 < 500 * (G.edgeSet.ncard : ℤ) := by
      by_cases hbr1 : 2 * (#(P 1) + #(P 2)) ≤ n
      · by_cases hr1_205 : 1000 * #(P 2) ≤ 205 * n
        · exact checkCell_sound G hn hH P hdisj hind hcov heRLo heRHi cell_C0a_e106
            (fun g hg => by
              change g ∈ (base ++ [⟨0, -10000, -10000, 0, 5000⟩, ⟨0, 0, -10000, 0, 2050⟩]) at hg
              rw [List.mem_append] at hg
              rcases hg with h | h
              · exact hbase_nn g h
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl <;> simp [evalV5] <;> omega)
            (fun i hi => hbase_strict _ i hi) chk_C0a_e106
        · exact checkCell_sound G hn hH P hdisj hind hcov heRLo heRHi cell_C0b_e106
            (fun g hg => by
              change g ∈ (base ++ [⟨0, -10000, -10000, 0, 5000⟩, ⟨0, 0, 10000, 0, -2050⟩]) at hg
              rw [List.mem_append] at hg
              rcases hg with h | h
              · exact hbase_nn g h
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl <;> simp [evalV5] <;> omega)
            (fun i hi => hbase_strict _ i hi) chk_C0b_e106
      · by_cases har1 : 2 * (#(P 0) + #(P 2)) ≤ n
        · by_cases hbr2 : 2 * (#(P 1) + #(P 3)) ≤ n
          · exact checkCell_sound G hn hH P hdisj hind hcov heRLo heRHi cell_C1_e106
              (fun g hg => by
                change g ∈ (base ++ [⟨-10000, 0, -10000, 0, 5000⟩, ⟨0, 10000, 10000, 0, -5000⟩, ⟨0, -10000, 0, -10000, 5000⟩]) at hg
                rw [List.mem_append] at hg
                rcases hg with h | h
                · exact hbase_nn g h
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl | rfl | rfl <;> simp [evalV5] <;> omega)
              (fun i hi => hbase_strict _ i hi) chk_C1_e106
          · exact checkCell_sound G hn hH P hdisj hind hcov heRLo heRHi cell_C2_e106
              (fun g hg => by
                change g ∈ (base ++ [⟨-10000, 0, -10000, 0, 5000⟩, ⟨0, 10000, 10000, 0, -5000⟩, ⟨0, 10000, 0, 10000, -5000⟩]) at hg
                rw [List.mem_append] at hg
                rcases hg with h | h
                · exact hbase_nn g h
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl | rfl | rfl <;> simp [evalV5] <;> omega)
              (fun i hi => hbase_strict _ i hi) chk_C2_e106
        · by_cases hbr2 : 2 * (#(P 1) + #(P 3)) ≤ n
          · exact checkCell_sound G hn hH P hdisj hind hcov heRLo heRHi cell_C3_e106
              (fun g hg => by
                change g ∈ (base ++ [⟨10000, 0, 10000, 0, -5000⟩, ⟨0, -10000, 0, -10000, 5000⟩]) at hg
                rw [List.mem_append] at hg
                rcases hg with h | h
                · exact hbase_nn g h
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl | rfl <;> simp [evalV5] <;> omega)
              (fun i hi => hbase_strict _ i hi) chk_C3_e106
          · exact checkCell_sound G hn hH P hdisj hind hcov heRLo heRHi cell_C4_e106
              (fun g hg => by
                change g ∈ (base ++ [⟨10000, 0, 10000, 0, -5000⟩, ⟨0, 10000, 0, 10000, -5000⟩]) at hg
                rw [List.mem_append] at hg
                rcases hg with h | h
                · exact hbase_nn g h
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl | rfl <;> simp [evalV5] <;> omega)
              (fun i hi => hbase_strict _ i hi) chk_C4_e106
    exact_mod_cast h53z
  refine ⟨h53, fun he1147 => ?_⟩
  by_contra hr1_ge
  have h1147z : (1147 : ℤ) * (Fintype.card V : ℤ) ^ 2 < 10000 * (G.edgeSet.ncard : ℤ) :=
    checkCell_sound G hn hH P hdisj hind hcov heRLo heRHi cell_C3_r1_332
    (fun g hg => by
      change g ∈ (base ++ [⟨10000, 0, 10000, 0, -5000⟩, ⟨0, -10000, 0, -10000, 5000⟩, ⟨0, 0, 10000, 0, -3320⟩]) at hg
      rw [List.mem_append] at hg
      rcases hg with h | h
      · exact hbase_nn g h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> simp [evalV5] <;> omega)
    (fun i hi => hbase_strict _ i hi) chk_C3_r1_332
  have h1147 : 1147 * n ^ 2 < 10000 * G.edgeSet.ncard := by exact_mod_cast h1147z
  omega

end Helpers

set_option maxHeartbeats 2000000 in
/-- Main reduction of `Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H2.R1.H2` into two
disjoint tightened leaves `H1` (`(G.induce R).Colorable 3`, pair-covering 5-colorable)
and `H2` (`¬ (G.induce R).Colorable 3`, 4-chromatic `G[R]` with `28 ≤ n`). -/
theorem main :
    H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1.H2 := by
  intro hH1 hH2
  unfold OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1.H2
  intro V _ G
  dsimp only
  intro hTF hn23 hnot4 hnot3 he_lo he_hi hq1 hα hC5 hB hq2 hq3 hcomp_ub
    hmin29 hab_all hmax_pack hB3 hC4
  classical
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  have hn : 0 < n := by omega
  by_contra hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2 := by
    intro V' hV'
    by_contra hle; exact hno ⟨V', hV', by omega⟩
  -- Orient maximum-weight heavy edge so d(u) ≤ d(v)
  obtain ⟨u0, v0, huv0, hhe0, hmax0, heR_lo0, heR_hi0, hRnot20⟩ := hmax_pack
  have hex_uv : ∃ u v : V,
      let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard ∧
      n < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      17 * n ^ 2 < 1000 * (G.induce R).edgeSet.ncard ∧
      1000 * (G.induce R).edgeSet.ncard < 22 * n ^ 2 ∧
      ¬ (G.induce R).Colorable 2 := by
    by_cases hle0 : (G.neighborSet u0).ncard ≤ (G.neighborSet v0).ncard
    · exact ⟨u0, v0, huv0, hle0, hhe0, hmax0, heR_lo0, heR_hi0, hRnot20⟩
    · refine ⟨v0, u0, huv0.symm, by omega, by omega, fun x y hxy => by have := hmax0 x y hxy; omega, ?_, ?_, ?_⟩
      all_goals rw [Set.union_comm]; assumption
  obtain ⟨u, v, huv, hduv, hhe, hmax, heR_lo0, heR_hi0, hRnot2⟩ := hex_uv
  let ctxMax : R4Ctx G u v cfg_e_lt_1153_10000 :=
    ⟨hTF, hn, hH, huv, hduv, hα, hB, hB3,
     fun _ => hhe, fun h => absurd h (by decide),
     fun _ => hmax, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  -- 1. Universal R4 bounds around (u, v)
  have he1153 : 10000 * e < 1153 * n ^ 2 := by
    by_contra hle; push_neg at hle
    exact run_R4_cert G ctxMax tgt_e_lt_1153_10000 terms_e_lt_1153_10000 psds_e_lt_1153_10000
      valid_e_lt_1153_10000 neg_e_lt_1153_10000 (sum_tgt_eGe G u v 5000 1153 (by exact_mod_cast hle))
  have hab521_uv : 1000 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 521 * n := by
    by_contra hle; push_neg at hle
    exact run_R4_cert G ctxMax tgt_ab_lt_521_1000 terms_ab_lt_521_1000 psds_ab_lt_521_1000
      valid_ab_lt_521_1000 neg_ab_lt_521_1000 (sum_tgt_abGe G hTF huv 1000 521 (by exact_mod_cast hle))
  have hab521 : ∀ x y : V, G.Adj x y → 1000 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 521 * n := by
    intro x y hxy; have := hmax x y hxy; omega
  have ha2385 : 2385 * n < 10000 * (G.neighborSet u).ncard := by
    by_contra hle; push_neg at hle
    exact run_R4_cert G ctxMax tgt_a_gt_2385_10000 terms_a_gt_2385_10000 psds_a_gt_2385_10000
      valid_a_gt_2385_10000 neg_a_gt_2385_10000 (sum_tgt_aLe G u v 10000 2385 (by exact_mod_cast hle))
  have ha2605 : 10000 * (G.neighborSet u).ncard < 2605 * n := by
    by_contra hle; push_neg at hle
    exact run_R4_cert G ctxMax tgt_a_lt_2605_10000 terms_a_lt_2605_10000 psds_a_lt_2605_10000
      valid_a_lt_2605_10000 neg_a_lt_2605_10000 (sum_tgt_aGe G u v 10000 2605 (by exact_mod_cast hle))
  have hb2500 : n < 4 * (G.neighborSet v).ncard := by omega
  have hb2642 : 10000 * (G.neighborSet v).ncard < 2642 * n := by
    by_contra hle; push_neg at hle
    exact run_R4_cert G ctxMax tgt_b_lt_2642_10000 terms_b_lt_2642_10000 psds_b_lt_2642_10000
      valid_b_lt_2642_10000 neg_b_lt_2642_10000 (sum_tgt_bGe G hTF huv 10000 2642 (by exact_mod_cast hle))
  have heR1724 : 1724 * n ^ 2 < 100000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard := by
    by_contra hle; push_neg at hle
    have hle' : 2 * (100000 : ℤ) * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) ≤
        3448 * (n : ℤ) ^ 2 := by
      have : 100000 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) ≤
          1724 * (n : ℤ) ^ 2 := by exact_mod_cast hle
      linarith
    exact run_R4_cert G ctxMax tgt_eR_gt_1724_100000 terms_eR_gt_1724_100000 psds_eR_gt_1724_100000
      valid_eR_gt_1724_100000 neg_eR_gt_1724_100000 (sum_tgt_eRLe G u v 100000 3448 hle')
  have heR2182 : 100000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 2182 * n ^ 2 := by
    by_contra hle; push_neg at hle
    have hle' : (4364 : ℤ) * (n : ℤ) ^ 2 ≤
        2 * 100000 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) := by
      have : 2182 * (n : ℤ) ^ 2 ≤
          100000 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) := by
        exact_mod_cast hle
      linarith
    exact run_R4_cert G ctxMax tgt_eR_lt_2182_100000 terms_eR_lt_2182_100000 psds_eR_lt_2182_100000
      valid_eR_lt_2182_100000 neg_eR_lt_2182_100000 (sum_tgt_eRGe G u v 100000 4364 hle')
  -- 2. Universal α < 357n/1000 from indep_density_coupling + e < 1153n^2/10000
  have hα357 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 357 * n := by
    intro I hI
    have hIlt := hα I hI
    let Ifin : Finset V := I.toFinset
    have hcard : #Ifin = I.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have hind : ∀ x ∈ Ifin, ∀ y ∈ Ifin, ¬ G.Adj x y := fun x hx y hy hxy =>
      hI (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) (G.ne_of_adj hxy) hxy
    have hidc := indep_density_coupling G hn hH Ifin hind (by omega)
    rw [hcard] at hidc
    have he1153z : 10000 * (e : ℤ) < 1153 * (n : ℤ) ^ 2 := by exact_mod_cast he1153
    have hn_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    by_contra hge; push_neg at hge
    have hIz : 357 * (n : ℤ) ≤ 1000 * (I.ncard : ℤ) := by exact_mod_cast hge
    have hpos : (0 : ℤ) < (n : ℤ) - 2 * (I.ncard : ℤ) := by omega
    have hscale := mul_lt_mul_of_pos_left he1153z hpos
    have h1 : 40000 * (n : ℤ) * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 <
        57650 * ((n : ℤ) - 2 * (I.ncard : ℤ)) * (n : ℤ) ^ 2 := by
      nlinarith only [hidc, hscale]
    let t : ℤ := 1000 * (I.ncard : ℤ) - 357 * (n : ℤ)
    have ht : 0 ≤ t := by dsimp [t]; linarith only [hIz]
    have h2 : 0 ≤ 40000 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 -
        57650 * (n : ℤ) * ((n : ℤ) - 2 * (I.ncard : ℤ)) := by
      have heq : 1000000 * (40000 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 -
          57650 * (n : ℤ) * ((n : ℤ) - 2 * (I.ncard : ℤ))) =
          40000 * t ^ 2 + 63860000 * ((n : ℤ) * t) + 50060000 * (n : ℤ) ^ 2 := by
        dsimp only [t]
        ring
      nlinarith only [heq, sq_nonneg t, sq_nonneg (n : ℤ), mul_nonneg (le_of_lt hn_z) ht]
    have h3 := mul_nonneg (le_of_lt hn_z) h2
    nlinarith only [h1, h3]
  -- 3. Minimum-degree vertex w and its max-degree neighbor w1
  have hmin_pack : ∃ w : V, (∀ x : V, (G.neighborSet w).ncard ≤ (G.neighborSet x).ncard) ∧
      250 * (G.neighborSet w).ncard < 57 * n ∧
      ∀ y : V, G.Adj w y →
        2 * ((G.neighborSet w).ncard + (G.neighborSet y).ncard) ≤ n ∧
        500 * (G.neighborSet y).ncard < 139 * n := by
    have hne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by simpa using hn)
    obtain ⟨w, _, hw_min⟩ := Finset.exists_min_image Finset.univ (fun x => (G.neighborSet x).ncard) hne
    have hw_all : ∀ x : V, (G.neighborSet w).ncard ≤ (G.neighborSet x).ncard :=
      fun x => hw_min x (Finset.mem_univ x)
    by_cases hdw0 : (G.neighborSet w).ncard = 0
    · refine ⟨w, hw_all, by omega, fun y hwy => ?_⟩
      have hpos : 0 < (G.neighborSet w).ncard := (Set.ncard_pos (s := G.neighborSet w)).mpr ⟨y, hwy⟩
      omega
    · have hnbr_ne : (Finset.univ.filter (G.Adj w)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h0 := ncard_neighborSet_eq_card_filter G w
        rw [hemp, Finset.card_empty] at h0; exact hdw0 h0
      obtain ⟨w1, hw1_mem, hw1_max⟩ :=
        Finset.exists_max_image (Finset.univ.filter (G.Adj w)) (fun x => (G.neighborSet x).ncard) hnbr_ne
      have hww1 : G.Adj w w1 := (Finset.mem_filter.mp hw1_mem).2
      have hw1_all : ∀ x : V, G.Adj w x → (G.neighborSet x).ncard ≤ (G.neighborSet w1).ncard :=
        fun x hwx => hw1_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwx⟩)
      have hsubh_ww1 : 2 * ((G.neighborSet w).ncard + (G.neighborSet w1).ncard) ≤ n := by
        by_contra hgt; push_neg at hgt
        let ctxMH : R4Ctx G w w1 cfg_mindeg_not_heavy :=
          ⟨hTF, hn, hH, hww1, hw_all w1, hα, hB, hB3,
           fun _ => hgt, fun h => absurd h (by decide),
           fun h => absurd h (by decide), fun h => absurd h (by decide),
           fun _ => ⟨hw_all, hw1_all, hab521, he_lo⟩⟩
        exact run_R4_cert G ctxMH tgt_mindeg_not_heavy terms_mindeg_not_heavy psds_mindeg_not_heavy
          valid_mindeg_not_heavy neg_mindeg_not_heavy (by simp [evalTgt, tgt_mindeg_not_heavy])
      let ctxMS : R4Ctx G w w1 cfg_mindeg_lt_228_1000 :=
        ⟨hTF, hn, hH, hww1, hw_all w1, hα, hB, hB3,
         fun h => absurd h (by decide), fun _ => hsubh_ww1,
         fun h => absurd h (by decide), fun h => absurd h (by decide),
         fun _ => ⟨hw_all, hw1_all, hab521, he_lo⟩⟩
      have hdw228 : 1000 * (G.neighborSet w).ncard < 228 * n := by
        by_contra hle; push_neg at hle
        exact run_R4_cert G ctxMS tgt_mindeg_lt_228_1000 terms_mindeg_lt_228_1000 psds_mindeg_lt_228_1000
          valid_mindeg_lt_228_1000 neg_mindeg_lt_228_1000 (sum_tgt_aGe G w w1 1000 228 (by exact_mod_cast hle))
      have hdw1_278 : 1000 * (G.neighborSet w1).ncard < 278 * n := by
        by_contra hle; push_neg at hle
        exact run_R4_cert G ctxMS tgt_minnbr_lt_278_1000 terms_minnbr_lt_278_1000 psds_minnbr_lt_278_1000
          valid_minnbr_lt_278_1000 neg_minnbr_lt_278_1000 (sum_tgt_bGe G hTF hww1 1000 278 (by exact_mod_cast hle))
      refine ⟨w, hw_all, by omega, fun y hwy => ?_⟩
      have hy_le := hw1_all y hwy
      exact ⟨by omega, by omega⟩
  -- 4. Split on (G.induce R).Colorable 3
  set Rset : Set V := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  by_cases hR3 : (G.induce Rset).Colorable 3
  · -- Branch H1: (G.induce R).Colorable 3 -> Q0 R4 tightenings + 5-partite exact Handelman/SOS
    let ctxQ0 : R4Ctx G u v cfg_Q0_e_lt_1147_10000 :=
      ⟨hTF, hn, hH, huv, hduv, hα, hB, hB3,
       fun _ => hhe, fun h => absurd h (by decide),
       fun _ => hmax, fun _ => hR3, fun h => absurd h (by decide)⟩
    have he1147 : 10000 * e < 1147 * n ^ 2 := by
      by_contra hle; push_neg at hle
      exact run_R4_cert G ctxQ0 tgt_Q0_e_lt_1147_10000 terms_Q0_e_lt_1147_10000 psds_Q0_e_lt_1147_10000
        valid_Q0_e_lt_1147_10000 neg_Q0_e_lt_1147_10000 (sum_tgt_eGe G u v 5000 1147 (by exact_mod_cast hle))
    have hab5191_uv : 10000 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 5191 * n := by
      by_contra hle; push_neg at hle
      exact run_R4_cert G ctxQ0 tgt_Q0_ab_lt_5191_10000 terms_Q0_ab_lt_5191_10000 psds_Q0_ab_lt_5191_10000
        valid_Q0_ab_lt_5191_10000 neg_Q0_ab_lt_5191_10000 (sum_tgt_abGe G hTF huv 10000 5191 (by exact_mod_cast hle))
    have hab5191 : ∀ x y : V, G.Adj x y → 10000 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 5191 * n := by
      intro x y hxy; have := hmax x y hxy; omega
    have ha2395 : 2395 * n < 10000 * (G.neighborSet u).ncard := by
      by_contra hle; push_neg at hle
      exact run_R4_cert G ctxQ0 tgt_Q0_a_gt_2395_10000 terms_Q0_a_gt_2395_10000 psds_Q0_a_gt_2395_10000
        valid_Q0_a_gt_2395_10000 neg_Q0_a_gt_2395_10000 (sum_tgt_aLe G u v 10000 2395 (by exact_mod_cast hle))
    have ha2596 : 10000 * (G.neighborSet u).ncard < 2596 * n := by
      by_contra hle; push_neg at hle
      exact run_R4_cert G ctxQ0 tgt_Q0_a_lt_2596_10000 terms_Q0_a_lt_2596_10000 psds_Q0_a_lt_2596_10000
        valid_Q0_a_lt_2596_10000 neg_Q0_a_lt_2596_10000 (sum_tgt_aGe G u v 10000 2596 (by exact_mod_cast hle))
    have hb2632 : 10000 * (G.neighborSet v).ncard < 2632 * n := by
      by_contra hle; push_neg at hle
      exact run_R4_cert G ctxQ0 tgt_Q0_b_lt_2632_10000 terms_Q0_b_lt_2632_10000 psds_Q0_b_lt_2632_10000
        valid_Q0_b_lt_2632_10000 neg_Q0_b_lt_2632_10000 (sum_tgt_bGe G hTF huv 10000 2632 (by exact_mod_cast hle))
    have heR1744 : 1744 * n ^ 2 < 100000 * (G.induce Rset).edgeSet.ncard := by
      by_contra hle; push_neg at hle
      have hle' : 2 * (100000 : ℤ) * ((G.induce Rset).edgeSet.ncard : ℤ) ≤ 3488 * (n : ℤ) ^ 2 := by
        have : 100000 * ((G.induce Rset).edgeSet.ncard : ℤ) ≤ 1744 * (n : ℤ) ^ 2 := by exact_mod_cast hle
        linarith
      exact run_R4_cert G ctxQ0 tgt_Q0_eR_gt_1744_100000 terms_Q0_eR_gt_1744_100000 psds_Q0_eR_gt_1744_100000
        valid_Q0_eR_gt_1744_100000 neg_Q0_eR_gt_1744_100000 (sum_tgt_eRLe G u v 100000 3488 hle')
    have heR2146 : 100000 * (G.induce Rset).edgeSet.ncard < 2146 * n ^ 2 := by
      by_contra hle; push_neg at hle
      have hle' : (4292 : ℤ) * (n : ℤ) ^ 2 ≤ 2 * 100000 * ((G.induce Rset).edgeSet.ncard : ℤ) := by
        have : 2146 * (n : ℤ) ^ 2 ≤ 100000 * ((G.induce Rset).edgeSet.ncard : ℤ) := by exact_mod_cast hle
        linarith
      exact run_R4_cert G ctxQ0 tgt_Q0_eR_lt_2146_100000 terms_Q0_eR_lt_2146_100000 psds_Q0_eR_lt_2146_100000
        valid_Q0_eR_lt_2146_100000 neg_Q0_eR_lt_2146_100000 (sum_tgt_eRGe G u v 100000 4292 hle')
    -- α < 355n/1000 from indep_density_coupling + e < 1147n^2/10000
    have hα355 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 355 * n := by
      intro I hI
      have hIlt := hα I hI
      let Ifin : Finset V := I.toFinset
      have hcard : #Ifin = I.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      have hind : ∀ x ∈ Ifin, ∀ y ∈ Ifin, ¬ G.Adj x y := fun x hx y hy hxy =>
        hI (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) (G.ne_of_adj hxy) hxy
      have hidc := indep_density_coupling G hn hH Ifin hind (by omega)
      rw [hcard] at hidc
      have he1147z : 10000 * (e : ℤ) < 1147 * (n : ℤ) ^ 2 := by exact_mod_cast he1147
      have hn_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      by_contra hge; push_neg at hge
      have hIz : 355 * (n : ℤ) ≤ 1000 * (I.ncard : ℤ) := by exact_mod_cast hge
      have hpos : (0 : ℤ) < (n : ℤ) - 2 * (I.ncard : ℤ) := by omega
      have hscale := mul_lt_mul_of_pos_left he1147z hpos
      have h1 : 40000 * (n : ℤ) * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 <
          57350 * ((n : ℤ) - 2 * (I.ncard : ℤ)) * (n : ℤ) ^ 2 := by
        nlinarith only [hidc, hscale]
      let t : ℤ := 1000 * (I.ncard : ℤ) - 355 * (n : ℤ)
      have ht : 0 ≤ t := by dsimp [t]; linarith only [hIz]
      have h2 : 0 ≤ 40000 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 -
          57350 * (n : ℤ) * ((n : ℤ) - 2 * (I.ncard : ℤ)) := by
        have heq : 1000000 * (40000 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 -
            57350 * (n : ℤ) * ((n : ℤ) - 2 * (I.ncard : ℤ))) =
            40000 * t ^ 2 + 63100000 * ((n : ℤ) * t) + 9500000 * (n : ℤ) ^ 2 := by
          dsimp only [t]
          ring
        nlinarith only [heq, sq_nonneg t, sq_nonneg (n : ℤ), mul_nonneg (le_of_lt hn_z) ht]
      have h3 := mul_nonneg (le_of_lt hn_z) h2
      nlinarith only [h1, h3]
    -- Build sorted 5-partition P = (A, B, R1, R2, R3) and apply 5-partite certs
    let Afin : Finset V := Finset.univ.filter (G.Adj u)
    let Bfin : Finset V := Finset.univ.filter (G.Adj v)
    let Rfin : Finset V := Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z)
    have hRfin_coe : (Rfin : Set V) = Rset := by ext z; simp [Rfin, Rset, SimpleGraph.mem_neighborSet]
    have hR3_fin : (G.induce (Rfin : Set V)).Colorable 3 := by rw [hRfin_coe]; exact hR3
    obtain ⟨R1, R2, R3, hR1i, hR2i, hR3i, hd12, hd13, hd23, hRcov, h32, h21⟩ :=
      exists_sorted_three_coloring G Rfin hR3_fin
    let P : Fin 5 → Finset V
      | ⟨0, _⟩ => Afin
      | ⟨1, _⟩ => Bfin
      | ⟨2, _⟩ => R1
      | ⟨3, _⟩ => R2
      | ⟨4, _⟩ => R3
    have hAB_disj : Disjoint Afin Bfin := by
      rw [Finset.disjoint_filter]; intro z _ huz hvz; exact not_adj_of_common_nbr hTF huv huz hvz
    have hAR_disj : Disjoint Afin Rfin := by rw [Finset.disjoint_filter]; intro z _ h1 h2; exact h2.1 h1
    have hBR_disj : Disjoint Bfin Rfin := by rw [Finset.disjoint_filter]; intro z _ h1 h2; exact h2.2 h1
    have hR1_sub : R1 ⊆ Rfin := by rw [← hRcov]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hR2_sub : R2 ⊆ Rfin := by rw [← hRcov]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hR3_sub : R3 ⊆ Rfin := by rw [← hRcov]; exact Finset.subset_union_right
    have hP_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact hAB_disj | exact hAB_disj.symm
        | exact Finset.disjoint_of_subset_right hR1_sub hAR_disj
        | exact (Finset.disjoint_of_subset_right hR1_sub hAR_disj).symm
        | exact Finset.disjoint_of_subset_right hR2_sub hAR_disj
        | exact (Finset.disjoint_of_subset_right hR2_sub hAR_disj).symm
        | exact Finset.disjoint_of_subset_right hR3_sub hAR_disj
        | exact (Finset.disjoint_of_subset_right hR3_sub hAR_disj).symm
        | exact Finset.disjoint_of_subset_right hR1_sub hBR_disj
        | exact (Finset.disjoint_of_subset_right hR1_sub hBR_disj).symm
        | exact Finset.disjoint_of_subset_right hR2_sub hBR_disj
        | exact (Finset.disjoint_of_subset_right hR2_sub hBR_disj).symm
        | exact Finset.disjoint_of_subset_right hR3_sub hBR_disj
        | exact (Finset.disjoint_of_subset_right hR3_sub hBR_disj).symm
        | exact hd12 | exact hd12.symm | exact hd13 | exact hd13.symm | exact hd23 | exact hd23.symm
    have hP_ind : ∀ i : Fin 5, ∀ x ∈ P i, ∀ y ∈ P i, ¬ G.Adj x y := by
      intro i; fin_cases i
      · intro x hx y hy; exact not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      · intro x hx y hy; exact not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      · exact hR1i
      · exact hR2i
      · exact hR3i
    have hP_cov : P 0 ∪ P 1 ∪ P 2 ∪ P 3 ∪ P 4 = Finset.univ := by
      change Afin ∪ Bfin ∪ R1 ∪ R2 ∪ R3 = Finset.univ
      have h1 : Afin ∪ Bfin ∪ R1 ∪ R2 ∪ R3 = Afin ∪ Bfin ∪ (R1 ∪ R2 ∪ R3) := by
        ext z; simp only [Finset.mem_union]; tauto
      rw [h1, hRcov]
      ext z; simp only [Afin, Bfin, Rfin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hu : G.Adj u z
      · exact Or.inl (Or.inl hu)
      · by_cases hv : G.Adj v z
        · exact Or.inl (Or.inr hv)
        · exact Or.inr ⟨hu, hv⟩
    have hAcard : #(P 0) = (G.neighborSet u).ncard := (ncard_neighborSet_eq_card_filter G u).symm
    have hBcard : #(P 1) = (G.neighborSet v).ncard := (ncard_neighborSet_eq_card_filter G v).symm
    have hR1_lt355 : 1000 * #(P 2) < 355 * n := by
      have h := hα355 (R1 : Set V) (fun x hx y hy _ => hR1i x hx y hy)
      rw [Set.ncard_coe_finset] at h; exact h
    have hP234_eq : ((P 2 ∪ P 3 ∪ P 4 : Finset V) : Set V) = Rset := by
      change ((R1 ∪ R2 ∪ R3 : Finset V) : Set V) = Rset
      rw [hRcov, hRfin_coe]
    have hfp := five_part_apply_cell G hn hH P hP_disj hP_ind hP_cov
      (by rw [hP234_eq]; exact heR1744) (by rw [hP234_eq]; exact heR2146)
      (by rw [hAcard]; exact ha2385) (by rw [hAcard]; exact ha2605)
      (by rw [hBcard]; exact hb2500) (by rw [hBcard]; exact hb2642)
      (by rw [hAcard, hBcard]; exact hduv) (by rw [hAcard, hBcard]; exact hhe)
      (by rw [hAcard, hBcard]; exact hab5191_uv) h21 h32 hR1_lt355
    have h53 : 53 * n ^ 2 < 500 * e := hfp.1
    have hR1_332 : 1000 * (R1 : Set V).ncard < 332 * n := by
      rw [Set.ncard_coe_finset]; exact hfp.2 he1147
    exact hno (hH1 V G hTF hn23 hnot4 hnot3 h53 he1147 hq1 hα355 hC5 hB hq2 hq3 hcomp_ub
      hmin_pack hab5191
      ⟨u, v, huv, hduv, hhe, ha2395, ha2596, hb2500, hb2632, hmax, heR1744, heR2146, hRnot2, hR3,
       (R1 : Set V), (R2 : Set V), (R3 : Set V),
       (fun x hx y hy _ => hR1i x hx y hy), (fun x hx y hy _ => hR2i x hx y hy), (fun x hx y hy _ => hR3i x hx y hy),
       Finset.disjoint_coe.mpr hd12, Finset.disjoint_coe.mpr hd13, Finset.disjoint_coe.mpr hd23,
       (by simpa only [Finset.coe_union] using
         (congrArg (fun s : Finset V => (s : Set V)) hRcov).trans hRfin_coe),
       (by rw [Set.ncard_coe_finset, Set.ncard_coe_finset]; exact h32),
       (by rw [Set.ncard_coe_finset, Set.ncard_coe_finset]; exact h21),
       hR1_332⟩
      hB3 hC4)
  · -- Branch H2: ¬ (G.induce R).Colorable 3 -> 17 ≤ e(G[R]), 28 ≤ n, 14 ≤ |R|
    let Rfin : Finset V := Finset.univ.filter (fun z => ¬ G.Adj u z ∧ ¬ G.Adj v z)
    have hRfin_coe : (Rfin : Set V) = Rset := by ext z; simp [Rfin, Rset, SimpleGraph.mem_neighborSet]
    have heR17 : 17 ≤ (G.induce Rset).edgeSet.ncard := by
      rw [← hRfin_coe]
      exact non_three_colorable_induce_edges_ge_17 G hTF Rfin (by rw [hRfin_coe]; exact hR3)
    have hn28 : 28 ≤ n := by
      by_contra hlt; push_neg at hlt
      have h1 : 1700000 < 2182 * n ^ 2 := by omega
      have h2 : n ^ 2 ≤ 27 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hRcard14 : 14 ≤ Rset.ncard := by
      rw [← hRfin_coe, Set.ncard_coe_finset]
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun z => G.Adj u z ∨ G.Adj v z)
      rw [Finset.card_univ] at h
      have heq : Finset.univ.filter (fun z => ¬ (G.Adj u z ∨ G.Adj v z)) = Rfin := by ext z; simp [Rfin, not_or]
      have hun : #(Finset.univ.filter (fun z => G.Adj u z ∨ G.Adj v z)) =
          (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
        rw [ncard_neighborSet_eq_card_filter G u, ncard_neighborSet_eq_card_filter G v, ← Finset.card_union_of_disjoint]
        · congr 1; ext z; simp
        · rw [Finset.disjoint_filter]; intro z _ huz hvz; exact not_adj_of_common_nbr hTF huv huz hvz
      rw [heq, hun] at h
      omega
    exact hno (hH2 V G hTF hn28 hnot4 hnot3 he_lo he1153 hq1 hα357 hC5 hB hq2 hq3 hcomp_ub
      hmin_pack hab521
      ⟨u, v, huv, hduv, hhe, ha2385, ha2605, hb2500, hb2642, hmax, hRcard14, heR17, heR1724, heR2182, hR3⟩
      hB3 hC4)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1

