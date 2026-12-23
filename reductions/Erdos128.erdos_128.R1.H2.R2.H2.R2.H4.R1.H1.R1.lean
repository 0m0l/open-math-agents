import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H1

/-!
# Reduction of `Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H1`
# (Sub-half-edge Case B1: `∀ u ~ v, 2(d(u)+d(v)) ≤ n`, `2 D ≤ n e`, `8 e ≤ n^2`)

Using a unified exact finite-`n` 135-state asymmetric 2-rooted 4-free-vertex with-replacement
flag algebra engine (`R4`) bootstrapped between a maximum-degree vertex `uX` paired with its
maximum-degree neighbor `vX` and an ordered maximum-weight edge `uM ~ vM` (`d(uM) ≤ d(vM)`),
combined with the sub-half union fractional cut `fcut_1AB_wR` and the recursive 4-colorable
subset floor `four_color_subset_Q0`, we tighten global and regime-specific invariants across `H1`:
1. Sharpens the universal independent-set ceiling from `2 / 5 = 0.400` to **`3 / 8 = 0.375`**
   (`8 * α(G) < 3 * n`), and lowers the minimum-degree ceiling from `63 / 200 = 0.315` to
   **`1 / 4 = 0.250`** (`∃ v, 4 * d(v) ≤ n`).
2. Lowers the universal maximum-degree ceiling from `2 / 5 = 0.400` to **`5 / 16 = 0.3125`**
   (`∀ v, 16 * d(v) < 5 * n`) via two exact integer certificates (`C1`, `C2`).
3. Establishes sharp structural bounds on the ordered maximum-weight edge `uM ~ vM`:
   `4 * e ≤ n * (d(uM) + d(vM))`, **`41 * n < 250 * d(uM)`**, **`1000 * e(G[R_M]) < 47 * n^2`**,
   and **`3 * n^2 < 400 * e(G[A_M ∪ B_M])`**, **`250 * e(G[A_M ∪ B_M]) < 11 * n^2`** (`C3`–`C6`).
4. In the triple-sub-half regime (`∀ a b c` independent, `2 |N(a) ∪ N(b) ∪ N(c)| < n`), closes
   the entire upper density band `0.115 n^2 ≤ e ≤ 0.125 n^2` (**`200 * e < 23 * n^2`**, which
   completely eliminates 3-colorable graphs), lowers `Δ(G)` to **`67 / 250 = 0.268`**
   (`∀ v, 250 * d(v) < 67 * n`), lowers `α(G)` to **`357 / 1000`**, and tightens `e(G[R_M])` to
   **`< 43 / 1000 * n^2`** and `d(uM)` to **`> 33 / 200 * n`** (`C7`–`C10`).
5. Splits `H4.R1.H1` cleanly along the 2×2 Cartesian dichotomy
   `(triple-sub-half vs triple-covering) × (4-colorable vs non-4-colorable)` into four disjoint
   tightened structural leaves:
   * `H1`: Triple-sub-half + non-4-colorable (`e < 23n^2/200`, `Δ < 67n/250`, `α < 357n/1000`,
     `¬ (G.induce R_M).Colorable 2`; houses `M_22`).
   * `H2`: Triple-sub-half + 4-colorable sliver (`n^2 < 9e`, `10000e < 1145n^2`, `¬ G.Colorable 3`,
     `Δ < 257n/1000`, `α < 356n/1000`, `21 ≤ n → ∃ C_4`; `C11`–`C12`).
   * `H3`: Triple-covering + 4-colorable (`n^2 < 9e`, `8e ≤ n^2`, `Δ < 312n/1000`, plus sharpened
     3-colorable bounds `Δ < 3n/10`, `200 e(R_M) < 9n^2`, `2n^2 < 125 e(AB)`; `C13`–`C16`).
   * `H4`: Triple-covering + non-4-colorable (`934n^2 < 10000e`, `8e ≤ n^2`, `Δ < 5n/16`,
     `¬ (G.induce R_M).Colorable 2`; houses Higman–Sims).
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1

/- ## Section 1: Elementary structural, fractional-cut, and 4-colorable Q0 lemmas -/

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



private lemma sq_sum_le_card_mul_sum_sq_int {V : Type} [Fintype V] (f : V → ℤ) :
    (∑ v : V, f v) ^ 2 ≤ (Fintype.card V : ℤ) * ∑ v : V, f v ^ 2 := by
  have hnn : 0 ≤ ∑ u : V, ∑ v : V, (f u - f v) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ u : V, ∑ v : V, (f u - f v) ^ 2) =
      2 * (Fintype.card V : ℤ) * (∑ v : V, f v ^ 2) - 2 * (∑ v : V, f v) ^ 2 := by
    have h1 : ∀ u v : V, (f u - f v) ^ 2 = f u ^ 2 - 2 * (f u * f v) + f v ^ 2 := fun u v => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [← Finset.mul_sum]; ring
  linarith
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
  have hsum_deg : (∑ v : V, (G.neighborSet v).ncard) = 2 * G.edgeSet.ncard := (two_mul_edgeSet_ncard G).symm
  have hD_le : (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤ n * (n - 1) := by
    have hsplit : (∑ v : V, (G.neighborSet v).ncard * ((G.neighborSet v).ncard - 1)) +
        (∑ v : V, (G.neighborSet v).ncard) = ∑ v : V, (G.neighborSet v).ncard ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      cases hd : (G.neighborSet v).ncard with
      | zero => simp
      | succ k => simp; ring
    omega
  have hcs : (∑ v : V, (G.neighborSet v).ncard) ^ 2 ≤ n * (∑ v : V, (G.neighborSet v).ncard ^ 2) := by
    have hq := sq_sum_le_card_mul_sum_sq_int (fun v : V => ((G.neighborSet v).ncard : ℤ))
    exact_mod_cast hq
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



/-- Universal pairwise neighborhood-union bound in `H1`: for ALL `x, y : V`,
`2 * |N(x) ∪ N(y)| ≤ n`. -/
private lemma all_pairs_union_le_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hCaseB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB1 : ∀ u v : V, G.Adj u v → 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ≤ Fintype.card V)
    (x y : V) :
    2 * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ Fintype.card V := by
  by_cases hxy : G.Adj x y
  · have hdisj : Disjoint (G.neighborSet x) (G.neighborSet y) := by
      rw [Set.disjoint_left]
      intro z hzx hzy
      exact not_adj_of_cliqueFree_three hTF hxy hzy hzx
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    exact hB1 x y hxy
  · exact Nat.le_of_lt (hCaseB x y hxy)

/-- Sub-half union fractional cut `fcut_1AB_wR`: for disjoint independent sets `A, B` with
`R = V \ (A ∪ B)` and `2 * (#A + #B) ≤ n` (so `n ≤ 2 * #R`), weighting `1` on `A ∪ B` and
`(2 * #R - n) / (2 * #R)` on `R` gives the exact finite-`n` integer inequality. -/
private lemma fcut_1AB_wR_ineq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (A B R : Finset V)
    (hAB : Disjoint A B) (hAR : Disjoint A R) (hBR : Disjoint B R)
    (hpart : A ∪ B ∪ R = Finset.univ)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hR_ge : Fintype.card V ≤ 2 * #R) :
    4 * (#R : ℤ) ^ 2 * (Fintype.card V : ℤ) ^ 2 ≤
      200 * (#R : ℤ) ^ 2 * (crossEdges G A B : ℤ) +
      100 * (#R : ℤ) * (2 * (#R : ℤ) - (Fintype.card V : ℤ)) *
        ((crossEdges G A R : ℤ) + (crossEdges G B R : ℤ)) +
      25 * (2 * (#R : ℤ) - (Fintype.card V : ℤ)) ^ 2 * (crossEdges G R R : ℤ) := by
  set n := Fintype.card V
  have hR_pos : 0 < #R := by omega
  have hRq_pos : (0 : ℚ) < (#R : ℚ) := by exact_mod_cast hR_pos
  have hnq_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hR_ge_q : (n : ℚ) ≤ 2 * (#R : ℚ) := by exact_mod_cast hR_ge
  let w : ℚ := (2 * (#R : ℚ) - (n : ℚ)) / (2 * (#R : ℚ))
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let x : V → ℚ := fun v => if v ∈ R then w else 1
  have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := fun v => by
    dsimp only [x]; split_ifs <;> constructor <;> linarith
  have hAB_R : Disjoint (A ∪ B) R := Finset.disjoint_union_left.mpr ⟨hAR, hBR⟩
  have hcard_sum : #A + #B + #R = n := by
    have := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hAB_R, Finset.card_union_of_disjoint hAB, Finset.card_univ] at this
    exact this
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
    rw [← hpart, Finset.sum_union hAB_R, Finset.sum_union hAB]
    have h1 : ∑ v ∈ A, x v = (#A : ℚ) := by
      trans ∑ _v ∈ A, (1 : ℚ)
      · exact Finset.sum_congr rfl fun v hv => by
          have hvR : v ∉ R := Finset.disjoint_left.mp hAR hv; simp [x, hvR]
      · simp
    have h2 : ∑ v ∈ B, x v = (#B : ℚ) := by
      trans ∑ _v ∈ B, (1 : ℚ)
      · exact Finset.sum_congr rfl fun v hv => by
          have hvR : v ∉ R := Finset.disjoint_left.mp hBR hv; simp [x, hvR]
      · simp
    have h3 : ∑ v ∈ R, x v = (#R : ℚ) * w := by
      trans ∑ _v ∈ R, w
      · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
      · simp
    rw [h1, h2, h3]
    have hcsq : (#A : ℚ) + (#B : ℚ) + (#R : ℚ) = (n : ℚ) := by exact_mod_cast hcard_sum
    dsimp only [w]; field_simp [ne_of_gt hRq_pos]; linarith
  have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hquad_part : ∀ (S T : Finset V) (c1 c2 : ℚ),
      (∀ u ∈ S, x u = c1) → (∀ v ∈ T, x v = c2) →
      (∑ u ∈ S, ∑ v ∈ T, if G.Adj u v then x u * x v else 0) =
        c1 * c2 * (crossEdges G S T : ℚ) := by
    intro S T c1 c2 hS hT
    rw [crossEdges_eq_sum_ite]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [hS u hu, hT v hv]; split_ifs <;> ring
  have hxA : ∀ u ∈ A, x u = 1 := fun u hu => by
    have : u ∉ R := Finset.disjoint_left.mp hAR hu; simp [x, this]
  have hxB : ∀ u ∈ B, x u = 1 := fun u hu => by
    have : u ∉ R := Finset.disjoint_left.mp hBR hu; simp [x, this]
  have hxR : ∀ u ∈ R, x u = w := fun u hu => by simp [x, hu]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
      2 * (crossEdges G A B : ℚ) +
      2 * w * ((crossEdges G A R : ℚ) + (crossEdges G B R : ℚ)) +
      w ^ 2 * (crossEdges G R R : ℚ) := by
    have hsplit : ∀ f : V → ℚ, (∑ u : V, f u) = (∑ u ∈ A, f u) + (∑ u ∈ B, f u) + (∑ u ∈ R, f u) := by
      intro f; rw [← hpart, Finset.sum_union hAB_R, Finset.sum_union hAB]
    rw [hsplit]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hquad_part A A 1 1 hxA hxA, hquad_part A B 1 1 hxA hxB, hquad_part A R 1 w hxA hxR,
        hquad_part B A 1 1 hxB hxA, hquad_part B B 1 1 hxB hxB, hquad_part B R 1 w hxB hxR,
        hquad_part R A w 1 hxR hxA, hquad_part R B w 1 hxR hxB, hquad_part R R w w hxR hxR]
    have hAA : crossEdges G A A = 0 := crossEdges_indep_self G hA
    have hBB : crossEdges G B B = 0 := crossEdges_indep_self G hB
    have hBA : crossEdges G B A = crossEdges G A B := crossEdges_comm G B A
    have hRA : crossEdges G R A = crossEdges G A R := crossEdges_comm G R A
    have hRB : crossEdges G R B = crossEdges G B R := crossEdges_comm G R B
    rw [hAA, hBB, hBA, hRA, hRB]; push_cast; ring
  rw [hquad] at hedge_gt
  have hclear : (n : ℚ) ^ 2 * (4 * (#R : ℚ) ^ 2) <
      25 * (2 * (crossEdges G A B : ℚ) +
            2 * w * ((crossEdges G A R : ℚ) + (crossEdges G B R : ℚ)) +
            w ^ 2 * (crossEdges G R R : ℚ)) * (4 * (#R : ℚ) ^ 2) :=
    mul_lt_mul_of_pos_right hedge_gt (by positivity)
  have hrhs : 25 * (2 * (crossEdges G A B : ℚ) +
            2 * w * ((crossEdges G A R : ℚ) + (crossEdges G B R : ℚ)) +
            w ^ 2 * (crossEdges G R R : ℚ)) * (4 * (#R : ℚ) ^ 2) =
      200 * (#R : ℚ) ^ 2 * (crossEdges G A B : ℚ) +
      100 * (#R : ℚ) * (2 * (#R : ℚ) - (n : ℚ)) *
        ((crossEdges G A R : ℚ) + (crossEdges G B R : ℚ)) +
      25 * (2 * (#R : ℚ) - (n : ℚ)) ^ 2 * (crossEdges G R R : ℚ) := by
    dsimp only [w]; field_simp [ne_of_gt hRq_pos]; ring
  have hfinal : 4 * (#R : ℚ) ^ 2 * (n : ℚ) ^ 2 ≤
      200 * (#R : ℚ) ^ 2 * (crossEdges G A B : ℚ) +
      100 * (#R : ℚ) * (2 * (#R : ℚ) - (n : ℚ)) *
        ((crossEdges G A R : ℚ) + (crossEdges G B R : ℚ)) +
      25 * (2 * (#R : ℚ) - (n : ℚ)) ^ 2 * (crossEdges G R R : ℚ) := by linarith
  exact_mod_cast hfinal

/-- Sharpened independent-set ceiling from `200 * e < 23 * n ^ 2`: `1000 * |I| < 357 * n`. -/
private lemma alpha_lt_357_1000_of_e_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (he : 200 * G.edgeSet.ncard < 23 * Fintype.card V ^ 2)
    (I : Set V) (hI : G.IsIndepSet I) :
    1000 * I.ncard < 357 * Fintype.card V := by
  set n := Fintype.card V
  have h5i : 5 * I.ncard < 2 * n := hα I hI
  have hc := indep_density_coupling G hn hH hα I hI
  have h1 : 16 * (n - I.ncard) ^ 2 < 23 * n * (n - 2 * I.ncard) := by
    have hpos : 0 < n - 2 * I.ncard := by omega
    have hmul : 16 * n * (n - I.ncard) ^ 2 < 23 * n ^ 2 * (n - 2 * I.ncard) := by nlinarith
    nlinarith
  by_contra hge; push Not at hge
  have h1z : 16 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 < 23 * (n : ℤ) * ((n : ℤ) - 2 * (I.ncard : ℤ)) := by
    have hcast : ((16 * (n - I.ncard) ^ 2 : ℕ) : ℤ) < ((23 * n * (n - 2 * I.ncard) : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show I.ncard ≤ n by omega),
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 2 * I.ncard ≤ n by omega),
        Nat.cast_mul] at hcast
    push_cast at hcast; linarith
  have hgez : 357 * (n : ℤ) ≤ 1000 * (I.ncard : ℤ) := by exact_mod_cast hge
  have hnz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hfac : (1000 * (I.ncard : ℤ) - 357 * (n : ℤ)) * (16000 * (I.ncard : ℤ) + 19712 * (n : ℤ)) +
      37184 * (n : ℤ) ^ 2 =
      1000000 * (16 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 - 23 * (n : ℤ) * ((n : ℤ) - 2 * (I.ncard : ℤ))) := by ring
  nlinarith

/-- Sharpened independent-set ceiling from `10000 * e < 1145 * n ^ 2`: `1000 * |I| < 356 * n`. -/
private lemma alpha_lt_356_1000_of_e_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (he : 10000 * G.edgeSet.ncard < 1145 * Fintype.card V ^ 2)
    (I : Set V) (hI : G.IsIndepSet I) :
    1000 * I.ncard < 356 * Fintype.card V := by
  set n := Fintype.card V
  have h5i : 5 * I.ncard < 2 * n := hα I hI
  have hc := indep_density_coupling G hn hH hα I hI
  have h1 : 160 * (n - I.ncard) ^ 2 < 229 * n * (n - 2 * I.ncard) := by
    have hpos : 0 < n - 2 * I.ncard := by omega
    have hmul : 800 * n * (n - I.ncard) ^ 2 < 1145 * n ^ 2 * (n - 2 * I.ncard) := by nlinarith
    nlinarith
  by_contra hge; push Not at hge
  have h1z : 160 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 < 229 * (n : ℤ) * ((n : ℤ) - 2 * (I.ncard : ℤ)) := by
    have hcast : ((160 * (n - I.ncard) ^ 2 : ℕ) : ℤ) < ((229 * n * (n - 2 * I.ncard) : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show I.ncard ≤ n by omega),
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 2 * I.ncard ≤ n by omega),
        Nat.cast_mul] at hcast
    push_cast at hcast; linarith
  have hgez : 356 * (n : ℤ) ≤ 1000 * (I.ncard : ℤ) := by exact_mod_cast hge
  have hnz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hfac : (1000 * (I.ncard : ℤ) - 356 * (n : ℤ)) * (160000 * (I.ncard : ℤ) + 194960 * (n : ℤ)) +
      405760 * (n : ℤ) ^ 2 =
      1000000 * (160 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 - 229 * (n : ℤ) * ((n : ℤ) - 2 * (I.ncard : ℤ))) := by ring
  nlinarith

/-- Minimum degree bound `∃ v, 4 * d(v) ≤ n` from `8 * e ≤ n^2`. -/
private lemma exists_min_deg_le_quarter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V) (he : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2) :
    ∃ v : V, 4 * (G.neighborSet v).ncard ≤ Fintype.card V := by
  by_contra hno; push Not at hno
  have hsum_deg : ∑ v : V, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard := (two_mul_edgeSet_ncard G).symm
  have hgt : Fintype.card V ^ 2 < ∑ v : V, 4 * (G.neighborSet v).ncard := by
    have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn)
    calc Fintype.card V ^ 2 = ∑ _v : V, Fintype.card V := by simp [sq]
      _ < ∑ v : V, 4 * (G.neighborSet v).ncard := Finset.sum_lt_sum_of_nonempty hne (fun v _ => hno v)
  rw [← Finset.mul_sum, hsum_deg] at hgt
  omega

/-- Strict minimum degree bound `∃ v, 4 * d(v) < n` from `8 * e < n^2`. -/
private lemma exists_min_deg_lt_quarter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hn : 0 < Fintype.card V) (he : 8 * G.edgeSet.ncard < Fintype.card V ^ 2) :
    ∃ v : V, 4 * (G.neighborSet v).ncard < Fintype.card V := by
  by_contra hno; push Not at hno
  have hsum_deg : ∑ v : V, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard := (two_mul_edgeSet_ncard G).symm
  have hge : Fintype.card V ^ 2 ≤ ∑ v : V, 4 * (G.neighborSet v).ncard := by
    calc Fintype.card V ^ 2 = ∑ _v : V, Fintype.card V := by simp [sq]
      _ ≤ ∑ v : V, 4 * (G.neighborSet v).ncard := Finset.sum_le_sum (fun v _ => hno v)
  rw [← Finset.mul_sum, hsum_deg] at hge
  omega

/-- Average edge degree-sum lower bound: `4 * e ≤ n * (d(uM) + d(vM))` for any max-weight edge `uM ~ vM`. -/
private lemma four_mul_e_le_n_mul_max_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (hmax : ∀ x y : V, G.Adj x y →
      (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    4 * G.edgeSet.ncard ≤ Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) := by
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  set M := (G.neighborSet u).ncard + (G.neighborSet v).ncard
  have hsum_deg : ∑ x : V, (G.neighborSet x).ncard = 2 * e := (two_mul_edgeSet_ncard G).symm
  have hD_le : 2 * (∑ x : V, (G.neighborSet x).ncard ^ 2) ≤ 2 * e * M := by
    have h1 : (∑ x : V, ∑ y : V, if G.Adj x y then (G.neighborSet x).ncard + (G.neighborSet y).ncard else 0) =
        2 * (∑ x : V, (G.neighborSet x).ncard ^ 2) := by
      have hsplit : ∀ x y : V, (if G.Adj x y then (G.neighborSet x).ncard + (G.neighborSet y).ncard else 0) =
          (if G.Adj x y then (G.neighborSet x).ncard else 0) + (if G.Adj x y then (G.neighborSet y).ncard else 0) := by
        intro x y; split_ifs <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hL : (∑ x : V, ∑ y : V, if G.Adj x y then (G.neighborSet x).ncard else 0) =
          ∑ x : V, (G.neighborSet x).ncard ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            ← ncard_neighborSet_eq_card_filter, sq]
      have hR : (∑ x : V, ∑ y : V, if G.Adj x y then (G.neighborSet y).ncard else 0) =
          ∑ y : V, (G.neighborSet y).ncard ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hsym : ∀ x : V, (if G.Adj x y then (G.neighborSet y).ncard else 0) =
            if G.Adj y x then (G.neighborSet y).ncard else 0 := fun x => by
          by_cases h : G.Adj x y
          · simp [h, h.symm]
          · have h' : ¬ G.Adj y x := fun h2 => h h2.symm
            simp [h, h']
        simp_rw [hsym]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            ← ncard_neighborSet_eq_card_filter, sq]
      rw [hL, hR]; ring
    have h2 : (∑ x : V, ∑ y : V, if G.Adj x y then (G.neighborSet x).ncard + (G.neighborSet y).ncard else 0) ≤
        ∑ x : V, ∑ y : V, if G.Adj x y then M else 0 :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
        split_ifs with hxy
        · exact hmax x y hxy
        · exact le_refl 0
    have h3 : (∑ x : V, ∑ y : V, if G.Adj x y then M else 0) = 2 * e * M := by
      have : ∀ x : V, (∑ y : V, if G.Adj x y then M else 0) = (G.neighborSet x).ncard * M := fun x => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            ← ncard_neighborSet_eq_card_filter]
      simp_rw [this, ← Finset.sum_mul, hsum_deg]
    omega
  have hcs : (2 * e) ^ 2 ≤ n * (∑ x : V, (G.neighborSet x).ncard ^ 2) := by
    have hsq := sq_sum_le_card_mul_sum_sq_int (fun x : V => ((G.neighborSet x).ncard : ℤ))
    have h1 : (∑ x : V, ((G.neighborSet x).ncard : ℤ)) = (2 * e : ℤ) := by exact_mod_cast hsum_deg
    rw [h1] at hsq
    exact_mod_cast hsq
  by_cases he0 : e = 0
  · rw [he0]; omega
  · have hmul : 4 * e * e ≤ n * M * e := by nlinarith
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero he0)

/-- Maximum-weight edge `uM ~ vM` with `d(uM) ≤ d(vM)` (no heavy-edge hypothesis needed). -/
private lemma exists_max_edge_subhalf {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : 0 < G.edgeSet.ncard) :
    ∃ u v : V, G.Adj u v ∧ (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard ∧
      ∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
  have hEne : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).Nonempty := by
    obtain ⟨e0, he0⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt he)
    induction e0 using Sym2.ind with
    | _ x y => exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0⟩⟩
  obtain ⟨⟨u, v⟩, huvE, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2))
    (fun p => (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard) hEne
  have huv : G.Adj u v := (Finset.mem_filter.mp huvE).2
  by_cases hle : (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard
  · refine ⟨u, v, huv, hle, fun x y hxy => ?_⟩
    exact hmax (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
  · refine ⟨v, u, huv.symm, by omega, fun x y hxy => ?_⟩
    have := hmax (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
    dsimp only at this; omega

/-- Maximum-degree vertex `u` with a maximum-degree neighbor `v` (needs only `e > 0`). -/
private lemma exists_max_deg_max_nbr_pos {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V) (he : 0 < G.edgeSet.ncard) :
    ∃ u v : V, G.Adj u v ∧
      (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet u).ncard) ∧
      (∀ w : V, G.Adj u w → (G.neighborSet w).ncard ≤ (G.neighborSet v).ncard) := by
  have hVne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn)
  obtain ⟨u, _, hmaxU⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun x => (G.neighborSet x).ncard) hVne
  have hNu_ne : (Finset.univ.filter (G.Adj u)).Nonempty := by
    obtain ⟨e0, he0⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt he)
    induction e0 using Sym2.ind with
    | _ x y =>
      have hx : 0 < (G.neighborSet x).ncard := by
        rw [ncard_neighborSet_eq_card_filter]
        exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0⟩⟩
      have hu : 0 < (G.neighborSet u).ncard := lt_of_lt_of_le hx (hmaxU x (Finset.mem_univ x))
      rw [ncard_neighborSet_eq_card_filter] at hu
      exact Finset.card_pos.mp hu
  obtain ⟨v, hvNu, hmaxV⟩ := Finset.exists_max_image (Finset.univ.filter (G.Adj u)) (fun w => (G.neighborSet w).ncard) hNu_ne
  exact ⟨u, v, (Finset.mem_filter.mp hvNu).2, fun x => hmaxU x (Finset.mem_univ x),
    fun w hw => hmaxV w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)⟩

/- ### Recursive 4-colorable subset floor `four_color_subset_Q0` -/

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


/- ## Section 3: Certificate DSL, validators, and nonnegativity proofs -/

private inductive LinItem where
  | degu_ub (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | degu_lb (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool) (num den : ℤ)
  | du_le_dv (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | light_uv (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxdeg0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxe_01 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxe_u0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxe_v0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | maxnbr (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | pair_01 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | pair_u0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | pair_v0 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | cb3_012 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | cb3_u01 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | cb3_v01 (c : ℤ) (t0 t1 t2 : C3) (x01 x02 x12 : Bool)
  | e_lb (c : ℤ) (t0 t1 : C3) (x01 : Bool) (num den : ℤ)
  | eR_lb (c : ℤ) (t0 t1 : C3) (x01 : Bool) (num den : ℤ)
  | eAB_lb (c : ℤ) (t0 t1 : C3) (x01 : Bool) (num den : ℤ)
  | eAB_ub (c : ℤ) (t0 t1 : C3) (x01 : Bool) (num den : ℤ)
  | R01 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | Ru0 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | Rv0 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | Ruv (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | Ru01 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | Rv01 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | q0_R01 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | q0_Ru0 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | q0_Rv0 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | q0_Ruv (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | q0_Ru01 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | q0_Rv01 (c : ℤ) (t0 t1 : C3) (x01 : Bool)
  | hmom (c : ℤ) (t0 : C3)
  | fcut_10R_A (c : ℤ)
  | fcut_10R_B (c : ℤ)
  | fcut_1AB_wR (c : ℤ)
  | cut1v_u (c : ℤ)
  | cut1v_v (c : ℤ)

private def evalQ0 (w2 w3 e23 : Bool) : ℤ :=
  25 * b2i (w2 && w3 && e23) - 8 * b2i (w2 && w3) + 4 * b2i w2 - 1

private def evalLinItem (l : LinItem) (g : R4) : ℤ :=
  match l with
  | .degu_ub c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (num - den * b2i (g.c3.beq .a)) else 0
  | .degu_lb c t0 t1 t2 x01 x02 x12 num den =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (den * b2i (g.c3.beq .a) - num) else 0
  | .du_le_dv c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .b) - b2i (g.c3.beq .a)) else 0
  | .light_uv c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (!(g.c3.beq .r))) else 0
  | .maxdeg0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .a) - b2i g.e03) else 0
  | .maxe_01 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (!(g.c3.beq .r)) - b2i (g.e03 || g.e13)) else 0
  | .maxe_u0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .b) - b2i g.e03) else 0
  | .maxe_v0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .a) - b2i g.e03) else 0
  | .maxnbr c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (b2i (g.c3.beq .b) - b2i g.e03) else 0
  | .pair_01 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.e03 || g.e13)) else 0
  | .pair_u0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.c3.beq .a || g.e03)) else 0
  | .pair_v0 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.c3.beq .b || g.e03)) else 0
  | .cb3_012 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.e03 || g.e13 || g.e23)) else 0
  | .cb3_u01 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.c3.beq .a || g.e03 || g.e13)) else 0
  | .cb3_v01 c t0 t1 t2 x01 x02 x12 =>
    if matchTri g t0 t1 t2 x01 x02 x12 then c * (1 - 2 * b2i (g.c3.beq .b || g.e03 || g.e13)) else 0
  | .e_lb c t0 t1 x01 num den =>
    if matchPair g t0 t1 x01 then c * (den * b2i g.e23 - 2 * num) else 0
  | .eR_lb c t0 t1 x01 num den =>
    if matchPair g t0 t1 x01 then c * (den * b2i (g.c2.beq .r && g.c3.beq .r && g.e23) - 2 * num) else 0
  | .eAB_lb c t0 t1 x01 num den =>
    if matchPair g t0 t1 x01 then c * (den * b2i (g.c2.beq .a && g.c3.beq .b && g.e23) - num) else 0
  | .eAB_ub c t0 t1 x01 num den =>
    if matchPair g t0 t1 x01 then c * (num - den * b2i (g.c2.beq .a && g.c3.beq .b && g.e23)) else 0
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
  | .Ruv c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      if g.c2.beq .r && g.c3.beq .r then c * (25 * b2i g.e23 - 4) else 0
    else 0
  | .Ru01 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      if !(g.c2.beq .a) && !g.e02 && !g.e12 && !(g.c3.beq .a) && !g.e03 && !g.e13 then
        c * (25 * b2i g.e23 - 4) else 0
    else 0
  | .Rv01 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      if !(g.c2.beq .b) && !g.e02 && !g.e12 && !(g.c3.beq .b) && !g.e03 && !g.e13 then
        c * (25 * b2i g.e23 - 4) else 0
    else 0
  | .q0_R01 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then c * evalQ0 (!g.e02 && !g.e12) (!g.e03 && !g.e13) g.e23 else 0
  | .q0_Ru0 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then c * evalQ0 (!(g.c2.beq .a) && !g.e02) (!(g.c3.beq .a) && !g.e03) g.e23 else 0
  | .q0_Rv0 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then c * evalQ0 (!(g.c2.beq .b) && !g.e02) (!(g.c3.beq .b) && !g.e03) g.e23 else 0
  | .q0_Ruv c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then c * evalQ0 (g.c2.beq .r) (g.c3.beq .r) g.e23 else 0
  | .q0_Ru01 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      c * evalQ0 (!(g.c2.beq .a) && !g.e02 && !g.e12) (!(g.c3.beq .a) && !g.e03 && !g.e13) g.e23
    else 0
  | .q0_Rv01 c t0 t1 x01 =>
    if matchPair g t0 t1 x01 then
      c * evalQ0 (!(g.c2.beq .b) && !g.e02 && !g.e12) (!(g.c3.beq .b) && !g.e03 && !g.e13) g.e23
    else 0
  | .hmom c t0 =>
    if g.c0.beq t0 then c * (14163 * b2i g.e12 - 22480 * b2i (g.e12 && g.e13) - 1862) else 0
  | .fcut_10R_A c =>
    c * (100 * b2i (g.c0.beq .r && g.c2.beq .a && g.c3.beq .r && g.e23) * (1 - 2 * b2i (g.c1.beq .a)) +
         25 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23) * (1 - 2 * b2i (g.c0.beq .a)) * (1 - 2 * b2i (g.c1.beq .a)) -
         4 * b2i (g.c0.beq .r && g.c1.beq .r))
  | .fcut_10R_B c =>
    c * (100 * b2i (g.c0.beq .r && g.c2.beq .b && g.c3.beq .r && g.e23) * (1 - 2 * b2i (g.c1.beq .b)) +
         25 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23) * (1 - 2 * b2i (g.c0.beq .b)) * (1 - 2 * b2i (g.c1.beq .b)) -
         4 * b2i (g.c0.beq .r && g.c1.beq .r))
  | .fcut_1AB_wR c =>
    c * (200 * b2i (g.c0.beq .r && g.c1.beq .r && g.c2.beq .a && g.c3.beq .b && g.e23) +
         100 * b2i (g.c0.beq .r && !(g.c2.beq .r) && g.c3.beq .r && g.e23) * (2 * b2i (g.c1.beq .r) - 1) +
         25 * b2i (g.c2.beq .r && g.c3.beq .r && g.e23) * (2 * b2i (g.c0.beq .r) - 1) * (2 * b2i (g.c1.beq .r) - 1) -
         4 * b2i (g.c0.beq .r && g.c1.beq .r))
  | .cut1v_u c =>
    c * (100 * b2i (!(g.c0.beq .a) && g.c2.beq .a && !(g.c3.beq .a) && g.e23) * (1 - 2 * b2i (g.c1.beq .a)) +
         25 * b2i (!(g.c2.beq .a) && !(g.c3.beq .a) && g.e23) * (1 - 2 * b2i (g.c0.beq .a)) * (1 - 2 * b2i (g.c1.beq .a)) -
         4 * b2i (!(g.c0.beq .a) && !(g.c1.beq .a)))
  | .cut1v_v c =>
    c * (100 * b2i (!(g.c0.beq .b) && g.c2.beq .b && !(g.c3.beq .b) && g.e23) * (1 - 2 * b2i (g.c1.beq .b)) +
         25 * b2i (!(g.c2.beq .b) && !(g.c3.beq .b) && g.e23) * (1 - 2 * b2i (g.c0.beq .b)) * (1 - 2 * b2i (g.c1.beq .b)) -
         4 * b2i (!(g.c0.beq .b) && !(g.c1.beq .b)))

private inductive SosItem where
  | q0v (c : ℤ) (w : V16)
  | q2v (c : ℤ) (t0 t1 : C3) (x01 : Bool) (w : V12)
  | q1w_d0 (c : ℤ) (t0 : C3) (num den : ℤ) (w : V6)
  | q1w_dudv (c : ℤ) (t0 : C3) (w : V6)
  | q1w_lightuv (c : ℤ) (t0 : C3) (w : V6)
  | q1w_maxdeg (c : ℤ) (t0 : C3) (w : V6)
  | q1w_maxeu0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_maxev0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_maxnbr (c : ℤ) (t0 : C3) (w : V6)
  | q1w_pairu0 (c : ℤ) (t0 : C3) (w : V6)
  | q1w_pairv0 (c : ℤ) (t0 : C3) (w : V6)
  | q0w_VNau (c : ℤ) (w : V3)
  | q0w_VNav (c : ℤ) (w : V3)
  | q0w_compA (c : ℤ) (w : V3)
  | q0w_compB (c : ℤ) (w : V3)
  | q0w_compR (c : ℤ) (w : V3)
  | q0w_q0A (c : ℤ) (w : V3)
  | q0w_q0B (c : ℤ) (w : V3)
  | q0w_q0R (c : ℤ) (w : V3)
  | q0w_elb (c : ℤ) (num den : ℤ) (w : V3)
  | q0w_eub (c : ℤ) (num den : ℤ) (w : V3)

private def evalSosItem (s : SosItem) (g : R4) : ℤ :=
  match s with
  | .q0v c w => c * evalV16 w g.c0 g.c1 g.e01 * evalV16 w g.c2 g.c3 g.e23
  | .q2v c t0 t1 x01 w =>
    if matchPair g t0 t1 x01 then c * evalV12 w g.c2 g.e02 g.e12 * evalV12 w g.c3 g.e03 g.e13 else 0
  | .q1w_d0 c t0 num den w =>
    if g.c0.beq t0 then c * (num - den * b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_dudv c t0 w =>
    if g.c0.beq t0 then c * (b2i (g.c3.beq .b) - b2i (g.c3.beq .a)) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_lightuv c t0 w =>
    if g.c0.beq t0 then c * (1 - 2 * b2i (!(g.c3.beq .r))) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_maxdeg c t0 w =>
    if g.c0.beq t0 then c * (b2i (g.c3.beq .a) - b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_maxeu0 c t0 w =>
    if g.c0.beq t0 then c * (b2i (g.c3.beq .b) - b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_maxev0 c t0 w =>
    if g.c0.beq t0 then c * (b2i (g.c3.beq .a) - b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_maxnbr c t0 w =>
    if g.c0.beq t0 then c * (b2i (g.c3.beq .b) - b2i g.e03) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_pairu0 c t0 w =>
    if g.c0.beq t0 then c * (1 - 2 * b2i (g.c3.beq .a || g.e03)) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q1w_pairv0 c t0 w =>
    if g.c0.beq t0 then c * (1 - 2 * b2i (g.c3.beq .b || g.e03)) * evalV6 w g.c1 g.e01 * evalV6 w g.c2 g.e02 else 0
  | .q0w_VNau c w =>
    c * (b2i (!(g.c2.beq .a)) * (1 - 2 * b2i (g.c3.beq .a)) - 2 * b2i (!(g.c2.beq .a) && !(g.c3.beq .a) && g.e23)) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_VNav c w =>
    c * (b2i (!(g.c2.beq .b)) * (1 - 2 * b2i (g.c3.beq .b)) - 2 * b2i (!(g.c2.beq .b) && !(g.c3.beq .b) && g.e23)) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_compA c w =>
    c * (if !(g.c2.beq .a) && !(g.c3.beq .a) then 25 * b2i g.e23 - 4 else 0) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_compB c w =>
    c * (if !(g.c2.beq .b) && !(g.c3.beq .b) then 25 * b2i g.e23 - 4 else 0) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_compR c w =>
    c * (if g.c2.beq .r && g.c3.beq .r then 25 * b2i g.e23 - 4 else 0) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_q0A c w =>
    c * evalQ0 (!(g.c2.beq .a)) (!(g.c3.beq .a)) g.e23 * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_q0B c w =>
    c * evalQ0 (!(g.c2.beq .b)) (!(g.c3.beq .b)) g.e23 * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_q0R c w =>
    c * evalQ0 (g.c2.beq .r) (g.c3.beq .r) g.e23 * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_elb c num den w =>
    c * (den * b2i g.e23 - 2 * num) * evalV3 w g.c0 * evalV3 w g.c1
  | .q0w_eub c num den w =>
    c * (2 * num - den * b2i g.e23) * evalV3 w g.c0 * evalV3 w g.c1

private def evalCert (lin : List LinItem) (sos : List SosItem) (g : R4) : ℤ :=
  sos.foldl (fun acc s => acc + evalSosItem s g)
    (lin.foldl (fun acc l => acc + evalLinItem l g) 0)

private structure CertCfg where
  isMaxDeg : Bool
  isTripleSub : Bool
  isFourCol : Bool
  eLoNum : ℤ
  eLoDen : ℤ
  eHiNum : ℤ
  eHiDen : ℤ
  eRLoNum : ℤ
  eRLoDen : ℤ
  eABLoNum : ℤ
  eABLoDen : ℤ
  eABHiNum : ℤ
  eABHiDen : ℤ
  degHiNum : ℤ
  degHiDen : ℤ
  duLoNum : ℤ
  duLoDen : ℤ
  duHiNum : ℤ
  duHiDen : ℤ

private def linValid (cfg : CertCfg) (l : LinItem) : Bool :=
  match l with
  | .degu_ub c _ _ _ _ _ _ num den => isNonnegInt c &&
      (((num == cfg.duHiNum) && (den == cfg.duHiDen)) || ((num == cfg.degHiNum) && (den == cfg.degHiDen)))
  | .degu_lb c _ _ _ _ _ _ num den => isNonnegInt c && (num == cfg.duLoNum) && (den == cfg.duLoDen)
  | .du_le_dv c _ _ _ _ _ _ => isNonnegInt c && !cfg.isMaxDeg
  | .light_uv c _ _ _ _ _ _ => isNonnegInt c
  | .maxdeg0 c _ _ _ _ _ _ => isNonnegInt c && cfg.isMaxDeg
  | .maxe_01 c _ _ _ x01 _ _ => isNonnegInt c && !cfg.isMaxDeg && x01
  | .maxe_u0 c t0 _ _ _ _ _ => isNonnegInt c && !cfg.isMaxDeg && t0.beq .a
  | .maxe_v0 c t0 _ _ _ _ _ => isNonnegInt c && !cfg.isMaxDeg && t0.beq .b
  | .maxnbr c t0 _ _ _ _ _ => isNonnegInt c && cfg.isMaxDeg && t0.beq .a
  | .pair_01 c _ _ _ _ _ _ => isNonnegInt c
  | .pair_u0 c _ _ _ _ _ _ => isNonnegInt c
  | .pair_v0 c _ _ _ _ _ _ => isNonnegInt c
  | .cb3_012 c _ _ _ x01 x02 x12 => isNonnegInt c && cfg.isTripleSub && !x01 && !x02 && !x12
  | .cb3_u01 c t0 t1 _ x01 _ _ => isNonnegInt c && cfg.isTripleSub && !(t0.beq .a) && !(t1.beq .a) && !x01
  | .cb3_v01 c t0 t1 _ x01 _ _ => isNonnegInt c && cfg.isTripleSub && !(t0.beq .b) && !(t1.beq .b) && !x01
  | .e_lb c _ _ _ num den => isNonnegInt c && (num == cfg.eLoNum) && (den == cfg.eLoDen)
  | .eR_lb c _ _ _ num den => isNonnegInt c && (num == cfg.eRLoNum) && (den == cfg.eRLoDen)
  | .eAB_lb c _ _ _ num den => isNonnegInt c && (num == cfg.eABLoNum) && (den == cfg.eABLoDen)
  | .eAB_ub c _ _ _ num den => isNonnegInt c && (num == cfg.eABHiNum) && (den == cfg.eABHiDen)
  | .R01 c _ _ _ => isNonnegInt c
  | .Ru0 c _ _ _ => isNonnegInt c
  | .Rv0 c _ _ _ => isNonnegInt c
  | .Ruv c _ _ _ => isNonnegInt c
  | .Ru01 c t0 t1 x01 => isNonnegInt c && cfg.isTripleSub && !(t0.beq .a) && !(t1.beq .a) && !x01
  | .Rv01 c t0 t1 x01 => isNonnegInt c && cfg.isTripleSub && !(t0.beq .b) && !(t1.beq .b) && !x01
  | .q0_R01 c _ _ _ => isNonnegInt c && cfg.isFourCol
  | .q0_Ru0 c _ _ _ => isNonnegInt c && cfg.isFourCol
  | .q0_Rv0 c _ _ _ => isNonnegInt c && cfg.isFourCol
  | .q0_Ruv c _ _ _ => isNonnegInt c && cfg.isFourCol
  | .q0_Ru01 c t0 t1 x01 => isNonnegInt c && cfg.isFourCol && cfg.isTripleSub && !(t0.beq .a) && !(t1.beq .a) && !x01
  | .q0_Rv01 c t0 t1 x01 => isNonnegInt c && cfg.isFourCol && cfg.isTripleSub && !(t0.beq .b) && !(t1.beq .b) && !x01
  | .hmom c _ => isNonnegInt c
  | .fcut_10R_A c => isNonnegInt c
  | .fcut_10R_B c => isNonnegInt c
  | .fcut_1AB_wR c => isNonnegInt c
  | .cut1v_u c => isNonnegInt c
  | .cut1v_v c => isNonnegInt c

private def sosValid (cfg : CertCfg) (s : SosItem) : Bool :=
  match s with
  | .q0v c _ => isNonnegInt c
  | .q2v c _ _ _ _ => isNonnegInt c
  | .q1w_d0 c _ num den _ => isNonnegInt c && (num == cfg.degHiNum) && (den == cfg.degHiDen)
  | .q1w_dudv c _ _ => isNonnegInt c && !cfg.isMaxDeg
  | .q1w_lightuv c _ _ => isNonnegInt c
  | .q1w_maxdeg c _ _ => isNonnegInt c && cfg.isMaxDeg
  | .q1w_maxeu0 c t0 _ => isNonnegInt c && !cfg.isMaxDeg && t0.beq .a
  | .q1w_maxev0 c t0 _ => isNonnegInt c && !cfg.isMaxDeg && t0.beq .b
  | .q1w_maxnbr c t0 _ => isNonnegInt c && cfg.isMaxDeg && t0.beq .a
  | .q1w_pairu0 c _ _ => isNonnegInt c
  | .q1w_pairv0 c _ _ => isNonnegInt c
  | .q0w_VNau c _ => isNonnegInt c
  | .q0w_VNav c _ => isNonnegInt c
  | .q0w_compA c _ => isNonnegInt c
  | .q0w_compB c _ => isNonnegInt c
  | .q0w_compR c _ => isNonnegInt c
  | .q0w_q0A c _ => isNonnegInt c && cfg.isFourCol
  | .q0w_q0B c _ => isNonnegInt c && cfg.isFourCol
  | .q0w_q0R c _ => isNonnegInt c && cfg.isFourCol
  | .q0w_elb c num den _ => isNonnegInt c && (num == cfg.eLoNum) && (den == cfg.eLoDen)
  | .q0w_eub c num den _ => isNonnegInt c && (num == cfg.eHiNum) && (den == cfg.eHiDen)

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
  hB1 : ∀ x y : V, G.Adj x y → 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ≤ Fintype.card V
  hVNa : ∀ x : V, 4 * (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard <
    (Fintype.card V - 1 - (G.neighborSet x).ncard) * (Fintype.card V - 2 * (G.neighborSet x).ncard)
  hmom : 11240 * (∑ x : V, (G.neighborSet x).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
    14163 * Fintype.card V * G.edgeSet.ncard
  huv : G.Adj u v
  hmode : if cfg.isMaxDeg then
      (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet u).ncard) ∧
      (∀ w : V, G.Adj u w → (G.neighborSet w).ncard ≤ (G.neighborSet v).ncard)
    else
      (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard)
  hTSH : cfg.isTripleSub = true →
    ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V
  h4col : cfg.isFourCol = true → G.Colorable 4
  heLo : cfg.eLoNum * (Fintype.card V : ℤ) ^ 2 ≤ cfg.eLoDen * (G.edgeSet.ncard : ℤ)
  heHi : cfg.eHiDen * (G.edgeSet.ncard : ℤ) ≤ cfg.eHiNum * (Fintype.card V : ℤ) ^ 2
  heRLo : cfg.eRLoNum * (Fintype.card V : ℤ) ^ 2 ≤
    cfg.eRLoDen * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ)
  heABLo : cfg.eABLoNum * (Fintype.card V : ℤ) ^ 2 ≤
    cfg.eABLoDen * ((G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard : ℤ)
  heABHi : cfg.eABHiDen * ((G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard : ℤ) ≤
    cfg.eABHiNum * (Fintype.card V : ℤ) ^ 2
  hdegHi : ∀ x : V, cfg.degHiDen * ((G.neighborSet x).ncard : ℤ) ≤ cfg.degHiNum * (Fintype.card V : ℤ)
  hduLo : cfg.duLoNum * (Fintype.card V : ℤ) ≤ cfg.duLoDen * ((G.neighborSet u).ncard : ℤ)
  hduHi : cfg.duHiDen * ((G.neighborSet u).ncard : ℤ) ≤ cfg.duHiNum * (Fintype.card V : ℤ)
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



private lemma vcol_eq_a_false_iff {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v x : V) : (vcol G u v x).beq .a = false ↔ ¬ G.Adj u x := by
  rw [Bool.eq_false_iff, Ne, vcol_eq_a_iff]

private lemma vcol_eq_b_false_iff {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) (x : V) :
    (vcol G u v x).beq .b = false ↔ ¬ G.Adj v x := by
  rw [Bool.eq_false_iff, Ne, vcol_eq_b_iff hTF huv]

private lemma vcol_eq_r_false_iff {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v x : V) : (vcol G u v x).beq .r = false ↔ G.Adj u x ∨ G.Adj v x := by
  rw [Bool.eq_false_iff, Ne, vcol_eq_r_iff]; tauto
private lemma sum_b2i_or3_adj_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    (∑ w : V, b2i (decide (G.Adj x w) || decide (G.Adj y w) || decide (G.Adj z w))) =
      ((G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z).ncard : ℤ) := by
  rw [sum_b2i_eq_card]
  have hEq : (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z) =
      ((Finset.univ.filter (fun w : V =>
        (decide (G.Adj x w) || decide (G.Adj y w) || decide (G.Adj z w)) = true) : Finset V) : Set V) := by
    ext w; simp [SimpleGraph.mem_neighborSet, or_assoc]
  rw [hEq, Set.ncard_coe_finset]

private lemma card_filter_comp_pair_ge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (hxy : 2 * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ Fintype.card V)
    (p : V → Bool) (hp : ∀ z : V, p z = true ↔ ¬ G.Adj x z ∧ ¬ G.Adj y z) :
    Fintype.card V ≤ 2 * #(Finset.univ.filter (fun z => p z = true)) := by
  let S : Finset V := Finset.univ.filter (fun z => p z = true)
  let U : Finset V := Finset.univ.filter (fun z => G.Adj x z ∨ G.Adj y z)
  have hU_card : #U = (G.neighborSet x ∪ G.neighborSet y).ncard := by
    have hEq : (G.neighborSet x ∪ G.neighborSet y) = (U : Set V) := by
      ext z; simp [U, SimpleGraph.mem_neighborSet]
    rw [hEq, Set.ncard_coe_finset]
  have hdisj : Disjoint S U := by
    rw [Finset.disjoint_left]; intro z hzS hzU
    have h1 := (hp z).mp (Finset.mem_filter.mp hzS).2
    have h2 := (Finset.mem_filter.mp hzU).2
    rcases h2 with h | h
    · exact h1.1 h
    · exact h1.2 h
  have hunion : S ∪ U = Finset.univ := by
    ext z; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_filter, true_and, S, U, hp]
    tauto
  have hadd : #S + #U = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  change Fintype.card V ≤ 2 * #S
  omega

private lemma card_filter_comp_triple_ge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V)
    (hxyz : 2 * (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z).ncard < Fintype.card V)
    (p : V → Bool) (hp : ∀ w : V, p w = true ↔ ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w) :
    Fintype.card V ≤ 2 * #(Finset.univ.filter (fun w => p w = true)) := by
  let S : Finset V := Finset.univ.filter (fun w => p w = true)
  let U : Finset V := Finset.univ.filter (fun w => G.Adj x w ∨ G.Adj y w ∨ G.Adj z w)
  have hU_card : #U = (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z).ncard := by
    have hEq : (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z) = (U : Set V) := by
      ext w; simp [U, SimpleGraph.mem_neighborSet, or_assoc]
    rw [hEq, Set.ncard_coe_finset]
  have hdisj : Disjoint S U := by
    rw [Finset.disjoint_left]; intro w hwS hwU
    have h1 := (hp w).mp (Finset.mem_filter.mp hwS).2
    have h2 := (Finset.mem_filter.mp hwU).2
    rcases h2 with h | h | h
    · exact h1.1 h
    · exact h1.2.1 h
    · exact h1.2.2 h
  have hunion : S ∪ U = Finset.univ := by
    ext w; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_filter, true_and, S, U, hp]
    tauto
  have hadd : #S + #U = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  change Fintype.card V ≤ 2 * #S
  omega

private lemma sum_evalQ0_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h4 : G.Colorable 4) (p : V → Bool)
    (hS : Fintype.card V ≤ 2 * #(Finset.univ.filter (fun z => p z = true))) :
    0 ≤ ∑ x2 : V, ∑ x3 : V, evalQ0 (p x2) (p x3) (decide (G.Adj x2 x3)) := by
  let W : Finset V := Finset.univ.filter (fun z => p z = true)
  have hq0 := four_color_subset_Q0 G hn hH h4 W hS
  have h1 : (∑ x2 : V, ∑ x3 : V, b2i (p x2 && p x3 && decide (G.Adj x2 x3))) =
      (crossEdges G W W : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ W)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : p x2 = true := (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.subset_univ W)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : p x3 = true := (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : p x3 = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : p x2 = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  have h2 : (∑ x2 : V, ∑ x3 : V, b2i (p x2 && p x3)) = (#W : ℤ) ^ 2 := by
    have : ∀ x2 x3 : V, b2i (p x2 && p x3) = b2i (p x2) * b2i (p x3) := fun x2 x3 => by
      cases p x2 <;> cases p x3 <;> rfl
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, sum_b2i_eq_card, sq]; rfl
  have h3 : (∑ x2 : V, ∑ _x3 : V, b2i (p x2)) = (#W : ℤ) * (Fintype.card V : ℤ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_b2i_eq_card, mul_comm]
  have h4s : (∑ _x2 : V, ∑ _x3 : V, (1 : ℤ)) = (Fintype.card V : ℤ) ^ 2 := by
    simp [sq]
  dsimp only [evalQ0]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, h3, h4s]; linarith

private lemma sum_e_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x2 : V, ∑ x3 : V, b2i (decide (G.Adj x2 x3))) = 2 * (G.edgeSet.ncard : ℤ) := by
  have h := crossEdges_univ_eq_two_mul G
  rw [crossEdges_eq_sum_ite] at h
  have h1 : (∑ x2 : V, ∑ x3 : V, b2i (decide (G.Adj x2 x3))) =
      ((∑ x2 : V, ∑ x3 : V, if G.Adj x2 x3 then (1 : ℕ) else 0) : ℤ) := by
    push_cast; refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => ?_
    by_cases h23 : G.Adj x2 x3 <;> simp [h23, b2i]
  rw [h1]; exact_mod_cast h

private lemma sum_eR_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (∑ x2 : V, ∑ x3 : V, b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3))) =
      2 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) := by
  let R : Finset V := Finset.univ.filter (fun z => (vcol G u v z).beq .r = true)
  have hR_set : (R : Set V) = Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by
    ext z; simp [R, vcol_eq_r_iff, SimpleGraph.mem_neighborSet]
  have hcr := crossEdges_self_eq_two_mul_induce G R
  rw [hR_set] at hcr
  have h1 : (∑ x2 : V, ∑ x3 : V, b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3))) =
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
  rw [h1]; exact_mod_cast hcr

private lemma sum_eAB_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    (∑ x2 : V, ∑ x3 : V, b2i ((vcol G u v x2).beq .a && (vcol G u v x3).beq .b && decide (G.Adj x2 x3))) =
      ((G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard : ℤ) := by
  let A : Finset V := Finset.univ.filter (fun z => (vcol G u v z).beq .a = true)
  let B : Finset V := Finset.univ.filter (fun z => (vcol G u v z).beq .b = true)
  have hA_set : (A : Set V) = G.neighborSet u := by ext z; simp [A, vcol_eq_a_iff, SimpleGraph.mem_neighborSet]
  have hB_set : (B : Set V) = G.neighborSet v := by ext z; simp [B, vcol_eq_b_iff hTF huv, SimpleGraph.mem_neighborSet]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro z hzA hzB
    have h1 := (vcol_eq_a_iff u v z).mp (Finset.mem_filter.mp hzA).2
    have h2 := (vcol_eq_b_iff hTF huv z).mp (Finset.mem_filter.mp hzB).2
    exact not_adj_of_cliqueFree_three hTF huv h2 h1
  have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr hTF ((vcol_eq_a_iff u v x).mp (Finset.mem_filter.mp hx).2)
      ((vcol_eq_a_iff u v y).mp (Finset.mem_filter.mp hy).2)
  have hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr hTF ((vcol_eq_b_iff hTF huv x).mp (Finset.mem_filter.mp hx).2)
      ((vcol_eq_b_iff hTF huv y).mp (Finset.mem_filter.mp hy).2)
  have hcr := crossEdges_bipartite_eq_induce G hdisj hA_ind hB_ind
  have hunion : ((A ∪ B : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet v := by
    rw [Finset.coe_union, hA_set, hB_set]
  rw [hunion] at hcr
  have h1 : (∑ x2 : V, ∑ x3 : V, b2i ((vcol G u v x2).beq .a && (vcol G u v x3).beq .b && decide (G.Adj x2 x3))) =
      (crossEdges G A B : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : (vcol G u v x2).beq .a = true := (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : (vcol G u v x3).beq .b = true := (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : (vcol G u v x3).beq .b = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : (vcol G u v x2).beq .a = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  rw [h1]; exact_mod_cast hcr

private lemma sum_VNa_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hVNa : ∀ x : V, 4 * (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard <
      (Fintype.card V - 1 - (G.neighborSet x).ncard) * (Fintype.card V - 2 * (G.neighborSet x).ncard))
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hTF : G.CliqueFree 3) (w : V) (p : V → Bool)
    (hp : ∀ z : V, p z = true ↔ G.Adj w z) :
    0 ≤ ∑ x2 : V, ∑ x3 : V,
      (b2i (!p x2) * (1 - 2 * b2i (p x3)) - 2 * b2i (!p x2 && !p x3 && decide (G.Adj x2 x3))) := by
  set n := Fintype.card V
  let Nw : Finset V := Finset.univ.filter (fun z => p z = true)
  let Vw : Finset V := Finset.univ.filter (fun z => (!p z) = true)
  have hNw_card : #Nw = (G.neighborSet w).ncard := by
    rw [ncard_neighborSet_eq_card_filter]; congr 1; ext z; simp [Nw, hp]
  have hVw_set : (Vw : Set V) = Set.univ \ G.neighborSet w := by
    ext z
    simp only [Vw, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_sdiff, SimpleGraph.mem_neighborSet]
    rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, hp]; tauto
  have hVw_card : #Vw = n - (G.neighborSet w).ncard := by
    have hdisj : Disjoint Vw Nw := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have h1 := (Finset.mem_filter.mp hz1).2
      have h2 := (Finset.mem_filter.mp hz2).2
      simp [h2] at h1
    have hunion : Vw ∪ Nw = Finset.univ := by
      ext z; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_filter, true_and, Vw, Nw]
      cases p z <;> simp
    have hadd : #Vw + #Nw = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega
  have hdeg_lt : 2 * (G.neighborSet w).ncard < n := by
    have hind : G.IsIndepSet (G.neighborSet w) := fun a ha b hb _ hab =>
      not_adj_of_cliqueFree_three hTF ha hab hb
    have := hα (G.neighborSet w) hind; omega
  have hv := hVNa w
  have hcr := crossEdges_self_eq_two_mul_induce G Vw
  rw [hVw_set] at hcr
  have h1 : (∑ x2 : V, ∑ x3 : V, b2i (!p x2) * (1 - 2 * b2i (p x3))) =
      (#Vw : ℤ) * ((n : ℤ) - 2 * (#Nw : ℤ)) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_b2i_eq_card]
    simp [n, Vw, Nw]
  have h2 : (∑ x2 : V, ∑ x3 : V, b2i (!p x2 && !p x3 && decide (G.Adj x2 x3))) = (crossEdges G Vw Vw : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ Vw)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : (!p x2) = true := (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.subset_univ Vw)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : (!p x3) = true := (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : (!p x3) = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : (!p x2) = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  simp_rw [Finset.sum_sub_distrib]
  rw [h1]
  simp_rw [← Finset.mul_sum]
  rw [h2]
  have hcr_z : (crossEdges G Vw Vw : ℤ) = 2 * ((G.induce (Set.univ \ G.neighborSet w)).edgeSet.ncard : ℤ) := by
    exact_mod_cast hcr
  have hv_z : 4 * ((G.induce (Set.univ \ G.neighborSet w)).edgeSet.ncard : ℤ) ≤
      ((n : ℤ) - ((G.neighborSet w).ncard : ℤ)) * ((n : ℤ) - 2 * ((G.neighborSet w).ncard : ℤ)) := by
    have hle1 : n - 1 - (G.neighborSet w).ncard ≤ n - (G.neighborSet w).ncard := by omega
    have hle2 : 4 * (G.induce (Set.univ \ G.neighborSet w)).edgeSet.ncard ≤
        (n - (G.neighborSet w).ncard) * (n - 2 * (G.neighborSet w).ncard) :=
      le_trans (Nat.le_of_lt hv) (Nat.mul_le_mul_right _ hle1)
    have hsub1 : ((n - (G.neighborSet w).ncard : ℕ) : ℤ) = (n : ℤ) - ((G.neighborSet w).ncard : ℤ) := by omega
    have hsub2 : ((n - 2 * (G.neighborSet w).ncard : ℕ) : ℤ) = (n : ℤ) - 2 * ((G.neighborSet w).ncard : ℤ) := by omega
    have := (Int.ofNat_le.mpr hle2)
    push_cast at this
    rw [hsub1, hsub2] at this
    exact this
  rw [hcr_z, hVw_card, hNw_card]
  have hsub1 : ((n - (G.neighborSet w).ncard : ℕ) : ℤ) = (n : ℤ) - ((G.neighborSet w).ncard : ℤ) := by omega
  rw [hsub1]; linarith

private lemma sum_fcut_10R_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : ℤ) (hc : 0 ≤ c) (pA pR : V → Bool)
    (hdisj : ∀ z : V, !(pA z && pR z) = true)
    (hA : ∀ x y : V, pA x = true → pA y = true → ¬ G.Adj x y)
    (hA_lt : 2 * #(Finset.univ.filter (fun z => pA z = true)) < Fintype.card V)
    (hcov : Fintype.card V ≤
      2 * (#(Finset.univ.filter (fun z => pA z = true)) +
           #(Finset.univ.filter (fun z => pR z = true)))) :
    0 ≤ ∑ f : Fin 4 → V,
      c * (100 * b2i (pR (f 0) && pA (f 2) && pR (f 3) && decide (G.Adj (f 2) (f 3))) * (1 - 2 * b2i (pA (f 1))) +
           25 * b2i (pR (f 2) && pR (f 3) && decide (G.Adj (f 2) (f 3))) * (1 - 2 * b2i (pA (f 0))) * (1 - 2 * b2i (pA (f 1))) -
           4 * b2i (pR (f 0) && pR (f 1))) := by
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
  rw [← Finset.mul_sum]
  refine mul_nonneg hc ?_
  rw [sum_fin4_raw (fun x0 x1 x2 x3 =>
    100 * b2i (pR x0 && pA x2 && pR x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (pA x1)) +
    25 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (pA x0)) * (1 - 2 * b2i (pA x1)) -
    4 * b2i (pR x0 && pR x1))]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcrAR : (∑ x2 : V, ∑ x3 : V, b2i (pA x2 && pR x3 && decide (G.Adj x2 x3))) = (crossEdges G A R : ℤ) := by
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
  have hcrRR : (∑ x2 : V, ∑ x3 : V, b2i (pR x2 && pR x3 && decide (G.Adj x2 x3))) = (crossEdges G R R : ℤ) := by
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
  have hlinA : (∑ z : V, (1 - 2 * b2i (pA z))) = (n : ℤ) - 2 * (#A : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_eq_card]; simp [n, A]
  have hsumR : (∑ z : V, b2i (pR z)) = (#R : ℤ) := sum_b2i_eq_card pR
  have hT1 : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
      100 * b2i (pR x0 && pA x2 && pR x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (pA x1))) =
      100 * (crossEdges G A R : ℤ) * (#R : ℤ) * ((n : ℤ) - 2 * (#A : ℤ)) := by
    have hrw : ∀ x0 x1 x2 x3 : V,
        100 * b2i (pR x0 && pA x2 && pR x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (pA x1)) =
        (100 * b2i (pR x0) * (1 - 2 * b2i (pA x1))) * b2i (pA x2 && pR x3 && decide (G.Adj x2 x3)) := by
      intro x0 x1 x2 x3
      cases pR x0 <;> cases pA x2 <;> cases pR x3 <;> cases decide (G.Adj x2 x3) <;>
        (dsimp [b2i]; ring)
    simp_rw [hrw, ← Finset.mul_sum, hcrAR, ← Finset.sum_mul, ← Finset.mul_sum, hlinA, ← Finset.sum_mul, ← Finset.mul_sum, hsumR]; ring
  have hT2 : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
      25 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (pA x0)) * (1 - 2 * b2i (pA x1))) =
      25 * (crossEdges G R R : ℤ) * ((n : ℤ) - 2 * (#A : ℤ)) ^ 2 := by
    have hrw : ∀ x0 x1 x2 x3 : V,
        25 * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3)) * (1 - 2 * b2i (pA x0)) * (1 - 2 * b2i (pA x1)) =
        (25 * (1 - 2 * b2i (pA x0)) * (1 - 2 * b2i (pA x1))) * b2i (pR x2 && pR x3 && decide (G.Adj x2 x3)) := by
      intro x0 x1 x2 x3; ring
    simp_rw [hrw, ← Finset.mul_sum, hcrRR, ← Finset.sum_mul, ← Finset.mul_sum, hlinA, ← Finset.sum_mul, ← Finset.mul_sum, hlinA]; ring
  have hT3 : (∑ x0 : V, ∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V, 4 * b2i (pR x0 && pR x1)) =
      4 * (#R : ℤ) ^ 2 * (n : ℤ) ^ 2 := by
    have hrw : ∀ x0 x1 : V, b2i (pR x0 && pR x1) = b2i (pR x0) * b2i (pR x1) := fun x0 x1 => by
      cases pR x0 <;> cases pR x1 <;> rfl
    simp_rw [hrw]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul : ∀ x0 x1 : V, (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) * (4 * (b2i (pR x0) * b2i (pR x1)))) =
        ((4 * (n : ℤ) ^ 2) * b2i (pR x0)) * b2i (pR x1) := fun x0 x1 => by dsimp only [n]; ring
    simp_rw [hmul, ← Finset.mul_sum, hsumR, ← Finset.sum_mul, ← Finset.mul_sum, hsumR]; ring
  rw [hT1, hT2, hT3]; linarith

private lemma sum_fcut_1AB_wR_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (u v : V) (huv : G.Adj u v)
    (hB1uv : 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ≤ Fintype.card V)
    (c : ℤ) (hc : 0 ≤ c) :
    0 ≤ ∑ f : Fin 4 → V,
      c * (200 * b2i ((vcol G u v (f 0)).beq .r && (vcol G u v (f 1)).beq .r &&
                      (vcol G u v (f 2)).beq .a && (vcol G u v (f 3)).beq .b && decide (G.Adj (f 2) (f 3))) +
           100 * b2i ((vcol G u v (f 0)).beq .r && !((vcol G u v (f 2)).beq .r) &&
                      (vcol G u v (f 3)).beq .r && decide (G.Adj (f 2) (f 3))) * (2 * b2i ((vcol G u v (f 1)).beq .r) - 1) +
           25 * b2i ((vcol G u v (f 2)).beq .r && (vcol G u v (f 3)).beq .r && decide (G.Adj (f 2) (f 3))) *
                (2 * b2i ((vcol G u v (f 0)).beq .r) - 1) * (2 * b2i ((vcol G u v (f 1)).beq .r) - 1) -
           4 * b2i ((vcol G u v (f 0)).beq .r && (vcol G u v (f 1)).beq .r)) := by
  set n := Fintype.card V
  let A : Finset V := Finset.univ.filter (fun z => (vcol G u v z).beq .a = true)
  let B : Finset V := Finset.univ.filter (fun z => (vcol G u v z).beq .b = true)
  let R : Finset V := Finset.univ.filter (fun z => (vcol G u v z).beq .r = true)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro z hzA hzB
    have h1 := (Finset.mem_filter.mp hzA).2; have h2 := (Finset.mem_filter.mp hzB).2
    cases hvz : vcol G u v z <;> simp [hvz, C3.beq] at h1 h2
  have hAR : Disjoint A R := by
    rw [Finset.disjoint_left]; intro z hzA hzR
    have h1 := (Finset.mem_filter.mp hzA).2; have h2 := (Finset.mem_filter.mp hzR).2
    cases hvz : vcol G u v z <;> simp [hvz, C3.beq] at h1 h2
  have hBR : Disjoint B R := by
    rw [Finset.disjoint_left]; intro z hzB hzR
    have h1 := (Finset.mem_filter.mp hzB).2; have h2 := (Finset.mem_filter.mp hzR).2
    cases hvz : vcol G u v z <;> simp [hvz, C3.beq] at h1 h2
  have hpart : A ∪ B ∪ R = Finset.univ := by
    ext z; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_filter, true_and, A, B, R]
    cases vcol G u v z <;> simp [C3.beq]
  have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr hTF ((vcol_eq_a_iff u v x).mp (Finset.mem_filter.mp hx).2)
      ((vcol_eq_a_iff u v y).mp (Finset.mem_filter.mp hy).2)
  have hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr hTF ((vcol_eq_b_iff hTF huv x).mp (Finset.mem_filter.mp hx).2)
      ((vcol_eq_b_iff hTF huv y).mp (Finset.mem_filter.mp hy).2)
  have hA_card : #A = (G.neighborSet u).ncard := by
    rw [ncard_neighborSet_eq_card_filter]; congr 1; ext z; simp [A, vcol_eq_a_iff]
  have hB_card : #B = (G.neighborSet v).ncard := by
    rw [ncard_neighborSet_eq_card_filter]; congr 1; ext z; simp [B, vcol_eq_b_iff hTF huv]
  have hR_ge : n ≤ 2 * #R := by
    have hAB_R : Disjoint (A ∪ B) R := Finset.disjoint_union_left.mpr ⟨hAR, hBR⟩
    have hc := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hAB_R, Finset.card_union_of_disjoint hAB, Finset.card_univ] at hc
    omega
  have hineq := fcut_1AB_wR_ineq G hn hH A B R hAB hAR hBR hpart hA_ind hB_ind hR_ge
  rw [← Finset.mul_sum]
  refine mul_nonneg hc ?_
  rw [sum_fin4_raw (fun x0 x1 x2 x3 =>
    200 * b2i ((vcol G u v x0).beq .r && (vcol G u v x1).beq .r &&
               (vcol G u v x2).beq .a && (vcol G u v x3).beq .b && decide (G.Adj x2 x3)) +
    100 * b2i ((vcol G u v x0).beq .r && !((vcol G u v x2).beq .r) &&
               (vcol G u v x3).beq .r && decide (G.Adj x2 x3)) * (2 * b2i ((vcol G u v x1).beq .r) - 1) +
    25 * b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3)) *
         (2 * b2i ((vcol G u v x0).beq .r) - 1) * (2 * b2i ((vcol G u v x1).beq .r) - 1) -
    4 * b2i ((vcol G u v x0).beq .r && (vcol G u v x1).beq .r))]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsumR : (∑ z : V, b2i ((vcol G u v z).beq .r)) = (#R : ℤ) := sum_b2i_eq_card _
  have hlinR : (∑ z : V, (2 * b2i ((vcol G u v z).beq .r) - 1)) = 2 * (#R : ℤ) - (n : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumR]; simp [n]
  have hcrAB : (∑ x2 : V, ∑ x3 : V, b2i ((vcol G u v x2).beq .a && (vcol G u v x3).beq .b && decide (G.Adj x2 x3))) =
      (crossEdges G A B : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : (vcol G u v x2).beq .a = true := (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : (vcol G u v x3).beq .b = true := (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : (vcol G u v x3).beq .b = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : (vcol G u v x2).beq .a = false := Bool.eq_false_iff.mpr fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  have hcrABR : (∑ x2 : V, ∑ x3 : V, b2i (!((vcol G u v x2).beq .r) && (vcol G u v x3).beq .r && decide (G.Adj x2 x3))) =
      (crossEdges G A R : ℤ) + (crossEdges G B R : ℤ) := by
    have h1 : crossEdges G (A ∪ B) R = crossEdges G A R + crossEdges G B R := crossEdges_union_left G hAB
    rw [← Nat.cast_add, ← h1, crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B))]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hp2 : (!((vcol G u v x2).beq .r)) = true := by
        rcases Finset.mem_union.mp hx2 with h | h
        · have := (Finset.mem_filter.mp h).2; cases hvz : vcol G u v x2 <;> simp [hvz, C3.beq] at this ⊢
        · have := (Finset.mem_filter.mp h).2; cases hvz : vcol G u v x2 <;> simp [hvz, C3.beq] at this ⊢
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · exact Finset.sum_congr rfl fun x3 hx3 => by
          have hp3 : (vcol G u v x3).beq .r = true := (Finset.mem_filter.mp hx3).2
          by_cases h : G.Adj x2 x3 <;> simp [hp2, hp3, h, b2i]
      · intro x3 _ hx3
        have hp3 : (vcol G u v x3).beq .r = false := Bool.eq_false_iff.mpr fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hp2, hp3, b2i]
    · intro x2 _ hx2
      have hp2 : (!((vcol G u v x2).beq .r)) = false := by
        simp only [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hx2
        cases hvz : vcol G u v x2 <;> simp [hvz, C3.beq] at hx2 ⊢
      exact Finset.sum_eq_zero fun x3 _ => by simp [hp2, b2i]
  have hcrRR : (∑ x2 : V, ∑ x3 : V, b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3))) =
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
  have hT1 : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
      200 * b2i ((vcol G u v x0).beq .r && (vcol G u v x1).beq .r &&
                 (vcol G u v x2).beq .a && (vcol G u v x3).beq .b && decide (G.Adj x2 x3))) =
      200 * (#R : ℤ) ^ 2 * (crossEdges G A B : ℤ) := by
    have hrw : ∀ x0 x1 x2 x3 : V,
        200 * b2i ((vcol G u v x0).beq .r && (vcol G u v x1).beq .r &&
                   (vcol G u v x2).beq .a && (vcol G u v x3).beq .b && decide (G.Adj x2 x3)) =
        (200 * b2i ((vcol G u v x0).beq .r) * b2i ((vcol G u v x1).beq .r)) *
          b2i ((vcol G u v x2).beq .a && (vcol G u v x3).beq .b && decide (G.Adj x2 x3)) := by
      intro x0 x1 x2 x3
      cases (vcol G u v x0).beq .r <;> cases (vcol G u v x1).beq .r <;>
        cases (vcol G u v x2).beq .a <;> cases (vcol G u v x3).beq .b <;>
        cases decide (G.Adj x2 x3) <;> dsimp [b2i]
    simp_rw [hrw, ← Finset.mul_sum, hcrAB, ← Finset.sum_mul, ← Finset.mul_sum, hsumR, ← Finset.sum_mul, ← Finset.mul_sum, hsumR]; ring
  have hT2 : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
      100 * b2i ((vcol G u v x0).beq .r && !((vcol G u v x2).beq .r) &&
                 (vcol G u v x3).beq .r && decide (G.Adj x2 x3)) * (2 * b2i ((vcol G u v x1).beq .r) - 1)) =
      100 * (#R : ℤ) * (2 * (#R : ℤ) - (n : ℤ)) * ((crossEdges G A R : ℤ) + (crossEdges G B R : ℤ)) := by
    have hrw : ∀ x0 x1 x2 x3 : V,
        100 * b2i ((vcol G u v x0).beq .r && !((vcol G u v x2).beq .r) &&
                   (vcol G u v x3).beq .r && decide (G.Adj x2 x3)) * (2 * b2i ((vcol G u v x1).beq .r) - 1) =
        (100 * b2i ((vcol G u v x0).beq .r) * (2 * b2i ((vcol G u v x1).beq .r) - 1)) *
          b2i (!((vcol G u v x2).beq .r) && (vcol G u v x3).beq .r && decide (G.Adj x2 x3)) := by
      intro x0 x1 x2 x3
      cases (vcol G u v x0).beq .r <;> cases (vcol G u v x2).beq .r <;>
        cases (vcol G u v x3).beq .r <;> cases decide (G.Adj x2 x3) <;>
        (dsimp [b2i]; ring)
    simp_rw [hrw, ← Finset.mul_sum, hcrABR, ← Finset.sum_mul, ← Finset.mul_sum, hlinR, ← Finset.sum_mul, ← Finset.mul_sum, hsumR]
  have hT3 : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
      25 * b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3)) *
           (2 * b2i ((vcol G u v x0).beq .r) - 1) * (2 * b2i ((vcol G u v x1).beq .r) - 1)) =
      25 * (2 * (#R : ℤ) - (n : ℤ)) ^ 2 * (crossEdges G R R : ℤ) := by
    have hrw : ∀ x0 x1 x2 x3 : V,
        25 * b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3)) *
             (2 * b2i ((vcol G u v x0).beq .r) - 1) * (2 * b2i ((vcol G u v x1).beq .r) - 1) =
        (25 * (2 * b2i ((vcol G u v x0).beq .r) - 1) * (2 * b2i ((vcol G u v x1).beq .r) - 1)) *
          b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3)) := by
      intro x0 x1 x2 x3; ring
    simp_rw [hrw, ← Finset.mul_sum, hcrRR, ← Finset.sum_mul, ← Finset.mul_sum, hlinR, ← Finset.sum_mul, ← Finset.mul_sum, hlinR]; ring
  have hT4 : (∑ x0 : V, ∑ x1 : V, ∑ _x2 : V, ∑ _x3 : V,
      4 * b2i ((vcol G u v x0).beq .r && (vcol G u v x1).beq .r)) =
      4 * (#R : ℤ) ^ 2 * (n : ℤ) ^ 2 := by
    have hrw : ∀ x0 x1 : V, b2i ((vcol G u v x0).beq .r && (vcol G u v x1).beq .r) =
        b2i ((vcol G u v x0).beq .r) * b2i ((vcol G u v x1).beq .r) := fun x0 x1 => by
      cases (vcol G u v x0).beq .r <;> cases (vcol G u v x1).beq .r <;> rfl
    simp_rw [hrw]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul : ∀ x0 x1 : V, (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) * (4 * (b2i ((vcol G u v x0).beq .r) * b2i ((vcol G u v x1).beq .r)))) =
        ((4 * (n : ℤ) ^ 2) * b2i ((vcol G u v x0).beq .r)) * b2i ((vcol G u v x1).beq .r) := fun x0 x1 => by dsimp only [n]; ring
    simp_rw [hmul, ← Finset.mul_sum, hsumR, ← Finset.sum_mul, ← Finset.mul_sum, hsumR]; ring
  rw [hT1, hT2, hT3, hT4]; linarith

private lemma sum_q0w_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : ℤ) (hc : 0 ≤ c) (w : V3)
    (wt : V → V → ℤ)
    (hwt : 0 ≤ ∑ x2 : V, ∑ x3 : V, wt x2 x3) :
    0 ≤ ∑ f : Fin 4 → V,
      c * wt (f 2) (f 3) * evalV3 w (vcol G u v (f 0)) * evalV3 w (vcol G u v (f 1)) := by
  rw [sum_fin4_raw (fun x0 x1 x2 x3 => c * wt x2 x3 * evalV3 w (vcol G u v x0) * evalV3 w (vcol G u v x1))]
  let g : V → ℤ := fun z => evalV3 w (vcol G u v z)
  have hfac : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, c * wt x2 x3 * g x0 * g x1) =
      c * (∑ x2 : V, ∑ x3 : V, wt x2 x3) * ((∑ x0 : V, g x0) * (∑ x1 : V, g x1)) := by
    have h1 : ∀ x0 x1 : V, (∑ x2 : V, ∑ x3 : V, c * wt x2 x3 * g x0 * g x1) =
        (c * (∑ x2 : V, ∑ x3 : V, wt x2 x3)) * g x0 * g x1 := fun x0 x1 => by
      have : ∀ x2 x3 : V, c * wt x2 x3 * g x0 * g x1 = (c * g x0 * g x1) * wt x2 x3 := fun x2 x3 => by ring
      simp_rw [this, ← Finset.mul_sum]; ring
    simp_rw [h1]
    have h2 : ∀ x0 : V, (∑ x1 : V, (c * (∑ x2 : V, ∑ x3 : V, wt x2 x3)) * g x0 * g x1) =
        (c * (∑ x2 : V, ∑ x3 : V, wt x2 x3)) * (g x0 * (∑ x1 : V, g x1)) := fun x0 => by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [h2, ← Finset.mul_sum, ← Finset.sum_mul]
  change 0 ≤ ∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, c * wt x2 x3 * g x0 * g x1
  rw [hfac]
  exact mul_nonneg (mul_nonneg hc hwt) (mul_self_nonneg _)

private lemma sum_linItem_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (cfg : CertCfg) (H : CertHyp G u v cfg) (l : LinItem)
    (hv : linValid cfg l = true) :
    0 ≤ ∑ f : Fin 4 → V, evalLinItem l (ofVerts G u v f) := by
  have hall := all_pairs_union_le_half G H.hTF H.hCaseB H.hB1
  cases l with
  | degu_ub c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
    obtain ⟨hc, hcfg⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ x3 => num - den * b2i ((vcol G u v x3).beq .a)) (fun _ _ _ _ => by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_a]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rcases hcfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · linarith [H.hduHi]
        · linarith [H.hdegHi u])
  | degu_lb c t0 t1 t2 x01 x02 x12 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ x3 => cfg.duLoDen * b2i ((vcol G u v x3).beq .a) - cfg.duLoNum) (fun _ _ _ _ => by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_vcol_a]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith [H.hduLo])
  | du_le_dv c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun _ _ _ x3 => b2i ((vcol G u v x3).beq .b) - b2i ((vcol G u v x3).beq .a)) (fun _ _ _ _ => by
        rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_vcol_a]; omega)
  | light_uv c t0 t1 t2 x01 x02 x12 =>
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 t2 x01 x02 x12
      (fun _ _ _ x3 => 1 - 2 * b2i (!((vcol G u v x3).beq .r))) (fun _ _ _ _ => by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_eq_card]
        have hEq : (G.neighborSet u ∪ G.neighborSet v) =
            ((Finset.univ.filter (fun z : V => (!((vcol G u v z).beq .r)) = true) : Finset V) : Set V) := by
          ext z; simp [vcol_eq_r_false_iff, SimpleGraph.mem_neighborSet]
        have hc2 : #(Finset.univ.filter (fun z : V => (!((vcol G u v z).beq .r)) = true)) =
            (G.neighborSet u ∪ G.neighborSet v).ncard := by rw [hEq, Set.ncard_coe_finset]
        rw [hc2]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := hall u v; omega)
  | maxdeg0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 x01 x02 x12
      (fun a _ _ x3 => b2i ((vcol G u v x3).beq .a) - b2i (decide (G.Adj a x3))) (fun a _ _ _ => by
        rw [Finset.sum_sub_distrib, sum_b2i_vcol_a, sum_b2i_adj]; have := hm.1 a; omega)
  | maxe_01 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, hx01⟩ := hv
    subst hx01
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 true x02 x12
      (fun a b _ x3 => b2i (!((vcol G u v x3).beq .r)) - b2i (decide (G.Adj a x3) || decide (G.Adj b x3)))
      (fun a b _ hmatch => by
        have hab : G.Adj a b := by
          simp only [matchTri, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_true_eq] at hmatch
          exact hmatch.1.1.2
        rw [Finset.sum_sub_distrib, sum_b2i_or_adj_of_adj G H.hTF hab, sum_b2i_vcol_ne_r G H.hTF H.huv]
        have := hm.2 a b hab; omega)
  | maxe_u0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    have ht0' : t0 = .a := (C3.beq_eq_true t0 .a).mp ht0; subst ht0'
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) .a t1 t2 x01 x02 x12
      (fun a _ _ x3 => b2i ((vcol G u v x3).beq .b) - b2i (decide (G.Adj a x3))) (fun a _ _ hmatch => by
        have hua : G.Adj u a := by
          simp only [matchTri, mkR4, Bool.and_eq_true] at hmatch
          exact (vcol_eq_a_iff u v a).mp hmatch.1.1.1.1.1
        rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_adj]
        have := hm.2 u a hua; omega)
  | maxe_v0 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    have ht0' : t0 = .b := (C3.beq_eq_true t0 .b).mp ht0; subst ht0'
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) .b t1 t2 x01 x02 x12
      (fun a _ _ x3 => b2i ((vcol G u v x3).beq .a) - b2i (decide (G.Adj a x3))) (fun a _ _ hmatch => by
        have hva : G.Adj v a := by
          simp only [matchTri, mkR4, Bool.and_eq_true] at hmatch
          exact (vcol_eq_b_iff H.hTF H.huv a).mp hmatch.1.1.1.1.1
        rw [Finset.sum_sub_distrib, sum_b2i_vcol_a, sum_b2i_adj]
        have := hm.2 v a hva; omega)
  | maxnbr c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    have ht0' : t0 = .a := (C3.beq_eq_true t0 .a).mp ht0; subst ht0'
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) .a t1 t2 x01 x02 x12
      (fun a _ _ x3 => b2i ((vcol G u v x3).beq .b) - b2i (decide (G.Adj a x3))) (fun a _ _ hmatch => by
        have hua : G.Adj u a := by
          simp only [matchTri, mkR4, Bool.and_eq_true] at hmatch
          exact (vcol_eq_a_iff u v a).mp hmatch.1.1.1.1.1
        rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_adj]
        have := hm.2 a hua; omega)
  | pair_01 c t0 t1 t2 x01 x02 x12 =>
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 t2 x01 x02 x12
      (fun a b _ x3 => 1 - 2 * b2i (decide (G.Adj a x3) || decide (G.Adj b x3))) (fun a b _ _ => by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_ncard]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := hall a b; omega)
  | pair_u0 c t0 t1 t2 x01 x02 x12 =>
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 t2 x01 x02 x12
      (fun a _ _ x3 => 1 - 2 * b2i ((vcol G u v x3).beq .a || decide (G.Adj a x3))) (fun a _ _ _ => by
        have hEq : ∀ x3 : V, ((vcol G u v x3).beq .a || decide (G.Adj a x3)) =
            (decide (G.Adj u x3) || decide (G.Adj a x3)) := fun x3 => by
          have h' : (vcol G u v x3).beq .a = decide (G.Adj u x3) :=
            Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
          rw [h']
        simp_rw [hEq]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_ncard]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := hall u a; omega)
  | pair_v0 c t0 t1 t2 x01 x02 x12 =>
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 t1 t2 x01 x02 x12
      (fun a _ _ x3 => 1 - 2 * b2i ((vcol G u v x3).beq .b || decide (G.Adj a x3))) (fun a _ _ _ => by
        have hEq : ∀ x3 : V, ((vcol G u v x3).beq .b || decide (G.Adj a x3)) =
            (decide (G.Adj v x3) || decide (G.Adj a x3)) := fun x3 => by
          have h' : (vcol G u v x3).beq .b = decide (G.Adj v x3) :=
            Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
          rw [h']
        simp_rw [hEq]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_ncard]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := hall v a; omega)
  | cb3_012 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨⟨hc, htsh⟩, hx01⟩, hx02⟩, hx12⟩ := hv
    subst hx01; subst hx02; subst hx12
    have hB3 := H.hTSH htsh
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 false false false
      (fun a b d x3 => 1 - 2 * b2i (decide (G.Adj a x3) || decide (G.Adj b x3) || decide (G.Adj d x3)))
      (fun a b d hmatch => by
        simp only [matchTri, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_false_iff_not] at hmatch
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or3_adj_ncard]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := hB3 a b d hmatch.1.1.2 hmatch.1.2 hmatch.2; omega)
  | cb3_u01 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨⟨hc, htsh⟩, ht0⟩, ht1⟩, hx01⟩ := hv
    subst hx01
    have hB3 := H.hTSH htsh
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 false x02 x12
      (fun a b _ x3 => 1 - 2 * b2i ((vcol G u v x3).beq .a || decide (G.Adj a x3) || decide (G.Adj b x3)))
      (fun a b _ hmatch => by
        simp only [matchTri, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_false_iff_not] at hmatch
        have ha : ¬ G.Adj u a := by
          intro hua; have := (vcol_eq_a_iff u v a).mpr hua
          have h1 := (C3.beq_eq_true _ _).mp hmatch.1.1.1.1.1
          have h2 := (C3.beq_eq_true _ _).mp this
          rw [h1] at h2; rw [h2] at ht0; simp [C3.beq] at ht0
        have hb : ¬ G.Adj u b := by
          intro hub; have := (vcol_eq_a_iff u v b).mpr hub
          have h1 := (C3.beq_eq_true _ _).mp hmatch.1.1.1.1.2
          have h2 := (C3.beq_eq_true _ _).mp this
          rw [h1] at h2; rw [h2] at ht1; simp [C3.beq] at ht1
        have hEq : ∀ x3 : V, ((vcol G u v x3).beq .a || decide (G.Adj a x3) || decide (G.Adj b x3)) =
            (decide (G.Adj u x3) || decide (G.Adj a x3) || decide (G.Adj b x3)) := fun x3 => by
          have h' : (vcol G u v x3).beq .a = decide (G.Adj u x3) :=
            Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
          rw [h']
        simp_rw [hEq]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or3_adj_ncard]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := hB3 u a b ha hb hmatch.1.1.2; omega)
  | cb3_v01 c t0 t1 t2 x01 x02 x12 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨⟨hc, htsh⟩, ht0⟩, ht1⟩, hx01⟩ := hv
    subst hx01
    have hB3 := H.hTSH htsh
    exact sum_tri_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 t2 false x02 x12
      (fun a b _ x3 => 1 - 2 * b2i ((vcol G u v x3).beq .b || decide (G.Adj a x3) || decide (G.Adj b x3)))
      (fun a b _ hmatch => by
        simp only [matchTri, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_false_iff_not] at hmatch
        have ha : ¬ G.Adj v a := by
          intro hva; have := (vcol_eq_b_iff H.hTF H.huv a).mpr hva
          have h1 := (C3.beq_eq_true _ _).mp hmatch.1.1.1.1.1
          have h2 := (C3.beq_eq_true _ _).mp this
          rw [h1] at h2; rw [h2] at ht0; simp [C3.beq] at ht0
        have hb : ¬ G.Adj v b := by
          intro hvb; have := (vcol_eq_b_iff H.hTF H.huv b).mpr hvb
          have h1 := (C3.beq_eq_true _ _).mp hmatch.1.1.1.1.2
          have h2 := (C3.beq_eq_true _ _).mp this
          rw [h1] at h2; rw [h2] at ht1; simp [C3.beq] at ht1
        have hEq : ∀ x3 : V, ((vcol G u v x3).beq .b || decide (G.Adj a x3) || decide (G.Adj b x3)) =
            (decide (G.Adj v x3) || decide (G.Adj a x3) || decide (G.Adj b x3)) := fun x3 => by
          have h' : (vcol G u v x3).beq .b = decide (G.Adj v x3) :=
            Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
          rw [h']
        simp_rw [hEq]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or3_adj_ncard]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := hB3 v a b ha hb hmatch.1.1.2; omega)
  | e_lb c t0 t1 x01 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x2 x3 => cfg.eLoDen * b2i (decide (G.Adj x2 x3)) - 2 * cfg.eLoNum) (fun _ _ _ => by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sum_e_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heLo])
  | eR_lb c t0 t1 x01 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x2 x3 => cfg.eRLoDen * b2i ((vcol G u v x2).beq .r && (vcol G u v x3).beq .r && decide (G.Adj x2 x3)) - 2 * cfg.eRLoNum)
      (fun _ _ _ => by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sum_eR_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heRLo])
  | eAB_lb c t0 t1 x01 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x2 x3 => cfg.eABLoDen * b2i ((vcol G u v x2).beq .a && (vcol G u v x3).beq .b && decide (G.Adj x2 x3)) - cfg.eABLoNum)
      (fun _ _ _ => by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sum_eAB_eq G H.hTF H.huv]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heABLo])
  | eAB_ub c t0 t1 x01 num den =>
    simp only [linValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x2 x3 => cfg.eABHiNum - cfg.eABHiDen * b2i ((vcol G u v x2).beq .a && (vcol G u v x3).beq .b && decide (G.Adj x2 x3)))
      (fun _ _ _ => by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sum_eAB_eq G H.hTF H.huv]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heABHi])
  | R01 c t0 t1 x01 =>
    have hc := zero_le_of_isNonnegInt hv
    have hbody_eq : ∀ f : Fin 4 → V, evalLinItem (.R01 c t0 t1 x01) (ofVerts G u v f) =
        if matchPair (ofVerts G u v f) t0 t1 x01 then
          c * (if (!decide (G.Adj (f 0) (f 2)) && !decide (G.Adj (f 1) (f 2))) &&
                  (!decide (G.Adj (f 0) (f 3)) && !decide (G.Adj (f 1) (f 3))) then
                25 * b2i (decide (G.Adj (f 2) (f 3))) - 4 else 0)
        else 0 := fun f => by
      dsimp only [evalLinItem, ofVerts, mkR4]
      split_ifs <;> simp_all
    simp_rw [hbody_eq]
    exact sum_pair_nonneg G u v c hc t0 t1 x01 _ (fun a b _ =>
      sum_dense_subset_nonneg G H.hn H.hH (fun z => !decide (G.Adj a z) && !decide (G.Adj b z))
        (card_filter_comp_pair_ge G a b (hall a b) _ (fun z => by simp)))
  | Ru0 c t0 t1 x01 =>
    have hc := zero_le_of_isNonnegInt hv
    have hbody_eq : ∀ f : Fin 4 → V, evalLinItem (.Ru0 c t0 t1 x01) (ofVerts G u v f) =
        if matchPair (ofVerts G u v f) t0 t1 x01 then
          c * (if (!((vcol G u v (f 2)).beq .a) && !decide (G.Adj (f 0) (f 2))) &&
                  (!((vcol G u v (f 3)).beq .a) && !decide (G.Adj (f 0) (f 3))) then
                25 * b2i (decide (G.Adj (f 2) (f 3))) - 4 else 0)
        else 0 := fun f => by
      dsimp only [evalLinItem, ofVerts, mkR4]
      split_ifs <;> simp_all
    simp_rw [hbody_eq]
    exact sum_pair_nonneg G u v c hc t0 t1 x01 _ (fun a _ _ =>
      sum_dense_subset_nonneg G H.hn H.hH (fun z => !((vcol G u v z).beq .a) && !decide (G.Adj a z))
        (card_filter_comp_pair_ge G u a (hall u a) _ (fun z => by simp [vcol_eq_a_false_iff])))
  | Rv0 c t0 t1 x01 =>
    have hc := zero_le_of_isNonnegInt hv
    have hbody_eq : ∀ f : Fin 4 → V, evalLinItem (.Rv0 c t0 t1 x01) (ofVerts G u v f) =
        if matchPair (ofVerts G u v f) t0 t1 x01 then
          c * (if (!((vcol G u v (f 2)).beq .b) && !decide (G.Adj (f 0) (f 2))) &&
                  (!((vcol G u v (f 3)).beq .b) && !decide (G.Adj (f 0) (f 3))) then
                25 * b2i (decide (G.Adj (f 2) (f 3))) - 4 else 0)
        else 0 := fun f => by
      dsimp only [evalLinItem, ofVerts, mkR4]
      split_ifs <;> simp_all
    simp_rw [hbody_eq]
    exact sum_pair_nonneg G u v c hc t0 t1 x01 _ (fun a _ _ =>
      sum_dense_subset_nonneg G H.hn H.hH (fun z => !((vcol G u v z).beq .b) && !decide (G.Adj a z))
        (card_filter_comp_pair_ge G v a (hall v a) _ (fun z => by simp [vcol_eq_b_false_iff H.hTF H.huv])))
  | Ruv c t0 t1 x01 =>
    have hc := zero_le_of_isNonnegInt hv
    have hbody_eq : ∀ f : Fin 4 → V, evalLinItem (.Ruv c t0 t1 x01) (ofVerts G u v f) =
        if matchPair (ofVerts G u v f) t0 t1 x01 then
          c * (if (vcol G u v (f 2)).beq .r && (vcol G u v (f 3)).beq .r then
                25 * b2i (decide (G.Adj (f 2) (f 3))) - 4 else 0)
        else 0 := fun f => by
      dsimp only [evalLinItem, ofVerts, mkR4]
      split_ifs <;> simp_all
    simp_rw [hbody_eq]
    exact sum_pair_nonneg G u v c hc t0 t1 x01 _ (fun _ _ _ =>
      sum_dense_subset_nonneg G H.hn H.hH (fun z => (vcol G u v z).beq .r)
        (card_filter_comp_pair_ge G u v (hall u v) _ (fun z => by simp [vcol_eq_r_iff])))
  | Ru01 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨⟨hc, htsh⟩, ht0⟩, ht1⟩, hx01⟩ := hv
    subst hx01
    have hB3 := H.hTSH htsh
    have hbody_eq : ∀ f : Fin 4 → V, evalLinItem (.Ru01 c t0 t1 false) (ofVerts G u v f) =
        if matchPair (ofVerts G u v f) t0 t1 false then
          c * (if (!((vcol G u v (f 2)).beq .a) && !decide (G.Adj (f 0) (f 2)) && !decide (G.Adj (f 1) (f 2))) &&
                  (!((vcol G u v (f 3)).beq .a) && !decide (G.Adj (f 0) (f 3)) && !decide (G.Adj (f 1) (f 3))) then
                25 * b2i (decide (G.Adj (f 2) (f 3))) - 4 else 0)
        else 0 := fun f => by
      dsimp only [evalLinItem, ofVerts, mkR4]
      split_ifs <;> simp_all
    simp_rw [hbody_eq]
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 false _ (fun a b hmatch => by
      simp only [matchPair, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_false_iff_not] at hmatch
      have ha : ¬ G.Adj u a := by
        intro hua; have := (vcol_eq_a_iff u v a).mpr hua
        have h1 := (C3.beq_eq_true _ _).mp hmatch.1.1
        have h2 := (C3.beq_eq_true _ _).mp this
        rw [h1] at h2; rw [h2] at ht0; simp [C3.beq] at ht0
      have hb : ¬ G.Adj u b := by
        intro hub; have := (vcol_eq_a_iff u v b).mpr hub
        have h1 := (C3.beq_eq_true _ _).mp hmatch.1.2
        have h2 := (C3.beq_eq_true _ _).mp this
        rw [h1] at h2; rw [h2] at ht1; simp [C3.beq] at ht1
      exact sum_dense_subset_nonneg G H.hn H.hH
        (fun z => !((vcol G u v z).beq .a) && !decide (G.Adj a z) && !decide (G.Adj b z))
        (card_filter_comp_triple_ge G u a b (hB3 u a b ha hb hmatch.2) _ (fun z => by simp [vcol_eq_a_false_iff, and_assoc])))
  | Rv01 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨⟨hc, htsh⟩, ht0⟩, ht1⟩, hx01⟩ := hv
    subst hx01
    have hB3 := H.hTSH htsh
    have hbody_eq : ∀ f : Fin 4 → V, evalLinItem (.Rv01 c t0 t1 false) (ofVerts G u v f) =
        if matchPair (ofVerts G u v f) t0 t1 false then
          c * (if (!((vcol G u v (f 2)).beq .b) && !decide (G.Adj (f 0) (f 2)) && !decide (G.Adj (f 1) (f 2))) &&
                  (!((vcol G u v (f 3)).beq .b) && !decide (G.Adj (f 0) (f 3)) && !decide (G.Adj (f 1) (f 3))) then
                25 * b2i (decide (G.Adj (f 2) (f 3))) - 4 else 0)
        else 0 := fun f => by
      dsimp only [evalLinItem, ofVerts, mkR4]
      split_ifs <;> simp_all
    simp_rw [hbody_eq]
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 false _ (fun a b hmatch => by
      simp only [matchPair, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_false_iff_not] at hmatch
      have ha : ¬ G.Adj v a := by
        intro hva; have := (vcol_eq_b_iff H.hTF H.huv a).mpr hva
        have h1 := (C3.beq_eq_true _ _).mp hmatch.1.1
        have h2 := (C3.beq_eq_true _ _).mp this
        rw [h1] at h2; rw [h2] at ht0; simp [C3.beq] at ht0
      have hb : ¬ G.Adj v b := by
        intro hvb; have := (vcol_eq_b_iff H.hTF H.huv b).mpr hvb
        have h1 := (C3.beq_eq_true _ _).mp hmatch.1.2
        have h2 := (C3.beq_eq_true _ _).mp this
        rw [h1] at h2; rw [h2] at ht1; simp [C3.beq] at ht1
      exact sum_dense_subset_nonneg G H.hn H.hH
        (fun z => !((vcol G u v z).beq .b) && !decide (G.Adj a z) && !decide (G.Adj b z))
        (card_filter_comp_triple_ge G v a b (hB3 v a b ha hb hmatch.2) _ (fun z => by simp [vcol_eq_b_false_iff H.hTF H.huv, and_assoc])))
  | q0_R01 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, h4c⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun a b x2 x3 => evalQ0 (!decide (G.Adj a x2) && !decide (G.Adj b x2)) (!decide (G.Adj a x3) && !decide (G.Adj b x3)) (decide (G.Adj x2 x3)))
      (fun a b _ => sum_evalQ0_nonneg G H.hn H.hH (H.h4col h4c)
        (fun z => !decide (G.Adj a z) && !decide (G.Adj b z))
        (card_filter_comp_pair_ge G a b (hall a b) _ (fun z => by simp)))
  | q0_Ru0 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, h4c⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun a _ x2 x3 => evalQ0 (!((vcol G u v x2).beq .a) && !decide (G.Adj a x2)) (!((vcol G u v x3).beq .a) && !decide (G.Adj a x3)) (decide (G.Adj x2 x3)))
      (fun a _ _ => sum_evalQ0_nonneg G H.hn H.hH (H.h4col h4c)
        (fun z => !((vcol G u v z).beq .a) && !decide (G.Adj a z))
        (card_filter_comp_pair_ge G u a (hall u a) _ (fun z => by simp [vcol_eq_a_false_iff])))
  | q0_Rv0 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, h4c⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun a _ x2 x3 => evalQ0 (!((vcol G u v x2).beq .b) && !decide (G.Adj a x2)) (!((vcol G u v x3).beq .b) && !decide (G.Adj a x3)) (decide (G.Adj x2 x3)))
      (fun a _ _ => sum_evalQ0_nonneg G H.hn H.hH (H.h4col h4c)
        (fun z => !((vcol G u v z).beq .b) && !decide (G.Adj a z))
        (card_filter_comp_pair_ge G v a (hall v a) _ (fun z => by simp [vcol_eq_b_false_iff H.hTF H.huv])))
  | q0_Ruv c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true] at hv
    obtain ⟨hc, h4c⟩ := hv
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 x01
      (fun _ _ x2 x3 => evalQ0 ((vcol G u v x2).beq .r) ((vcol G u v x3).beq .r) (decide (G.Adj x2 x3)))
      (fun _ _ _ => sum_evalQ0_nonneg G H.hn H.hH (H.h4col h4c)
        (fun z => (vcol G u v z).beq .r)
        (card_filter_comp_pair_ge G u v (hall u v) _ (fun z => by simp [vcol_eq_r_iff])))
  | q0_Ru01 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨⟨⟨hc, h4c⟩, htsh⟩, ht0⟩, ht1⟩, hx01⟩ := hv
    subst hx01
    have hB3 := H.hTSH htsh
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 false
      (fun a b x2 x3 => evalQ0 (!((vcol G u v x2).beq .a) && !decide (G.Adj a x2) && !decide (G.Adj b x2))
                               (!((vcol G u v x3).beq .a) && !decide (G.Adj a x3) && !decide (G.Adj b x3))
                               (decide (G.Adj x2 x3)))
      (fun a b hmatch => by
        simp only [matchPair, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_false_iff_not] at hmatch
        have ha : ¬ G.Adj u a := by
          intro hua; have := (vcol_eq_a_iff u v a).mpr hua
          have h1 := (C3.beq_eq_true _ _).mp hmatch.1.1
          have h2 := (C3.beq_eq_true _ _).mp this
          rw [h1] at h2; rw [h2] at ht0; simp [C3.beq] at ht0
        have hb : ¬ G.Adj u b := by
          intro hub; have := (vcol_eq_a_iff u v b).mpr hub
          have h1 := (C3.beq_eq_true _ _).mp hmatch.1.2
          have h2 := (C3.beq_eq_true _ _).mp this
          rw [h1] at h2; rw [h2] at ht1; simp [C3.beq] at ht1
        exact sum_evalQ0_nonneg G H.hn H.hH (H.h4col h4c)
          (fun z => !((vcol G u v z).beq .a) && !decide (G.Adj a z) && !decide (G.Adj b z))
          (card_filter_comp_triple_ge G u a b (hB3 u a b ha hb hmatch.2) _ (fun z => by simp [vcol_eq_a_false_iff, and_assoc])))
  | q0_Rv01 c t0 t1 x01 =>
    simp only [linValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨⟨⟨hc, h4c⟩, htsh⟩, ht0⟩, ht1⟩, hx01⟩ := hv
    subst hx01
    have hB3 := H.hTSH htsh
    exact sum_pair_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 t1 false
      (fun a b x2 x3 => evalQ0 (!((vcol G u v x2).beq .b) && !decide (G.Adj a x2) && !decide (G.Adj b x2))
                               (!((vcol G u v x3).beq .b) && !decide (G.Adj a x3) && !decide (G.Adj b x3))
                               (decide (G.Adj x2 x3)))
      (fun a b hmatch => by
        simp only [matchPair, mkR4, Bool.and_eq_true, boolEq_eq_true, decide_eq_false_iff_not] at hmatch
        have ha : ¬ G.Adj v a := by
          intro hva; have := (vcol_eq_b_iff H.hTF H.huv a).mpr hva
          have h1 := (C3.beq_eq_true _ _).mp hmatch.1.1
          have h2 := (C3.beq_eq_true _ _).mp this
          rw [h1] at h2; rw [h2] at ht0; simp [C3.beq] at ht0
        have hb : ¬ G.Adj v b := by
          intro hvb; have := (vcol_eq_b_iff H.hTF H.huv b).mpr hvb
          have h1 := (C3.beq_eq_true _ _).mp hmatch.1.2
          have h2 := (C3.beq_eq_true _ _).mp this
          rw [h1] at h2; rw [h2] at ht1; simp [C3.beq] at ht1
        exact sum_evalQ0_nonneg G H.hn H.hH (H.h4col h4c)
          (fun z => !((vcol G u v z).beq .b) && !decide (G.Adj a z) && !decide (G.Adj b z))
          (card_filter_comp_triple_ge G v a b (hB3 v a b ha hb hmatch.2) _ (fun z => by simp [vcol_eq_b_false_iff H.hTF H.huv, and_assoc])))
  | hmom c t0 =>
    exact sum_c0_nonneg G u v c (zero_le_of_isNonnegInt hv) t0
      (fun _ x1 x2 x3 => 14163 * b2i (decide (G.Adj x1 x2)) - 22480 * b2i (decide (G.Adj x1 x2) && decide (G.Adj x1 x3)) - 1862)
      (fun _ _ => by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h1 : (∑ x1 : V, ∑ x2 : V, ∑ _x3 : V, b2i (decide (G.Adj x1 x2))) =
            (Fintype.card V : ℤ) * (2 * (G.edgeSet.ncard : ℤ)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp_rw [← Finset.mul_sum]; rw [sum_e_eq]
        have h2 : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, b2i (decide (G.Adj x1 x2) && decide (G.Adj x1 x3))) =
            ∑ x1 : V, ((G.neighborSet x1).ncard : ℤ) ^ 2 := by
          refine Finset.sum_congr rfl fun x1 _ => ?_
          have hrw : ∀ x2 x3 : V, b2i (decide (G.Adj x1 x2) && decide (G.Adj x1 x3)) =
              b2i (decide (G.Adj x1 x2)) * b2i (decide (G.Adj x1 x3)) := fun x2 x3 => by
            cases decide (G.Adj x1 x2) <;> cases decide (G.Adj x1 x3) <;> rfl
          simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul, sum_b2i_adj, sq]
        have h3 : (∑ _x1 : V, ∑ _x2 : V, ∑ _x3 : V, (1862 : ℤ)) = 1862 * (Fintype.card V : ℤ) ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        rw [h1, h2, h3]
        have hm : 11240 * (∑ x : V, ((G.neighborSet x).ncard : ℤ) ^ 2) + 931 * (Fintype.card V : ℤ) ^ 3 <
            14163 * (Fintype.card V : ℤ) * (G.edgeSet.ncard : ℤ) := by exact_mod_cast H.hmom
        linarith)
  | fcut_10R_A c =>
    have hA_card : #(Finset.univ.filter (fun z => (vcol G u v z).beq .a = true)) = (G.neighborSet u).ncard := by
      rw [ncard_neighborSet_eq_card_filter]; congr 1; ext z; simp [vcol_eq_a_iff]
    have hR_ge : Fintype.card V ≤ 2 * #(Finset.univ.filter (fun z => (vcol G u v z).beq .r = true)) :=
      card_filter_comp_pair_ge G u v (hall u v) _ (fun z => by simp [vcol_eq_r_iff])
    exact sum_fcut_10R_nonneg G H.hH c (zero_le_of_isNonnegInt hv)
      (fun z => (vcol G u v z).beq .a) (fun z => (vcol G u v z).beq .r)
      (fun z => by cases vcol G u v z <;> rfl)
      (fun x y hx hy => not_adj_of_common_nbr H.hTF ((vcol_eq_a_iff u v x).mp hx) ((vcol_eq_a_iff u v y).mp hy))
      (by rw [hA_card]; have hind : G.IsIndepSet (G.neighborSet u) := fun a ha b hb _ hab =>
            not_adj_of_cliqueFree_three H.hTF ha hab hb
          have := H.hα (G.neighborSet u) hind; omega)
      (by omega)
  | fcut_10R_B c =>
    have hB_card : #(Finset.univ.filter (fun z => (vcol G u v z).beq .b = true)) = (G.neighborSet v).ncard := by
      rw [ncard_neighborSet_eq_card_filter]; congr 1; ext z; simp [vcol_eq_b_iff H.hTF H.huv]
    have hR_ge : Fintype.card V ≤ 2 * #(Finset.univ.filter (fun z => (vcol G u v z).beq .r = true)) :=
      card_filter_comp_pair_ge G u v (hall u v) _ (fun z => by simp [vcol_eq_r_iff])
    exact sum_fcut_10R_nonneg G H.hH c (zero_le_of_isNonnegInt hv)
      (fun z => (vcol G u v z).beq .b) (fun z => (vcol G u v z).beq .r)
      (fun z => by cases vcol G u v z <;> rfl)
      (fun x y hx hy => not_adj_of_common_nbr H.hTF ((vcol_eq_b_iff H.hTF H.huv x).mp hx) ((vcol_eq_b_iff H.hTF H.huv y).mp hy))
      (by rw [hB_card]; have hind : G.IsIndepSet (G.neighborSet v) := fun a ha b hb _ hab =>
            not_adj_of_cliqueFree_three H.hTF ha hab hb
          have := H.hα (G.neighborSet v) hind; omega)
      (by omega)
  | fcut_1AB_wR c =>
    exact sum_fcut_1AB_wR_nonneg G H.hn H.hTF H.hH u v H.huv (H.hB1 u v H.huv) c (zero_le_of_isNonnegInt hv)
  | cut1v_u c =>
    have hA_card : #(Finset.univ.filter (fun z => (vcol G u v z).beq .a = true)) = (G.neighborSet u).ncard := by
      rw [ncard_neighborSet_eq_card_filter]; congr 1; ext z; simp [vcol_eq_a_iff]
    have hdisj : Disjoint (Finset.univ.filter (fun z => (vcol G u v z).beq .a = true))
                          (Finset.univ.filter (fun z => (!((vcol G u v z).beq .a)) = true)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    have hunion : (Finset.univ.filter (fun z => (vcol G u v z).beq .a = true)) ∪
                  (Finset.univ.filter (fun z => (!((vcol G u v z).beq .a)) = true)) = Finset.univ := by
      ext z; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_filter, true_and]
      cases (vcol G u v z).beq .a <;> simp
    have hsum : #(Finset.univ.filter (fun z => (vcol G u v z).beq .a = true)) +
                #(Finset.univ.filter (fun z => (!((vcol G u v z).beq .a)) = true)) = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    exact sum_fcut_10R_nonneg G H.hH c (zero_le_of_isNonnegInt hv)
      (fun z => (vcol G u v z).beq .a) (fun z => !((vcol G u v z).beq .a))
      (fun z => by cases (vcol G u v z).beq .a <;> rfl)
      (fun x y hx hy => not_adj_of_common_nbr H.hTF ((vcol_eq_a_iff u v x).mp hx) ((vcol_eq_a_iff u v y).mp hy))
      (by rw [hA_card]; have hind : G.IsIndepSet (G.neighborSet u) := fun a ha b hb _ hab =>
            not_adj_of_cliqueFree_three H.hTF ha hab hb
          have := H.hα (G.neighborSet u) hind; omega)
      (by omega)
  | cut1v_v c =>
    have hB_card : #(Finset.univ.filter (fun z => (vcol G u v z).beq .b = true)) = (G.neighborSet v).ncard := by
      rw [ncard_neighborSet_eq_card_filter]; congr 1; ext z; simp [vcol_eq_b_iff H.hTF H.huv]
    have hdisj : Disjoint (Finset.univ.filter (fun z => (vcol G u v z).beq .b = true))
                          (Finset.univ.filter (fun z => (!((vcol G u v z).beq .b)) = true)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    have hunion : (Finset.univ.filter (fun z => (vcol G u v z).beq .b = true)) ∪
                  (Finset.univ.filter (fun z => (!((vcol G u v z).beq .b)) = true)) = Finset.univ := by
      ext z; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_filter, true_and]
      cases (vcol G u v z).beq .b <;> simp
    have hsum : #(Finset.univ.filter (fun z => (vcol G u v z).beq .b = true)) +
                #(Finset.univ.filter (fun z => (!((vcol G u v z).beq .b)) = true)) = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    exact sum_fcut_10R_nonneg G H.hH c (zero_le_of_isNonnegInt hv)
      (fun z => (vcol G u v z).beq .b) (fun z => !((vcol G u v z).beq .b))
      (fun z => by cases (vcol G u v z).beq .b <;> rfl)
      (fun x y hx hy => not_adj_of_common_nbr H.hTF ((vcol_eq_b_iff H.hTF H.huv x).mp hx) ((vcol_eq_b_iff H.hTF H.huv y).mp hy))
      (by rw [hB_card]; have hind : G.IsIndepSet (G.neighborSet v) := fun a ha b hb _ hab =>
            not_adj_of_cliqueFree_three H.hTF ha hab hb
          have := H.hα (G.neighborSet v) hind; omega)
      (by omega)

private lemma sum_sosItem_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (cfg : CertCfg) (H : CertHyp G u v cfg) (s : SosItem)
    (hv : sosValid cfg s = true) :
    0 ≤ ∑ f : Fin 4 → V, evalSosItem s (ofVerts G u v f) := by
  have hall := all_pairs_union_le_half G H.hTF H.hCaseB H.hB1
  cases s with
  | q0v c w =>
    have hc := zero_le_of_isNonnegInt hv
    dsimp only [evalSosItem, ofVerts, mkR4]
    rw [sum_fin4_raw (fun x0 x1 x2 x3 => c * evalV16 w (vcol G u v x0) (vcol G u v x1) (decide (G.Adj x0 x1)) *
        evalV16 w (vcol G u v x2) (vcol G u v x3) (decide (G.Adj x2 x3)))]
    let g : V → V → ℤ := fun a b => evalV16 w (vcol G u v a) (vcol G u v b) (decide (G.Adj a b))
    have hfac : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, c * g x0 x1 * g x2 x3) =
        c * ((∑ x0 : V, ∑ x1 : V, g x0 x1) * (∑ x2 : V, ∑ x3 : V, g x2 x3)) := by
      have h1 : ∀ x0 x1 : V, (∑ x2 : V, ∑ x3 : V, c * g x0 x1 * g x2 x3) =
          (c * g x0 x1) * (∑ x2 : V, ∑ x3 : V, g x2 x3) := fun x0 x1 => by simp_rw [← Finset.mul_sum]
      simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    change 0 ≤ ∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, c * g x0 x1 * g x2 x3
    rw [hfac]; exact mul_nonneg hc (mul_self_nonneg _)
  | q2v c t0 t1 x01 w =>
    have hc := zero_le_of_isNonnegInt hv
    have hbody_eq : ∀ f : Fin 4 → V, evalSosItem (.q2v c t0 t1 x01 w) (ofVerts G u v f) =
        if matchPair (ofVerts G u v f) t0 t1 x01 then
          c * (evalV12 w (vcol G u v (f 2)) (decide (G.Adj (f 0) (f 2))) (decide (G.Adj (f 1) (f 2))) *
               evalV12 w (vcol G u v (f 3)) (decide (G.Adj (f 0) (f 3))) (decide (G.Adj (f 1) (f 3))))
        else 0 := fun f => by
      simp only [evalSosItem, ofVerts, mkR4, mul_assoc]
      rfl
    simp_rw [hbody_eq]
    exact sum_pair_nonneg G u v c hc t0 t1 x01 _ (fun a b _ => by
      let g : V → ℤ := fun z => evalV12 w (vcol G u v z) (decide (G.Adj a z)) (decide (G.Adj b z))
      change 0 ≤ ∑ x2 : V, ∑ x3 : V, g x2 * g x3
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; exact mul_self_nonneg _)
  | q1w_d0 c t0 num den w =>
    simp only [sosValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w
      (fun a x3 => cfg.degHiNum - cfg.degHiDen * b2i (decide (G.Adj a x3))) (fun a _ => by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_adj]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.hdegHi a])
  | q1w_dudv c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w
      (fun _ x3 => b2i ((vcol G u v x3).beq .b) - b2i ((vcol G u v x3).beq .a)) (fun _ _ => by
        rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_vcol_a]; omega)
  | q1w_lightuv c t0 w =>
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 w
      (fun _ x3 => 1 - 2 * b2i (!((vcol G u v x3).beq .r))) (fun _ _ => by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_eq_card]
        have hEq : (G.neighborSet u ∪ G.neighborSet v) =
            ((Finset.univ.filter (fun z : V => (!((vcol G u v z).beq .r)) = true) : Finset V) : Set V) := by
          ext z; simp [vcol_eq_r_false_iff, SimpleGraph.mem_neighborSet]
        have hc2 : #(Finset.univ.filter (fun z : V => (!((vcol G u v z).beq .r)) = true)) =
            (G.neighborSet u ∪ G.neighborSet v).ncard := by rw [hEq, Set.ncard_coe_finset]
        rw [hc2]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := hall u v; omega)
  | q1w_maxdeg c t0 w =>
    simp only [sosValid, Bool.and_eq_true] at hv
    obtain ⟨hc, hmd⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) t0 w
      (fun a x3 => b2i ((vcol G u v x3).beq .a) - b2i (decide (G.Adj a x3))) (fun a _ => by
        rw [Finset.sum_sub_distrib, sum_b2i_vcol_a, sum_b2i_adj]; have := hm.1 a; omega)
  | q1w_maxeu0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    have ht0' : t0 = .a := (C3.beq_eq_true t0 .a).mp ht0; subst ht0'
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) .a w
      (fun a x3 => b2i ((vcol G u v x3).beq .b) - b2i (decide (G.Adj a x3))) (fun a ha => by
        have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp ha
        rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_adj]
        have := hm.2 u a hua; omega)
  | q1w_maxev0 c t0 w =>
    simp only [sosValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    have ht0' : t0 = .b := (C3.beq_eq_true t0 .b).mp ht0; subst ht0'
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) .b w
      (fun a x3 => b2i ((vcol G u v x3).beq .a) - b2i (decide (G.Adj a x3))) (fun a ha => by
        have hva : G.Adj v a := (vcol_eq_b_iff H.hTF H.huv a).mp ha
        rw [Finset.sum_sub_distrib, sum_b2i_vcol_a, sum_b2i_adj]
        have := hm.2 v a hva; omega)
  | q1w_maxnbr c t0 w =>
    simp only [sosValid, Bool.and_eq_true] at hv
    obtain ⟨⟨hc, hmd⟩, ht0⟩ := hv
    have hm := H.hmode; rw [hmd] at hm; simp only [↓reduceIte] at hm
    have ht0' : t0 = .a := (C3.beq_eq_true t0 .a).mp ht0; subst ht0'
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hc) .a w
      (fun a x3 => b2i ((vcol G u v x3).beq .b) - b2i (decide (G.Adj a x3))) (fun a ha => by
        have hua : G.Adj u a := (vcol_eq_a_iff u v a).mp ha
        rw [Finset.sum_sub_distrib, sum_b2i_vcol_b G H.hTF H.huv, sum_b2i_adj]
        have := hm.2 a hua; omega)
  | q1w_pairu0 c t0 w =>
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 w
      (fun a x3 => 1 - 2 * b2i ((vcol G u v x3).beq .a || decide (G.Adj a x3))) (fun a _ => by
        have hEq : ∀ x3 : V, ((vcol G u v x3).beq .a || decide (G.Adj a x3)) =
            (decide (G.Adj u x3) || decide (G.Adj a x3)) := fun x3 => by
          have h' : (vcol G u v x3).beq .a = decide (G.Adj u x3) :=
            Bool.eq_iff_iff.mpr (by simp [vcol_eq_a_iff])
          rw [h']
        simp_rw [hEq]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_ncard]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := hall u a; omega)
  | q1w_pairv0 c t0 w =>
    exact sum_q1w_nonneg G u v c (zero_le_of_isNonnegInt hv) t0 w
      (fun a x3 => 1 - 2 * b2i ((vcol G u v x3).beq .b || decide (G.Adj a x3))) (fun a _ => by
        have hEq : ∀ x3 : V, ((vcol G u v x3).beq .b || decide (G.Adj a x3)) =
            (decide (G.Adj v x3) || decide (G.Adj a x3)) := fun x3 => by
          have h' : (vcol G u v x3).beq .b = decide (G.Adj v x3) :=
            Bool.eq_iff_iff.mpr (by simp [vcol_eq_b_iff H.hTF H.huv])
          rw [h']
        simp_rw [hEq]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_b2i_or_adj_ncard]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := hall v a; omega)
  | q0w_VNau c w =>
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hv) w
      (fun x2 x3 => b2i (!((vcol G u v x2).beq .a)) * (1 - 2 * b2i ((vcol G u v x3).beq .a)) -
        2 * b2i (!((vcol G u v x2).beq .a) && !((vcol G u v x3).beq .a) && decide (G.Adj x2 x3)))
      (sum_VNa_nonneg G H.hVNa H.hα H.hTF u (fun z => (vcol G u v z).beq .a) (vcol_eq_a_iff u v))
  | q0w_VNav c w =>
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hv) w
      (fun x2 x3 => b2i (!((vcol G u v x2).beq .b)) * (1 - 2 * b2i ((vcol G u v x3).beq .b)) -
        2 * b2i (!((vcol G u v x2).beq .b) && !((vcol G u v x3).beq .b) && decide (G.Adj x2 x3)))
      (sum_VNa_nonneg G H.hVNa H.hα H.hTF v (fun z => (vcol G u v z).beq .b) (vcol_eq_b_iff H.hTF H.huv))
  | q0w_compA c w =>
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hv) w
      (fun x2 x3 => if !((vcol G u v x2).beq .a) && !((vcol G u v x3).beq .a) then 25 * b2i (decide (G.Adj x2 x3)) - 4 else 0)
      (sum_dense_subset_nonneg G H.hn H.hH (fun z => !((vcol G u v z).beq .a))
        (card_filter_comp_pair_ge G u u (hall u u) _ (fun z => by simp [vcol_eq_a_false_iff])))
  | q0w_compB c w =>
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hv) w
      (fun x2 x3 => if !((vcol G u v x2).beq .b) && !((vcol G u v x3).beq .b) then 25 * b2i (decide (G.Adj x2 x3)) - 4 else 0)
      (sum_dense_subset_nonneg G H.hn H.hH (fun z => !((vcol G u v z).beq .b))
        (card_filter_comp_pair_ge G v v (hall v v) _ (fun z => by simp [vcol_eq_b_false_iff H.hTF H.huv])))
  | q0w_compR c w =>
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hv) w
      (fun x2 x3 => if (vcol G u v x2).beq .r && (vcol G u v x3).beq .r then 25 * b2i (decide (G.Adj x2 x3)) - 4 else 0)
      (sum_dense_subset_nonneg G H.hn H.hH (fun z => (vcol G u v z).beq .r)
        (card_filter_comp_pair_ge G u v (hall u v) _ (fun z => by simp [vcol_eq_r_iff])))
  | q0w_q0A c w =>
    simp only [sosValid, Bool.and_eq_true] at hv
    obtain ⟨hc, h4c⟩ := hv
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hc) w
      (fun x2 x3 => evalQ0 (!((vcol G u v x2).beq .a)) (!((vcol G u v x3).beq .a)) (decide (G.Adj x2 x3)))
      (sum_evalQ0_nonneg G H.hn H.hH (H.h4col h4c) (fun z => !((vcol G u v z).beq .a))
        (card_filter_comp_pair_ge G u u (hall u u) _ (fun z => by simp [vcol_eq_a_false_iff])))
  | q0w_q0B c w =>
    simp only [sosValid, Bool.and_eq_true] at hv
    obtain ⟨hc, h4c⟩ := hv
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hc) w
      (fun x2 x3 => evalQ0 (!((vcol G u v x2).beq .b)) (!((vcol G u v x3).beq .b)) (decide (G.Adj x2 x3)))
      (sum_evalQ0_nonneg G H.hn H.hH (H.h4col h4c) (fun z => !((vcol G u v z).beq .b))
        (card_filter_comp_pair_ge G v v (hall v v) _ (fun z => by simp [vcol_eq_b_false_iff H.hTF H.huv])))
  | q0w_q0R c w =>
    simp only [sosValid, Bool.and_eq_true] at hv
    obtain ⟨hc, h4c⟩ := hv
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hc) w
      (fun x2 x3 => evalQ0 ((vcol G u v x2).beq .r) ((vcol G u v x3).beq .r) (decide (G.Adj x2 x3)))
      (sum_evalQ0_nonneg G H.hn H.hH (H.h4col h4c) (fun z => (vcol G u v z).beq .r)
        (card_filter_comp_pair_ge G u v (hall u v) _ (fun z => by simp [vcol_eq_r_iff])))
  | q0w_elb c num den w =>
    simp only [sosValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hc) w
      (fun x2 x3 => cfg.eLoDen * b2i (decide (G.Adj x2 x3)) - 2 * cfg.eLoNum) (by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sum_e_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heLo])
  | q0w_eub c num den w =>
    simp only [sosValid, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := hv
    exact sum_q0w_nonneg G u v c (zero_le_of_isNonnegInt hc) w
      (fun x2 x3 => 2 * cfg.eHiNum - cfg.eHiDen * b2i (decide (G.Adj x2 x3))) (by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sum_e_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [H.heHi])

/- ### Fast forced-field skip-zero kernel evaluator + 15×9 canon chunking -/

private def forceC3 (c : C3) (k : C3 → ℤ) : ℤ := match c with | .a => k .a | .b => k .b | .r => k .r
private def forceB (b : Bool) (k : Bool → ℤ) : ℤ := match b with | false => k false | true => k true
private def forceR4 (g : R4) (k : R4 → ℤ) : ℤ :=
  match g with
  | ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩ =>
    forceC3 c0 fun c0 => forceC3 c1 fun c1 => forceC3 c2 fun c2 => forceC3 c3 fun c3 =>
    forceB e01 fun e01 => forceB e02 fun e02 => forceB e03 fun e03 =>
    forceB e12 fun e12 => forceB e13 fun e13 => forceB e23 fun e23 =>
    k ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩

private lemma forceR4_eq (g : R4) (k : R4 → ℤ) : forceR4 g k = k g := by
  rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  have hc : ∀ (x : C3) (f : C3 → ℤ), forceC3 x f = f x := fun x f => by cases x <;> rfl
  have hb : ∀ (x : Bool) (f : Bool → ℤ), forceB x f = f x := fun x f => by cases x <;> rfl
  simp only [forceR4, hc, hb]

private def evalQ0Fast (w2 w3 e23 : Bool) : ℤ :=
  match w2, w3, e23 with
  | true, true, true => 20
  | true, true, false => -5
  | true, false, _ => 3
  | false, _, _ => -1

private lemma evalQ0Fast_eq (w2 w3 e23 : Bool) : evalQ0Fast w2 w3 e23 = evalQ0 w2 w3 e23 := by
  cases w2 <;> cases w3 <;> cases e23 <;> rfl

private def fcut10RA_wt (c0 c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c0, c2, c3, e23 with
    | .r, .a, .r, true => match c1 with | .a => -100 | _ => 100
    | _, _, _, _ => 0
  let t2 : ℤ := match c2, c3, e23 with
    | .r, .r, true =>
      match c0, c1 with
      | .a, .a => 25 | .a, _ => -25 | _, .a => -25 | _, _ => 25
    | _, _, _ => 0
  let t3 : ℤ := match c0, c1 with | .r, .r => -4 | _, _ => 0
  Int.add (Int.add t1 t2) t3

private lemma fcut10RA_wt_eq (c0 c1 c2 c3 : C3) (e23 : Bool) :
    fcut10RA_wt c0 c1 c2 c3 e23 =
      100 * b2i (c0.beq .r && c2.beq .a && c3.beq .r && e23) * (1 - 2 * b2i (c1.beq .a)) +
      25 * b2i (c2.beq .r && c3.beq .r && e23) * (1 - 2 * b2i (c0.beq .a)) * (1 - 2 * b2i (c1.beq .a)) -
      4 * b2i (c0.beq .r && c1.beq .r) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def fcut10RB_wt (c0 c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c0, c2, c3, e23 with
    | .r, .b, .r, true => match c1 with | .b => -100 | _ => 100
    | _, _, _, _ => 0
  let t2 : ℤ := match c2, c3, e23 with
    | .r, .r, true =>
      match c0, c1 with
      | .b, .b => 25 | .b, _ => -25 | _, .b => -25 | _, _ => 25
    | _, _, _ => 0
  let t3 : ℤ := match c0, c1 with | .r, .r => -4 | _, _ => 0
  Int.add (Int.add t1 t2) t3

private lemma fcut10RB_wt_eq (c0 c1 c2 c3 : C3) (e23 : Bool) :
    fcut10RB_wt c0 c1 c2 c3 e23 =
      100 * b2i (c0.beq .r && c2.beq .b && c3.beq .r && e23) * (1 - 2 * b2i (c1.beq .b)) +
      25 * b2i (c2.beq .r && c3.beq .r && e23) * (1 - 2 * b2i (c0.beq .b)) * (1 - 2 * b2i (c1.beq .b)) -
      4 * b2i (c0.beq .r && c1.beq .r) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def fcut1ABwR_wt (c0 c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t0 : ℤ := match c0, c1, c2, c3, e23 with
    | .r, .r, .a, .b, true => 200
    | _, _, _, _, _ => 0
  let t1 : ℤ := match c0, c2, c3, e23 with
    | .r, .a, .r, true | .r, .b, .r, true => match c1 with | .r => 100 | _ => -100
    | _, _, _, _ => 0
  let t2 : ℤ := match c2, c3, e23 with
    | .r, .r, true =>
      match c0, c1 with
      | .r, .r => 25 | .r, _ => -25 | _, .r => -25 | _, _ => 25
    | _, _, _ => 0
  let t3 : ℤ := match c0, c1 with | .r, .r => -4 | _, _ => 0
  Int.add (Int.add (Int.add t0 t1) t2) t3

private lemma fcut1ABwR_wt_eq (c0 c1 c2 c3 : C3) (e23 : Bool) :
    fcut1ABwR_wt c0 c1 c2 c3 e23 =
      200 * b2i (c0.beq .r && c1.beq .r && c2.beq .a && c3.beq .b && e23) +
      100 * b2i (c0.beq .r && !(c2.beq .r) && c3.beq .r && e23) * (2 * b2i (c1.beq .r) - 1) +
      25 * b2i (c2.beq .r && c3.beq .r && e23) * (2 * b2i (c0.beq .r) - 1) * (2 * b2i (c1.beq .r) - 1) -
      4 * b2i (c0.beq .r && c1.beq .r) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def cut1vu_wt (c0 c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c0, c2, c3, e23 with
    | .a, _, _, _ | _, _, .a, _ | _, _, _, false => 0
    | _, .a, _, true => match c1 with | .a => -100 | _ => 100
    | _, _, _, true => 0
  let t2 : ℤ := match c2, c3, e23 with
    | .a, _, _ | _, .a, _ | _, _, false => 0
    | _, _, true =>
      match c0, c1 with
      | .a, .a => 25 | .a, _ => -25 | _, .a => -25 | _, _ => 25
  let t3 : ℤ := match c0, c1 with | .a, _ | _, .a => 0 | _, _ => -4
  Int.add (Int.add t1 t2) t3

private lemma cut1vu_wt_eq (c0 c1 c2 c3 : C3) (e23 : Bool) :
    cut1vu_wt c0 c1 c2 c3 e23 =
      100 * b2i (!(c0.beq .a) && c2.beq .a && !(c3.beq .a) && e23) * (1 - 2 * b2i (c1.beq .a)) +
      25 * b2i (!(c2.beq .a) && !(c3.beq .a) && e23) * (1 - 2 * b2i (c0.beq .a)) * (1 - 2 * b2i (c1.beq .a)) -
      4 * b2i (!(c0.beq .a) && !(c1.beq .a)) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases e23 <;> rfl

private def cut1vv_wt (c0 c1 c2 c3 : C3) (e23 : Bool) : ℤ :=
  let t1 : ℤ := match c0, c2, c3, e23 with
    | .b, _, _, _ | _, _, .b, _ | _, _, _, false => 0
    | _, .b, _, true => match c1 with | .b => -100 | _ => 100
    | _, _, _, true => 0
  let t2 : ℤ := match c2, c3, e23 with
    | .b, _, _ | _, .b, _ | _, _, false => 0
    | _, _, true =>
      match c0, c1 with
      | .b, .b => 25 | .b, _ => -25 | _, .b => -25 | _, _ => 25
  let t3 : ℤ := match c0, c1 with | .b, _ | _, .b => 0 | _, _ => -4
  Int.add (Int.add t1 t2) t3

private lemma cut1vv_wt_eq (c0 c1 c2 c3 : C3) (e23 : Bool) :
    cut1vv_wt c0 c1 c2 c3 e23 =
      100 * b2i (!(c0.beq .b) && c2.beq .b && !(c3.beq .b) && e23) * (1 - 2 * b2i (c1.beq .b)) +
      25 * b2i (!(c2.beq .b) && !(c3.beq .b) && e23) * (1 - 2 * b2i (c0.beq .b)) * (1 - 2 * b2i (c1.beq .b)) -
      4 * b2i (!(c0.beq .b) && !(c1.beq .b)) := by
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
  | .fcut_1AB_wR c =>
    let wt := fcut1ABwR_wt g.c0 g.c1 g.c2 g.c3 g.e23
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
  case fcut_1AB_wR => rw [← fcut1ABwR_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  case cut1v_u => rw [← cut1vu_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  case cut1v_v => rw [← cut1vv_wt_eq]; split_ifs with h <;> simp_all [hIadd, hImul]
  all_goals rfl

private def addLinC0Fast (acc : ℤ) (l : LinItem) (g : R4) : ℤ :=
  match l with
  | .hmom c _ =>
    Int.add acc (Int.mul c (match g.e12, g.e13 with
      | true, true => -10179 | true, false => 12301 | false, _ => -1862))
  | l => Int.add acc (evalLinItem l g)

private def addLinPairFast (acc : ℤ) (l : LinItem) (g : R4) : ℤ :=
  match l with
  | .degu_ub c _ _ t2 _ x02 x12 num den =>
    if matchTri3 g t2 x02 x12 then
      Int.add acc (Int.mul c (if g.c3.beq .a then Int.sub num den else num))
    else acc
  | .degu_lb c _ _ t2 _ x02 x12 num den =>
    if matchTri3 g t2 x02 x12 then
      Int.add acc (Int.mul c (if g.c3.beq .a then Int.sub den num else Int.neg num))
    else acc
  | .du_le_dv c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3 with | .b => Int.add acc c | .a => Int.sub acc c | .r => acc
    else acc
  | .light_uv c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3 with | .r => Int.add acc c | _ => Int.sub acc c
    else acc
  | .maxdeg0 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3.beq .a, g.e03 with
      | true, false => Int.add acc c | false, true => Int.sub acc c | _, _ => acc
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
  | .maxnbr c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      match g.c3.beq .b, g.e03 with
      | true, false => Int.add acc c | false, true => Int.sub acc c | _, _ => acc
    else acc
  | .pair_01 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      if g.e03 || g.e13 then Int.sub acc c else Int.add acc c
    else acc
  | .pair_u0 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      if g.c3.beq .a || g.e03 then Int.sub acc c else Int.add acc c
    else acc
  | .pair_v0 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      if g.c3.beq .b || g.e03 then Int.sub acc c else Int.add acc c
    else acc
  | .cb3_012 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      if g.e03 || g.e13 || g.e23 then Int.sub acc c else Int.add acc c
    else acc
  | .cb3_u01 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      if g.c3.beq .a || g.e03 || g.e13 then Int.sub acc c else Int.add acc c
    else acc
  | .cb3_v01 c _ _ t2 _ x02 x12 =>
    if matchTri3 g t2 x02 x12 then
      if g.c3.beq .b || g.e03 || g.e13 then Int.sub acc c else Int.add acc c
    else acc
  | .e_lb c _ _ _ num den =>
    Int.add acc (Int.mul c (Int.sub (if g.e23 then den else 0) (Int.mul 2 num)))
  | .eR_lb c _ _ _ num den =>
    Int.add acc (Int.mul c (Int.sub (if g.c2.beq .r && g.c3.beq .r && g.e23 then den else 0) (Int.mul 2 num)))
  | .eAB_lb c _ _ _ num den =>
    Int.add acc (Int.mul c (Int.sub (if g.c2.beq .a && g.c3.beq .b && g.e23 then den else 0) num))
  | .eAB_ub c _ _ _ num den =>
    Int.add acc (Int.mul c (Int.sub num (if g.c2.beq .a && g.c3.beq .b && g.e23 then den else 0)))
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
  | .Ruv c _ _ _ =>
    if g.c2.beq .r && g.c3.beq .r then
      Int.add acc (Int.mul c (if g.e23 then 21 else -4))
    else acc
  | .Ru01 c _ _ _ =>
    if !(g.c2.beq .a) && !g.e02 && !g.e12 && !(g.c3.beq .a) && !g.e03 && !g.e13 then
      Int.add acc (Int.mul c (if g.e23 then 21 else -4))
    else acc
  | .Rv01 c _ _ _ =>
    if !(g.c2.beq .b) && !g.e02 && !g.e12 && !(g.c3.beq .b) && !g.e03 && !g.e13 then
      Int.add acc (Int.mul c (if g.e23 then 21 else -4))
    else acc
  | .q0_R01 c _ _ _ =>
    Int.add acc (Int.mul c (evalQ0Fast (!g.e02 && !g.e12) (!g.e03 && !g.e13) g.e23))
  | .q0_Ru0 c _ _ _ =>
    Int.add acc (Int.mul c (evalQ0Fast (!(g.c2.beq .a) && !g.e02) (!(g.c3.beq .a) && !g.e03) g.e23))
  | .q0_Rv0 c _ _ _ =>
    Int.add acc (Int.mul c (evalQ0Fast (!(g.c2.beq .b) && !g.e02) (!(g.c3.beq .b) && !g.e03) g.e23))
  | .q0_Ruv c _ _ _ =>
    Int.add acc (Int.mul c (evalQ0Fast (g.c2.beq .r) (g.c3.beq .r) g.e23))
  | .q0_Ru01 c _ _ _ =>
    Int.add acc (Int.mul c (evalQ0Fast (!(g.c2.beq .a) && !g.e02 && !g.e12) (!(g.c3.beq .a) && !g.e03 && !g.e13) g.e23))
  | .q0_Rv01 c _ _ _ =>
    Int.add acc (Int.mul c (evalQ0Fast (!(g.c2.beq .b) && !g.e02 && !g.e12) (!(g.c3.beq .b) && !g.e03 && !g.e13) g.e23))
  | l => Int.add acc (evalLinItem l g)

private def addSosAnyFast (acc : ℤ) (s : SosItem) (g : R4) : ℤ :=
  match s with
  | .q0v c w =>
    let a := evalV16 w g.c0 g.c1 g.e01
    let b := evalV16 w g.c2 g.c3 g.e23
    Int.add acc (Int.mul (Int.mul c a) b)
  | .q0w_VNau c w =>
    match g.c2, g.c3, g.e23 with
    | .a, _, _ => acc
    | _, .a, _ => Int.sub acc (Int.mul (Int.mul c (evalV3 w g.c0)) (evalV3 w g.c1))
    | _, _, true => Int.sub acc (Int.mul (Int.mul c (evalV3 w g.c0)) (evalV3 w g.c1))
    | _, _, false => Int.add acc (Int.mul (Int.mul c (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_VNav c w =>
    match g.c2, g.c3, g.e23 with
    | .b, _, _ => acc
    | _, .b, _ => Int.sub acc (Int.mul (Int.mul c (evalV3 w g.c0)) (evalV3 w g.c1))
    | _, _, true => Int.sub acc (Int.mul (Int.mul c (evalV3 w g.c0)) (evalV3 w g.c1))
    | _, _, false => Int.add acc (Int.mul (Int.mul c (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_compA c w =>
    match g.c2, g.c3, g.e23 with
    | .a, _, _ => acc
    | _, .a, _ => acc
    | _, _, true => Int.add acc (Int.mul (Int.mul (Int.mul c 21) (evalV3 w g.c0)) (evalV3 w g.c1))
    | _, _, false => Int.add acc (Int.mul (Int.mul (Int.mul c (-4)) (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_compB c w =>
    match g.c2, g.c3, g.e23 with
    | .b, _, _ => acc
    | _, .b, _ => acc
    | _, _, true => Int.add acc (Int.mul (Int.mul (Int.mul c 21) (evalV3 w g.c0)) (evalV3 w g.c1))
    | _, _, false => Int.add acc (Int.mul (Int.mul (Int.mul c (-4)) (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_compR c w =>
    match g.c2, g.c3, g.e23 with
    | .r, .r, true => Int.add acc (Int.mul (Int.mul (Int.mul c 21) (evalV3 w g.c0)) (evalV3 w g.c1))
    | .r, .r, false => Int.add acc (Int.mul (Int.mul (Int.mul c (-4)) (evalV3 w g.c0)) (evalV3 w g.c1))
    | _, _, _ => acc
  | .q0w_q0A c w =>
    let wt := evalQ0Fast (!(g.c2.beq .a)) (!(g.c3.beq .a)) g.e23
    Int.add acc (Int.mul (Int.mul (Int.mul c wt) (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_q0B c w =>
    let wt := evalQ0Fast (!(g.c2.beq .b)) (!(g.c3.beq .b)) g.e23
    Int.add acc (Int.mul (Int.mul (Int.mul c wt) (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_q0R c w =>
    let wt := evalQ0Fast (g.c2.beq .r) (g.c3.beq .r) g.e23
    Int.add acc (Int.mul (Int.mul (Int.mul c wt) (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_elb c num den w =>
    let wt := if g.e23 then Int.sub den (Int.mul 2 num) else Int.neg (Int.mul 2 num)
    Int.add acc (Int.mul (Int.mul (Int.mul c wt) (evalV3 w g.c0)) (evalV3 w g.c1))
  | .q0w_eub c num den w =>
    let wt := if g.e23 then Int.sub (Int.mul 2 num) den else Int.mul 2 num
    Int.add acc (Int.mul (Int.mul (Int.mul c wt) (evalV3 w g.c0)) (evalV3 w g.c1))
  | s => Int.add acc (evalSosItem s g)

private lemma addSosAnyFast_eq (acc : ℤ) (s : SosItem) (g : R4) :
    addSosAnyFast acc s g = acc + evalSosItem s g := by
  have hIadd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hIsub : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  have hImul : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have hIneg : ∀ a : ℤ, Int.neg a = -a := fun _ => rfl
  rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  cases s <;> dsimp only [addSosAnyFast, evalSosItem]
  case q0v => rfl
  case q0w_VNau => cases c2 <;> cases c3 <;> cases e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q0w_VNav => cases c2 <;> cases c3 <;> cases e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q0w_compA => cases c2 <;> cases c3 <;> cases e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q0w_compB => cases c2 <;> cases c3 <;> cases e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q0w_compR => cases c2 <;> cases c3 <;> cases e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q0w_q0A => simp [hIadd, hImul, evalQ0Fast_eq]
  case q0w_q0B => simp [hIadd, hImul, evalQ0Fast_eq]
  case q0w_q0R => simp [hIadd, hImul, evalQ0Fast_eq]
  case q0w_elb => cases e23 <;> simp [hIadd, hIsub, hImul, hIneg, b2i] <;> ring
  case q0w_eub => cases e23 <;> simp [hIadd, hIsub, hImul, hIneg, b2i] <;> ring
  all_goals rfl

private def addSosC0Fast (acc : ℤ) (s : SosItem) (g : R4) : ℤ :=
  match s with
  | .q1w_d0 c _ num den w =>
    let wt := if g.e03 then Int.sub num den else num
    let a := evalV6 w g.c1 g.e01
    let b := evalV6 w g.c2 g.e02
    Int.add acc (Int.mul (Int.mul (Int.mul c wt) a) b)
  | .q1w_dudv c _ w =>
    match g.c3 with
    | .r => acc
    | .b => Int.add acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | .a => Int.sub acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
  | .q1w_lightuv c _ w =>
    let p := Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02)
    match g.c3 with | .r => Int.add acc p | _ => Int.sub acc p
  | .q1w_maxdeg c _ w =>
    match g.c3.beq .a, g.e03 with
    | true, false => Int.add acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | false, true => Int.sub acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | _, _ => acc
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
  | .q1w_maxnbr c _ w =>
    match g.c3.beq .b, g.e03 with
    | true, false => Int.add acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | false, true => Int.sub acc (Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02))
    | _, _ => acc
  | .q1w_pairu0 c _ w =>
    let p := Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02)
    if g.c3.beq .a || g.e03 then Int.sub acc p else Int.add acc p
  | .q1w_pairv0 c _ w =>
    let p := Int.mul (Int.mul c (evalV6 w g.c1 g.e01)) (evalV6 w g.c2 g.e02)
    if g.c3.beq .b || g.e03 then Int.sub acc p else Int.add acc p
  | s => Int.add acc (evalSosItem s g)

private def addSosPairFast (acc : ℤ) (s : SosItem) (g : R4) : ℤ :=
  match s with
  | .q2v c _ _ _ w =>
    Int.add acc (Int.mul (Int.mul c (evalV12 w g.c2 g.e02 g.e12)) (evalV12 w g.c3 g.e03 g.e13))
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
  | .hmom _ c0 => c0.beq t0
  | _ => false

private lemma linHasC0_zero (t0 : C3) (l : LinItem) (g : R4)
    (h1 : linHasC0 t0 l = true) (h2 : g.c0.beq t0 = false) : evalLinItem l g = 0 := by
  cases l <;> simp_all [linHasC0, evalLinItem]
  case hmom c c0 =>
    have heq : c0 = t0 := (C3.beq_eq_true c0 t0).mp h1
    subst heq; simp [h2]

private lemma addLinC0Fast_eq (acc : ℤ) (l : LinItem) (g : R4)
    (hc : linHasC0 g.c0 l = true) : addLinC0Fast acc l g = acc + evalLinItem l g := by
  have hIadd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hImul : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  cases l <;> dsimp only [linHasC0] at hc
  all_goals try (exact absurd hc (by decide))
  case hmom c t0 =>
    have heq : t0 = g.c0 := (C3.beq_eq_true t0 g.c0).mp hc
    subst heq
    rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
    have hc0 : c0.beq c0 = true := by cases c0 <;> rfl
    cases e12 <;> cases e13 <;> simp [addLinC0Fast, evalLinItem, hc0, hIadd, hImul, b2i] <;> ring

private def linHasPair (t0 t1 : C3) (x01 : Bool) : LinItem → Bool
  | .degu_ub _ a b _ e _ _ _ _ | .degu_lb _ a b _ e _ _ _ _
  | .du_le_dv _ a b _ e _ _ | .light_uv _ a b _ e _ _ | .maxdeg0 _ a b _ e _ _
  | .maxe_01 _ a b _ e _ _ | .maxe_u0 _ a b _ e _ _ | .maxe_v0 _ a b _ e _ _
  | .maxnbr _ a b _ e _ _ | .pair_01 _ a b _ e _ _ | .pair_u0 _ a b _ e _ _
  | .pair_v0 _ a b _ e _ _ | .cb3_012 _ a b _ e _ _ | .cb3_u01 _ a b _ e _ _
  | .cb3_v01 _ a b _ e _ _
  | .e_lb _ a b e _ _ | .eR_lb _ a b e _ _ | .eAB_lb _ a b e _ _ | .eAB_ub _ a b e _ _
  | .R01 _ a b e | .Ru0 _ a b e | .Rv0 _ a b e | .Ruv _ a b e | .Ru01 _ a b e | .Rv01 _ a b e
  | .q0_R01 _ a b e | .q0_Ru0 _ a b e | .q0_Rv0 _ a b e | .q0_Ruv _ a b e | .q0_Ru01 _ a b e | .q0_Rv01 _ a b e =>
    a.beq t0 && b.beq t1 && boolEq e x01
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

private lemma addLinPairFast_eq (acc : ℤ) (l : LinItem) (g : R4)
    (hp : linHasPair g.c0 g.c1 g.e01 l = true) :
    addLinPairFast acc l g = acc + evalLinItem l g := by
  have hIadd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hIsub : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  have hImul : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have hIneg : ∀ a : ℤ, Int.neg a = -a := fun _ => rfl
  have hmp := matchPair_self g
  cases l <;> dsimp only [linHasPair] at hp
  all_goals try (exact absurd hp (by decide))
  all_goals
    simp only [Bool.and_eq_true, C3.beq_eq_true, boolEq_eq_true] at hp
    rcases hp with ⟨⟨rfl, rfl⟩, rfl⟩
    dsimp only [addLinPairFast, evalLinItem]
  case degu_ub => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case degu_lb => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, hImul, hIneg, C3.beq, b2i] <;> ring
  case du_le_dv => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case light_uv => rw [matchTri_self]; cases g.c3 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case maxdeg0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case maxe_01 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> cases g.e13 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case maxe_u0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case maxe_v0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case maxnbr => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case pair_01 => rw [matchTri_self]; cases g.e03 <;> cases g.e13 <;> split_ifs <;> simp_all [hIadd, hIsub, b2i] <;> ring
  case pair_u0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case pair_v0 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case cb3_012 => rw [matchTri_self]; cases g.e03 <;> cases g.e13 <;> cases g.e23 <;> split_ifs <;> simp_all [hIadd, hIsub, b2i] <;> ring
  case cb3_u01 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> cases g.e13 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case cb3_v01 => rw [matchTri_self]; cases g.c3 <;> cases g.e03 <;> cases g.e13 <;> split_ifs <;> simp_all [hIadd, hIsub, C3.beq, b2i] <;> ring
  case e_lb => rw [hmp]; cases g.e23 <;> simp [hIadd, hIsub, hImul, b2i] <;> ring
  case eR_lb => rw [hmp]; cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case eAB_lb => rw [hmp]; cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case eAB_ub => rw [hmp]; cases g.c2 <;> cases g.c3 <;> cases g.e23 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case R01 => rw [hmp]; cases g.e23 <;> split_ifs <;> simp_all [hIadd, hImul, b2i] <;> ring
  case Ru0 => rw [hmp]; cases g.e23 <;> split_ifs <;> simp_all [hIadd, hImul, b2i] <;> ring
  case Rv0 => rw [hmp]; cases g.e23 <;> split_ifs <;> simp_all [hIadd, hImul, b2i] <;> ring
  case Ruv => rw [hmp]; cases g.e23 <;> split_ifs <;> simp_all [hIadd, hImul, b2i] <;> ring
  case Ru01 => rw [hmp]; cases g.e23 <;> split_ifs <;> simp_all [hIadd, hImul, b2i] <;> ring
  case Rv01 => rw [hmp]; cases g.e23 <;> split_ifs <;> simp_all [hIadd, hImul, b2i] <;> ring
  case q0_R01 => rw [hmp]; simp [hIadd, hImul, evalQ0Fast_eq]
  case q0_Ru0 => rw [hmp]; simp [hIadd, hImul, evalQ0Fast_eq]
  case q0_Rv0 => rw [hmp]; simp [hIadd, hImul, evalQ0Fast_eq]
  case q0_Ruv => rw [hmp]; simp [hIadd, hImul, evalQ0Fast_eq]
  case q0_Ru01 => rw [hmp]; simp [hIadd, hImul, evalQ0Fast_eq]
  case q0_Rv01 => rw [hmp]; simp [hIadd, hImul, evalQ0Fast_eq]

private def sosHasC0 (t0 : C3) : SosItem → Bool
  | .q1w_d0 _ c0 _ _ _ | .q1w_dudv _ c0 _ | .q1w_lightuv _ c0 _ | .q1w_maxdeg _ c0 _
  | .q1w_maxeu0 _ c0 _ | .q1w_maxev0 _ c0 _ | .q1w_maxnbr _ c0 _
  | .q1w_pairu0 _ c0 _ | .q1w_pairv0 _ c0 _ => c0.beq t0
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
    rw [hc0]
  case q1w_d0 => cases g.e03 <;> simp [hIadd, hIsub, hImul, b2i] <;> ring
  case q1w_dudv => cases g.c3 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_lightuv => cases g.c3 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_maxdeg => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_maxeu0 => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_maxev0 => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_maxnbr => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_pairu0 => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring
  case q1w_pairv0 => cases g.c3 <;> cases g.e03 <;> simp [hIadd, hIsub, hImul, C3.beq, b2i] <;> ring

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
  simp [addSosPairFast, evalSosItem, matchPair_self, hIadd, hImul]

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
  have hnonneg : 0 ≤ ∑ f : Fin 4 → V, evalCert lin sos (ofVerts G u v f) :=
    sum_foldl_nonneg G u v evalSosItem sos
      (fun g => lin.foldl (fun acc l => acc + evalLinItem l g) 0)
      (sum_foldl_nonneg G u v evalLinItem lin (fun _ => 0) (by simp) hlin) hsos
  exact flagR4_refute G H.hTF H.hn u v H.huv (evalCert lin sos) hnonneg hneg

/- ## Section 4: Exact integer certificates C1..C16 -/

/-- Certificate `C1` (`C1_glob_Delta_157_500`, mode `max_deg_max_nbr`, max_val = `-1888`). -/
private abbrev cert_C1_cfg : CertCfg := ⟨true, false, false, 934, 10000, 1, 8, 0, 1, 0, 1, 1, 1, 3, 8, 157, 500, 3, 8⟩
private def cert_C1_b : CertBuckets := {
  linAny := [.fcut_1AB_wR 1174,
.fcut_10R_A 3353,
.cut1v_u 2991],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.light_uv 100 .a .a .a bf bf bf,
.pair_u0 300 .a .a .b bf bf bf,
.maxnbr 11063 .a .a .b bf bf bf,
.pair_u0 600 .a .a .b bf bf bt,
.maxnbr 10463 .a .a .b bf bf bt,
.light_uv 300 .a .a .b bf bt bt,
.pair_u0 500 .a .a .r bf bt bf,
.pair_u0 500 .a .a .r bf bt bt], [.maxnbr 43298 .a .b .b bf bf bf,
.degu_lb 1216 .a .b .b bf bt bf 157 500,
.light_uv 36510 .a .b .b bf bt bf,
.pair_u0 58294 .a .b .b bf bt bf,
.degu_lb 728 .a .b .r bf bf bf 157 500,
.pair_u0 227801 .a .b .r bf bf bf,
.maxnbr 110529 .a .b .r bf bf bf,
.pair_u0 140537 .a .b .r bf bf bt,
.maxnbr 285055 .a .b .r bf bf bt,
.degu_lb 1366 .a .b .r bf bt bf 157 500,
.pair_u0 129060 .a .b .r bf bt bf,
.maxnbr 46752 .a .b .r bf bt bf,
.degu_lb 564 .a .b .r bf bt bt 157 500,
.pair_u0 3511 .a .b .r bf bt bt,
.maxnbr 283925 .a .b .r bf bt bt], [.degu_lb 1133 .a .b .b bt bt bf 157 500,
.light_uv 41248 .a .b .b bt bt bf,
.pair_u0 36645 .a .b .b bt bt bf,
.degu_lb 1190 .a .b .r bt bf bf 157 500,
.pair_u0 87263 .a .b .r bt bf bf,
.maxnbr 387771 .a .b .r bt bf bf,
.degu_lb 462 .a .b .r bt bf bt 157 500,
.maxnbr 562297 .a .b .r bt bf bt,
.degu_lb 2270 .a .b .r bt bt bf 157 500,
.pair_u0 150520 .a .b .r bt bt bf], [.degu_lb 638 .a .r .r bf bf bf 157 500,
.light_uv 7632 .a .r .r bf bf bf,
.pair_u0 160427 .a .r .r bf bf bf,
.pair_u0 136381 .a .r .r bf bf bt,
.maxnbr 48091 .a .r .r bf bf bt,
.degu_lb 3001 .a .r .r bf bt bf 157 500,
.pair_u0 197857 .a .r .r bf bt bf,
.maxnbr 342554 .a .r .r bf bt bf,
.degu_lb 1819 .a .r .r bf bt bt 157 500,
.pair_u0 136764 .a .r .r bf bt bt,
.maxnbr 464740 .a .r .r bf bt bt], [.pair_01 6962 .a .r .b bt bf bt,
.degu_lb 2888 .a .r .r bt bt bf 157 500,
.pair_u0 208707 .a .r .r bt bt bf], [], [], [.degu_ub 3954 .b .b .b bf bf bf 3 8,
.light_uv 58927 .b .b .r bf bf bf,
.light_uv 60376 .b .b .r bf bf bt,
.light_uv 8411 .b .b .r bf bt bt], [.light_uv 72653 .b .r .r bf bf bf,
.degu_lb 218 .b .r .r bf bf bt 157 500,
.light_uv 28920 .b .r .r bf bf bt,
.degu_lb 977 .b .r .r bf bt bf 157 500,
.light_uv 72653 .b .r .r bf bt bf,
.degu_lb 1568 .b .r .r bf bt bt 157 500], [.degu_lb 977 .b .r .r bt bt bf 157 500], [.pair_u0 500 .r .a .a bf bf bf,
.pair_u0 500 .r .a .a bf bt bf,
.maxdeg0 13925 .r .a .b bf bt bf,
.maxdeg0 13925 .r .a .b bf bt bt,
.pair_u0 21834 .r .a .r bf bf bf,
.pair_u0 21834 .r .a .r bf bf bt,
.pair_u0 21592 .r .a .r bf bt bf,
.pair_u0 37050 .r .a .r bf bt bt], [.pair_u0 6962 .r .a .b bt bf bf,
.pair_u0 6962 .r .a .b bt bf bt,
.pair_u0 15216 .r .a .r bt bt bf], [.pair_u0 94517 .r .b .b bf bf bf,
.pair_u0 171049 .r .b .b bf bt bf,
.maxdeg0 22045 .r .b .b bf bt bf,
.pair_u0 8495 .r .b .r bf bf bf,
.pair_u0 8495 .r .b .r bf bf bt], [.pair_u0 69570 .r .b .b bt bt bf,
.maxdeg0 35969 .r .b .b bt bt bf,
.maxdeg0 16991 .r .b .r bt bf bf,
.maxdeg0 16991 .r .b .r bt bf bt], [.light_uv 13725 .r .r .r bf bf bf,
.pair_u0 16246 .r .r .r bf bf bf,
.degu_lb 886 .r .r .r bf bf bt 157 500,
.light_uv 40990 .r .r .r bf bf bt,
.pair_u0 16246 .r .r .r bf bf bt,
.pair_u0 788 .r .r .r bf bt bf,
.degu_lb 1929 .r .r .r bf bt bt 157 500,
.light_uv 48654 .r .r .r bf bt bt,
.pair_u0 16246 .r .r .r bf bt bt], [.pair_01 15529 .r .r .r bt bf bf,
.pair_01 15601 .r .r .r bt bf bt]⟩,
  sosAny := [],
  sosC0 := ⟨[], [], []⟩,
  sosPair := ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩
}
private abbrev cert_C1_lin : List LinItem := cert_C1_b.allLin
private abbrev cert_C1_sos : List SosItem := cert_C1_b.allSos
private theorem cert_C1_bok : cert_C1_b.ok = true := by decide +kernel
private theorem cert_C1_valid : certValid cert_C1_cfg cert_C1_lin cert_C1_sos = true := by decide +kernel
private theorem cert_C1_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C1_b) orb)) = true := by decide +kernel
private theorem cert_C1_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C1_b) orb)) = true := by decide +kernel
private theorem cert_C1_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C1_lin cert_C1_sos) g)) = true := allCanons_neg_of_buckets cert_C1_b cert_C1_bok (allCanonOrbits_all_of_2 _ cert_C1_n0 cert_C1_n1)

/-- Certificate `C2` (`C2_glob_Delta_5_16`, mode `max_deg_max_nbr`, max_val = `-1925904647040`). -/
private abbrev cert_C2_cfg : CertCfg := ⟨true, false, false, 934, 10000, 1, 8, 0, 1, 0, 1, 1, 1, 157, 500, 5, 16, 157, 500⟩
private def cert_C2_b : CertBuckets := {
  linAny := [.fcut_1AB_wR 24352077490834,
.fcut_10R_A 71378167346961,
.cut1v_u 59930533501503],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.degu_lb 15046130066 .a .a .a bf bf bf 5 16,
.light_uv 245753457756 .a .a .a bf bf bf,
.degu_lb 5 .a .a .b bf bf bf 5 16,
.pair_u0 87 .a .a .b bf bf bf,
.maxnbr 239240657843773 .a .a .b bf bf bf,
.pair_u0 61 .a .a .b bf bf bt,
.maxnbr 239240657843852 .a .a .b bf bf bt,
.maxnbr 46 .a .a .b bf bt bt,
.pair_u0 491506915548 .a .a .r bf bt bf,
.maxnbr 3816589889855331 .a .a .r bf bt bf,
.pair_u0 491506915544 .a .a .r bf bt bt,
.maxnbr 3816589889855364 .a .a .r bf bt bt], [.maxnbr 3160192437425743 .a .b .b bf bf bf,
.degu_lb 588321333258006 .a .b .b bf bt bf 5 16,
.maxnbr 6429130628416925 .a .b .b bf bt bf,
.degu_lb 415149899371739 .a .b .r bf bf bf 5 16,
.pair_u0 3427443149928022 .a .b .r bf bf bf,
.maxnbr 2269158697004130 .a .b .r bf bf bf,
.pair_u0 2090153370257934 .a .b .r bf bf bt,
.maxnbr 6209870213428822 .a .b .r bf bf bt,
.degu_lb 511390214181416 .a .b .r bf bt bf 5 16,
.pair_u0 2731598429084484 .a .b .r bf bt bf,
.maxnbr 1274560013560406 .a .b .r bf bt bf,
.maxnbr 6532091375400309 .a .b .r bf bt bt], [.degu_lb 566572182544918 .a .b .b bt bt bf 5 16,
.maxnbr 3268938190991173 .a .b .b bt bt bf,
.degu_lb 712407535858116 .a .b .r bt bf bf 5 16,
.pair_u0 1337289779669920 .a .b .r bt bf bf,
.maxnbr 6558211191085779 .a .b .r bt bf bf,
.degu_lb 297257636486373 .a .b .r bt bf bt 5 16,
.maxnbr 10498922707510484 .a .b .r bt bf bt,
.degu_lb 1253773261573542 .a .b .r bt bt bf 5 16,
.pair_u0 1326426354405046 .a .b .r bt bt bf,
.maxnbr 4193649916483856 .a .b .r bt bt bf], [.degu_lb 414866373369318 .a .r .r bf bf bf 5 16,
.pair_u0 3308793998240844 .a .r .r bf bf bf,
.maxnbr 36373320603372 .a .r .r bf bf bf,
.degu_lb 118805376570990 .a .r .r bf bf bt 5 16,
.light_uv 299299426208120 .a .r .r bf bf bt,
.pair_u0 3960046637084711 .a .r .r bf bf bt,
.degu_lb 1938726299586150 .a .r .r bf bt bf 5 16,
.pair_u0 4516571200958789 .a .r .r bf bt bf,
.maxnbr 3258454698279246 .a .r .r bf bt bf,
.degu_lb 1416379164880914 .a .r .r bf bt bt 5 16,
.pair_u0 6552808622335192 .a .r .r bf bt bt,
.maxnbr 452111812610771 .a .r .r bf bt bt], [.pair_01 102832748164154 .a .r .b bt bf bt,
.degu_lb 1990734487835680 .a .r .r bt bt bf 5 16,
.pair_u0 1892758498296692 .a .r .r bt bt bf,
.maxnbr 1852118786518371 .a .r .r bt bt bf], [], [.pair_u0 32 .b .a .a bt bt bf], [.degu_ub 5841422083002 .b .b .b bf bf bf 157 500,
.light_uv 677461379052273 .b .b .b bf bf bf,
.light_uv 1740347763459186 .b .b .r bf bf bf,
.light_uv 3470939896002838 .b .b .r bf bf bt,
.light_uv 1496776680367875 .b .b .r bf bt bt], [.light_uv 1368762666554894 .b .r .r bf bf bf,
.degu_lb 386513111478670 .b .r .r bf bf bt 5 16,
.light_uv 825595062113780 .b .r .r bf bf bt,
.degu_lb 616952409242108 .b .r .r bf bt bf 5 16,
.light_uv 1368762666554994 .b .r .r bf bt bf,
.degu_lb 1459814929455319 .b .r .r bf bt bt 5 16,
.light_uv 500124690129969 .b .r .r bf bt bt], [.pair_01 23 .b .r .a bt bf bf,
.pair_01 57 .b .r .b bt bf bt,
.degu_lb 616952409242034 .b .r .r bt bt bf 5 16,
.Rv0 6 .b .r bt], [.pair_u0 491506915575 .r .a .a bf bf bf,
.pair_u0 491506915543 .r .a .a bf bt bf,
.pair_u0 661215934389047 .r .a .b bf bf bf,
.pair_u0 28149955846912 .r .a .b bf bf bt,
.pair_u0 633065978542331 .r .a .b bf bt bf,
.maxdeg0 205665496328322 .r .a .b bf bt bf,
.maxdeg0 205665496328319 .r .a .b bf bt bt,
.pair_u0 633065978542185 .r .a .r bf bf bf,
.pair_u0 316379393359932 .r .a .r bf bt bf], [.pair_u0 104 .r .a .b bt bf bf], [.pair_u0 1104350669291592 .r .b .b bf bf bf,
.pair_u0 1411120371175264 .r .b .b bf bt bf,
.maxdeg0 1857127342838816 .r .b .b bf bt bf,
.pair_u0 344836541029201 .r .b .r bf bf bf,
.pair_u0 344836541029372 .r .b .r bf bf bt,
.pair_u0 102832748164292 .r .b .r bf bt bt], [.pair_u0 334919657730754 .r .b .b bt bt bf,
.maxdeg0 1800827431144079 .r .b .b bt bt bf,
.pair_u0 194 .r .b .r bt bf bf,
.maxdeg0 484007585729428 .r .b .r bt bf bf,
.maxdeg0 484007585729740 .r .b .r bt bf bt], [.pair_01 70 .r .r .b bf bt bt,
.light_uv 305876282147981 .r .r .r bf bf bf,
.pair_u0 316686585182185 .r .r .r bf bf bf,
.degu_lb 472328676656300 .r .r .r bf bf bt 5 16,
.light_uv 233058080905695 .r .r .r bf bf bt,
.pair_u0 316686585182185 .r .r .r bf bf bt,
.degu_lb 1014493650568484 .r .r .r bf bt bt 5 16,
.pair_u0 316686585182186 .r .r .r bf bt bt], [.pair_01 16 .r .r .a bt bf bf,
.pair_01 51416374082152 .r .r .b bt bf bf,
.pair_01 421441031066014 .r .r .r bt bf bf,
.pair_01 526195476949842 .r .r .r bt bf bt]⟩,
  sosAny := [],
  sosC0 := ⟨[], [], []⟩,
  sosPair := ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩
}
private abbrev cert_C2_lin : List LinItem := cert_C2_b.allLin
private abbrev cert_C2_sos : List SosItem := cert_C2_b.allSos
private theorem cert_C2_bok : cert_C2_b.ok = true := by decide +kernel
private theorem cert_C2_valid : certValid cert_C2_cfg cert_C2_lin cert_C2_sos = true := by decide +kernel
private theorem cert_C2_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C2_b) orb)) = true := by decide +kernel
private theorem cert_C2_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C2_b) orb)) = true := by decide +kernel
private theorem cert_C2_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C2_lin cert_C2_sos) g)) = true := allCanons_neg_of_buckets cert_C2_b cert_C2_bok (allCanonOrbits_all_of_2 _ cert_C2_n0 cert_C2_n1)

/-- Certificate `C3` (`C3_glob_duM_41_250`, mode `max_edge`, max_val = `-120320952`). -/
private abbrev cert_C3_cfg : CertCfg := ⟨false, false, false, 934, 10000, 1, 8, 0, 1, 0, 1, 1, 1, 5, 16, 0, 1, 41, 250⟩
private def cert_C3_b : CertBuckets := {
  linAny := [.fcut_1AB_wR 209926681872,
.fcut_10R_B 559513641149,
.cut1v_v 60544393526],
  linC0 := ⟨[], [.hmom 200348920 .b], []⟩,
  linPair := ⟨[.degu_ub 58844957624 .a .a .b bf bf bt 41 250,
.degu_ub 91938118762 .a .a .r bf bf bf 41 250,
.degu_ub 307746428725 .a .a .r bf bf bt 41 250,
.degu_ub 36840378719 .a .a .r bf bt bt 41 250], [.degu_ub 250958130092 .a .b .b bf bf bf 41 250,
.degu_ub 252158493359 .a .b .b bf bt bf 41 250,
.degu_ub 186538847152 .a .b .r bf bf bt 41 250,
.degu_ub 395681395292 .a .b .r bf bt bf 41 250,
.R01 533285495752 .a .b bf], [.degu_ub 147330569308 .a .b .b bt bt bf 41 250,
.degu_ub 260354305 .a .b .r bt bf bf 41 250,
.degu_ub 157487407103 .a .b .r bt bf bt 41 250,
.degu_ub 203277215010 .a .b .r bt bt bf 41 250], [.degu_ub 79142251830 .a .r .r bf bf bf 41 250,
.degu_ub 201858977082 .a .r .r bf bf bt 41 250,
.degu_ub 250639293543 .a .r .r bf bt bf 41 250,
.R01 392076064305 .a .r bf], [.maxe_01 71397712817707 .a .r .a bt bf bt,
.maxe_01 52256492974897 .a .r .b bt bf bt,
.degu_ub 6477889092 .a .r .r bt bt bf 41 250,
.maxe_01 20084991029833 .a .r .r bt bt bf], [.maxe_v0 4166583036774 .b .a .b bf bf bf,
.maxe_v0 67261115865415 .b .a .r bf bf bf,
.maxe_v0 56421379568953 .b .a .r bf bt bf], [.maxe_v0 62483822357731 .b .a .b bt bf bt,
.maxe_v0 27492815160245 .b .a .r bt bf bf,
.maxe_v0 70117123567534 .b .a .r bt bt bf], [.degu_ub 33172613193 .b .b .b bf bf bf 41 250,
.degu_ub 124828863920 .b .b .r bf bf bt 41 250,
.maxe_v0 55654933819430 .b .b .r bf bt bt,
.R01 751756678964 .b .b bf], [.degu_ub 24871582479 .b .r .r bf bf bf 41 250,
.maxe_v0 18447694349402 .b .r .r bf bf bf,
.degu_ub 280657873820 .b .r .r bf bf bt 41 250,
.degu_ub 22035078611 .b .r .r bf bt bf 41 250,
.maxe_v0 15039346265818 .b .r .r bf bt bt,
.R01 482988566287 .b .r bf], [.maxe_01 67627127263681 .b .r .a bt bf bt,
.maxe_01 40837724304081 .b .r .b bt bf bt,
.degu_ub 35178932792 .b .r .r bt bt bf 41 250], [], [], [], [], [.degu_ub 10918911519 .r .r .r bf bf bf 41 250,
.degu_ub 217231565293 .r .r .r bf bf bt 41 250,
.degu_ub 61346644726 .r .r .r bf bt bt 41 250], [.maxe_01 45570289545668 .r .r .a bt bf bt,
.maxe_01 45598735831351 .r .r .r bt bf bf,
.maxe_01 33532702050999 .r .r .r bt bf bt,
.Ru0 34680622467 .r .r bt,
.Rv0 105594370075 .r .r bt]⟩,
  sosAny := [.q0v 262185 (v16 (-231) 678 (-414) (-1000) 526 678 (-414) 433 408 686 (-1000) 526 408 686 (-360) 918),
.q0v 4618656 (v16 30 1000 (-5) (-7) (-11) 1000 (-5) (-6) 4 (-998) (-7) (-11) 4 (-998) 0 1),
.q0w_compB 2181383 (v3 (-1000) 192 196),
.q0v 1010723 (v16 (-371) (-572) (-25) 484 (-1000) (-572) (-25) 142 (-236) (-592) 484 (-1000) (-236) (-592) 478 (-778)),
.q0v 993742 (v16 (-1000) 375 187 38 (-282) 375 187 (-78) (-17) 411 38 (-282) (-17) 411 (-39) 33),
.q0v 3179900 (v16 1000 113 266 (-538) (-822) 113 266 (-189) 8 464 (-538) (-822) 8 464 172 146),
.q0v 3074220 (v16 59 (-479) 104 750 (-470) (-479) 104 814 (-552) (-441) 750 (-470) (-552) (-441) 339 (-1000)),
.q0v 3589984 (v16 (-666) 226 (-774) (-203) (-1000) 226 (-774) 180 182 125 (-203) (-1000) 182 125 91 85),
.q0w_eub 359385 1 8 (v3 (-1000) 205 192)],
  sosC0 := ⟨[.q1w_lightuv 10479929 .a (v6 813 0 (-1000) 139 (-134) 866),
.q1w_lightuv 11454125 .a (v6 (-119) 0 (-711) 384 18 1000),
.q1w_pairv0 18183709 .a (v6 (-244) 0 1000 405 (-257) (-259)),
.q1w_pairv0 777302 .a (v6 1000 0 25 525 (-508) 480),
.q1w_pairu0 4763540 .a (v6 (-854) 0 1000 68 66 (-627)),
.q1w_pairv0 12568587 .a (v6 (-1000) 0 94 104 249 164),
.q1w_dudv 10031888 .a (v6 678 0 864 (-203) (-275) (-1000)),
.q1w_d0 458742 .a 5 16 (v6 479 0 (-1000) 225 (-57) 962),
.q1w_maxeu0 43636177 .a (v6 (-1000) 0 (-125) 263 227 519)], [.q1w_maxev0 7007262 .b (v6 888 0 (-709) 0 1000 629),
.q1w_maxev0 2844120 .b (v6 630 (-1000) 817 0 (-842) (-455)),
.q1w_dudv 23083114 .b (v6 (-995) 4 3 0 (-3) 1000),
.q1w_maxev0 71468746 .b (v6 41 0 523 0 (-596) (-1000)),
.q1w_lightuv 9927315 .b (v6 1000 536 463 0 (-465) (-265)),
.q1w_lightuv 6381567 .b (v6 (-206) 1000 (-301) 0 (-124) 936),
.q1w_pairv0 1152863 .b (v6 (-515) 713 (-279) 0 (-47) 1000),
.q1w_pairv0 537912 .b (v6 1000 488 137 0 (-255) (-441)),
.q1w_maxev0 12389992 .b (v6 (-135) (-738) 411 0 (-1000) (-581))], [.q1w_d0 4403082 .r 5 16 (v6 239 1000 (-213) 518 (-277) 672),
.q1w_pairu0 8704494 .r (v6 223 1000 (-245) 566 (-274) 712),
.q1w_dudv 20796499 .r (v6 (-192) 551 (-330) 374 (-147) 1000),
.q1w_pairv0 12513764 .r (v6 (-1000) (-107) 65 977 (-87) 959),
.q1w_dudv 14372961 .r (v6 122 1000 (-284) 230 (-214) 791)]⟩,
  sosPair := ⟨[.q2v 1906465 .a .a bf (v12 (-91) 0 0 0 (-512) (-44) (-44) (-1000) 248 388 388 (-344)),
.q2v 3552667 .a .a bf (v12 184 0 0 0 139 424 424 115 (-173) (-477) (-477) 1000),
.q2v 2816451 .a .a bf (v12 (-587) 0 0 0 1000 (-51) (-51) 544 103 (-747) (-747) (-603)),
.q2v 846006 .a .a bf (v12 (-1000) 0 0 0 (-300) (-845) (-845) (-114) 554 635 635 (-961)),
.q2v 4300673 .a .a bf (v12 368 0 0 0 (-1000) (-561) (-561) (-47) 74 548 548 389),
.q2v 6900032 .a .a bf (v12 0 0 0 0 0 1000 (-1000) 0 0 722 (-722) 0)], [.q2v 676733 .a .b bf (v12 302 (-556) 0 0 (-407) 0 (-572) 0 433 (-213) (-1000) 516),
.q2v 591330 .a .b bf (v12 213 15 0 0 795 0 (-1) 0 (-202) (-118) (-1000) 179),
.q2v 902393 .a .b bf (v12 197 305 0 0 33 0 1000 0 (-539) 984 556 (-770)),
.q2v 1663050 .a .b bf (v12 (-787) 74 0 0 301 0 (-1000) 0 470 (-640) (-210) (-145)),
.q2v 6405594 .a .b bf (v12 (-120) (-356) 0 0 (-828) 0 (-41) 0 308 (-372) 1000 225),
.q2v 1813451 .a .b bf (v12 460 1000 0 0 (-329) 0 (-66) 0 (-225) 359 31 560)], [.q2v 832138 .a .b bt (v12 (-555) 467 0 0 (-50) 0 608 0 (-65) (-568) (-1000) 0),
.q2v 1031341 .a .b bt (v12 (-1000) 282 0 0 658 0 (-56) 0 175 (-972) (-958) 0),
.q2v 20524578 .a .b bt (v12 166 1000 0 0 351 0 746 0 (-621) 328 (-127) 0),
.q2v 3700154 .a .b bt (v12 (-1000) (-160) 0 0 24 0 38 0 18 938 62 0),
.q2v 1933014 .a .b bt (v12 (-642) 544 0 0 (-531) 0 (-188) 0 402 (-647) (-1000) 0)], [.q2v 985165 .a .r bf (v12 111 350 0 0 160 1000 235 (-115) (-260) 107 (-193) 810),
.q2v 9561389 .a .r bf (v12 3 492 0 0 581 1000 (-23) 593 (-275) 270 (-649) 123),
.q2v 726397 .a .r bf (v12 (-98) 41 0 0 (-284) (-142) 696 (-898) (-282) 418 1000 (-937)),
.q2v 14000335 .a .r bf (v12 279 (-575) 0 0 27 (-674) (-244) 838 165 (-562) 229 (-1000)),
.q2v 2406731 .a .r bf (v12 (-336) 122 0 0 (-86) 428 (-720) 465 387 95 (-1000) 913)], [.q2v 50000 .a .r bt (v12 435 3 0 0 537 589 (-159) 0 (-710) 1000 119 0),
.q2v 2121992 .a .r bt (v12 208 (-168) 0 0 255 (-567) 701 0 78 (-1000) 194 0),
.q2v 18976176 .a .r bt (v12 457 (-397) 0 0 48 (-504) 399 0 175 (-1000) 103 0),
.q2v 99676236 .a .r bt (v12 (-462) 408 0 0 (-582) 209 (-380) 0 13 1000 (-9) 0),
.q2v 26236736 .a .r bt (v12 40 (-176) 0 0 (-361) (-799) 655 0 1 (-678) 1000 0),
.q2v 11575403 .a .r bt (v12 329 1000 0 0 (-475) 109 (-32) 0 (-295) 323 319 0),
.q2v 46414080 .a .r bt (v12 (-511) 502 0 0 132 1000 132 0 (-362) 630 159 0)], [.q2v 9934272 .b .a bf (v12 (-132) 0 5 0 1000 (-5) 0 0 (-142) (-723) (-677) 546)], [], [.q2v 2295572 .b .b bf (v12 (-44) (-101) (-101) 187 (-356) 0 0 0 7 856 856 (-1000)),
.q2v 1531049 .b .b bf (v12 302 (-494) (-494) 347 1000 0 0 0 (-411) (-769) (-769) 625),
.q2v 1243095 .b .b bf (v12 (-61) 830 830 (-1000) 577 0 0 0 (-438) 12 12 787),
.q2v 828677 .b .b bf (v12 339 (-219) (-219) 753 512 0 0 0 (-173) (-878) (-878) 1000)], [.q2v 1846785 .b .r bf (v12 233 (-440) (-405) 556 684 (-165) 0 0 (-25) (-1000) (-25) (-193)),
.q2v 3585278 .b .r bf (v12 99 (-240) (-849) 854 798 (-410) 0 0 106 (-1000) (-537) 392),
.q2v 7604644 .b .r bf (v12 (-69) (-417) (-495) 1000 (-7) (-734) 0 0 390 (-369) (-361) (-134)),
.q2v 5477204 .b .r bf (v12 11 (-671) 35 (-771) (-16) (-349) 0 0 199 (-314) 207 (-1000))], [.q2v 61544800 .b .r bt (v12 604 (-675) 200 0 202 (-769) 0 0 246 (-1000) (-70) 0),
.q2v 7155054 .b .r bt (v12 575 (-65) 1000 0 487 328 0 0 (-464) (-961) 642 0),
.q2v 2671348 .b .r bt (v12 177 (-508) 48 0 (-285) (-1000) 0 0 515 (-305) (-333) 0),
.q2v 29568782 .b .r bt (v12 (-254) (-295) (-1000) 0 172 (-90) 0 0 307 80 (-580) 0)], [], [], [], [], [.q2v 2261613 .r .r bf (v12 0 895 (-895) 0 0 823 (-823) 0 0 1000 (-1000) 0),
.q2v 3262796 .r .r bf (v12 0 (-926) 926 0 0 (-830) 830 0 0 (-1000) 1000 0)], [.q2v 15451947 .r .r bt (v12 0 (-516) 516 0 0 (-1000) 1000 0 0 (-971) 971 0),
.q2v 12422483 .r .r bt (v12 0 (-695) 695 0 0 (-699) 699 0 0 (-1000) 1000 0),
.q2v 1152613 .r .r bt (v12 0 (-558) 558 0 0 (-807) 807 0 0 (-1000) 1000 0),
.q2v 2706094 .r .r bt (v12 0 (-788) 788 0 0 (-127) 127 0 0 (-1000) 1000 0)]⟩
}
private abbrev cert_C3_lin : List LinItem := cert_C3_b.allLin
private abbrev cert_C3_sos : List SosItem := cert_C3_b.allSos
private theorem cert_C3_bok : cert_C3_b.ok = true := by decide +kernel
private theorem cert_C3_valid : certValid cert_C3_cfg cert_C3_lin cert_C3_sos = true := by decide +kernel
private theorem cert_C3_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C3_b) orb)) = true := by decide +kernel
private theorem cert_C3_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C3_b) orb)) = true := by decide +kernel
private theorem cert_C3_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C3_lin cert_C3_sos) g)) = true := allCanons_neg_of_buckets cert_C3_b cert_C3_bok (allCanonOrbits_all_of_2 _ cert_C3_n0 cert_C3_n1)

/-- Certificate `C4` (`C4_glob_eR_47_1000`, mode `max_edge`, max_val = `-146574`). -/
private abbrev cert_C4_cfg : CertCfg := ⟨false, false, false, 934, 10000, 1, 8, 47, 1000, 0, 1, 1, 1, 5, 16, 0, 1, 5, 16⟩
private def cert_C4_b : CertBuckets := {
  linAny := [.fcut_10R_A 7688873,
.fcut_10R_B 11220370],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.du_le_dv 28205980 .a .a .r bf bf bt,
.eR_lb 42692 .a .a bf 47 1000], [.du_le_dv 4177395 .a .b .b bf bf bf,
.du_le_dv 337831788 .a .b .r bf bf bt,
.du_le_dv 116259173 .a .b .r bf bt bt,
.eR_lb 1894184 .a .b bf 47 1000], [.du_le_dv 16877692 .a .b .b bt bt bf], [.R01 22228452 .a .r bf,
.eR_lb 825616 .a .r bf 47 1000], [.maxe_01 3217787326 .a .r .a bt bf bt,
.maxe_01 198564827 .a .r .b bt bf bf,
.maxe_01 2305890743 .a .r .b bt bf bt,
.maxe_01 25176732 .a .r .b bt bt bf,
.eR_lb 456702 .a .r bt 47 1000], [], [], [.du_le_dv 61030147 .b .b .r bf bf bt,
.eR_lb 474530 .b .b bf 47 1000], [.du_le_dv 242696643 .b .r .r bf bt bt,
.R01 15617446 .b .r bf,
.eR_lb 5177 .b .r bf 47 1000], [.maxe_01 2782737087 .b .r .a bt bf bt,
.maxe_01 21785868 .b .r .a bt bt bf,
.maxe_01 3575664075 .b .r .b bt bf bt,
.eR_lb 713505 .b .r bt 47 1000], [.Ru0 3082252 .r .a bf,
.Rv0 4615268 .r .a bf], [], [.Ru0 10470474 .r .b bf,
.Rv0 371278 .r .b bf], [], [.R01 16407 .r .r bf,
.eR_lb 228643 .r .r bf 47 1000], [.maxe_01 388914612 .r .r .a bt bf bf,
.maxe_01 3325036585 .r .r .a bt bf bt,
.maxe_01 111207723 .r .r .b bt bf bf,
.maxe_01 2944491832 .r .r .b bt bf bt,
.maxe_01 3489169005 .r .r .r bt bf bf,
.maxe_01 3969242879 .r .r .r bt bf bt,
.Ru0 50613879 .r .r bt,
.Rv0 91136409 .r .r bt,
.eR_lb 2443919 .r .r bt 47 1000]⟩,
  sosAny := [.q0w_elb 5 934 10000 (v3 60 (-1) (-24)),
.q0v 2223 (v16 60 59 25 (-26) 26 59 25 (-12) (-24) (-57) (-26) 26 (-24) (-57) 15 25),
.q0v 78944 (v16 19 (-3) (-11) 1 4 (-3) (-11) 13 12 (-60) 1 4 12 (-60) 8 (-35)),
.q0v 125645 (v16 (-16) 14 (-13) 18 (-58) 14 (-13) 12 11 (-35) 18 (-58) 11 (-35) 12 (-60)),
.q0w_compA 2635 (v3 (-60) 36 10),
.q0v 4963 (v16 21 46 28 13 (-60) 46 28 21 (-15) 13 13 (-60) (-15) 13 (-15) (-9)),
.q0v 28019 (v16 12 (-7) 1 (-6) (-16) (-7) 1 (-31) 29 (-7) (-6) (-16) 29 (-7) 14 (-60))],
  sosC0 := ⟨[.q1w_pairu0 6034 .a (v6 (-60) 0 (-34) (-11) 30 56),
.q1w_dudv 57746 .a (v6 (-29) 0 (-27) (-60) 43 17),
.q1w_dudv 27115 .a (v6 (-26) 0 37 60 (-32) 14),
.q1w_d0 21891 .a 5 16 (v6 0 0 (-18) 10 (-7) 60),
.q1w_lightuv 19515 .a (v6 (-58) 0 (-13) (-15) 43 (-60)),
.q1w_maxeu0 97057 .a (v6 (-60) 0 (-14) 1 22 60),
.q1w_lightuv 58131 .a (v6 (-60) 0 24 30 21 (-36)),
.q1w_pairu0 42024 .a (v6 8 0 (-9) 28 (-17) 60),
.q1w_pairv0 107365 .a (v6 46 0 47 23 (-29) (-60)),
.q1w_dudv 34606 .a (v6 9 0 38 33 (-34) 60)], [.q1w_lightuv 17878 .b (v6 (-60) (-12) (-31) 0 27 40),
.q1w_maxev0 3757 .b (v6 (-58) 60 19 0 (-9) 21),
.q1w_pairu0 6332 .b (v6 (-13) (-34) (-22) 0 31 (-60)),
.q1w_dudv 133389 .b (v6 (-20) (-15) (-21) 0 12 60),
.q1w_lightuv 14576 .b (v6 (-36) 2 (-60) 0 41 (-27)),
.q1w_dudv 130805 .b (v6 3 26 (-13) 0 (-1) 60),
.q1w_maxev0 372841 .b (v6 21 4 23 0 (-8) (-60)),
.q1w_d0 10965 .b 5 16 (v6 36 (-15) (-13) 0 10 (-60)),
.q1w_lightuv 15902 .b (v6 17 18 60 0 (-38) 13),
.q1w_lightuv 27140 .b (v6 60 33 (-15) 0 (-15) (-3)),
.q1w_pairv0 3204 .b (v6 20 (-6) (-42) 0 26 (-60)),
.q1w_dudv 113439 .b (v6 60 16 10 0 (-17) (-30)),
.q1w_dudv 34892 .b (v6 12 60 (-26) 0 (-2) 50)], [.q1w_dudv 51632 .r (v6 21 60 8 0 (-11) (-17)),
.q1w_dudv 7454 .r (v6 (-60) 4 55 1 (-7) (-46)),
.q1w_lightuv 32521 .r (v6 3 13 (-60) (-60) 14 41),
.q1w_dudv 150531 .r (v6 14 60 (-23) (-10) 4 12),
.q1w_pairu0 138203 .r (v6 (-46) (-20) (-28) (-14) 12 60),
.q1w_pairv0 22396 .r (v6 24 28 (-60) (-56) 10 24),
.q1w_pairv0 5101 .r (v6 24 (-60) (-50) (-16) 21 (-7)),
.q1w_pairv0 77650 .r (v6 60 49 (-20) (-25) (-5) (-38)),
.q1w_dudv 438 .r (v6 15 (-60) (-31) (-22) 23 (-1))]⟩,
  sosPair := ⟨[.q2v 115374 .a .a bf (v12 0 0 0 0 0 (-28) 28 0 0 (-60) 60 0),
.q2v 35865 .a .a bf (v12 54 0 0 0 60 27 27 7 (-55) 45 45 (-16))], [.q2v 62153 .a .b bf (v12 (-5) (-27) 0 0 (-5) 0 (-13) 0 16 (-4) 1 (-60)),
.q2v 48053 .a .b bf (v12 13 17 0 0 4 0 18 0 (-20) 60 44 (-38)),
.q2v 38341 .a .b bf (v12 (-32) 27 0 0 60 0 16 0 (-19) 37 (-52) 25),
.q2v 73342 .a .b bf (v12 (-5) (-12) 0 0 15 0 (-5) 0 16 (-59) (-60) (-16)),
.q2v 2396 .a .b bf (v12 (-12) (-9) 0 0 (-15) 0 (-39) 0 27 (-9) (-25) (-60))], [.q2v 21002 .a .b bt (v12 (-21) 16 0 0 (-19) 0 (-6) 0 3 60 (-33) 0),
.q2v 43229 .a .b bt (v12 (-8) (-19) 0 0 (-47) 0 (-18) 0 32 (-60) (-3) 0),
.q2v 147299 .a .b bt (v12 (-43) (-9) 0 0 (-38) 0 (-39) 0 20 60 25 0),
.q2v 43674 .a .b bt (v12 (-39) 11 0 0 15 0 9 0 (-12) 60 20 0),
.q2v 4563 .a .b bt (v12 (-16) (-24) 0 0 22 0 (-18) 0 (-2) 37 60 0),
.q2v 31143 .a .b bt (v12 (-60) 24 0 0 (-37) 0 6 0 28 (-39) (-35) 0),
.q2v 303950 .a .b bt (v12 0 (-20) 0 0 (-30) 0 4 0 8 (-31) 60 0),
.q2v 96295 .a .b bt (v12 (-30) 7 0 0 (-42) 0 (-23) 0 38 (-27) (-60) 0),
.q2v 69744 .a .b bt (v12 4 (-1) 0 0 7 0 (-18) 0 8 (-60) 32 0)], [.q2v 69946 .a .r bf (v12 11 26 0 0 (-6) 25 14 (-60) (-35) 53 4 (-3)),
.q2v 133676 .a .r bf (v12 13 (-4) 0 0 18 (-3) 18 0 (-3) (-19) (-14) (-60)),
.q2v 11142 .a .r bf (v12 (-11) 21 0 0 (-3) 32 39 (-44) (-28) 60 (-22) (-19)),
.q2v 51175 .a .r bf (v12 (-13) (-13) 0 0 4 (-5) (-1) 6 28 (-60) 40 39)], [.q2v 180286 .a .r bt (v12 (-25) 0 0 0 (-52) (-42) 8 0 2 34 60 0),
.q2v 217654 .a .r bt (v12 (-6) 60 0 0 (-24) 32 17 0 (-33) 34 31 0),
.q2v 500652 .a .r bt (v12 (-27) 38 0 0 (-24) 34 (-22) 0 (-11) 60 (-25) 0),
.q2v 112312 .a .r bt (v12 (-4) 16 0 0 0 (-20) 58 0 16 (-60) (-39) 0),
.q2v 73026 .a .r bt (v12 15 32 0 0 (-27) (-26) 16 0 (-18) (-12) 60 0),
.q2v 11319 .a .r bt (v12 17 (-6) 0 0 (-32) 16 9 0 27 (-47) (-60) 0),
.q2v 15144 .a .r bt (v12 (-20) 16 0 0 (-60) 42 (-7) 0 (-7) 51 (-9) 0)], [], [], [.q2v 59541 .b .b bf (v12 0 38 (-38) 0 0 0 0 0 0 60 (-60) 0),
.q2v 9829 .b .b bf (v12 18 18 18 26 (-21) 0 0 0 16 (-60) (-60) (-6)),
.q2v 18014 .b .b bf (v12 (-29) (-8) (-8) (-4) (-14) 0 0 0 29 (-60) (-60) 0)], [.q2v 17593 .b .r bf (v12 3 5 (-34) (-10) 16 18 0 0 26 (-60) 2 9),
.q2v 51277 .b .r bf (v12 (-19) 60 44 (-36) 25 8 0 0 (-50) 55 7 (-3)),
.q2v 72344 .b .r bf (v12 28 20 (-6) (-20) (-21) (-29) 0 0 15 11 (-52) (-60))], [.q2v 15774 .b .r bt (v12 60 (-26) (-56) 0 16 (-50) 0 0 (-16) 45 47 0),
.q2v 100220 .b .r bt (v12 (-23) (-6) (-22) 0 29 60 0 0 (-27) 31 15 0),
.q2v 288099 .b .r bt (v12 (-33) 52 (-30) 0 (-27) 52 0 0 (-14) 60 (-13) 0),
.q2v 236985 .b .r bt (v12 (-60) (-14) 6 0 (-48) 8 0 0 (-1) 49 59 0),
.q2v 15955 .b .r bt (v12 (-28) (-37) 48 0 (-5) 4 0 0 29 (-40) (-60) 0),
.q2v 95244 .b .r bt (v12 6 18 15 0 60 9 0 0 (-17) (-58) 24 0),
.q2v 62242 .b .r bt (v12 (-26) 28 33 0 (-37) 60 0 0 (-38) 53 57 0),
.q2v 64271 .b .r bt (v12 (-12) 35 (-23) 0 9 1 0 0 (-30) 37 60 0)], [], [], [], [], [.q2v 40480 .r .r bf (v12 (-37) (-20) (-20) (-4) (-28) (-12) (-12) 6 4 34 34 60),
.q2v 648789 .r .r bf (v12 0 27 (-27) 0 0 28 (-28) 0 0 60 (-60) 0),
.q2v 262970 .r .r bf (v12 23 3 3 (-18) 11 (-4) (-4) (-20) 12 (-24) (-24) (-60)),
.q2v 455677 .r .r bf (v12 0 (-31) 31 0 0 (-27) 27 0 0 (-60) 60 0),
.q2v 238299 .r .r bf (v12 24 15 15 (-31) 24 6 6 18 3 (-29) (-29) (-60))], [.q2v 649590 .r .r bt (v12 0 24 (-24) 0 0 32 (-32) 0 0 60 (-60) 0),
.q2v 215990 .r .r bt (v12 4 21 21 0 22 32 32 0 (-60) 16 16 0),
.q2v 55862 .r .r bt (v12 0 40 (-40) 0 0 17 (-17) 0 0 60 (-60) 0)]⟩
}
private abbrev cert_C4_lin : List LinItem := cert_C4_b.allLin
private abbrev cert_C4_sos : List SosItem := cert_C4_b.allSos
private theorem cert_C4_bok : cert_C4_b.ok = true := by decide +kernel
private theorem cert_C4_valid : certValid cert_C4_cfg cert_C4_lin cert_C4_sos = true := by decide +kernel
private theorem cert_C4_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C4_b) orb)) = true := by decide +kernel
private theorem cert_C4_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C4_b) orb)) = true := by decide +kernel
private theorem cert_C4_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C4_lin cert_C4_sos) g)) = true := allCanons_neg_of_buckets cert_C4_b cert_C4_bok (allCanonOrbits_all_of_2 _ cert_C4_n0 cert_C4_n1)

/-- Certificate `C5` (`C5_glob_eAB_3_400`, mode `max_edge`, max_val = `-6000`). -/
private abbrev cert_C5_cfg : CertCfg := ⟨false, false, false, 934, 10000, 1, 8, 0, 1, 0, 1, 3, 400, 5, 16, 0, 1, 5, 16⟩
private def cert_C5_b : CertBuckets := {
  linAny := [.fcut_1AB_wR 1308300],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.maxe_u0 8088153 .a .a .a bf bf bf,
.maxe_u0 27337692 .a .a .b bf bf bt,
.du_le_dv 1355475 .a .a .b bf bf bt,
.maxe_u0 51756561 .a .a .b bf bt bf,
.maxe_u0 103626272 .a .a .b bf bt bt,
.du_le_dv 9146095 .a .a .r bf bt bt,
.e_lb 2799 .a .a bf 934 10000,
.eAB_ub 155651 .a .a bf 3 400], [.maxe_u0 105733391 .a .b .r bf bf bt,
.maxe_u0 117790798 .a .b .r bf bt bt,
.R01 146818 .a .b bf], [.maxe_01 7700643 .a .b .a bt bf bt,
.maxe_01 42866998 .a .b .b bt bf bf,
.maxe_01 66382996 .a .b .b bt bt bf,
.du_le_dv 28963426 .a .b .b bt bt bf,
.maxe_01 22068068 .a .b .r bt bf bt,
.maxe_u0 110450049 .a .b .r bt bf bt,
.maxe_01 2621767 .a .b .r bt bt bf,
.du_le_dv 41607820 .a .b .r bt bt bf,
.e_lb 9247 .a .b bt 934 10000], [.maxe_u0 20652634 .a .r .r bf bt bf,
.maxe_u0 103865184 .a .r .r bf bt bt,
.eAB_ub 408762 .a .r bf 3 400], [.maxe_01 225646 .a .r .a bt bf bf,
.maxe_01 1748249 .a .r .b bt bf bf,
.maxe_01 10831806 .a .r .b bt bf bt,
.maxe_01 83002390 .a .r .r bt bf bf,
.maxe_01 62765214 .a .r .r bt bt bf,
.Ruv 3382395 .a .r bt,
.Rv0 44056 .a .r bt,
.e_lb 2774 .a .r bt 934 10000,
.eAB_ub 139487 .a .r bt 3 400], [.maxe_v0 29042882 .b .a .r bf bt bt], [.maxe_v0 37007323 .b .a .b bt bf bf,
.maxe_v0 15204172 .b .a .b bt bf bt,
.maxe_v0 34270942 .b .a .r bt bf bf,
.Rv0 23992 .b .a bt], [.maxe_v0 20517198 .b .b .r bf bt bt,
.du_le_dv 1621412 .b .b .r bf bt bt,
.R01 204457 .b .b bf,
.e_lb 1968 .b .b bf 934 10000], [.maxe_v0 18142383 .b .r .r bf bf bf,
.maxe_v0 593081 .b .r .r bf bf bt,
.maxe_v0 47402673 .b .r .r bf bt bf,
.Ruv 14391 .b .r bf,
.Ru0 4555 .b .r bf,
.R01 55187 .b .r bf,
.eAB_ub 179444 .b .r bf 3 400], [.maxe_01 19817270 .b .r .a bt bf bf,
.maxe_01 4213076 .b .r .b bt bf bf,
.maxe_01 60654389 .b .r .r bt bf bf,
.maxe_01 59618424 .b .r .r bt bf bt,
.maxe_01 40218932 .b .r .r bt bt bf,
.maxe_v0 6710693 .b .r .r bt bt bf,
.Ruv 195147 .b .r bt,
.Ru0 380306 .b .r bt,
.e_lb 1661 .b .r bt 934 10000,
.eAB_ub 274016 .b .r bt 3 400], [], [.Ru0 133851 .r .a bt,
.Rv0 208886 .r .a bt], [.Ru0 204455 .r .b bf], [], [.Ruv 54357 .r .r bf,
.eAB_ub 211921 .r .r bf 3 400], [.maxe_01 28234030 .r .r .a bt bf bt,
.maxe_01 164687 .r .r .b bt bf bf,
.maxe_01 43909604 .r .r .r bt bf bf,
.maxe_01 81751028 .r .r .r bt bf bt,
.Rv0 228410 .r .r bt,
.eAB_ub 674800 .r .r bt 3 400]⟩,
  sosAny := [.q0w_compA 484 (v3 25 (-3) (-7)),
.q0w_elb 5 934 10000 (v3 25 (-10) 0),
.q0v 6063 (v16 7 6 3 8 17 6 3 12 (-12) 11 8 17 (-12) 11 (-2) (-25)),
.q0v 4712 (v16 4 (-9) 23 25 8 (-9) 23 16 (-21) (-8) 25 8 (-21) (-8) 2 (-24)),
.q0v 52863 (v16 (-25) (-4) (-4) 10 (-1) (-4) (-4) (-1) (-5) 1 10 (-1) (-5) 1 (-3) 18),
.q0v 15966 (v16 (-18) 9 (-17) 0 1 9 (-17) 12 (-2) (-9) 0 1 (-2) (-9) 7 (-25)),
.q0v 22080 (v16 8 (-3) (-2) 7 (-25) (-3) (-2) (-3) 2 (-14) 7 (-25) 2 (-14) 2 2),
.q0w_VNau 8018 (v3 (-25) 10 4),
.q0v 17181 (v16 19 13 10 (-3) (-25) 13 10 (-3) (-4) (-23) (-3) (-25) (-4) (-23) 13 (-24))],
  sosC0 := ⟨[.q1w_maxeu0 285 .a (v6 23 0 25 0 (-16) (-16)),
.q1w_lightuv 68645 .a (v6 (-1) 0 (-25) (-22) 9 5),
.q1w_dudv 30506 .a (v6 5 0 (-4) 0 (-2) 25),
.q1w_maxeu0 54143 .a (v6 (-20) 0 (-2) (-6) 25 6),
.q1w_lightuv 44094 .a (v6 (-25) 0 2 (-6) 12 (-7)),
.q1w_pairu0 9830 .a (v6 25 0 2 19 (-18) 16),
.q1w_dudv 1064 .a (v6 25 0 (-6) (-4) (-6) 1),
.q1w_dudv 25255 .a (v6 (-4) 0 (-17) 4 1 25),
.q1w_maxeu0 27973 .a (v6 (-5) 0 25 8 (-18) (-19))], [.q1w_maxev0 39944 .b (v6 5 0 25 0 (-23) (-8)),
.q1w_dudv 22962 .b (v6 25 0 (-8) 0 (-3) (-8)),
.q1w_lightuv 49734 .b (v6 (-8) (-25) (-6) 0 10 (-7)),
.q1w_pairu0 24038 .b (v6 25 9 8 0 (-7) (-18)),
.q1w_maxev0 24928 .b (v6 17 (-4) 6 0 0 (-25)),
.q1w_maxev0 13505 .b (v6 (-13) 3 25 0 (-16) (-3)),
.q1w_lightuv 2732 .b (v6 2 (-4) 25 0 (-8) (-9)),
.q1w_maxev0 39950 .b (v6 (-15) (-18) (-4) 0 20 25)], [.q1w_pairv0 1826 .r (v6 25 15 (-23) (-8) (-1) (-2)),
.q1w_dudv 38605 .r (v6 (-3) (-3) 11 10 (-1) (-25)),
.q1w_lightuv 6484 .r (v6 7 25 (-12) 13 (-5) 17),
.q1w_pairv0 8720 .r (v6 14 (-9) (-5) (-25) 6 (-24)),
.q1w_pairv0 1650 .r (v6 25 (-11) (-15) (-12) 2 (-10)),
.q1w_dudv 2474 .r (v6 (-21) 21 7 19 6 (-25))]⟩,
  sosPair := ⟨[.q2v 125687 .a .a bf (v12 0 0 0 0 0 25 (-25) 0 0 25 (-25) 0)], [.q2v 3706 .a .b bf (v12 7 (-17) 0 0 (-2) 0 25 0 (-2) (-15) 17 (-25))], [.q2v 34321 .a .b bt (v12 8 (-18) 0 0 4 0 (-2) 0 5 (-25) 2 0),
.q2v 8483 .a .b bt (v12 (-6) (-21) 0 0 (-2) 0 (-25) 0 7 16 (-4) 0),
.q2v 42525 .a .b bt (v12 9 8 0 0 15 0 (-9) 0 1 (-2) (-25) 0)], [.q2v 1299 .a .r bf (v12 2 1 0 0 (-11) (-2) (-2) (-25) 1 0 4 7)], [.q2v 1169 .a .r bt (v12 (-25) 0 0 0 20 (-8) 0 0 6 (-6) (-11) 0),
.q2v 8715 .a .r bt (v12 13 (-25) 0 0 (-1) (-14) 8 0 3 (-24) 14 0),
.q2v 912 .a .r bt (v12 0 (-10) 0 0 7 23 (-25) 0 0 (-12) 0 0),
.q2v 4186 .a .r bt (v12 (-11) 5 0 0 4 3 (-2) 0 1 (-25) 8 0)], [], [], [.q2v 48814 .b .b bf (v12 0 24 (-24) 0 0 0 0 0 0 25 (-25) 0),
.q2v 434 .b .b bf (v12 9 (-3) (-3) (-8) (-25) 0 0 0 17 (-11) (-11) (-16)),
.q2v 640 .b .b bf (v12 7 (-13) (-13) 15 11 0 0 0 0 (-25) (-25) 21)], [.q2v 34568 .b .r bf (v12 (-7) 1 (-13) 0 (-12) 7 0 0 5 25 (-9) 5),
.q2v 3321 .b .r bf (v12 (-5) (-7) (-4) 25 2 (-2) 0 0 0 (-1) 5 2),
.q2v 50398 .b .r bf (v12 (-3) 11 18 23 (-6) 6 0 0 (-8) 11 12 25)], [.q2v 2335 .b .r bt (v12 (-6) 5 5 0 25 (-14) 0 0 (-7) (-3) 12 0),
.q2v 11925 .b .r bt (v12 2 11 12 0 4 12 0 0 (-14) (-7) 25 0)], [], [], [], [], [.q2v 274 .r .r bf (v12 22 (-5) (-5) (-12) (-5) (-14) (-14) (-2) 3 (-7) (-7) (-25)),
.q2v 59186 .r .r bf (v12 0 24 (-24) 0 0 22 (-22) 0 0 25 (-25) 0)], [.q2v 63694 .r .r bt (v12 0 (-16) 16 0 0 (-25) 25 0 0 (-24) 24 0),
.q2v 776 .r .r bt (v12 25 (-9) (-9) 0 (-24) 10 10 0 1 (-4) (-4) 0),
.q2v 2795 .r .r bt (v12 0 25 (-25) 0 0 (-3) 3 0 0 25 (-25) 0),
.q2v 10188 .r .r bt (v12 9 25 25 0 (-23) 1 1 0 (-7) 13 13 0)]⟩
}
private abbrev cert_C5_lin : List LinItem := cert_C5_b.allLin
private abbrev cert_C5_sos : List SosItem := cert_C5_b.allSos
private theorem cert_C5_bok : cert_C5_b.ok = true := by decide +kernel
private theorem cert_C5_valid : certValid cert_C5_cfg cert_C5_lin cert_C5_sos = true := by decide +kernel
private theorem cert_C5_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C5_b) orb)) = true := by decide +kernel
private theorem cert_C5_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C5_b) orb)) = true := by decide +kernel
private theorem cert_C5_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C5_lin cert_C5_sos) g)) = true := allCanons_neg_of_buckets cert_C5_b cert_C5_bok (allCanonOrbits_all_of_2 _ cert_C5_n0 cert_C5_n1)

/-- Certificate `C6` (`C6_glob_eAB_11_250`, mode `max_edge`, max_val = `-110034`). -/
private abbrev cert_C6_cfg : CertCfg := ⟨false, false, false, 934, 10000, 1, 8, 0, 1, 11, 250, 1, 1, 5, 16, 0, 1, 5, 16⟩
private def cert_C6_b : CertBuckets := {
  linAny := [.fcut_10R_A 1387635,
.fcut_10R_B 5274054],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.light_uv 48348404 .a .a .a bf bf bf,
.du_le_dv 23802413 .a .a .a bf bf bf,
.pair_u0 67569274 .a .a .b bf bf bf,
.light_uv 79448392 .a .a .b bf bf bt,
.du_le_dv 318885575 .a .a .b bf bt bt,
.light_uv 30752084 .a .a .r bf bf bf,
.du_le_dv 50873159 .a .a .r bf bf bf,
.light_uv 228324876 .a .a .r bf bf bt,
.pair_u0 25678624 .a .a .r bf bf bt,
.du_le_dv 87361405 .a .a .r bf bf bt], [.light_uv 70371698 .a .b .b bf bt bf,
.du_le_dv 255822189 .a .b .b bf bt bf,
.maxe_u0 103441702 .a .b .r bf bf bt,
.du_le_dv 193937847 .a .b .r bf bt bf,
.light_uv 151540151 .a .b .r bf bt bt,
.pair_u0 36714109 .a .b .r bf bt bt,
.du_le_dv 177026144 .a .b .r bf bt bt,
.eAB_lb 4056911 .a .b bf 11 250], [.maxe_01 36942596 .a .b .b bt bt bf,
.maxe_01 155232544 .a .b .r bt bf bf,
.pair_01 44145798 .a .b .r bt bf bt,
.maxe_01 205216484 .a .b .r bt bf bt,
.maxe_01 148101482 .a .b .r bt bt bf,
.du_le_dv 304125170 .a .b .r bt bt bf,
.eAB_lb 858377 .a .b bt 11 250], [.light_uv 8342607 .a .r .r bf bf bf,
.light_uv 30028036 .a .r .r bf bf bt,
.pair_u0 159004598 .a .r .r bf bf bt,
.du_le_dv 82436552 .a .r .r bf bf bt,
.light_uv 45066780 .a .r .r bf bt bt,
.pair_u0 335936118 .a .r .r bf bt bt], [.maxe_01 45422829 .a .r .b bt bt bf,
.pair_01 74864259 .a .r .r bt bf bf,
.maxe_01 193769449 .a .r .r bt bf bf,
.light_uv 40031439 .a .r .r bt bt bf,
.eAB_lb 2237475 .a .r bt 11 250], [.pair_v0 64409123 .b .a .a bf bf bf,
.pair_v0 216726862 .b .a .b bf bf bf,
.pair_v0 14796245 .b .a .b bf bf bt,
.maxe_v0 292590526 .b .a .r bf bf bf,
.pair_v0 289536606 .b .a .r bf bf bt,
.maxe_v0 271219280 .b .a .r bf bf bt,
.maxe_v0 290729238 .b .a .r bf bt bf,
.pair_v0 378229443 .b .a .r bf bt bt], [.maxe_v0 106734233 .b .a .a bt bt bf,
.pair_v0 291370355 .b .a .b bt bf bf,
.maxe_v0 241623386 .b .a .r bt bf bf,
.maxe_v0 910645118 .b .a .r bt bf bt,
.pair_v0 53875700 .b .a .r bt bt bf], [.light_uv 201313661 .b .b .r bf bf bt,
.pair_v0 89931571 .b .b .r bf bf bt,
.du_le_dv 78639154 .b .b .r bf bf bt,
.light_uv 42400469 .b .b .r bf bt bt,
.pair_v0 33600715 .b .b .r bf bt bt], [.pair_v0 16839745 .b .r .r bf bf bf,
.maxe_v0 164095277 .b .r .r bf bf bf,
.light_uv 5337763 .b .r .r bf bf bt,
.pair_v0 460573749 .b .r .r bf bf bt,
.du_le_dv 339938752 .b .r .r bf bf bt,
.maxe_v0 196553141 .b .r .r bf bt bf,
.pair_v0 613337765 .b .r .r bf bt bt,
.maxe_v0 261331692 .b .r .r bf bt bt,
.du_le_dv 346289535 .b .r .r bf bt bt], [.maxe_01 30529900 .b .r .a bt bf bf,
.pair_01 7332539 .b .r .b bt bf bt,
.maxe_01 353810415 .b .r .r bt bf bf,
.maxe_01 46715635 .b .r .r bt bt bf,
.maxe_v0 92578087 .b .r .r bt bt bf,
.eAB_lb 1677455 .b .r bt 11 250], [], [.Ru0 6076862 .r .a bt,
.Rv0 3620652 .r .a bt], [], [.pair_v0 40108188 .r .b .b bt bt bf,
.Ru0 5456620 .r .b bt,
.Rv0 5195325 .r .b bt], [.Ru0 2553829 .r .r bf,
.Rv0 1787756 .r .r bf,
.eAB_lb 2134398 .r .r bf 11 250], [.pair_01 12190029 .r .r .b bt bf bt,
.pair_01 118053417 .r .r .r bt bf bf,
.maxe_01 19627124 .r .r .r bt bf bf,
.Ru0 25207562 .r .r bt,
.Rv0 18684800 .r .r bt,
.eAB_lb 5894604 .r .r bt 11 250]⟩,
  sosAny := [.q0w_eub 13353 1 8 (v3 12 25 (-25)),
.q0v 44031 (v16 25 10 (-10) 3 22 10 (-10) (-4) (-12) 10 3 22 (-12) 10 12 (-17)),
.q0v 194156 (v16 25 (-9) 4 3 1 (-9) 4 (-5) (-7) (-10) 3 1 (-7) (-10) (-10) 18),
.q0v 232064 (v16 2 14 6 (-11) 1 14 6 12 (-4) 17 (-11) 1 (-4) 17 (-10) 25),
.q0v 91083 (v16 (-5) (-2) 19 1 5 (-2) 19 (-25) (-2) 7 1 5 (-2) 7 1 (-2)),
.q0w_elb 5 934 10000 (v3 (-25) 4 10)],
  sosC0 := ⟨[.q1w_lightuv 272924 .a (v6 (-2) 0 (-25) 0 1 21),
.q1w_dudv 463947 .a (v6 (-7) 0 2 25 (-9) 2),
.q1w_maxeu0 231426 .a (v6 (-20) 0 6 (-1) 25 (-10)),
.q1w_maxeu0 483003 .a (v6 (-19) 0 9 8 (-7) 25),
.q1w_lightuv 89706 .a (v6 25 0 0 0 (-3) (-23)),
.q1w_pairv0 7644 .a (v6 (-16) 0 (-20) 19 8 (-25))], [.q1w_lightuv 49980 .b (v6 1 0 24 0 (-25) 2),
.q1w_lightuv 112045 .b (v6 (-25) 0 25 0 (-1) 14),
.q1w_pairu0 19295 .b (v6 (-24) 15 (-8) 0 7 (-25)),
.q1w_pairv0 303433 .b (v6 (-8) 0 7 0 3 (-25)),
.q1w_maxev0 107332 .b (v6 1 0 (-19) 0 25 (-6))], [.q1w_pairv0 57722 .r (v6 3 (-25) 3 7 0 (-2)),
.q1w_lightuv 222218 .r (v6 (-12) 18 25 0 1 (-3)),
.q1w_pairv0 121815 .r (v6 12 25 (-17) (-11) 1 1)]⟩,
  sosPair := ⟨[.q2v 100853 .a .a bf (v12 0 0 0 0 0 25 (-25) 0 0 (-20) 20 0)], [], [.q2v 36016 .a .b bt (v12 (-24) 7 0 0 (-25) 0 9 0 16 (-24) (-25) 0),
.q2v 285241 .a .b bt (v12 (-4) 25 0 0 (-6) 0 (-11) 0 (-6) (-4) 14 0)], [.q2v 5060 .a .r bf (v12 3 (-8) 0 0 19 3 (-1) (-5) 0 (-1) (-25) 3),
.q2v 2795 .a .r bf (v12 3 25 0 0 3 2 (-7) 10 (-18) 25 (-7) 1)], [.q2v 78767 .a .r bt (v12 (-5) (-1) 0 0 (-20) (-8) 10 0 25 (-21) (-17) 0),
.q2v 75700 .a .r bt (v12 (-25) (-1) 0 0 10 (-3) 11 0 1 21 (-21) 0),
.q2v 158784 .a .r bt (v12 (-1) (-25) 0 0 10 (-3) (-1) 0 4 (-1) 2 0),
.q2v 240938 .a .r bt (v12 (-4) 3 0 0 16 21 (-17) 0 9 13 (-25) 0)], [], [], [.q2v 260024 .b .b bf (v12 0 7 (-7) 0 0 0 0 0 0 25 (-25) 0),
.q2v 7677 .b .b bf (v12 0 (-25) 25 0 0 0 0 0 0 21 (-21) 0)], [.q2v 29865 .b .r bf (v12 (-25) (-23) 1 3 5 13 0 0 (-4) (-3) 24 14)], [.q2v 196584 .b .r bt (v12 13 8 5 0 11 8 0 0 (-20) 10 25 0),
.q2v 746002 .b .r bt (v12 (-6) (-2) (-18) 0 1 8 0 0 1 25 (-5) 0),
.q2v 4973 .b .r bt (v12 5 (-25) 10 0 (-7) (-3) 0 0 8 (-15) (-19) 0)], [], [], [], [], [.q2v 405904 .r .r bf (v12 0 0 0 0 0 (-2) 2 0 0 (-25) 25 0),
.q2v 8066 .r .r bf (v12 (-2) (-14) (-14) 8 4 (-4) (-4) 4 (-17) 11 11 25),
.q2v 774075 .r .r bf (v12 0 13 (-13) 0 0 14 (-14) 0 0 25 (-25) 0)], [.q2v 375035 .r .r bt (v12 0 0 0 0 0 0 0 0 0 25 (-25) 0),
.q2v 247597 .r .r bt (v12 4 3 3 0 3 2 2 0 (-25) 9 9 0),
.q2v 73600 .r .r bt (v12 0 (-22) 22 0 0 5 (-5) 0 0 (-25) 25 0)]⟩
}
private abbrev cert_C6_lin : List LinItem := cert_C6_b.allLin
private abbrev cert_C6_sos : List SosItem := cert_C6_b.allSos
private theorem cert_C6_bok : cert_C6_b.ok = true := by decide +kernel
private theorem cert_C6_valid : certValid cert_C6_cfg cert_C6_lin cert_C6_sos = true := by decide +kernel
private theorem cert_C6_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C6_b) orb)) = true := by decide +kernel
private theorem cert_C6_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C6_b) orb)) = true := by decide +kernel
private theorem cert_C6_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C6_lin cert_C6_sos) g)) = true := allCanons_neg_of_buckets cert_C6_b cert_C6_bok (allCanonOrbits_all_of_2 _ cert_C6_n0 cert_C6_n1)

/-- Certificate `C7` (`C7_tsh_Delta_67_250`, mode `max_deg_max_nbr`, max_val = `-208416`). -/
private abbrev cert_C7_cfg : CertCfg := ⟨true, true, false, 934, 10000, 1, 8, 0, 1, 0, 1, 1, 1, 5, 16, 67, 250, 5, 16⟩
private def cert_C7_b : CertBuckets := {
  linAny := [.fcut_1AB_wR 332809407,
.fcut_10R_A 359297949],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.degu_lb 113306938 .a .a .a bf bf bf 67 250,
.degu_lb 21924102 .a .a .b bf bf bf 67 250,
.degu_lb 224546442 .a .a .b bf bf bt 67 250,
.maxnbr 4003501720 .a .a .b bf bt bf,
.degu_lb 201093088 .a .a .b bf bt bt 67 250,
.degu_lb 234982637 .a .a .r bf bf bf 67 250,
.degu_lb 145973716 .a .a .r bf bf bt 67 250,
.degu_lb 289627353 .a .a .r bf bt bt 67 250,
.maxnbr 38814746205 .a .a .r bf bt bt,
.Ru0 2392514667 .a .a bf,
.Rv01 6756522579 .a .a bf], [.degu_lb 532959435 .a .b .b bf bf bf 67 250,
.degu_lb 428287112 .a .b .b bf bt bf 67 250,
.maxnbr 124295637983 .a .b .b bf bt bf,
.degu_lb 212517560 .a .b .r bf bt bf 67 250,
.maxnbr 50373820805 .a .b .r bf bt bf,
.degu_lb 717194840 .a .b .r bf bt bt 67 250,
.maxnbr 17959278628 .a .b .r bf bt bt,
.Ruv 1924060356 .a .b bf,
.Ru0 1969022261 .a .b bf,
.R01 823568332 .a .b bf], [.degu_lb 278255158 .a .b .b bt bt bf 67 250,
.maxnbr 87555251191 .a .b .b bt bt bf,
.maxnbr 2428932736 .a .b .r bt bf bf,
.degu_lb 840304434 .a .b .r bt bf bt 67 250,
.degu_lb 56013143 .a .b .r bt bt bf 67 250,
.Ru0 1800901531 .a .b bt], [.degu_lb 146767373 .a .r .r bf bf bf 67 250,
.degu_lb 45604863 .a .r .r bf bf bt 67 250,
.maxnbr 35183792875 .a .r .r bf bf bt,
.degu_lb 575221368 .a .r .r bf bt bf 67 250,
.maxnbr 23639154613 .a .r .r bf bt bf,
.maxnbr 196482627982 .a .r .r bf bt bt,
.Ruv 828080027 .a .r bf,
.Ru0 1323960188 .a .r bf,
.Rv01 530273675 .a .r bf], [.degu_lb 211098780 .a .r .r bt bt bf 67 250,
.Ru0 13378181484 .a .r bt], [], [.maxdeg0 3803581930 .b .a .b bt bf bt], [.degu_lb 548984450 .b .b .r bf bf bf 67 250,
.degu_lb 1057972089 .b .b .r bf bf bt 67 250,
.degu_lb 1260410598 .b .b .r bf bt bt 67 250,
.Ru01 9781020977 .b .b bf], [.cb3_u01 168448323850 .b .r .a bf bf bf,
.cb3_u01 326540665160 .b .r .a bf bf bt,
.cb3_u01 107535656366 .b .r .a bf bt bf,
.cb3_u01 7409206597 .b .r .b bf bf bf,
.cb3_u01 83577341721 .b .r .r bf bf bt,
.degu_lb 686244739 .b .r .r bf bt bf 67 250,
.degu_lb 1051559915 .b .r .r bf bt bt 67 250,
.cb3_u01 454818716252 .b .r .r bf bt bt,
.Ru01 17719464048 .b .r bf], [.degu_lb 678351614 .b .r .r bt bt bf 67 250,
.Ruv 9499901488 .b .r bt], [], [], [], [], [.cb3_u01 143524794193 .r .r .a bf bf bf,
.cb3_u01 461559427682 .r .r .a bf bf bt,
.degu_lb 150458447 .r .r .r bf bf bf 67 250,
.degu_lb 1593733488 .r .r .r bf bf bt 67 250,
.degu_lb 1022320270 .r .r .r bf bt bt 67 250,
.cb3_u01 102527823269 .r .r .r bf bt bt,
.Ru01 15121906589 .r .r bf,
.Rv01 20366286 .r .r bf], [.Ruv 123946643 .r .r bt]⟩,
  sosAny := [.q0w_compR 433114 (v3 0 (-60) 6),
.q0v 390355 (v16 41 (-18) 44 (-60) 35 (-18) 44 19 1 (-12) (-60) 35 1 (-12) 38 (-45)),
.q0w_compR 250000 (v3 (-44) 60 (-41)),
.q0w_compB 852760 (v3 (-60) 46 13),
.q0v 1770457 (v16 (-4) (-4) 13 (-27) 18 (-4) 13 (-23) 58 (-60) (-27) 18 58 (-60) (-5) 4),
.q0w_VNau 6071006 (v3 (-60) 27 20),
.q0w_VNav 4968372 (v3 (-60) 34 18)],
  sosC0 := ⟨[.q1w_lightuv 11133892 .a (v6 0 0 60 1 0 (-60)),
.q1w_maxnbr 28830096 .a (v6 (-25) 0 60 18 (-22) (-26)),
.q1w_maxnbr 7099318 .a (v6 (-1) 0 (-25) (-60) 47 3),
.q1w_maxnbr 6632610 .a (v6 (-60) 0 (-5) 3 54 23)], [.q1w_d0 657515 .b 5 16 (v6 52 60 (-47) 0 (-17) 14),
.q1w_lightuv 3535402 .b (v6 (-39) (-22) (-60) 0 35 49),
.q1w_lightuv 20158734 .b (v6 27 42 (-4) 0 (-36) 60),
.q1w_pairu0 66680990 .b (v6 (-8) 8 (-4) 0 (-14) 60)], [.q1w_pairu0 4097259 .r (v6 14 46 4 58 (-31) 60),
.q1w_maxdeg 2819468 .r (v6 (-41) 54 60 (-12) (-2) (-37)),
.q1w_pairu0 8717147 .r (v6 (-36) (-57) 53 (-60) 24 (-59)),
.q1w_maxdeg 13180998 .r (v6 37 1 (-60) 29 (-5) 26),
.q1w_lightuv 5639590 .r (v6 16 41 28 60 (-33) 26),
.q1w_lightuv 3851291 .r (v6 (-19) 13 (-38) (-8) 8 60),
.q1w_pairu0 8919516 .r (v6 (-24) 13 50 60 (-19) 28),
.q1w_pairu0 16262891 .r (v6 31 60 (-54) 23 (-14) 35),
.q1w_lightuv 21167600 .r (v6 50 60 (-19) 0 (-24) (-2)),
.q1w_pairu0 13514766 .r (v6 12 40 (-36) 19 (-13) 60),
.q1w_pairu0 1295139 .r (v6 (-60) (-44) 14 45 17 40),
.q1w_maxdeg 5215965 .r (v6 60 10 (-8) 49 (-34) 20)]⟩,
  sosPair := ⟨[], [.q2v 18124329 .a .b bf (v12 (-10) 25 0 0 (-31) 0 20 0 (-4) 52 40 (-60)),
.q2v 65523371 .a .b bf (v12 16 27 0 0 2 0 (-42) 0 3 31 (-60) (-19)),
.q2v 8616703 .a .b bf (v12 (-20) 7 0 0 5 0 38 0 (-13) 18 60 (-50)),
.q2v 16975699 .a .b bf (v12 6 (-11) 0 0 23 0 (-2) 0 (-4) (-4) (-48) 60)], [.q2v 35569922 .a .b bt (v12 2 2 0 0 (-60) 0 (-2) 0 2 (-7) 58 0),
.q2v 22895330 .a .b bt (v12 31 53 0 0 (-9) 0 (-60) 0 (-15) 47 (-56) 0),
.q2v 2389372 .a .b bt (v12 47 (-5) 0 0 4 0 28 0 (-8) (-60) 3 0),
.q2v 16320400 .a .b bt (v12 19 11 0 0 (-15) 0 (-4) 0 (-24) 60 (-11) 0),
.q2v 9919641 .a .b bt (v12 10 26 0 0 (-4) 0 34 0 (-58) 60 32 0),
.q2v 9642948 .a .b bt (v12 (-24) 8 0 0 (-30) 0 (-60) 0 19 56 (-11) 0),
.q2v 2846411 .a .b bt (v12 18 (-34) 0 0 18 0 (-34) 0 44 (-60) (-35) 0)], [.q2v 33876083 .a .r bf (v12 (-28) 44 0 0 2 7 (-21) 42 1 60 (-28) 60),
.q2v 24956188 .a .r bf (v12 12 60 0 0 (-20) 10 (-21) 58 (-23) 33 (-1) 48),
.q2v 31311924 .a .r bf (v12 (-45) (-1) 0 0 (-8) 15 31 (-1) 4 41 58 (-60))], [.q2v 8651324 .a .r bt (v12 20 32 0 0 5 6 (-46) 0 8 17 (-60) 0),
.q2v 6481213 .a .r bt (v12 12 22 0 0 (-60) (-17) (-15) 0 (-5) 22 21 0),
.q2v 51802780 .a .r bt (v12 (-37) (-49) 0 0 (-7) (-31) 47 0 10 (-14) 60 0)], [], [], [.q2v 5584766 .b .b bf (v12 0 18 (-18) 0 0 0 0 0 0 60 (-60) 0),
.q2v 26177152 .b .b bf (v12 (-3) 11 11 7 (-33) 0 0 0 3 16 16 60),
.q2v 15735583 .b .b bf (v12 (-9) (-17) (-17) 22 (-25) 0 0 0 (-13) 60 60 (-1))], [.q2v 10985239 .b .r bf (v12 24 (-4) 21 (-39) 3 (-22) 0 0 (-2) (-23) 3 (-60)),
.q2v 32484675 .b .r bf (v12 (-2) (-9) (-8) 2 27 (-4) 0 0 15 (-37) (-60) 6),
.q2v 26342761 .b .r bf (v12 8 (-11) 14 (-25) 7 (-17) 0 0 18 (-30) (-60) 18),
.q2v 11122034 .b .r bf (v12 8 1 2 (-9) 20 (-10) 0 0 (-4) (-7) (-5) (-60))], [.q2v 659854 .b .r bt (v12 0 1 (-24) 0 2 (-47) 0 0 18 (-60) 19 0),
.q2v 2167872 .b .r bt (v12 32 (-59) (-12) 0 23 35 0 0 18 (-36) (-60) 0),
.q2v 67502962 .b .r bt (v12 (-2) 0 2 0 (-11) (-60) 0 0 9 (-18) 26 0),
.q2v 68962360 .b .r bt (v12 (-8) (-26) 2 0 18 (-12) 0 0 (-9) (-49) 60 0),
.q2v 1855781 .b .r bt (v12 (-25) 60 (-1) 0 (-24) 28 0 0 (-20) 58 25 0),
.q2v 20104106 .b .r bt (v12 53 6 46 0 (-39) 1 0 0 2 27 (-60) 0),
.q2v 20894543 .b .r bt (v12 (-7) (-2) (-19) 0 37 60 0 0 (-2) 2 (-43) 0)], [], [], [.q2v 27219955 .r .b bf (v12 11 8 0 16 (-15) 0 44 0 (-30) 60 27 30)], [], [.q2v 28827371 .r .r bf (v12 4 17 17 32 (-20) 45 45 44 (-32) 60 60 14),
.q2v 3435582 .r .r bf (v12 0 (-44) 44 0 0 (-49) 49 0 0 (-60) 60 0),
.q2v 5095596 .r .r bf (v12 0 36 (-36) 0 0 59 (-59) 0 0 60 (-60) 0),
.q2v 14669369 .r .r bf (v12 6 25 25 53 (-34) 49 49 (-48) (-14) 10 10 60),
.q2v 9300926 .r .r bf (v12 (-9) 3 3 (-60) 27 (-23) (-23) 18 15 (-37) (-37) (-13))], [.q2v 3140820 .r .r bt (v12 (-50) 60 60 0 (-26) (-19) (-19) 0 (-8) 34 34 0),
.q2v 8116988 .r .r bt (v12 (-7) (-5) (-5) 0 (-37) 60 60 0 (-8) 20 20 0),
.q2v 25950101 .r .r bt (v12 0 52 (-52) 0 0 44 (-44) 0 0 60 (-60) 0),
.q2v 1917251 .r .r bt (v12 0 60 (-60) 0 0 17 (-17) 0 0 21 (-21) 0),
.q2v 5246533 .r .r bt (v12 28 0 0 0 (-60) 50 50 0 (-12) 16 16 0)]⟩
}
private abbrev cert_C7_lin : List LinItem := cert_C7_b.allLin
private abbrev cert_C7_sos : List SosItem := cert_C7_b.allSos
private theorem cert_C7_bok : cert_C7_b.ok = true := by decide +kernel
private theorem cert_C7_valid : certValid cert_C7_cfg cert_C7_lin cert_C7_sos = true := by decide +kernel
private theorem cert_C7_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C7_b) orb)) = true := by decide +kernel
private theorem cert_C7_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C7_b) orb)) = true := by decide +kernel
private theorem cert_C7_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C7_lin cert_C7_sos) g)) = true := allCanons_neg_of_buckets cert_C7_b cert_C7_bok (allCanonOrbits_all_of_2 _ cert_C7_n0 cert_C7_n1)

/-- Certificate `C8` (`C8_tsh_e_23_200`, mode `max_edge`, max_val = `-2967256`). -/
private abbrev cert_C8_cfg : CertCfg := ⟨false, true, false, 23, 200, 1, 8, 0, 1, 0, 1, 1, 1, 67, 250, 0, 1, 67, 250⟩
private def cert_C8_b : CertBuckets := {
  linAny := [],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.cb3_012 3355991965 .a .a .b bf bf bf,
.cb3_v01 355034674 .a .a .b bf bf bt,
.maxe_u0 6086119501 .a .a .b bf bt bt,
.cb3_012 7610315800 .a .a .r bf bf bf,
.du_le_dv 10841368898 .a .a .r bf bf bt,
.maxe_u0 27977991822 .a .a .r bf bt bt,
.Rv01 265053907 .a .a bf,
.e_lb 13802613 .a .a bf 23 200], [.cb3_012 801344672 .a .b .b bf bf bf,
.maxe_u0 7227896994 .a .b .b bf bt bf,
.cb3_012 14315210702 .a .b .r bf bf bf,
.maxe_u0 2650502704 .a .b .r bf bt bf,
.Ruv 20590437 .a .b bf,
.Ru0 141501769 .a .b bf,
.R01 950399691 .a .b bf], [.maxe_01 4110194840 .a .b .a bt bf bt,
.maxe_01 2614266447 .a .b .r bt bf bf,
.du_le_dv 2940546915 .a .b .r bt bf bt,
.e_lb 6938218 .a .b bt 23 200], [.cb3_v01 15993798607 .a .r .a bf bf bt,
.cb3_v01 991537559 .a .r .b bf bf bf,
.cb3_v01 10416810502 .a .r .b bf bf bt,
.cb3_v01 2095032899 .a .r .b bf bt bf,
.cb3_v01 1021536158 .a .r .r bf bf bf,
.cb3_v01 3212699076 .a .r .r bf bt bf,
.cb3_v01 28552997292 .a .r .r bf bt bt,
.maxe_u0 20562318882 .a .r .r bf bt bt,
.du_le_dv 13882703354 .a .r .r bf bt bt,
.Rv01 698753351 .a .r bf], [.maxe_01 6896879513 .a .r .a bt bf bt,
.Ruv 48423070 .a .r bt,
.Ru0 83747916 .a .r bt,
.e_lb 18549095 .a .r bt 23 200], [.maxe_v0 5938451727 .b .a .a bf bt bf,
.maxe_v0 9129855419 .b .a .r bf bf bt,
.Rv0 171154703 .b .a bf], [.maxe_v0 8590138666 .b .a .b bt bf bt,
.maxe_v0 17761265645 .b .a .r bt bf bf,
.maxe_v0 4981248240 .b .a .r bt bf bt], [.cb3_u01 2696459610 .b .b .a bf bf bt,
.maxe_v0 49129185086 .b .b .r bf bt bt,
.Ru01 161694537 .b .b bf,
.e_lb 13105334 .b .b bf 23 200], [.cb3_u01 6779003265 .b .r .a bf bf bf,
.cb3_u01 4766453208 .b .r .a bf bf bt,
.cb3_u01 561422986 .b .r .a bf bt bf,
.cb3_u01 13900441245 .b .r .b bf bf bt,
.cb3_u01 32379359 .b .r .r bf bf bf,
.cb3_u01 2545322701 .b .r .r bf bt bf,
.cb3_u01 26901772566 .b .r .r bf bt bt,
.maxe_v0 28186224584 .b .r .r bf bt bt,
.Ru01 257912266 .b .r bf,
.e_lb 40500459 .b .r bf 23 200], [.e_lb 62798093 .b .r bt 23 200], [], [], [], [], [.cb3_u01 1335406450 .r .r .a bf bf bf,
.cb3_u01 4872653680 .r .r .a bf bf bt,
.cb3_v01 2391760712 .r .r .b bf bf bf,
.cb3_v01 11743083401 .r .r .b bf bf bt,
.cb3_u01 5668805364 .r .r .r bf bf bt,
.cb3_v01 2193263380 .r .r .r bf bf bt,
.cb3_u01 1426019531 .r .r .r bf bt bt,
.cb3_v01 2840003759 .r .r .r bf bt bt,
.Rv01 77330897 .r .r bf], [.maxe_01 15531445513 .r .r .r bt bf bt,
.e_lb 34575562 .r .r bt 23 200]⟩,
  sosAny := [.q0v 916586 (v16 (-1) 20 (-5) (-4) 0 20 (-5) 14 2 (-25) (-4) 0 2 (-25) 1 0),
.q0w_elb 40683 23 200 (v3 (-9) (-11) 25),
.q0w_elb 22174 23 200 (v3 (-25) 3 19),
.q0w_elb 43476 23 200 (v3 (-25) 23 (-14)),
.q0v 2148517 (v16 (-4) (-13) 6 8 (-13) (-13) 6 (-14) 4 (-12) 8 (-13) 4 (-12) 10 (-25)),
.q0v 823232 (v16 11 (-13) (-17) 4 1 (-13) (-17) 25 (-4) (-8) 4 1 (-4) (-8) 1 (-2)),
.q0v 1922365 (v16 20 7 (-8) (-1) 16 7 (-8) (-12) (-7) 10 (-1) 16 (-7) 10 (-9) 25),
.q0v 3693315 (v16 (-1) (-1) (-3) 12 (-22) (-1) (-3) 9 (-13) 25 12 (-22) (-13) 25 (-3) 6),
.q0v 8885060 (v16 25 (-15) (-15) (-2) (-5) (-15) (-15) 8 3 (-3) (-2) (-5) 3 (-3) 2 (-6)),
.q0w_compA 335114 (v3 (-25) 22 1),
.q0v 365600 (v16 20 9 6 (-10) (-2) 9 6 (-16) (-5) 24 (-10) (-2) (-5) 24 (-5) 25)],
  sosC0 := ⟨[.q1w_dudv 441330 .a (v6 0 0 (-19) 25 1 (-10)),
.q1w_dudv 2759699 .a (v6 (-8) 0 (-25) (-12) 23 (-3)),
.q1w_maxeu0 29063086 .a (v6 (-2) 0 (-25) 0 16 5),
.q1w_lightuv 1234041 .a (v6 (-4) 0 (-25) (-21) 9 14),
.q1w_dudv 2836513 .a (v6 5 0 (-25) 13 3 7),
.q1w_pairu0 2490826 .a (v6 11 0 23 25 (-18) (-1)),
.q1w_maxeu0 19767924 .a (v6 14 0 (-3) (-7) (-5) (-25)),
.q1w_lightuv 4460413 .a (v6 9 0 9 (-4) (-17) 25),
.q1w_lightuv 32766644 .a (v6 8 0 (-25) (-9) 4 7),
.q1w_maxeu0 1751631 .a (v6 (-25) 0 (-1) (-2) 16 5)], [.q1w_dudv 6143788 .b (v6 (-16) (-25) 10 0 13 (-25)),
.q1w_maxev0 15816538 .b (v6 (-25) 0 0 0 15 0),
.q1w_lightuv 3820765 .b (v6 17 0 (-3) 0 (-15) 25),
.q1w_lightuv 2145323 .b (v6 12 10 24 0 (-25) 12),
.q1w_lightuv 16840159 .b (v6 25 4 (-5) 0 0 (-19)),
.q1w_maxev0 10000 .b (v6 25 0 2 0 (-22) (-16)),
.q1w_lightuv 617650 .b (v6 (-12) 25 1 0 2 (-4)),
.q1w_dudv 2780369 .b (v6 0 14 25 0 (-18) (-11)),
.q1w_dudv 2721240 .b (v6 (-22) 23 (-3) 0 (-2) 25),
.q1w_maxev0 15155085 .b (v6 6 2 23 0 (-16) (-25)),
.q1w_maxev0 9429224 .b (v6 (-25) (-17) 10 0 11 11)], [.q1w_lightuv 2680598 .r (v6 24 (-5) (-25) 1 0 2),
.q1w_lightuv 1390173 .r (v6 6 (-17) 1 (-2) 7 (-25)),
.q1w_d0 23465 .r 67 250 (v6 (-10) (-5) (-7) (-25) 14 (-18)),
.q1w_d0 30717 .r 67 250 (v6 (-25) 5 25 3 0 (-2)),
.q1w_lightuv 1676769 .r (v6 6 (-8) (-12) (-22) 11 (-25)),
.q1w_dudv 8740217 .r (v6 (-2) (-8) 0 25 0 (-21)),
.q1w_d0 26180 .r 67 250 (v6 18 10 (-25) (-14) 5 (-8)),
.q1w_lightuv 3249396 .r (v6 10 0 (-7) 9 (-8) 25),
.q1w_dudv 2692999 .r (v6 (-21) (-2) 21 (-25) 1 (-6)),
.q1w_d0 36747 .r 67 250 (v6 2 (-4) 16 (-22) (-1) (-25)),
.q1w_d0 24242 .r 67 250 (v6 (-25) 10 14 (-9) 3 12),
.q1w_lightuv 2298845 .r (v6 1 (-6) (-17) 14 10 (-25)),
.q1w_d0 45716 .r 67 250 (v6 2 25 2 22 (-9) 10),
.q1w_d0 26562 .r 67 250 (v6 (-25) 6 24 (-11) 0 10),
.q1w_lightuv 1635466 .r (v6 (-11) 25 16 (-23) (-2) 2),
.q1w_dudv 6362809 .r (v6 2 4 (-14) 25 (-1) 11)]⟩,
  sosPair := ⟨[.q2v 4661136 .a .a bf (v12 (-4) 0 0 0 (-25) 14 14 (-16) 19 (-15) (-15) 10),
.q2v 470538 .a .a bf (v12 13 0 0 0 25 (-13) (-13) 2 (-13) 2 2 (-25))], [.q2v 1219324 .a .b bf (v12 12 16 0 0 (-3) 0 (-16) 0 (-5) (-2) (-20) 25)], [.q2v 15034030 .a .b bt (v12 (-20) 7 0 0 (-1) 0 (-3) 0 (-2) 25 (-3) 0),
.q2v 21638775 .a .b bt (v12 (-9) (-6) 0 0 25 0 5 0 1 2 (-18) 0)], [.q2v 9731554 .a .r bf (v12 5 11 0 0 2 (-3) (-15) 25 (-8) 17 (-2) 13),
.q2v 21961286 .a .r bf (v12 5 8 0 0 0 (-1) (-7) 25 (-6) 4 (-1) 11),
.q2v 2858534 .a .r bf (v12 (-4) (-25) 0 0 0 (-5) (-6) 12 13 (-9) (-12) (-2))], [.q2v 3156316 .a .r bt (v12 (-5) 25 0 0 2 (-10) 1 0 2 1 (-10) 0),
.q2v 9289969 .a .r bt (v12 10 4 0 0 (-25) (-20) (-6) 0 (-3) 0 19 0),
.q2v 162645 .a .r bt (v12 25 (-23) 0 0 3 0 7 0 (-16) (-3) 9 0)], [], [], [.q2v 2366202 .b .b bf (v12 (-25) 15 15 (-14) 8 0 0 0 10 (-18) (-18) 2),
.q2v 2003809 .b .b bf (v12 25 (-12) (-12) (-2) 1 0 0 0 (-4) 5 5 (-22))], [.q2v 15117801 .b .r bf (v12 0 4 13 (-25) (-7) (-2) 0 0 1 1 7 (-3)),
.q2v 9554518 .b .r bf (v12 (-1) 3 5 (-25) (-3) (-13) 0 0 8 (-5) (-2) (-14))], [.q2v 791695 .b .r bt (v12 (-25) (-23) (-8) 0 9 11 0 0 (-1) 0 16 0)], [], [], [], [], [.q2v 1053368 .r .r bf (v12 (-11) 17 17 18 8 19 19 25 (-17) 18 18 15),
.q2v 1917435 .r .r bf (v12 (-1) (-2) (-2) 6 8 (-7) (-7) 24 (-6) 13 13 (-25)),
.q2v 852221 .r .r bf (v12 (-11) 11 11 (-25) 7 (-14) (-14) (-14) 9 (-16) (-16) 18),
.q2v 307453 .r .r bf (v12 (-18) 6 6 2 21 (-6) (-6) 25 (-7) 14 14 (-11))], [.q2v 2813486 .r .r bt (v12 (-25) 11 11 0 25 (-12) (-12) 0 0 1 1 0),
.q2v 14667425 .r .r bt (v12 0 10 (-10) 0 0 14 (-14) 0 0 25 (-25) 0)]⟩
}
private abbrev cert_C8_lin : List LinItem := cert_C8_b.allLin
private abbrev cert_C8_sos : List SosItem := cert_C8_b.allSos
private theorem cert_C8_bok : cert_C8_b.ok = true := by decide +kernel
private theorem cert_C8_valid : certValid cert_C8_cfg cert_C8_lin cert_C8_sos = true := by decide +kernel
private theorem cert_C8_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C8_b) orb)) = true := by decide +kernel
private theorem cert_C8_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C8_b) orb)) = true := by decide +kernel
private theorem cert_C8_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C8_lin cert_C8_sos) g)) = true := allCanons_neg_of_buckets cert_C8_b cert_C8_bok (allCanonOrbits_all_of_2 _ cert_C8_n0 cert_C8_n1)

/-- Certificate `C9` (`C9_tsh_eR_43_1000`, mode `max_edge`, max_val = `-543626900`). -/
private abbrev cert_C9_cfg : CertCfg := ⟨false, true, false, 934, 10000, 23, 200, 43, 1000, 0, 1, 1, 1, 67, 250, 0, 1, 67, 250⟩
private def cert_C9_b : CertBuckets := {
  linAny := [],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.du_le_dv 254180748552 .a .a .b bf bf bt,
.eR_lb 1448942533 .a .a bf 43 1000], [.du_le_dv 2173289013758 .a .b .b bf bt bf,
.du_le_dv 6663071585 .a .b .r bf bf bt,
.du_le_dv 4038608358793 .a .b .r bf bt bf,
.R01 11675004372 .a .b bf,
.eR_lb 4175908645 .a .b bf 43 1000], [.du_le_dv 789385821280 .a .b .r bt bt bf], [.R01 28827208827 .a .r bf,
.Rv01 339135928721 .a .r bf], [.maxe_01 7943820678559 .a .r .a bt bf bt,
.maxe_01 1012887201469 .a .r .b bt bf bt,
.maxe_01 733447924637 .a .r .b bt bt bf,
.eR_lb 5540194166 .a .r bt 43 1000], [], [], [.eR_lb 2073977146 .b .b bf 43 1000], [.R01 30463509883 .b .r bf,
.Ru01 256286812222 .b .r bf], [.maxe_01 5426672899066 .b .r .a bt bf bt,
.maxe_01 6600469277002 .b .r .b bt bf bt,
.eR_lb 935215076 .b .r bt 43 1000], [], [], [], [], [.cb3_v01 86752362119 .r .r .a bf bt bt,
.cb3_v01 1122639305959 .r .r .b bf bf bf,
.cb3_v01 1492662968 .r .r .r bf bt bt,
.Ru01 93430694151 .r .r bf,
.Rv01 101547075960 .r .r bf,
.eR_lb 1163324769 .r .r bf 43 1000], [.maxe_01 83201356356 .r .r .a bt bf bf,
.maxe_01 10165188782789 .r .r .a bt bf bt,
.maxe_01 5635092466874 .r .r .b bt bf bt,
.maxe_01 8756288470610 .r .r .r bt bf bf,
.maxe_01 5575986755631 .r .r .r bt bf bt,
.R01 38146968675 .r .r bt,
.eR_lb 3930085841 .r .r bt 43 1000]⟩,
  sosAny := [.q0v 8844123 (v16 (-200) (-61) (-71) 32 176 (-61) (-71) (-4) 25 (-12) 32 176 25 (-12) (-32) 51),
.q0v 4319434 (v16 129 (-136) (-171) 57 (-41) (-136) (-171) 200 (-5) (-73) 57 (-41) (-5) (-73) 4 (-100)),
.q0v 1996755 (v16 92 (-113) 188 (-163) 193 (-113) 188 151 (-124) (-27) (-163) 193 (-124) (-27) 200 (-131)),
.q0v 57340909 (v16 34 15 43 (-10) 30 15 43 (-92) (-40) 200 (-10) 30 (-40) 200 (-21) 90),
.q0v 6405531 (v16 (-6) 67 (-52) (-81) 170 67 (-52) (-55) (-26) 63 (-81) 170 (-26) 63 (-12) 200),
.q0v 1501846 (v16 (-79) (-159) 84 (-45) 46 (-159) 84 89 (-161) 200 (-45) 46 (-161) 200 171 (-98)),
.q0w_compR 216887 (v3 (-155) (-200) 119),
.q0v 1710968 (v16 (-64) 32 44 13 60 32 44 (-41) (-200) 154 13 60 (-200) 154 147 (-87)),
.q0v 1687312 (v16 (-200) 55 74 4 109 55 74 7 21 (-65) 4 109 21 (-65) (-27) 39),
.q0w_elb 3481 934 10000 (v3 (-200) 94 37),
.q0w_eub 63451 23 200 (v3 (-200) (-155) 120),
.q0v 4233866 (v16 200 131 16 (-47) (-93) 131 16 44 63 (-58) (-47) (-93) 63 (-58) (-49) (-14)),
.q0v 23985537 (v16 15 (-10) 19 (-63) 200 (-10) 19 9 (-24) 78 (-63) 200 (-24) 78 (-7) 94),
.q0v 1217394 (v16 26 168 147 (-118) 83 168 147 134 47 (-200) (-118) 83 47 (-200) 57 (-189)),
.q0w_compR 1522583 (v3 (-200) 100 34),
.q0w_elb 500 934 10000 (v3 (-200) 190 3)],
  sosC0 := ⟨[.q1w_dudv 2802064 .a (v6 (-192) 0 (-192) (-53) 200 42),
.q1w_pairv0 110895659 .a (v6 57 0 12 (-28) 15 (-200)),
.q1w_maxeu0 22423535 .a (v6 50 0 (-200) (-112) 20 156),
.q1w_dudv 8552856 .a (v6 116 0 (-96) (-15) 10 200),
.q1w_lightuv 3748394 .a (v6 200 0 153 161 (-147) 20),
.q1w_lightuv 8749829 .a (v6 (-149) 0 50 107 (-6) 200),
.q1w_dudv 25021099 .a (v6 (-61) 0 (-68) (-84) 48 200),
.q1w_lightuv 542890 .a (v6 (-122) 0 (-66) (-33) 107 (-200)),
.q1w_pairu0 12482300 .a (v6 (-4) 0 (-26) 17 (-32) 200),
.q1w_dudv 7876862 .a (v6 (-152) 0 (-200) (-56) 137 (-186)),
.q1w_dudv 6873672 .a (v6 1 0 174 (-30) (-29) (-200))], [.q1w_lightuv 26775248 .b (v6 67 (-23) 123 0 (-26) (-200)),
.q1w_dudv 51493463 .b (v6 26 200 (-51) 0 (-3) 32),
.q1w_dudv 2495420 .b (v6 (-198) 138 25 0 108 (-200)),
.q1w_maxev0 10238494 .b (v6 92 (-200) (-134) 0 44 18),
.q1w_maxev0 46690716 .b (v6 (-200) (-124) 69 0 27 96),
.q1w_dudv 22486084 .b (v6 (-200) (-84) 76 0 27 (-60)),
.q1w_pairu0 9296108 .b (v6 (-200) (-188) (-49) 0 87 60),
.q1w_maxev0 6450336 .b (v6 200 66 50 0 (-47) (-186)),
.q1w_pairv0 11609058 .b (v6 38 46 (-200) 0 50 75),
.q1w_dudv 5933135 .b (v6 200 (-17) (-1) 0 5 (-163)),
.q1w_maxev0 3129912 .b (v6 39 200 171 0 (-79) (-114))], [.q1w_pairv0 3229002 .r (v6 (-200) 151 197 (-154) 1 1),
.q1w_lightuv 326102 .r (v6 (-23) 200 14 (-185) (-3) 18),
.q1w_lightuv 10616909 .r (v6 (-7) 200 (-33) (-3) (-43) 137),
.q1w_dudv 17409922 .r (v6 149 52 51 (-200) 17 (-129)),
.q1w_pairv0 13885531 .r (v6 (-98) 80 200 46 (-38) (-26)),
.q1w_pairv0 77882285 .r (v6 (-99) (-22) (-87) 88 0 200),
.q1w_d0 13454 .r 67 250 (v6 200 (-139) (-132) 50 38 (-169)),
.q1w_d0 219194 .r 67 250 (v6 74 (-66) 86 56 7 (-200)),
.q1w_pairu0 33007404 .r (v6 64 42 7 200 (-63) 60),
.q1w_dudv 29408439 .r (v6 (-21) (-122) (-42) 32 (-47) 200)]⟩,
  sosPair := ⟨[.q2v 15252298 .a .a bf (v12 37 0 0 0 (-27) (-17) (-17) 108 (-78) 200 200 101),
.q2v 7881944 .a .a bf (v12 (-14) 0 0 0 57 (-2) (-2) (-27) (-64) 200 200 46)], [.q2v 11904726 .a .b bf (v12 (-123) 0 0 0 28 0 (-48) 0 31 187 117 (-200)),
.q2v 98095106 .a .b bf (v12 (-30) (-26) 0 0 40 0 (-71) 0 33 (-90) (-200) 67),
.q2v 37375048 .a .b bf (v12 32 33 0 0 (-10) 0 35 0 (-49) 200 114 (-36)),
.q2v 30738855 .a .b bf (v12 15 41 0 0 37 0 54 0 (-12) (-68) (-200) 127),
.q2v 33702220 .a .b bf (v12 (-20) 0 0 0 25 0 44 0 (-38) (-78) 171 200)], [.q2v 16900095 .a .b bt (v12 134 (-14) 0 0 (-77) 0 (-29) 0 13 (-200) 127 0),
.q2v 28106737 .a .b bt (v12 (-12) 102 0 0 (-37) 0 (-153) 0 21 200 (-180) 0),
.q2v 45111954 .a .b bt (v12 21 (-26) 0 0 (-23) 0 (-40) 0 (-53) 124 200 0),
.q2v 35891384 .a .b bt (v12 5 84 0 0 (-198) 0 (-200) 0 67 183 (-149) 0),
.q2v 16921062 .a .b bt (v12 143 0 0 0 28 0 138 0 (-131) 200 79 0),
.q2v 12331089 .a .b bt (v12 (-74) 2 0 0 90 0 (-2) 0 (-72) 200 120 0),
.q2v 4655506 .a .b bt (v12 (-156) (-72) 0 0 (-200) 0 (-90) 0 185 (-166) (-103) 0),
.q2v 23986197 .a .b bt (v12 (-111) (-104) 0 0 (-152) 0 25 0 3 200 197 0)], [.q2v 727065 .a .r bf (v12 6 (-200) 0 0 (-54) (-83) (-97) 15 153 (-200) (-195) 120),
.q2v 23915401 .a .r bf (v12 26 63 0 0 70 24 (-9) (-44) 55 (-200) (-106) 123),
.q2v 12964947 .a .r bf (v12 (-69) (-29) 0 0 (-3) (-26) (-107) (-2) 127 (-99) (-200) 37),
.q2v 40988683 .a .r bf (v12 77 40 0 0 31 117 (-17) 200 (-54) 36 (-88) 30),
.q2v 39530433 .a .r bf (v12 17 64 0 0 32 6 129 28 (-97) 137 67 (-200)),
.q2v 41092285 .a .r bf (v12 (-10) 112 0 0 21 (-11) 12 184 (-78) 97 71 200),
.q2v 8585046 .a .r bf (v12 27 (-28) 0 0 (-55) 25 (-138) 127 20 135 (-200) (-71))], [.q2v 269136 .a .r bt (v12 151 36 0 0 (-28) 200 134 0 (-125) (-63) 129 0),
.q2v 206090991 .a .r bt (v12 109 (-83) 0 0 102 (-68) (-19) 0 33 (-200) (-23) 0),
.q2v 179172410 .a .r bt (v12 66 (-35) 0 0 (-9) (-34) 69 0 (-26) (-164) 200 0),
.q2v 34060970 .a .r bt (v12 39 200 0 0 130 (-48) 127 0 (-37) (-83) (-97) 0),
.q2v 18688664 .a .r bt (v12 41 (-200) 0 0 77 (-3) 47 0 48 (-184) (-7) 0)], [], [], [.q2v 1673465 .b .b bf (v12 (-115) 76 76 (-200) (-33) 0 0 0 88 (-185) (-185) 93),
.q2v 84144838 .b .b bf (v12 0 85 (-85) 0 0 0 0 0 0 200 (-200) 0),
.q2v 612703 .b .b bf (v12 63 (-30) (-30) (-9) 123 0 0 0 (-122) 200 200 (-22))], [.q2v 74923056 .b .r bf (v12 24 (-79) 43 40 (-69) 3 0 0 (-68) 200 92 (-100)),
.q2v 6602487 .b .r bf (v12 43 74 142 (-130) (-16) 172 0 0 (-118) 119 200 (-115)),
.q2v 31157516 .b .r bf (v12 85 101 41 151 69 26 0 0 (-47) 40 (-171) (-200)),
.q2v 3949797 .b .r bf (v12 (-94) 7 (-53) 20 64 30 0 0 (-86) 200 121 (-173)),
.q2v 58587847 .b .r bf (v12 (-7) (-23) (-45) (-128) 41 76 0 0 36 3 (-200) (-125)),
.q2v 7120226 .b .r bf (v12 42 (-132) (-39) 62 (-90) 21 0 0 141 (-192) (-200) 58),
.q2v 12922887 .b .r bf (v12 (-98) (-38) (-172) 200 50 (-71) 0 0 (-2) 125 (-45) 25),
.q2v 72928031 .b .r bf (v12 31 10 3 (-16) 2 (-68) 0 0 13 28 (-90) (-200))], [.q2v 39628352 .b .r bt (v12 (-200) (-84) (-124) 0 (-81) 12 0 0 35 167 45 0),
.q2v 141644068 .b .r bt (v12 47 (-90) 15 0 39 (-200) 0 0 36 (-183) 146 0),
.q2v 23342791 .b .r bt (v12 (-6) (-44) (-8) 0 (-200) 10 0 0 66 167 (-132) 0),
.q2v 1968360 .b .r bt (v12 (-121) 20 (-179) 0 200 191 0 0 (-25) 76 (-195) 0)], [], [], [], [], [.q2v 16884505 .r .r bf (v12 108 (-176) (-176) 21 (-99) 200 200 23 (-3) (-3) (-3) 0),
.q2v 50509879 .r .r bf (v12 84 (-27) (-27) (-120) 81 (-18) (-18) (-90) 79 (-200) (-200) (-191)),
.q2v 16100787 .r .r bf (v12 (-198) 17 17 56 (-4) 6 6 (-14) (-41) 200 200 99),
.q2v 41056036 .r .r bf (v12 0 189 (-189) 0 0 65 (-65) 0 0 200 (-200) 0),
.q2v 60229654 .r .r bf (v12 71 12 12 (-28) 39 (-61) (-61) (-67) 35 (-81) (-81) (-200)),
.q2v 36496506 .r .r bf (v12 64 (-86) (-86) 135 (-62) 62 62 (-200) 17 (-37) (-37) 44),
.q2v 9218867 .r .r bf (v12 28 (-78) (-78) 75 (-200) (-7) (-7) (-36) (-6) 171 171 (-14)),
.q2v 19844103 .r .r bf (v12 (-200) 159 159 16 67 (-107) (-107) 152 (-52) 141 141 150),
.q2v 118490502 .r .r bf (v12 0 130 (-130) 0 0 121 (-121) 0 0 200 (-200) 0)], [.q2v 2223137 .r .r bt (v12 200 (-40) (-40) 0 (-200) 98 98 0 (-1) 0 0 0),
.q2v 26580608 .r .r bt (v12 0 200 (-200) 0 0 21 (-21) 0 0 194 (-194) 0),
.q2v 139647933 .r .r bt (v12 0 100 (-100) 0 0 125 (-125) 0 0 200 (-200) 0)]⟩
}
private abbrev cert_C9_lin : List LinItem := cert_C9_b.allLin
private abbrev cert_C9_sos : List SosItem := cert_C9_b.allSos
private theorem cert_C9_bok : cert_C9_b.ok = true := by decide +kernel
private theorem cert_C9_valid : certValid cert_C9_cfg cert_C9_lin cert_C9_sos = true := by decide +kernel
private theorem cert_C9_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C9_b) orb)) = true := by decide +kernel
private theorem cert_C9_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C9_b) orb)) = true := by decide +kernel
private theorem cert_C9_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C9_lin cert_C9_sos) g)) = true := allCanons_neg_of_buckets cert_C9_b cert_C9_bok (allCanonOrbits_all_of_2 _ cert_C9_n0 cert_C9_n1)

/-- Certificate `C10` (`C10_tsh_duM_33_200`, mode `max_edge`, max_val = `-735384`). -/
private abbrev cert_C10_cfg : CertCfg := ⟨false, true, false, 934, 10000, 23, 200, 0, 1, 0, 1, 1, 1, 67, 250, 0, 1, 33, 200⟩
private def cert_C10_b : CertBuckets := {
  linAny := [.fcut_1AB_wR 186957612,
.fcut_10R_B 391420010],
  linC0 := ⟨[.hmom 62975 .a], [.hmom 487939 .b], [.hmom 52834 .r]⟩,
  linPair := ⟨[.degu_ub 28005839 .a .a .a bf bf bf 33 200,
.degu_ub 96443490 .a .a .b bf bf bf 33 200,
.degu_ub 102446983 .a .a .b bf bf bt 33 200,
.degu_ub 9791509 .a .a .r bf bf bt 33 200], [.degu_ub 112275608 .a .b .b bf bf bf 33 200,
.degu_ub 44057817 .a .b .b bf bt bf 33 200,
.degu_ub 124166876 .a .b .r bf bf bf 33 200,
.degu_ub 222098448 .a .b .r bf bf bt 33 200,
.R01 53344205 .a .b bf], [.degu_ub 99737393 .a .b .b bt bt bf 33 200,
.degu_ub 74248883 .a .b .r bt bf bf 33 200,
.degu_ub 105183745 .a .b .r bt bf bt 33 200,
.degu_ub 424904775 .a .b .r bt bt bf 33 200], [.cb3_v01 9091948 .a .r .b bf bt bf,
.degu_ub 192197779 .a .r .r bf bf bt 33 200,
.degu_ub 22020478 .a .r .r bf bt bf 33 200,
.degu_ub 390850326 .a .r .r bf bt bt 33 200,
.R01 319161879 .a .r bf], [.maxe_01 14631104977 .a .r .a bt bf bt,
.maxe_01 136445138 .a .r .b bt bf bf,
.maxe_01 14911827598 .a .r .b bt bf bt,
.maxe_01 13182347086 .a .r .r bt bf bf,
.degu_ub 230045743 .a .r .r bt bt bf 33 200,
.maxe_01 10780932542 .a .r .r bt bt bf], [.maxe_v0 15263675552 .b .a .b bf bf bt,
.maxe_v0 33457734145 .b .a .r bf bf bf,
.maxe_v0 7577396382 .b .a .r bf bf bt,
.maxe_v0 22893412745 .b .a .r bf bt bf], [.maxe_v0 4586593363 .b .a .a bt bt bf,
.maxe_v0 572460093 .b .a .b bt bf bf,
.maxe_v0 25927562960 .b .a .b bt bf bt,
.maxe_v0 19205999074 .b .a .r bt bf bf,
.maxe_v0 14200736727 .b .a .r bt bf bt,
.maxe_v0 10079616419 .b .a .r bt bt bf], [.degu_ub 94138055 .b .b .r bf bf bf 33 200,
.maxe_v0 17372450737 .b .b .r bf bf bf,
.maxe_v0 193875658 .b .b .r bf bt bf,
.degu_ub 7503578 .b .b .r bf bt bt 33 200,
.R01 364906966 .b .b bf], [.degu_ub 110080141 .b .r .r bf bf bf 33 200,
.maxe_v0 15713481271 .b .r .r bf bf bf,
.degu_ub 122887130 .b .r .r bf bf bt 33 200,
.degu_ub 219640948 .b .r .r bf bt bf 33 200,
.maxe_v0 51575789371 .b .r .r bf bt bf,
.degu_ub 320021606 .b .r .r bf bt bt 33 200,
.maxe_v0 70745493092 .b .r .r bf bt bt,
.Ru01 592565936 .b .r bf], [.maxe_01 43357890259 .b .r .a bt bf bt,
.maxe_01 42389657479 .b .r .b bt bf bt], [], [], [], [], [.cb3_v01 2967625559 .r .r .b bf bf bf,
.degu_ub 2577229 .r .r .r bf bf bf 33 200,
.degu_ub 104863125 .r .r .r bf bf bt 33 200,
.degu_ub 89513159 .r .r .r bf bt bt 33 200,
.Ru01 105456144 .r .r bf,
.Rv01 129483213 .r .r bf], [.maxe_01 28277023354 .r .r .a bt bf bt,
.maxe_01 9609346201 .r .r .b bt bf bt,
.maxe_01 29894807876 .r .r .r bt bf bf,
.maxe_01 25644058378 .r .r .r bt bf bt]⟩,
  sosAny := [.q0v 54894 (v16 5 40 (-51) 16 (-60) 40 (-51) 6 0 45 16 (-60) 0 45 (-31) 60),
.q0v 407595 (v16 (-22) 60 2 4 0 60 2 (-12) 2 (-54) 4 0 2 (-54) (-2) 3),
.q0v 1110108 (v16 (-10) 9 0 (-17) (-60) 9 0 20 (-7) 7 (-17) (-60) (-7) 7 16 2),
.q0v 19681 (v16 (-13) (-54) 6 27 (-36) (-54) 6 (-57) (-18) (-60) 27 (-36) (-18) (-60) 44 (-36)),
.q0v 367300 (v16 (-19) (-53) 24 14 (-45) (-53) 24 7 (-10) (-56) 14 (-45) (-10) (-56) 40 (-60)),
.q0v 135058 (v16 (-2) 23 (-9) (-33) 22 23 (-9) 27 20 24 (-33) 22 20 24 4 (-60)),
.q0v 1379499 (v16 13 31 8 (-17) 8 31 8 (-60) 20 35 (-17) 8 20 35 (-25) 57),
.q0v 1202280 (v16 26 (-21) 34 (-6) 60 (-21) 34 7 (-10) (-9) (-6) 60 (-10) (-9) (-1) 12),
.q0v 1006435 (v16 (-60) 39 16 3 13 39 16 (-6) 0 (-35) 3 13 0 (-35) 1 2)],
  sosC0 := ⟨[.q1w_pairv0 820142 .a (v6 (-11) 0 19 57 (-23) 60),
.q1w_d0 11504 .a 67 250 (v6 29 0 60 (-11) (-15) (-60)),
.q1w_lightuv 2645840 .a (v6 (-40) 0 60 34 (-8) (-13)),
.q1w_lightuv 1191150 .a (v6 60 0 (-5) 1 (-17) (-4)),
.q1w_dudv 584740 .a (v6 21 0 (-30) 29 (-14) 60)], [.q1w_maxev0 573592 .b (v6 60 0 (-56) 0 11 0),
.q1w_maxev0 10195227 .b (v6 6 0 27 0 (-2) (-60)),
.q1w_lightuv 421297 .b (v6 19 60 (-48) 0 8 15),
.q1w_maxev0 7621260 .b (v6 0 0 31 0 (-60) (-20)),
.q1w_lightuv 329485 .b (v6 (-56) 8 (-6) 0 1 60),
.q1w_lightuv 810943 .b (v6 (-23) (-14) (-60) 0 36 (-3)),
.q1w_maxev0 4196644 .b (v6 20 60 (-38) 0 11 35)], [.q1w_pairu0 2644420 .r (v6 53 12 5 (-45) 3 (-60)),
.q1w_pairv0 60211 .r (v6 60 27 (-19) (-55) 5 (-40)),
.q1w_dudv 2024832 .r (v6 12 16 (-40) 40 (-9) 60),
.q1w_pairu0 2050883 .r (v6 (-11) 32 (-14) 52 (-15) 60),
.q1w_dudv 782083 .r (v6 (-4) 49 (-22) 28 (-12) 60)]⟩,
  sosPair := ⟨[.q2v 3292305 .a .a bf (v12 0 0 0 0 0 41 (-41) 0 0 60 (-60) 0),
.q2v 3490689 .a .a bf (v12 (-47) 0 0 0 (-37) (-4) (-4) 8 10 42 42 60)], [.q2v 547585 .a .b bf (v12 (-34) 18 0 0 18 0 (-60) 0 14 7 (-19) (-44)),
.q2v 1891801 .a .b bf (v12 20 (-9) 0 0 (-21) 0 48 0 (-15) 8 60 11),
.q2v 4980290 .a .b bf (v12 (-23) (-60) 0 0 18 0 20 0 5 (-16) (-11) 19),
.q2v 1036582 .a .b bf (v12 (-6) 5 0 0 (-2) 0 (-38) 0 10 (-60) (-6) 57),
.q2v 191085 .a .b bf (v12 2 (-2) 0 0 (-60) 0 0 0 15 57 35 (-54))], [.q2v 1201683 .a .b bt (v12 27 60 0 0 39 0 5 0 (-24) 27 (-55) 0),
.q2v 784839 .a .b bt (v12 (-59) 34 0 0 (-2) 0 (-51) 0 43 (-60) (-31) 0),
.q2v 3183231 .a .b bt (v12 (-33) 31 0 0 (-8) 0 (-10) 0 (-5) 60 (-8) 0),
.q2v 2857035 .a .b bt (v12 9 (-20) 0 0 13 0 (-37) 0 15 12 (-60) 0)], [.q2v 499559 .a .r bf (v12 (-27) 18 0 0 10 18 43 23 (-33) 60 46 (-17)),
.q2v 855473 .a .r bf (v12 (-43) (-31) 0 0 49 25 21 (-53) 10 (-8) (-31) (-60)),
.q2v 4301691 .a .r bf (v12 21 60 0 0 (-8) 12 (-22) 49 (-14) 27 (-19) 55),
.q2v 1107162 .a .r bf (v12 18 (-4) 0 0 7 (-20) 15 48 (-26) 6 60 (-34))], [.q2v 217216 .a .r bt (v12 (-60) 40 0 0 29 56 53 0 (-19) 37 1 0),
.q2v 7121932 .a .r bt (v12 1 39 0 0 (-41) 27 (-24) 0 (-8) 60 (-5) 0),
.q2v 1721932 .a .r bt (v12 29 28 0 0 (-38) (-55) 7 0 (-8) (-12) 60 0),
.q2v 2964780 .a .r bt (v12 21 (-25) 0 0 (-14) (-9) 29 0 (-3) (-60) 54 0),
.q2v 1236031 .a .r bt (v12 16 (-33) 0 0 (-13) (-60) (-25) 0 23 2 (-18) 0)], [], [], [.q2v 10000 .b .b bf (v12 16 7 7 12 60 0 0 0 (-57) 55 55 (-30)),
.q2v 195041 .b .b bf (v12 (-34) 30 30 (-30) (-50) 0 0 0 51 (-60) (-60) 52)], [.q2v 239405 .b .r bf (v12 1 (-1) (-60) (-16) 25 38 0 0 (-3) 0 (-29) 30),
.q2v 778954 .b .r bf (v12 1 (-15) 17 6 (-1) 10 0 0 (-18) 26 46 (-60)),
.q2v 778949 .b .r bf (v12 (-3) 40 34 (-39) 30 60 0 0 (-30) (-2) 13 24),
.q2v 11374499 .b .r bf (v12 25 29 40 60 (-2) (-14) 0 0 (-10) (-14) 12 14),
.q2v 354874 .b .r bf (v12 (-5) 4 (-54) 18 22 (-60) 0 0 25 (-45) (-48) 47),
.q2v 705684 .b .r bf (v12 (-12) 2 33 5 (-28) 31 0 0 (-8) 60 8 (-16))], [.q2v 10060570 .b .r bt (v12 (-28) 32 (-7) 0 (-19) 56 0 0 (-16) 60 2 0),
.q2v 984579 .b .r bt (v12 58 57 (-5) 0 (-2) (-3) 0 0 2 2 (-60) 0),
.q2v 1401503 .b .r bt (v12 41 (-16) 42 0 4 (-40) 0 0 1 (-60) 25 0),
.q2v 791098 .b .r bt (v12 36 (-60) 20 0 (-45) (-20) 0 0 35 (-29) (-25) 0),
.q2v 862485 .b .r bt (v12 (-11) 55 (-30) 0 60 39 0 0 (-46) (-2) 45 0)], [], [], [], [], [.q2v 290148 .r .r bf (v12 (-15) 4 4 39 (-4) 4 4 60 (-17) 35 35 34),
.q2v 1251186 .r .r bf (v12 (-25) 34 34 60 1 3 3 28 (-21) 41 41 29),
.q2v 720053 .r .r bf (v12 2 0 0 60 (-38) 41 41 19 (-18) 38 38 58),
.q2v 252086 .r .r bf (v12 23 12 12 (-60) 23 (-11) (-11) (-24) 14 (-60) (-60) (-8)),
.q2v 848943 .r .r bf (v12 (-17) 35 35 (-25) 8 (-27) (-27) 60 (-6) 8 8 32),
.q2v 3549929 .r .r bf (v12 0 47 (-47) 0 0 45 (-45) 0 0 60 (-60) 0)], [.q2v 3284851 .r .r bt (v12 0 16 (-16) 0 0 54 (-54) 0 0 60 (-60) 0),
.q2v 2057798 .r .r bt (v12 0 57 (-57) 0 0 21 (-21) 0 0 60 (-60) 0),
.q2v 505229 .r .r bt (v12 0 4 (-4) 0 0 60 (-60) 0 0 49 (-49) 0)]⟩
}
private abbrev cert_C10_lin : List LinItem := cert_C10_b.allLin
private abbrev cert_C10_sos : List SosItem := cert_C10_b.allSos
private theorem cert_C10_bok : cert_C10_b.ok = true := by decide +kernel
private theorem cert_C10_valid : certValid cert_C10_cfg cert_C10_lin cert_C10_sos = true := by decide +kernel
private theorem cert_C10_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C10_b) orb)) = true := by decide +kernel
private theorem cert_C10_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C10_b) orb)) = true := by decide +kernel
private theorem cert_C10_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C10_lin cert_C10_sos) g)) = true := allCanons_neg_of_buckets cert_C10_b cert_C10_bok (allCanonOrbits_all_of_2 _ cert_C10_n0 cert_C10_n1)

/-- Certificate `C11` (`C11_tsh4_e_1145_10000`, mode `max_edge`, max_val = `-106649118`). -/
private abbrev cert_C11_cfg : CertCfg := ⟨false, true, true, 1145, 10000, 23, 200, 0, 1, 0, 1, 1, 1, 67, 250, 0, 1, 67, 250⟩
private def cert_C11_b : CertBuckets := {
  linAny := [],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.cb3_012 511657629764 .a .a .b bf bf bf,
.du_le_dv 2901332642 .a .a .b bf bf bt,
.maxe_u0 194708426647 .a .a .b bf bt bt,
.cb3_012 39243691889 .a .a .r bf bf bf,
.du_le_dv 140666224822 .a .a .r bf bf bt,
.maxe_u0 3987427495809 .a .a .r bf bt bt,
.q0_Rv01 16929361748 .a .a bf], [.cb3_012 227896376999 .a .b .b bf bf bf,
.du_le_dv 113428618470 .a .b .b bf bt bf,
.cb3_012 1804216194948 .a .b .r bf bf bf,
.q0_Ruv 1748249724 .a .b bf,
.q0_R01 113749983542 .a .b bf,
.e_lb 56642550 .a .b bf 1145 10000], [.maxe_u0 191772107885 .a .b .b bt bt bf,
.maxe_01 326117130091 .a .b .r bt bf bf,
.maxe_01 192101730123 .a .b .r bt bt bf,
.maxe_u0 1335077148612 .a .b .r bt bt bf], [.cb3_v01 826712919534 .a .r .a bf bf bt,
.cb3_v01 314060549193 .a .r .b bf bf bf,
.cb3_v01 1099940437521 .a .r .b bf bf bt,
.cb3_v01 252352649523 .a .r .b bf bt bf,
.cb3_v01 59293002300 .a .r .r bf bf bt,
.cb3_v01 252188201727 .a .r .r bf bt bf,
.cb3_v01 2328608159959 .a .r .r bf bt bt,
.maxe_u0 1627935545701 .a .r .r bf bt bt,
.du_le_dv 1242710828436 .a .r .r bf bt bt,
.q0_Rv01 29328828093 .a .r bf,
.e_lb 22948689 .a .r bf 1145 10000], [.q0_Ruv 13211317920 .a .r bt,
.q0_Ru0 4691521806 .a .r bt,
.e_lb 43742817 .a .r bt 1145 10000], [.maxe_v0 6830795379 .b .a .r bf bt bf,
.q0_Rv0 5766641770 .b .a bf], [.maxe_v0 1893239838191 .b .a .r bt bf bf], [.cb3_u01 113913634600 .b .b .a bf bf bt,
.maxe_v0 5889678306545 .b .b .r bf bt bt,
.e_lb 3050658 .b .b bf 1145 10000], [.cb3_u01 554070916741 .b .r .a bf bf bf,
.cb3_u01 773256156378 .b .r .a bf bf bt,
.cb3_u01 1735521364290 .b .r .b bf bf bt,
.cb3_u01 23523678755 .b .r .r bf bt bf,
.cb3_u01 2347385462631 .b .r .r bf bt bt,
.maxe_v0 1708600502226 .b .r .r bf bt bt,
.q0_Ru01 34542536359 .b .r bf,
.e_lb 65601345 .b .r bf 1145 10000], [.e_lb 149354553 .b .r bt 1145 10000], [], [], [], [], [.cb3_u01 514775958677 .r .r .a bf bf bt,
.cb3_v01 6789893204 .r .r .a bf bf bt,
.cb3_v01 87971159379 .r .r .b bf bf bf,
.cb3_v01 1095065866718 .r .r .b bf bf bt,
.cb3_u01 299021618970 .r .r .r bf bf bt,
.cb3_v01 555782207764 .r .r .r bf bf bt,
.cb3_v01 332149193855 .r .r .r bf bt bt,
.q0_Rv01 701862216 .r .r bf], [.maxe_01 1389303023423 .r .r .r bt bf bt,
.q0_Ru0 588631188 .r .r bt,
.q0_Rv0 12160857793 .r .r bt,
.e_lb 55231266 .r .r bt 1145 10000]⟩,
  sosAny := [.q0w_elb 14158 1145 10000 (v3 (-60) 44 7),
.q0v 11476807 (v16 3 (-15) 16 (-21) 32 (-15) 16 (-60) 38 (-46) (-21) 32 38 (-46) 10 (-15)),
.q0v 92210311 (v16 60 23 (-19) (-21) (-7) 23 (-19) (-12) 1 17 (-21) (-7) 1 17 (-9) 31),
.q0v 25307262 (v16 (-22) (-28) 29 42 (-60) (-28) 29 16 (-39) 39 42 (-60) (-39) 39 17 (-43)),
.q0v 26174368 (v16 (-60) 60 (-1) 11 (-37) 60 (-1) (-21) 20 (-42) 11 (-37) 20 (-42) 10 (-42)),
.q0v 28040860 (v16 (-37) 27 (-32) 28 (-60) 27 (-32) 35 (-21) 57 28 (-60) (-21) 57 (-9) 16),
.q0v 35807506 (v16 (-31) (-7) (-5) 27 (-27) (-7) (-5) 29 (-4) (-51) 27 (-27) (-4) (-51) 22 (-60)),
.q0v 40315844 (v16 (-52) 24 60 4 (-13) 24 60 (-58) 2 11 4 (-13) 2 11 7 (-18)),
.q0v 10856786 (v16 3 18 (-9) 36 (-48) 18 (-9) 16 (-49) 60 36 (-48) (-49) 60 (-6) 19),
.q0w_q0R 4475997 (v3 50 (-60) 4),
.q0w_elb 10000 1145 10000 (v3 (-54) 13 60),
.q0w_elb 28718 1145 10000 (v3 22 (-60) 33)],
  sosC0 := ⟨[.q1w_maxeu0 392351359 .a (v6 22 0 60 (-3) (-44) (-34)),
.q1w_dudv 5290590 .a (v6 (-49) 0 (-60) (-22) 51 33),
.q1w_lightuv 93003980 .a (v6 3 0 (-60) 16 14 15),
.q1w_lightuv 18957525 .a (v6 (-60) 0 51 54 10 (-8)),
.q1w_lightuv 82731335 .a (v6 (-15) 0 10 (-12) 30 (-60)),
.q1w_lightuv 168750679 .a (v6 (-15) 0 (-60) (-4) 28 8),
.q1w_maxeu0 62654787 .a (v6 (-59) 0 (-17) 48 33 60),
.q1w_lightuv 136721540 .a (v6 37 0 32 (-22) (-4) (-60)),
.q1w_lightuv 106949442 .a (v6 (-21) 0 26 60 1 (-21)),
.q1w_maxeu0 192996054 .a (v6 12 0 (-60) 7 29 (-11)),
.q1w_d0 310057 .a 67 250 (v6 54 0 (-54) (-60) 7 (-17)),
.q1w_maxeu0 313274967 .a (v6 60 0 (-30) 6 (-9) (-49))], [.q1w_lightuv 74038505 .b (v6 50 (-25) 60 0 (-36) (-28)),
.q1w_lightuv 122152786 .b (v6 (-60) (-47) 37 0 12 (-2)),
.q1w_lightuv 121893496 .b (v6 29 (-20) (-14) 0 25 (-60)),
.q1w_lightuv 14868071 .b (v6 (-60) (-51) (-10) 0 37 6),
.q1w_maxev0 407302662 .b (v6 (-13) 5 60 0 (-24) (-39)),
.q1w_maxev0 322080588 .b (v6 (-60) (-9) 13 0 28 22),
.q1w_lightuv 47366619 .b (v6 (-27) 18 2 0 30 (-60)),
.q1w_dudv 212405655 .b (v6 60 37 (-19) 0 9 (-54)),
.q1w_dudv 109194251 .b (v6 23 40 (-60) 0 27 32),
.q1w_dudv 31724931 .b (v6 50 (-52) (-29) 0 39 (-60)),
.q1w_maxev0 29356507 .b (v6 60 1 50 0 (-57) (-57))], [.q1w_lightuv 30551482 .r (v6 (-13) (-1) 3 (-15) 21 (-60)),
.q1w_d0 479063 .r 67 250 (v6 40 (-60) (-29) (-24) 7 (-5)),
.q1w_d0 1239088 .r 67 250 (v6 26 (-2) (-18) 60 (-14) 26),
.q1w_lightuv 57120638 .r (v6 51 (-59) (-53) 25 19 (-60)),
.q1w_lightuv 40783944 .r (v6 (-2) (-23) (-2) 60 (-13) 43),
.q1w_dudv 94567493 .r (v6 (-10) (-1) 27 (-60) (-7) 23),
.q1w_d0 449026 .r 67 250 (v6 (-8) (-57) 2 (-60) 19 (-19)),
.q1w_d0 3138495 .r 67 250 (v6 (-60) (-22) 48 24 1 21),
.q1w_dudv 72376682 .r (v6 (-3) 1 60 (-56) (-11) (-1)),
.q1w_d0 162411 .r 67 250 (v6 4 28 (-14) 26 (-13) 60),
.q1w_lightuv 30552419 .r (v6 2 15 (-38) (-15) 25 (-60)),
.q1w_d0 726397 .r 67 250 (v6 20 60 (-26) 29 (-16) 45),
.q1w_lightuv 6598145 .r (v6 (-5) (-13) (-28) 46 20 (-60)),
.q1w_lightuv 4138528 .r (v6 55 4 (-60) 33 (-13) 43)]⟩,
  sosPair := ⟨[.q2v 176793200 .a .a bf (v12 (-4) 0 0 0 60 (-12) (-12) 24 (-20) 13 13 (-31))], [], [.q2v 11275044 .a .b bt (v12 12 54 0 0 (-7) 0 53 0 (-60) 12 5 0),
.q2v 33727054 .a .b bt (v12 (-60) 2 0 0 48 0 (-15) 0 10 55 (-51) 0),
.q2v 7905299 .a .b bt (v12 (-26) (-6) 0 0 27 0 (-40) 0 33 (-60) 35 0),
.q2v 632734261 .a .b bt (v12 (-10) (-1) 0 0 60 0 (-2) 0 2 3 (-55) 0),
.q2v 193683139 .a .b bt (v12 60 6 0 0 (-26) 0 (-11) 0 4 (-51) 12 0),
.q2v 55077384 .a .b bt (v12 60 (-22) 0 0 (-39) 0 13 0 1 4 (-16) 0)], [.q2v 429832207 .a .r bf (v12 12 7 0 0 3 (-11) (-21) 60 (-6) 0 (-15) 17),
.q2v 173990151 .a .r bf (v12 9 22 0 0 (-2) 2 (-26) 60 (-21) 36 11 22),
.q2v 40199282 .a .r bf (v12 7 (-3) 0 0 12 (-23) (-15) 60 (-11) 16 (-11) 34)], [.q2v 52527734 .a .r bt (v12 15 (-60) 0 0 (-7) 18 3 0 (-11) (-8) 32 0),
.q2v 141704825 .a .r bt (v12 (-26) (-18) 0 0 60 60 24 0 1 6 (-41) 0),
.q2v 47725498 .a .r bt (v12 11 (-60) 0 0 (-14) 26 (-4) 0 (-6) (-11) 32 0)], [], [], [.q2v 20870685 .b .b bf (v12 60 (-35) (-35) 18 (-21) 0 0 0 (-17) 39 39 (-16)),
.q2v 41229198 .b .b bf (v12 60 (-16) (-16) 13 2 0 0 0 (-15) 6 6 (-44)),
.q2v 91748803 .b .b bf (v12 60 (-12) (-12) 32 (-7) 0 0 0 (-25) 23 23 (-41))], [.q2v 45369363 .b .r bf (v12 (-8) 0 (-8) 7 15 60 0 0 (-34) 28 29 27),
.q2v 9830885 .b .r bf (v12 0 (-17) (-39) 60 10 9 0 0 1 12 (-24) 20),
.q2v 132570478 .b .r bf (v12 (-7) 17 13 (-60) (-16) (-37) 0 0 20 (-3) 10 (-30)),
.q2v 132970245 .b .r bf (v12 5 (-6) (-23) 60 (-3) 24 0 0 (-19) 39 11 26),
.q2v 112471111 .b .r bf (v12 3 27 26 (-60) (-19) 13 0 0 7 (-11) 10 (-33))], [.q2v 29728943 .b .r bt (v12 60 56 3 0 (-10) (-6) 0 0 4 3 (-54) 0)], [], [], [], [], [.q2v 2461988 .r .r bf (v12 17 (-4) (-4) (-32) (-21) 31 31 (-60) 10 (-36) (-36) 58),
.q2v 10125689 .r .r bf (v12 4 (-24) (-24) 48 9 24 24 60 (-24) 45 45 (-52)),
.q2v 43545616 .r .r bf (v12 (-24) 9 9 (-53) 10 10 10 (-26) 12 (-30) (-30) 60)], [.q2v 41901350 .r .r bt (v12 (-60) 36 36 0 58 (-21) (-21) 0 (-1) (-8) (-8) 0),
.q2v 217382774 .r .r bt (v12 0 36 (-36) 0 0 45 (-45) 0 0 60 (-60) 0),
.q2v 42708833 .r .r bt (v12 0 19 (-19) 0 0 29 (-29) 0 0 60 (-60) 0)]⟩
}
private abbrev cert_C11_lin : List LinItem := cert_C11_b.allLin
private abbrev cert_C11_sos : List SosItem := cert_C11_b.allSos
private theorem cert_C11_bok : cert_C11_b.ok = true := by decide +kernel
private theorem cert_C11_valid : certValid cert_C11_cfg cert_C11_lin cert_C11_sos = true := by decide +kernel
private theorem cert_C11_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C11_b) orb)) = true := by decide +kernel
private theorem cert_C11_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C11_b) orb)) = true := by decide +kernel
private theorem cert_C11_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C11_lin cert_C11_sos) g)) = true := allCanons_neg_of_buckets cert_C11_b cert_C11_bok (allCanonOrbits_all_of_2 _ cert_C11_n0 cert_C11_n1)

/-- Certificate `C12` (`C12_tsh4_Delta_257_1000`, mode `max_deg_max_nbr`, max_val = `-2261068`). -/
private abbrev cert_C12_cfg : CertCfg := ⟨true, true, true, 1, 9, 1145, 10000, 0, 1, 0, 1, 1, 1, 67, 250, 257, 1000, 67, 250⟩
private def cert_C12_b : CertBuckets := {
  linAny := [],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.degu_lb 583493 .a .a .a bf bf bf 257 1000,
.degu_lb 98695 .a .a .b bf bf bf 257 1000,
.maxnbr 1455338544 .a .a .b bf bf bt,
.degu_lb 1061939 .a .a .b bf bt bt 257 1000,
.maxnbr 6257808130 .a .a .b bf bt bt,
.degu_lb 872414 .a .a .r bf bf bf 257 1000,
.degu_lb 3622728 .a .a .r bf bf bt 257 1000,
.maxnbr 6853208454 .a .a .r bf bt bt,
.q0_Ruv 44048026 .a .a bf,
.q0_Ru0 54695911 .a .a bf,
.q0_Rv01 148891410 .a .a bf], [.cb3_012 989877413 .a .b .b bf bf bf,
.degu_lb 10418500 .a .b .r bf bf bf 257 1000,
.cb3_012 3820261573 .a .b .r bf bf bf,
.degu_lb 33963887 .a .b .r bf bf bt 257 1000,
.maxnbr 641128628 .a .b .r bf bf bt,
.degu_lb 14730543 .a .b .r bf bt bf 257 1000,
.maxnbr 721356478 .a .b .r bf bt bf,
.degu_lb 24255071 .a .b .r bf bt bt 257 1000,
.q0_Ru0 326482751 .a .b bf,
.q0_R01 195838310 .a .b bf], [.degu_lb 5016782 .a .b .r bt bf bf 257 1000,
.degu_lb 26345975 .a .b .r bt bf bt 257 1000,
.maxnbr 5260651465 .a .b .r bt bf bt,
.degu_lb 6870774 .a .b .r bt bt bf 257 1000,
.maxnbr 1552494894 .a .b .r bt bt bf,
.q0_Ruv 324452449 .a .b bt,
.q0_Ru0 173456109 .a .b bt], [.cb3_v01 1034930092 .a .r .b bf bf bf,
.cb3_v01 854468619 .a .r .b bf bf bt,
.degu_lb 315884 .a .r .r bf bf bf 257 1000,
.degu_lb 2868591 .a .r .r bf bf bt 257 1000,
.degu_lb 3813621 .a .r .r bf bt bf 257 1000,
.cb3_v01 8272324320 .a .r .r bf bt bt,
.maxnbr 14874199586 .a .r .r bf bt bt,
.q0_Ruv 65937043 .a .r bf,
.e_lb 281756212 .a .r bf 1 9], [.q0_Ruv 683344533 .a .r bt,
.q0_Ru0 431667194 .a .r bt], [.q0_Rv0 31368413 .b .a bf], [.maxdeg0 6736125243 .b .a .b bt bf bt], [.degu_lb 3290384 .b .b .r bf bt bt 257 1000,
.q0_Ru01 458206313 .b .b bf], [.cb3_u01 4416523066 .b .r .a bf bf bf,
.cb3_u01 12801954858 .b .r .a bf bf bt,
.cb3_u01 897255518 .b .r .a bf bt bf,
.degu_lb 1056091 .b .r .r bf bf bf 257 1000,
.degu_lb 1265285 .b .r .r bf bf bt 257 1000,
.cb3_u01 10035377569 .b .r .r bf bf bt,
.degu_lb 11658096 .b .r .r bf bt bf 257 1000,
.cb3_u01 30142792562 .b .r .r bf bt bt,
.q0_Ru01 482315251 .b .r bf], [.q0_Ruv 450714536 .b .r bt,
.e_lb 335170966 .b .r bt 1 9], [], [], [], [], [.cb3_u01 10047251029 .r .r .a bf bf bf,
.cb3_u01 24909879746 .r .r .a bf bf bt,
.cb3_v01 1699559389 .r .r .a bf bf bt,
.cb3_v01 2201291 .r .r .b bf bf bf,
.degu_lb 25263220 .r .r .r bf bf bt 257 1000,
.cb3_u01 2618534968 .r .r .r bf bf bt,
.degu_lb 9033576 .r .r .r bf bt bt 257 1000,
.cb3_u01 11313874191 .r .r .r bf bt bt,
.cb3_v01 2808728770 .r .r .r bf bt bt,
.q0_Ruv 13389000 .r .r bf,
.q0_Ru01 398359277 .r .r bf,
.e_lb 12707529 .r .r bf 1 9], [.q0_Ru0 776343464 .r .r bt]⟩,
  sosAny := [.q0v 2215 (v16 29 (-15) 0 37 (-15) (-15) 0 (-60) (-54) 8 37 (-15) (-54) 8 25 3),
.q0w_VNau 121970 (v3 (-7) (-60) 31),
.q0w_elb 115221 1 9 (v3 4 30 (-60)),
.q0v 45165 (v16 45 (-26) 12 60 (-26) (-26) 12 (-20) (-33) 12 60 (-26) (-33) 12 (-25) 6),
.q0v 231051 (v16 12 4 (-13) (-46) 22 4 (-13) 60 23 (-7) (-46) 22 23 (-7) (-1) 2),
.q0v 279873 (v16 (-39) 31 (-24) 60 (-10) 31 (-24) (-11) (-33) 27 60 (-10) (-33) 27 (-25) 32),
.q0w_q0R 34040 (v3 (-19) (-60) 16),
.q0w_elb 32860 1 9 (v3 45 (-60) 37),
.q0v 250287 (v16 59 (-2) 45 (-60) (-10) (-2) 45 55 (-34) (-38) (-60) (-10) (-34) (-38) 53 0),
.q0v 339682 (v16 (-43) 13 13 17 29 13 13 (-6) 0 (-60) 17 29 0 (-60) (-2) 8),
.q0v 69041 (v16 (-6) 29 24 3 (-8) 29 24 (-60) 6 14 3 (-8) 6 14 (-7) 1),
.q0w_q0B 18569 (v3 26 (-60) 15),
.q0w_VNau 44615 (v3 (-58) 60 2),
.q0w_elb 20101 1 9 (v3 (-46) (-22) 60)],
  sosC0 := ⟨[.q1w_d0 2371 .a 67 250 (v6 (-47) 0 (-4) (-60) 53 (-4)),
.q1w_maxnbr 1711560 .a (v6 0 0 (-46) (-60) 54 41),
.q1w_maxnbr 198561 .a (v6 0 0 60 (-59) (-47) 41),
.q1w_lightuv 46534 .a (v6 (-15) 0 (-15) 60 23 (-47)),
.q1w_lightuv 415604 .a (v6 (-60) 0 (-8) 4 44 (-13)),
.q1w_lightuv 891381 .a (v6 14 0 (-60) (-38) 17 15),
.q1w_pairu0 93524 .a (v6 (-15) 0 60 52 (-30) 11),
.q1w_maxnbr 1047405 .a (v6 (-23) 0 (-33) (-6) 60 23)], [.q1w_pairv0 1464710 .b (v6 (-46) (-60) (-9) 0 30 28),
.q1w_maxdeg 333580 .b (v6 39 (-30) (-40) 0 25 (-60)),
.q1w_maxdeg 43785 .b (v6 34 60 (-18) 0 (-15) (-2)),
.q1w_pairu0 320268 .b (v6 27 37 (-13) 0 (-32) 60),
.q1w_pairu0 774606 .b (v6 30 55 (-14) 0 (-37) 60),
.q1w_lightuv 69595 .b (v6 16 23 (-39) 0 33 (-60)),
.q1w_maxdeg 110483 .b (v6 (-60) 41 12 0 29 (-5)),
.q1w_maxdeg 430298 .b (v6 (-12) (-31) 60 0 (-12) (-46))], [.q1w_lightuv 1306269 .r (v6 14 17 (-10) 28 (-21) 60),
.q1w_maxdeg 185613 .r (v6 (-30) 8 60 (-47) 5 (-59)),
.q1w_d0 969 .r 67 250 (v6 (-37) (-26) 60 21 (-2) (-25)),
.q1w_maxdeg 4381293 .r (v6 36 28 (-60) (-20) 3 19),
.q1w_maxdeg 234283 .r (v6 54 60 20 (-27) (-31) (-44)),
.q1w_pairu0 213645 .r (v6 7 56 (-35) 42 (-15) 60),
.q1w_maxdeg 995417 .r (v6 (-26) 51 (-53) 19 12 60),
.q1w_d0 2556 .r 67 250 (v6 29 (-22) (-54) (-60) 25 (-22)),
.q1w_pairu0 1819241 .r (v6 21 28 (-6) 60 (-26) 36),
.q1w_d0 500 .r 67 250 (v6 (-11) 16 (-4) 60 (-7) 14),
.q1w_pairu0 814149 .r (v6 23 31 (-46) 60 (-13) 48)]⟩,
  sosPair := ⟨[.q2v 193506 .a .a bf (v12 (-4) 0 0 0 (-27) (-4) (-4) 39 (-22) 27 27 60),
.q2v 71200 .a .a bf (v12 3 0 0 0 (-60) 19 19 (-34) 44 (-36) (-36) (-2)),
.q2v 245209 .a .a bf (v12 0 0 0 0 0 (-57) 57 0 0 (-60) 60 0)], [.q2v 2662012 .a .b bf (v12 1 15 0 0 (-22) 0 3 0 3 13 39 (-60)),
.q2v 190127 .a .b bf (v12 23 (-18) 0 0 11 0 (-19) 0 7 (-60) (-15) 25)], [.q2v 1557504 .a .b bt (v12 3 (-15) 0 0 (-1) 0 (-10) 0 38 (-60) (-1) 0),
.q2v 995774 .a .b bt (v12 (-10) (-54) 0 0 7 0 (-32) 0 60 (-36) (-3) 0),
.q2v 1024586 .a .b bt (v12 (-11) (-19) 0 0 (-32) 0 39 0 (-5) (-21) 60 0)], [.q2v 2166747 .a .r bf (v12 (-10) (-28) 0 0 (-14) 2 25 (-60) 15 (-26) 31 (-52)),
.q2v 740019 .a .r bf (v12 8 (-23) 0 0 (-26) 15 6 (-15) (-2) 2 42 (-60))], [.q2v 1211360 .a .r bt (v12 (-9) (-12) 0 0 (-22) (-19) 37 0 (-17) (-22) 60 0),
.q2v 3252525 .a .r bt (v12 (-14) (-40) 0 0 38 (-23) 60 0 (-6) (-52) 28 0)], [], [], [.q2v 44083 .b .b bf (v12 42 (-24) (-24) 39 (-40) 0 0 0 (-13) 60 60 (-51)),
.q2v 555249 .b .b bf (v12 (-10) 21 21 (-19) 21 0 0 0 17 (-60) (-60) 3),
.q2v 230268 .b .b bf (v12 (-31) 13 13 (-26) 20 0 0 0 14 (-47) (-47) 60),
.q2v 140318 .b .b bf (v12 (-1) 19 19 (-60) (-18) 0 0 0 49 (-55) (-55) 29)], [.q2v 1053797 .b .r bf (v12 1 9 (-11) 60 5 47 0 0 (-36) 32 42 9),
.q2v 652486 .b .r bf (v12 (-5) (-42) 3 (-53) 14 (-60) 0 0 33 (-45) (-27) (-25))], [.q2v 3617255 .b .r bt (v12 (-13) (-4) (-7) 0 (-8) (-60) 0 0 16 (-48) 45 0),
.q2v 316548 .b .r bt (v12 16 (-5) 11 0 30 60 0 0 (-19) (-4) (-39) 0),
.q2v 3311236 .b .r bt (v12 (-32) (-57) (-27) 0 44 (-35) 0 0 8 (-60) 46 0),
.q2v 238243 .b .r bt (v12 (-28) (-28) (-34) 0 23 60 0 0 2 25 (-17) 0)], [], [], [], [], [.q2v 25720 .r .r bf (v12 37 (-15) (-15) 60 (-36) 52 52 (-43) (-16) 12 12 26),
.q2v 757528 .r .r bf (v12 7 1 1 60 (-25) 29 29 (-8) (-10) 14 14 27)], [.q2v 536444 .r .r bt (v12 23 16 16 0 (-60) (-36) (-36) 0 13 14 14 0),
.q2v 161892 .r .r bt (v12 15 1 1 0 (-60) 44 44 0 (-13) 28 28 0),
.q2v 491662 .r .r bt (v12 0 (-49) 49 0 0 (-60) 60 0 0 (-58) 58 0)]⟩
}
private abbrev cert_C12_lin : List LinItem := cert_C12_b.allLin
private abbrev cert_C12_sos : List SosItem := cert_C12_b.allSos
private theorem cert_C12_bok : cert_C12_b.ok = true := by decide +kernel
private theorem cert_C12_valid : certValid cert_C12_cfg cert_C12_lin cert_C12_sos = true := by decide +kernel
private theorem cert_C12_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C12_b) orb)) = true := by decide +kernel
private theorem cert_C12_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C12_b) orb)) = true := by decide +kernel
private theorem cert_C12_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C12_lin cert_C12_sos) g)) = true := allCanons_neg_of_buckets cert_C12_b cert_C12_bok (allCanonOrbits_all_of_2 _ cert_C12_n0 cert_C12_n1)

/-- Certificate `C13` (`C13_tc4_Delta_312_1000`, mode `max_deg_max_nbr`, max_val = `-14288`). -/
private abbrev cert_C13_cfg : CertCfg := ⟨true, false, true, 1, 9, 1, 8, 0, 1, 0, 1, 1, 1, 5, 16, 312, 1000, 5, 16⟩
private def cert_C13_b : CertBuckets := {
  linAny := [.fcut_1AB_wR 404445,
.fcut_10R_A 1401359,
.cut1v_u 705786],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.degu_lb 100 .a .a .a bf bf bf 312 1000,
.degu_lb 1249 .a .a .b bf bf bf 312 1000,
.pair_u0 2458176 .a .a .b bf bf bf,
.maxnbr 3295395 .a .a .b bf bf bf,
.degu_lb 14391 .a .a .b bf bf bt 312 1000,
.degu_lb 29541 .a .a .b bf bt bt 312 1000,
.maxnbr 2100219 .a .a .b bf bt bt,
.degu_lb 6017 .a .a .r bf bf bf 312 1000,
.maxnbr 8809236 .a .a .r bf bf bf,
.degu_lb 10629 .a .a .r bf bf bt 312 1000,
.pair_u0 348798 .a .a .r bf bt bf,
.degu_lb 53887 .a .a .r bf bt bt 312 1000,
.maxnbr 1898805 .a .a .r bf bt bt,
.q0_R01 259010 .a .a bf], [.degu_lb 71672 .a .b .b bf bt bf 312 1000,
.light_uv 7671471 .a .b .b bf bt bf,
.pair_u0 5818827 .a .b .b bf bt bf,
.degu_lb 80120 .a .b .r bf bf bf 312 1000,
.pair_u0 69565248 .a .b .r bf bf bf,
.maxnbr 88864923 .a .b .r bf bf bt,
.degu_lb 42687 .a .b .r bf bt bf 312 1000,
.pair_u0 36224339 .a .b .r bf bt bf,
.degu_lb 54894 .a .b .r bf bt bt 312 1000,
.maxnbr 39771621 .a .b .r bf bt bt], [.degu_lb 98372 .a .b .b bt bt bf 312 1000,
.pair_u0 1667355 .a .b .b bt bt bf,
.degu_lb 139272 .a .b .r bt bf bf 312 1000,
.light_uv 7512759 .a .b .r bt bf bf,
.pair_u0 70949883 .a .b .r bt bf bf,
.degu_lb 76538 .a .b .r bt bf bt 312 1000,
.pair_u0 9027364 .a .b .r bt bf bt,
.maxnbr 96562700 .a .b .r bt bf bt,
.degu_lb 216995 .a .b .r bt bt bf 312 1000,
.light_uv 13469487 .a .b .r bt bt bf,
.pair_u0 32611893 .a .b .r bt bt bf,
.q0_R01 29882 .a .b bt], [.degu_lb 79183 .a .r .r bf bf bf 312 1000,
.pair_u0 20699976 .a .r .r bf bf bf,
.maxnbr 59940996 .a .r .r bf bf bf,
.light_uv 8473715 .a .r .r bf bf bt,
.pair_u0 40119366 .a .r .r bf bf bt,
.degu_lb 430160 .a .r .r bf bt bf 312 1000,
.pair_u0 82889375 .a .r .r bf bt bf,
.maxnbr 83796440 .a .r .r bf bt bf,
.degu_lb 411198 .a .r .r bf bt bt 312 1000,
.light_uv 10677295 .a .r .r bf bt bt,
.pair_u0 105440164 .a .r .r bf bt bt,
.q0_R01 43370 .a .r bf], [.degu_lb 428410 .a .r .r bt bt bf 312 1000,
.pair_u0 65810858 .a .r .r bt bt bf], [], [], [.light_uv 5346408 .b .b .r bf bf bf,
.light_uv 3062099 .b .b .r bf bf bt,
.degu_lb 7803 .b .b .r bf bt bt 312 1000,
.light_uv 10499180 .b .b .r bf bt bt], [.degu_lb 25140 .b .r .r bf bf bf 312 1000,
.light_uv 4717505 .b .r .r bf bf bf,
.degu_lb 178605 .b .r .r bf bf bt 312 1000,
.degu_lb 81378 .b .r .r bf bt bf 312 1000,
.light_uv 9151236 .b .r .r bf bt bf,
.degu_lb 468723 .b .r .r bf bt bt 312 1000,
.q0_R01 365088 .b .r bf], [.pair_01 8027828 .b .r .a bt bf bt,
.pair_01 4500188 .b .r .b bt bf bt,
.degu_lb 42264 .b .r .r bt bt bf 312 1000,
.pair_01 424594 .b .r .r bt bt bf], [.pair_u0 943810 .r .a .b bf bf bf,
.maxdeg0 3162649 .r .a .b bf bt bt,
.pair_u0 14586625 .r .a .r bf bt bt], [.pair_u0 4371781 .r .a .b bt bf bt], [.pair_u0 1335437 .r .b .b bf bt bf,
.pair_u0 31461839 .r .b .r bf bt bt], [.maxdeg0 5258337 .r .b .b bt bt bf,
.pair_u0 373063 .r .b .r bt bf bf,
.maxdeg0 7267978 .r .b .r bt bf bt], [.degu_lb 93492 .r .r .r bf bf bt 312 1000,
.light_uv 18254431 .r .r .r bf bf bt,
.degu_lb 136619 .r .r .r bf bt bt 312 1000], [.pair_01 2191377 .r .r .a bt bf bt,
.pair_01 13720795 .r .r .b bt bf bf,
.pair_01 26300109 .r .r .b bt bf bt,
.pair_01 25985456 .r .r .r bt bf bf,
.pair_01 10086270 .r .r .r bt bf bt,
.pair_u0 3986381 .r .r .r bt bt bf,
.q0_Ru0 316145 .r .r bt]⟩,
  sosAny := [.q0w_q0B 241 (v3 (-1) (-25) 10),
.q0w_VNau 29420 (v3 (-25) 10 12),
.q0v 254 (v16 (-7) (-10) 6 0 (-10) (-10) 6 (-2) 20 (-25) 0 (-10) 20 (-25) 7 (-22)),
.q0v 4525 (v16 23 7 (-9) 13 8 7 (-9) (-17) (-25) 7 13 8 (-25) 7 (-19) 20),
.q0v 323 (v16 2 17 (-18) (-16) 17 17 (-18) (-1) 24 (-25) (-16) 17 24 (-25) (-15) 16)],
  sosC0 := ⟨[.q1w_lightuv 12627 .a (v6 9 0 15 (-11) 25 (-21)),
.q1w_pairu0 19287 .a (v6 3 0 (-23) (-25) 12 2),
.q1w_maxnbr 29673 .a (v6 (-22) 0 18 0 25 5)], [.q1w_pairv0 2310 .b (v6 25 25 25 0 (-25) (-25)),
.q1w_maxdeg 13549 .b (v6 17 16 25 0 (-20) (-20)),
.q1w_pairv0 2780 .b (v6 17 (-25) (-5) 0 4 (-18))], [.q1w_lightuv 3614 .r (v6 0 22 0 (-25) 1 (-1)),
.q1w_maxdeg 27111 .r (v6 9 (-1) (-3) (-1) (-21) 25),
.q1w_lightuv 9018 .r (v6 23 (-1) 5 (-25) 16 (-20)),
.q1w_pairv0 10756 .r (v6 15 25 (-22) (-18) (-7) 8),
.q1w_maxdeg 37843 .r (v6 (-8) (-12) 13 (-2) 16 (-25)),
.q1w_maxdeg 30102 .r (v6 13 13 17 25 (-15) (-14)),
.q1w_pairu0 2354 .r (v6 24 (-25) 25 (-16) 2 5),
.q1w_pairu0 4029 .r (v6 0 22 3 (-25) (-16) 19),
.q1w_pairv0 1447 .r (v6 17 (-25) (-9) 7 2 (-11)),
.q1w_pairv0 5073 .r (v6 (-15) (-12) 25 1 8 (-14)),
.q1w_maxdeg 16127 .r (v6 25 25 23 9 (-25) (-23))]⟩,
  sosPair := ⟨[.q2v 601 .a .a bf (v12 (-5) 0 0 0 (-3) 5 5 (-10) 13 (-23) (-23) 25)], [.q2v 1353 .a .b bf (v12 2 1 0 0 (-6) 0 7 0 (-4) 16 19 (-25)),
.q2v 1464 .a .b bf (v12 19 (-25) 0 0 (-2) 0 (-2) 0 (-1) (-7) (-11) 9),
.q2v 4275 .a .b bf (v12 (-6) 12 0 0 9 0 (-6) 0 (-8) 8 25 (-16))], [.q2v 940 .a .b bt (v12 (-14) 5 0 0 (-25) 0 20 0 19 (-8) (-25) 0),
.q2v 1102 .a .b bt (v12 (-11) 19 0 0 (-12) 0 18 0 0 25 (-12) 0)], [.q2v 2444 .a .r bf (v12 0 3 0 0 2 (-14) (-14) 25 (-1) 15 (-20) 7),
.q2v 813 .a .r bf (v12 2 1 0 0 (-14) 18 24 (-25) (-7) 9 6 (-3)),
.q2v 5923 .a .r bf (v12 0 (-21) 0 0 3 (-14) 15 0 8 (-14) 14 (-25))], [], [], [], [.q2v 1587 .b .b bf (v12 (-3) 0 0 8 3 0 0 0 (-1) (-8) (-8) 25),
.q2v 2721 .b .b bf (v12 (-5) (-6) (-6) 2 (-9) 0 0 0 13 (-25) (-25) 13),
.q2v 7843 .b .b bf (v12 0 25 (-25) 0 0 0 0 0 0 18 (-18) 0)], [.q2v 164 .b .r bf (v12 22 (-25) (-24) 16 (-8) 1 0 0 9 (-9) (-11) (-5)),
.q2v 4139 .b .r bf (v12 (-4) (-9) 8 20 8 2 0 0 (-5) (-11) 15 25),
.q2v 1010 .b .r bf (v12 (-19) 17 (-5) 9 14 (-13) 0 0 6 (-2) (-25) 25),
.q2v 7037 .b .r bf (v12 1 (-23) 16 4 (-6) 5 0 0 0 (-5) 25 (-22)),
.q2v 3643 .b .r bf (v12 1 10 7 (-25) (-5) 1 0 0 (-6) 16 (-5) (-17))], [.q2v 4735 .b .r bt (v12 (-4) (-3) (-3) 0 (-24) 18 0 0 15 (-25) (-6) 0),
.q2v 5970 .b .r bt (v12 (-10) (-5) 25 0 (-6) 14 0 0 (-11) 3 19 0),
.q2v 62922 .b .r bt (v12 0 21 (-3) 0 4 25 0 0 (-14) 8 (-16) 0)], [], [], [], [], [.q2v 12248 .r .r bf (v12 0 (-12) 12 0 0 (-17) 17 0 0 (-25) 25 0)], [.q2v 18683 .r .r bt (v12 0 (-4) 4 0 0 (-20) 20 0 0 (-25) 25 0),
.q2v 47935 .r .r bt (v12 0 14 (-14) 0 0 6 (-6) 0 0 25 (-25) 0)]⟩
}
private abbrev cert_C13_lin : List LinItem := cert_C13_b.allLin
private abbrev cert_C13_sos : List SosItem := cert_C13_b.allSos
private theorem cert_C13_bok : cert_C13_b.ok = true := by decide +kernel
private theorem cert_C13_valid : certValid cert_C13_cfg cert_C13_lin cert_C13_sos = true := by decide +kernel
private theorem cert_C13_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C13_b) orb)) = true := by decide +kernel
private theorem cert_C13_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C13_b) orb)) = true := by decide +kernel
private theorem cert_C13_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C13_lin cert_C13_sos) g)) = true := allCanons_neg_of_buckets cert_C13_b cert_C13_bok (allCanonOrbits_all_of_2 _ cert_C13_n0 cert_C13_n1)

/-- Certificate `C14` (`C14_tc3_Delta_3_10`, mode `max_deg_max_nbr`, max_val = `-2281872`). -/
private abbrev cert_C14_cfg : CertCfg := ⟨true, false, true, 3, 25, 1, 8, 0, 1, 0, 1, 1, 1, 312, 1000, 3, 10, 312, 1000⟩
private def cert_C14_b : CertBuckets := {
  linAny := [.fcut_1AB_wR 1516010],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.pair_u0 408177799 .a .a .a bf bf bf,
.maxnbr 70402396987 .a .a .a bf bf bf,
.pair_u0 176769571084 .a .a .b bf bf bf,
.maxnbr 109618454527 .a .a .b bf bf bf,
.maxnbr 362377064231 .a .a .b bf bt bf,
.degu_lb 119319614882 .a .a .b bf bt bt 3 10,
.light_uv 97720267574 .a .a .b bf bt bt,
.pair_u0 161434584772 .a .a .b bf bt bt,
.degu_lb 16412149441 .a .a .r bf bf bf 3 10,
.maxnbr 366608161784 .a .a .r bf bf bf,
.maxnbr 19416996265 .a .a .r bf bt bf,
.degu_lb 101509826164 .a .a .r bf bt bt 3 10,
.light_uv 47232519961 .a .a .r bf bt bt,
.pair_u0 53038790050 .a .a .r bf bt bt,
.q0_R01 2195693211 .a .a bf], [.light_uv 133601666862 .a .b .b bf bt bf,
.pair_u0 24369841041 .a .b .b bf bt bf,
.degu_lb 57652087211 .a .b .r bf bf bf 3 10,
.maxnbr 949216472699 .a .b .r bf bf bf,
.light_uv 285535824381 .a .b .r bf bf bt,
.pair_u0 63610017737 .a .b .r bf bf bt,
.maxnbr 820298768626 .a .b .r bf bt bf,
.degu_lb 229094856070 .a .b .r bf bt bt 3 10,
.light_uv 920196811533 .a .b .r bf bt bt,
.pair_u0 51083769621 .a .b .r bf bt bt,
.q0_Rv0 379378749 .a .b bf,
.q0_R01 4787120349 .a .b bf,
.e_lb 12124490373 .a .b bf 3 25], [.degu_lb 13139863646 .a .b .b bt bt bf 3 10,
.light_uv 91981906390 .a .b .b bt bt bf,
.light_uv 73505203110 .a .b .r bt bf bf,
.pair_u0 440950850656 .a .b .r bt bf bf,
.degu_lb 149443955905 .a .b .r bt bf bt 3 10,
.light_uv 475374649596 .a .b .r bt bf bt,
.pair_u0 94179481288 .a .b .r bt bf bt,
.light_uv 37031835889 .a .b .r bt bt bf,
.pair_u0 355481524253 .a .b .r bt bt bf,
.e_lb 9819794976 .a .b bt 3 25], [.degu_lb 41688308976 .a .r .r bf bf bf 3 10,
.light_uv 22603569558 .a .r .r bf bf bf,
.pair_u0 143075859550 .a .r .r bf bf bf,
.pair_u0 304148248646 .a .r .r bf bt bf,
.maxnbr 168715602999 .a .r .r bf bt bf,
.degu_lb 84918431003 .a .r .r bf bt bt 3 10,
.maxnbr 253828496075 .a .r .r bf bt bt,
.q0_R01 4945353373 .a .r bf,
.e_lb 2791539806 .a .r bf 3 25], [.e_lb 650839547 .a .r bt 3 25], [.pair_u0 26075186292 .b .a .r bf bt bt], [], [.degu_lb 14967864777 .b .b .r bf bf bt 3 10,
.light_uv 38592247209 .b .b .r bf bf bt,
.light_uv 17778434372 .b .b .r bf bt bt,
.e_lb 13270863162 .b .b bf 3 25], [.degu_lb 27963290919 .b .r .r bf bf bt 3 10,
.degu_lb 105623520328 .b .r .r bf bt bf 3 10,
.light_uv 466966281346 .b .r .r bf bt bf,
.degu_lb 89264210945 .b .r .r bf bt bt 3 10,
.light_uv 501333764133 .b .r .r bf bt bt,
.q0_R01 43716 .b .r bf,
.e_lb 6751945108 .b .r bf 3 25], [.pair_01 595713071664 .b .r .a bt bf bt,
.pair_01 1129715788339 .b .r .a bt bt bf,
.pair_01 340205531996 .b .r .b bt bf bf,
.pair_01 321779368371 .b .r .r bt bf bf,
.degu_lb 8708657299 .b .r .r bt bt bf 3 10,
.pair_u0 5886858956 .b .r .r bt bt bf,
.pair_01 920286020474 .b .r .r bt bt bf,
.e_lb 4363542615 .b .r bt 3 25], [.pair_u0 70525516591 .r .a .b bf bt bt,
.pair_u0 28010164138 .r .a .r bf bt bt], [], [], [.pair_u0 4151428978 .r .b .r bt bt bf], [.degu_lb 4001871204 .r .r .r bf bf bf 3 10,
.degu_lb 34669402798 .r .r .r bf bf bt 3 10,
.e_lb 802406779 .r .r bf 3 25], [.pair_01 52010973714 .r .r .a bt bf bt,
.pair_01 543338165989 .r .r .b bt bf bf,
.pair_01 363538346932 .r .r .b bt bf bt,
.pair_01 431073298180 .r .r .r bt bf bf,
.pair_01 151577848571 .r .r .r bt bf bt,
.q0_Rv0 10531081 .r .r bt]⟩,
  sosAny := [.q0v 206216 (v16 28 (-19) 14 33 (-17) (-19) 14 (-60) (-58) 29 33 (-17) (-58) 29 17 (-40)),
.q0v 10688381 (v16 14 (-11) (-25) 0 (-14) (-11) (-25) 60 (-3) 34 0 (-14) (-3) 34 (-18) 19),
.q0w_VNau 2119619 (v3 (-59) (-60) 59),
.q0w_VNav 1949715 (v3 45 (-60) (-3)),
.q0w_elb 3720387 3 25 (v3 (-6) 27 60),
.q0v 9286165 (v16 60 (-2) (-11) 37 4 (-2) (-11) (-29) (-51) 7 37 4 (-51) 7 (-27) (-5))],
  sosC0 := ⟨[.q1w_pairu0 13244504 .a (v6 60 0 (-20) 0 (-51) 43),
.q1w_pairu0 3422472 .a (v6 (-58) 0 (-33) (-60) 38 (-5)),
.q1w_maxnbr 45618152 .a (v6 (-18) 0 (-8) 13 7 (-60))], [.q1w_pairv0 33373077 .b (v6 (-60) (-47) (-14) 0 28 59),
.q1w_d0 10000 .b 312 1000 (v6 60 50 (-55) 0 (-8) (-21)),
.q1w_pairv0 2994476 .b (v6 2 (-13) 19 0 (-53) 60),
.q1w_maxdeg 193904190 .b (v6 (-19) (-6) (-32) 0 60 (-32)),
.q1w_pairv0 3686039 .b (v6 17 (-28) (-52) 0 (-17) 60),
.q1w_maxdeg 6342583 .b (v6 (-3) 30 (-33) 0 60 (-59)),
.q1w_maxdeg 14833320 .b (v6 (-55) (-10) 60 0 19 (-16)),
.q1w_pairu0 2857914 .b (v6 (-38) 12 (-22) 0 12 (-60)),
.q1w_pairu0 72917638 .b (v6 29 (-60) 24 0 24 (-34))], [.q1w_lightuv 43136045 .r (v6 (-60) (-22) 54 (-20) 16 (-30)),
.q1w_lightuv 9184993 .r (v6 (-37) 6 (-41) 6 (-30) 60),
.q1w_d0 30299 .r 312 1000 (v6 (-60) (-60) (-59) (-60) 60 59),
.q1w_pairu0 24487139 .r (v6 60 (-5) (-21) (-35) 6 (-7)),
.q1w_pairu0 22441719 .r (v6 4 60 (-46) 13 (-19) 53),
.q1w_pairu0 46340203 .r (v6 (-12) 55 (-45) 27 (-16) 60),
.q1w_maxdeg 13048209 .r (v6 60 (-14) (-49) (-5) (-28) 20),
.q1w_maxdeg 63366624 .r (v6 22 (-3) (-44) 47 (-29) 60),
.q1w_pairu0 43885994 .r (v6 60 (-19) (-8) (-50) 11 (-27)),
.q1w_maxdeg 190187482 .r (v6 7 2 (-31) 56 (-26) 60)]⟩,
  sosPair := ⟨[.q2v 14629183 .a .a bf (v12 (-43) 0 0 0 9 60 60 50 (-3) 42 42 40),
.q2v 5587210 .a .a bf (v12 29 0 0 0 (-42) 49 49 (-49) (-31) 60 60 (-53))], [.q2v 6641473 .a .b bf (v12 (-7) 39 0 0 20 0 (-36) 0 1 (-4) (-41) 60),
.q2v 31708494 .a .b bf (v12 (-9) 30 0 0 15 0 (-13) 0 (-8) 16 (-44) 60),
.q2v 2647558 .a .b bf (v12 25 (-47) 0 0 (-37) 0 23 0 15 (-13) 23 (-60))], [.q2v 45695 .a .b bt (v12 (-2) (-2) 0 0 60 0 (-52) 0 (-17) (-39) 60 0),
.q2v 12936161 .a .b bt (v12 15 60 0 0 (-36) 0 (-52) 0 (-16) 45 (-36) 0)], [.q2v 888152 .a .r bf (v12 (-10) 17 0 0 22 (-10) (-26) 14 26 (-29) (-48) 60),
.q2v 11036597 .a .r bf (v12 8 (-38) 0 0 (-21) 9 59 (-41) (-17) 6 48 (-60)),
.q2v 5258923 .a .r bf (v12 (-11) 29 0 0 5 (-6) (-54) 60 24 1 (-48) 47),
.q2v 776656 .a .r bf (v12 (-3) 35 0 0 1 25 (-60) 57 (-11) 39 (-26) 52)], [], [], [], [.q2v 15925203 .b .b bf (v12 0 45 (-45) 0 0 0 0 0 0 60 (-60) 0),
.q2v 11350112 .b .b bf (v12 (-5) 19 19 59 (-23) 0 0 0 (-27) 18 18 60)], [.q2v 14049322 .b .r bf (v12 27 14 33 7 (-37) (-60) 0 0 7 (-15) 10 (-12)),
.q2v 158472 .b .r bf (v12 (-8) 17 56 (-60) (-8) 14 0 0 (-15) (-25) 32 18)], [.q2v 161929088 .b .r bt (v12 35 (-60) (-60) 0 36 (-59) 0 0 60 (-35) (-35) 0),
.q2v 2535222 .b .r bt (v12 11 30 (-29) 0 (-11) 14 0 0 16 60 (-59) 0),
.q2v 30616464 .b .r bt (v12 (-1) 23 (-50) 0 (-3) 45 0 0 17 57 (-60) 0),
.q2v 347558257 .b .r bt (v12 11 31 (-42) 0 (-14) 27 0 0 16 57 (-60) 0)], [], [], [], [], [], [.q2v 197754458 .r .r bt (v12 0 36 (-36) 0 0 60 (-60) 0 0 59 (-59) 0),
.q2v 6089500 .r .r bt (v12 0 31 (-31) 0 0 46 (-46) 0 0 60 (-60) 0)]⟩
}
private abbrev cert_C14_lin : List LinItem := cert_C14_b.allLin
private abbrev cert_C14_sos : List SosItem := cert_C14_b.allSos
private theorem cert_C14_bok : cert_C14_b.ok = true := by decide +kernel
private theorem cert_C14_valid : certValid cert_C14_cfg cert_C14_lin cert_C14_sos = true := by decide +kernel
private theorem cert_C14_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C14_b) orb)) = true := by decide +kernel
private theorem cert_C14_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C14_b) orb)) = true := by decide +kernel
private theorem cert_C14_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C14_lin cert_C14_sos) g)) = true := allCanons_neg_of_buckets cert_C14_b cert_C14_bok (allCanonOrbits_all_of_2 _ cert_C14_n0 cert_C14_n1)

/-- Certificate `C15` (`C15_tc3_eR_9_200`, mode `max_edge`, max_val = `-50256`). -/
private abbrev cert_C15_cfg : CertCfg := ⟨false, false, true, 3, 25, 1, 8, 9, 200, 0, 1, 1, 1, 3, 10, 0, 1, 3, 10⟩
private def cert_C15_b : CertBuckets := {
  linAny := [],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.du_le_dv 479554 .a .a .r bf bt bt,
.e_lb 7481 .a .a bf 3 25,
.eR_lb 24773 .a .a bf 9 200], [.eR_lb 95079 .a .b bf 9 200], [.maxe_01 6842874 .a .b .b bt bf bf,
.maxe_01 2853617 .a .b .r bt bf bf,
.maxe_u0 4217299 .a .b .r bt bf bf,
.du_le_dv 2400172 .a .b .r bt bt bf], [.du_le_dv 636528 .a .r .r bf bt bt,
.e_lb 19349 .a .r bf 3 25,
.eR_lb 23444 .a .r bf 9 200], [.maxe_01 1238176 .a .r .a bt bf bf,
.maxe_01 1709237 .a .r .a bt bf bt,
.pair_01 1712511 .a .r .b bt bf bt,
.maxe_01 3034738 .a .r .b bt bf bt,
.maxe_01 3039422 .a .r .b bt bt bf,
.maxe_01 47462244 .a .r .r bt bf bf,
.maxe_01 19372320 .a .r .r bt bt bf,
.e_lb 854829 .a .r bt 3 25,
.eR_lb 184861 .a .r bt 9 200], [.maxe_v0 235399 .b .a .b bf bf bf,
.maxe_v0 702828 .b .a .b bf bf bt,
.maxe_v0 5568073 .b .a .r bf bf bt,
.maxe_v0 1402102 .b .a .r bf bt bf,
.maxe_v0 1614629 .b .a .r bf bt bt], [.maxe_v0 466788 .b .a .a bt bt bf,
.maxe_v0 990041 .b .a .b bt bf bf], [.maxe_v0 183032 .b .b .r bf bt bf,
.eR_lb 72737 .b .b bf 9 200], [], [.maxe_01 1531915 .b .r .a bt bf bf,
.maxe_01 9452765 .b .r .a bt bf bt,
.maxe_01 1649599 .b .r .a bt bt bf,
.maxe_01 12410569 .b .r .b bt bf bf,
.maxe_01 20267358 .b .r .b bt bf bt,
.maxe_01 47098140 .b .r .r bt bf bf,
.maxe_01 20203387 .b .r .r bt bf bt,
.maxe_01 10169178 .b .r .r bt bt bf,
.maxe_v0 4153584 .b .r .r bt bt bf,
.e_lb 1048170 .b .r bt 3 25,
.eR_lb 86056 .b .r bt 9 200], [.q0_Ru0 76765 .r .a bf], [.q0_Ru0 52887 .r .a bt,
.q0_Rv0 288466 .r .a bt], [.q0_Ru0 140573 .r .b bf], [.q0_Ru0 329643 .r .b bt,
.q0_Rv0 339685 .r .b bt], [.q0_Ru0 324309 .r .r bf,
.q0_Rv0 81679 .r .r bf], [.maxe_01 21831119 .r .r .a bt bf bt,
.maxe_01 1537001 .r .r .b bt bf bt,
.maxe_01 57878693 .r .r .r bt bf bf,
.maxe_01 60958807 .r .r .r bt bf bt,
.q0_Ru0 1673222 .r .r bt,
.q0_Rv0 1946148 .r .r bt,
.e_lb 148790 .r .r bt 3 25,
.eR_lb 278532 .r .r bt 9 200]⟩,
  sosAny := [.q0w_elb 168 3 25 (v3 25 (-25) 0),
.q0v 3667 (v16 (-2) 10 10 0 (-14) 10 10 (-25) (-3) 21 0 (-14) (-3) 21 4 3),
.q0w_VNav 888 (v3 (-7) (-25) 15),
.q0w_elb 100 3 25 (v3 (-14) (-25) 16),
.q0v 1342 (v16 6 16 (-4) (-6) 16 16 (-4) 7 2 10 (-6) 16 2 10 7 (-25)),
.q0v 3132 (v16 (-25) (-7) (-9) 19 1 (-7) (-9) 6 (-10) 25 19 1 (-10) 25 (-3) (-2)),
.q0w_elb 792 3 25 (v3 (-13) (-7) 25),
.q0v 1417 (v16 (-23) (-7) (-4) (-21) 10 (-7) (-4) (-6) 14 (-14) (-21) 10 14 (-14) 9 25),
.q0v 3183 (v16 (-1) (-2) 5 2 (-8) (-2) 5 11 11 3 2 (-8) 11 3 (-25) 11),
.q0v 2596 (v16 13 (-20) 22 (-12) 11 (-20) 22 (-9) (-8) 25 (-12) 11 (-8) 25 5 11),
.q0v 3337 (v16 19 (-10) 1 (-8) (-17) (-10) 1 (-25) 21 (-4) (-8) (-17) 21 (-4) 5 (-24)),
.q0w_q0R 127 (v3 (-25) (-18) 20)],
  sosC0 := ⟨[.q1w_dudv 10036 .a (v6 5 0 (-17) (-10) 4 (-25)),
.q1w_maxeu0 6679 .a (v6 (-2) 0 25 (-8) (-20) 17),
.q1w_lightuv 5105 .a (v6 (-9) 0 15 19 (-12) 25),
.q1w_pairu0 7637 .a (v6 10 0 (-6) 10 (-13) 25),
.q1w_pairv0 4686 .a (v6 0 0 12 25 (-15) 17),
.q1w_pairv0 7470 .a (v6 12 0 (-25) (-5) (-4) 22),
.q1w_lightuv 1243 .a (v6 (-10) 0 (-7) (-24) 12 25),
.q1w_lightuv 1785 .a (v6 (-25) 0 (-10) 11 13 (-9)),
.q1w_pairu0 5974 .a (v6 25 0 (-2) 1 (-14) 4)], [.q1w_lightuv 5861 .b (v6 13 14 (-25) 0 10 (-23)),
.q1w_dudv 8424 .b (v6 (-16) 25 (-9) 0 5 (-16)),
.q1w_pairu0 5296 .b (v6 (-10) (-8) 4 0 6 (-25)),
.q1w_lightuv 4323 .b (v6 (-25) (-18) 13 0 0 23),
.q1w_pairu0 5460 .b (v6 0 (-25) (-14) 0 19 (-13)),
.q1w_maxev0 12350 .b (v6 (-12) (-4) (-8) 0 22 (-25)),
.q1w_d0 724 .b 3 10 (v6 24 8 (-7) 0 1 (-25)),
.q1w_maxev0 18102 .b (v6 16 (-25) (-8) 0 (-7) 6),
.q1w_lightuv 1860 .b (v6 (-21) 6 7 0 3 (-25)),
.q1w_pairv0 4827 .b (v6 22 25 (-4) 0 (-6) (-25))], [.q1w_d0 2848 .r 3 10 (v6 2 (-7) (-6) (-2) (-14) 25),
.q1w_pairu0 15115 .r (v6 8 5 6 0 7 (-25)),
.q1w_d0 564 .r 3 10 (v6 (-7) 11 (-25) (-8) 15 9),
.q1w_dudv 5993 .r (v6 10 22 (-16) (-25) 6 8)]⟩,
  sosPair := ⟨[.q2v 5252 .a .a bf (v12 0 0 0 0 0 (-8) 8 0 0 (-25) 25 0),
.q2v 7930 .a .a bf (v12 (-11) 0 0 0 (-18) (-6) (-6) (-2) 17 (-16) (-16) (-25)),
.q2v 11970 .a .a bf (v12 (-13) 0 0 0 (-2) 2 2 8 0 13 13 25),
.q2v 32075 .a .a bf (v12 0 0 0 0 0 11 (-11) 0 0 25 (-25) 0)], [.q2v 519 .a .b bf (v12 (-5) 2 0 0 7 0 7 0 0 (-6) (-25) (-4)),
.q2v 13947 .a .b bf (v12 1 18 0 0 (-4) 0 (-4) 0 (-7) 25 (-10) 14)], [.q2v 10180 .a .b bt (v12 (-25) 3 0 0 10 0 4 0 0 (-25) 23 0),
.q2v 185 .a .b bt (v12 7 (-1) 0 0 (-21) 0 (-4) 0 0 7 25 0),
.q2v 6450 .a .b bt (v12 11 (-4) 0 0 20 0 8 0 (-3) (-1) (-25) 0),
.q2v 11164 .a .b bt (v12 (-6) 22 0 0 (-14) 0 (-15) 0 0 25 (-19) 0),
.q2v 3723 .a .b bt (v12 21 (-19) 0 0 13 0 0 0 (-6) 25 14 0),
.q2v 30580 .a .b bt (v12 (-17) 4 0 0 (-5) 0 (-12) 0 5 25 (-8) 0),
.q2v 4901 .a .b bt (v12 (-11) (-14) 0 0 (-14) 0 0 0 19 (-25) (-14) 0)], [], [.q2v 10017 .a .r bt (v12 (-15) (-14) 0 0 (-11) 0 1 0 25 (-22) (-10) 0),
.q2v 985 .a .r bt (v12 14 (-25) 0 0 2 3 5 0 (-4) (-11) 5 0),
.q2v 11613 .a .r bt (v12 4 4 0 0 (-3) 4 5 0 4 (-25) 22 0),
.q2v 1629 .a .r bt (v12 6 (-20) 0 0 (-17) (-7) 4 0 21 (-19) (-25) 0),
.q2v 20583 .a .r bt (v12 (-1) (-5) 0 0 (-2) (-2) 17 0 3 (-25) 16 0),
.q2v 7516 .a .r bt (v12 2 25 0 0 (-2) 3 9 0 (-15) 3 7 0)], [], [], [.q2v 55595 .b .b bf (v12 0 12 (-12) 0 0 0 0 0 0 25 (-25) 0)], [.q2v 1116 .b .r bf (v12 (-19) 4 16 (-7) 9 (-22) 0 0 (-17) 25 (-19) 7),
.q2v 4960 .b .r bf (v12 (-1) 1 (-12) (-15) (-7) (-22) 0 0 20 (-1) (-11) (-25)),
.q2v 5023 .b .r bf (v12 (-19) (-2) (-16) (-10) (-1) (-2) 0 0 0 25 (-1) 17)], [.q2v 1380 .b .r bt (v12 12 25 0 0 0 (-23) 0 0 3 0 (-12) 0),
.q2v 1906 .b .r bt (v12 (-16) 1 7 0 (-1) (-12) 0 0 22 (-25) (-9) 0),
.q2v 11984 .b .r bt (v12 10 8 (-7) 0 8 (-12) 0 0 (-8) (-3) 25 0),
.q2v 15850 .b .r bt (v12 6 25 (-6) 0 (-7) 13 0 0 (-12) 22 (-4) 0),
.q2v 2665 .b .r bt (v12 4 (-10) (-25) 0 6 (-17) 0 0 5 15 (-12) 0),
.q2v 19266 .b .r bt (v12 (-16) 14 (-6) 0 2 10 0 0 3 9 (-25) 0)], [], [], [], [], [.q2v 47021 .r .r bf (v12 0 (-21) 21 0 0 (-20) 20 0 0 (-25) 25 0),
.q2v 10756 .r .r bf (v12 0 0 0 0 0 16 (-16) 0 0 25 (-25) 0),
.q2v 61046 .r .r bf (v12 0 10 (-10) 0 0 5 (-5) 0 0 25 (-25) 0)], [.q2v 7570 .r .r bt (v12 0 1 (-1) 0 0 0 0 0 0 (-25) 25 0),
.q2v 87063 .r .r bt (v12 0 10 (-10) 0 0 15 (-15) 0 0 25 (-25) 0),
.q2v 39350 .r .r bt (v12 7 7 7 0 (-1) 6 6 0 (-25) 6 6 0)]⟩
}
private abbrev cert_C15_lin : List LinItem := cert_C15_b.allLin
private abbrev cert_C15_sos : List SosItem := cert_C15_b.allSos
private theorem cert_C15_bok : cert_C15_b.ok = true := by decide +kernel
private theorem cert_C15_valid : certValid cert_C15_cfg cert_C15_lin cert_C15_sos = true := by decide +kernel
private theorem cert_C15_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C15_b) orb)) = true := by decide +kernel
private theorem cert_C15_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C15_b) orb)) = true := by decide +kernel
private theorem cert_C15_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C15_lin cert_C15_sos) g)) = true := allCanons_neg_of_buckets cert_C15_b cert_C15_bok (allCanonOrbits_all_of_2 _ cert_C15_n0 cert_C15_n1)

/-- Certificate `C16` (`C16_tc3_eAB_2_125`, mode `max_edge`, max_val = `-2898`). -/
private abbrev cert_C16_cfg : CertCfg := ⟨false, false, true, 3, 25, 1, 8, 0, 1, 0, 1, 2, 125, 3, 10, 0, 1, 3, 10⟩
private def cert_C16_b : CertBuckets := {
  linAny := [.fcut_1AB_wR 183226],
  linC0 := ⟨[], [], []⟩,
  linPair := ⟨[.maxe_u0 16809720 .a .a .b bf bt bf,
.maxe_u0 10569719 .a .a .b bf bt bt,
.maxe_u0 128546 .a .a .r bf bf bf,
.du_le_dv 2662385 .a .a .r bf bf bt,
.maxe_u0 1019131 .a .a .r bf bt bt,
.q0_R01 309 .a .a bf,
.e_lb 39066 .a .a bf 3 25,
.eAB_ub 1143 .a .a bf 2 125], [.maxe_u0 8801650 .a .b .r bf bf bt,
.maxe_u0 13586317 .a .b .r bf bt bt,
.q0_R01 8922 .a .b bf,
.e_lb 261180 .a .b bf 3 25,
.eAB_ub 25847 .a .b bf 2 125], [.maxe_01 641041 .a .b .a bt bf bt,
.maxe_01 550284 .a .b .b bt bf bf,
.maxe_01 2876923 .a .b .r bt bf bf,
.maxe_u0 9426222 .a .b .r bt bf bf,
.maxe_01 10081683 .a .b .r bt bf bt,
.maxe_u0 5255560 .a .b .r bt bf bt,
.maxe_01 1212509 .a .b .r bt bt bf,
.du_le_dv 4040702 .a .b .r bt bt bf,
.e_lb 596250 .a .b bt 3 25], [.maxe_u0 1626704 .a .r .r bf bf bf,
.maxe_u0 802453 .a .r .r bf bt bf,
.e_lb 57274 .a .r bf 3 25,
.eAB_ub 187608 .a .r bf 2 125], [.maxe_01 2625829 .a .r .a bt bf bf,
.maxe_01 2767443 .a .r .a bt bf bt,
.maxe_01 5672067 .a .r .b bt bf bf,
.maxe_01 1854215 .a .r .b bt bf bt,
.maxe_01 4649293 .a .r .b bt bt bf,
.maxe_01 20118491 .a .r .r bt bf bf,
.maxe_01 18410582 .a .r .r bt bf bt,
.maxe_01 13453963 .a .r .r bt bt bf,
.q0_Rv0 59875 .a .r bt,
.e_lb 684316 .a .r bt 3 25,
.eAB_ub 71443 .a .r bt 2 125], [.maxe_v0 138012 .b .a .b bf bf bt,
.maxe_v0 2595238 .b .a .r bf bf bt,
.maxe_v0 5315826 .b .a .r bf bt bt], [.maxe_v0 3281718 .b .a .r bt bf bt], [.maxe_v0 646414 .b .b .r bf bf bf,
.du_le_dv 686670 .b .b .r bf bt bt,
.e_lb 230190 .b .b bf 3 25,
.eAB_ub 70408 .b .b bf 2 125], [.maxe_v0 9201075 .b .r .r bf bf bf,
.maxe_v0 3827427 .b .r .r bf bf bt,
.maxe_v0 2266592 .b .r .r bf bt bf,
.q0_R01 237 .b .r bf,
.e_lb 21912 .b .r bf 3 25,
.eAB_ub 158198 .b .r bf 2 125], [.maxe_01 2549986 .b .r .a bt bf bf,
.maxe_01 6348963 .b .r .b bt bf bf,
.maxe_01 4049644 .b .r .b bt bf bt,
.maxe_01 16525336 .b .r .r bt bf bf,
.maxe_01 9185116 .b .r .r bt bf bt,
.maxe_01 12415900 .b .r .r bt bt bf,
.e_lb 243387 .b .r bt 3 25,
.eAB_ub 173384 .b .r bt 2 125], [], [.q0_Ru0 5944 .r .a bt], [], [], [.du_le_dv 1234500 .r .r .r bf bf bt,
.q0_R01 22 .r .r bf,
.eAB_ub 50598 .r .r bf 2 125], [.maxe_01 1699145 .r .r .a bt bf bf,
.maxe_01 3436295 .r .r .b bt bf bf,
.pair_01 478521 .r .r .b bt bf bt,
.maxe_01 4028381 .r .r .b bt bf bt,
.maxe_01 8464658 .r .r .r bt bf bf,
.maxe_01 14274347 .r .r .r bt bf bt,
.e_lb 435311 .r .r bt 3 25,
.eAB_ub 350090 .r .r bt 2 125]⟩,
  sosAny := [.q0v 628 (v16 (-7) 7 (-21) (-16) 4 7 (-21) (-24) 25 (-4) (-16) 4 25 (-4) (-8) 21),
.q0v 258 (v16 16 4 0 1 9 4 0 8 (-4) (-25) 1 9 (-4) (-25) (-1) 9),
.q0v 1979 (v16 (-25) 2 (-6) 3 18 2 (-6) 6 (-4) (-1) 3 18 (-4) (-1) 1 (-8)),
.q0w_q0R 159 (v3 (-15) (-25) 23),
.q0w_q0R 53 (v3 (-25) (-3) 13),
.q0w_eub 1165 1 8 (v3 (-17) (-25) 18),
.q0v 544 (v16 25 (-2) 15 23 (-3) (-2) 15 (-1) (-11) 0 23 (-3) (-11) 0 (-11) (-15)),
.q0v 2585 (v16 16 5 (-8) (-10) 13 5 (-8) (-4) (-7) 7 (-10) 13 (-7) 7 8 (-25)),
.q0v 907 (v16 2 8 (-21) 13 (-1) 8 (-21) (-25) (-11) 11 13 (-1) (-11) 11 (-3) 20),
.q0w_q0A 50 (v3 (-25) 22 1)],
  sosC0 := ⟨[.q1w_maxeu0 2488 .a (v6 13 0 (-25) 0 6 (-1)),
.q1w_lightuv 460 .a (v6 (-15) 0 (-19) (-6) 25 (-2)),
.q1w_dudv 19191 .a (v6 (-10) 0 (-6) 13 0 25),
.q1w_lightuv 4547 .a (v6 2 0 (-25) (-16) 4 21),
.q1w_lightuv 2244 .a (v6 6 0 10 (-13) 6 (-25)),
.q1w_lightuv 1401 .a (v6 (-25) 0 9 (-2) 13 2),
.q1w_pairu0 989 .a (v6 (-9) 0 (-2) (-25) 20 (-12)),
.q1w_pairv0 6205 .a (v6 8 0 (-5) 25 (-13) 10)], [.q1w_lightuv 73 .b (v6 25 19 (-20) 0 1 (-6)),
.q1w_pairu0 2350 .b (v6 (-3) 25 16 0 (-16) (-5)),
.q1w_maxev0 1557 .b (v6 12 0 25 0 0 (-21)),
.q1w_dudv 225 .b (v6 (-12) 2 (-8) 0 25 (-8)),
.q1w_maxev0 1556 .b (v6 (-25) 4 14 0 15 19),
.q1w_lightuv 8439 .b (v6 8 25 (-14) 0 (-3) 5),
.q1w_dudv 1452 .b (v6 25 1 3 0 (-1) (-25))], [.q1w_lightuv 124 .r (v6 18 10 (-25) (-6) 0 13),
.q1w_dudv 1480 .r (v6 9 9 (-20) 23 (-15) 25),
.q1w_dudv 2885 .r (v6 13 25 (-5) (-16) (-1) (-3)),
.q1w_dudv 1671 .r (v6 4 11 18 0 (-3) (-25)),
.q1w_d0 399 .r 3 10 (v6 21 (-4) 14 (-8) (-3) (-25)),
.q1w_pairu0 2376 .r (v6 20 (-13) 14 (-15) (-1) (-25)),
.q1w_pairv0 736 .r (v6 16 23 (-25) 13 (-8) 13)]⟩,
  sosPair := ⟨[.q2v 21904 .a .a bf (v12 0 0 0 0 0 23 (-23) 0 0 25 (-25) 0)], [.q2v 79 .a .b bf (v12 (-8) (-3) 0 0 8 0 (-16) 0 8 25 (-22) (-22)),
.q2v 8010 .a .b bf (v12 (-5) (-3) 0 0 9 0 25 0 (-8) (-15) 12 2)], [.q2v 7561 .a .b bt (v12 2 18 0 0 0 0 (-21) 0 0 25 (-24) 0),
.q2v 5146 .a .b bt (v12 (-3) 3 0 0 25 0 13 0 (-11) (-3) (-8) 0)], [.q2v 866 .a .r bf (v12 6 4 0 0 1 (-2) 1 (-25) (-1) 0 (-4) (-7))], [.q2v 250 .a .r bt (v12 13 (-18) 0 0 5 (-11) 14 0 (-11) (-20) 25 0),
.q2v 233 .a .r bt (v12 (-6) (-12) 0 0 (-4) 12 (-16) 0 20 (-25) (-2) 0),
.q2v 3110 .a .r bt (v12 (-9) 3 0 0 6 25 20 0 (-6) (-5) (-2) 0),
.q2v 854 .a .r bt (v12 12 (-25) 0 0 (-5) 0 3 0 8 12 (-5) 0),
.q2v 3242 .a .r bt (v12 1 (-15) 0 0 3 (-23) 12 0 (-4) (-21) 25 0)], [], [], [.q2v 4779 .b .b bf (v12 0 24 (-24) 0 0 0 0 0 0 25 (-25) 0)], [.q2v 670 .b .r bf (v12 2 (-2) (-25) (-3) (-13) (-13) 0 0 15 9 0 0)], [.q2v 914 .b .r bt (v12 14 (-22) (-8) 0 8 (-25) 0 0 4 (-23) 8 0),
.q2v 178 .b .r bt (v12 0 7 (-8) 0 14 (-25) 0 0 (-4) 9 3 0),
.q2v 5635 .b .r bt (v12 4 17 (-25) 0 (-12) 8 0 0 7 15 (-19) 0),
.q2v 294 .b .r bt (v12 8 12 (-3) 0 (-5) 13 0 0 (-14) (-25) 23 0),
.q2v 14 .b .r bt (v12 (-25) 11 (-6) 0 17 (-11) 0 0 16 14 (-20) 0)], [], [], [], [], [.q2v 5 .r .r bf (v12 12 5 5 (-25) 6 (-17) (-17) 9 3 (-3) (-3) (-25)),
.q2v 14083 .r .r bf (v12 0 (-25) 25 0 0 (-21) 21 0 0 (-23) 23 0)], [.q2v 2382 .r .r bt (v12 0 12 (-12) 0 0 8 (-8) 0 0 25 (-25) 0),
.q2v 16477 .r .r bt (v12 0 25 (-25) 0 0 16 (-16) 0 0 18 (-18) 0),
.q2v 6028 .r .r bt (v12 0 (-13) 13 0 0 (-25) 25 0 0 (-18) 18 0)]⟩
}
private abbrev cert_C16_lin : List LinItem := cert_C16_b.allLin
private abbrev cert_C16_sos : List SosItem := cert_C16_b.allSos
private theorem cert_C16_bok : cert_C16_b.ok = true := by decide +kernel
private theorem cert_C16_valid : certValid cert_C16_cfg cert_C16_lin cert_C16_sos = true := by decide +kernel
private theorem cert_C16_n0 : ((allCanonOrbits.drop 0).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C16_b) orb)) = true := by decide +kernel
private theorem cert_C16_n1 : ((allCanonOrbits.drop 68).take 68).all (fun orb => isNegInt (symEvalOrbit (evalBucketsFast cert_C16_b) orb)) = true := by decide +kernel
private theorem cert_C16_neg : allCanons.all (fun g => isNegInt (symEval (evalCert cert_C16_lin cert_C16_sos) g)) = true := allCanons_neg_of_buckets cert_C16_b cert_C16_bok (allCanonOrbits_all_of_2 _ cert_C16_n0 cert_C16_n1)

/- ## Section 5: Disjoint tightened child leaves H1..H4 and main reduction theorem -/

/-- `H1`: Sub-half-edge triple-sub-half non-4-colorable core (`e < 23n^2/200`, `Δ < 67n/250`,
`α < 357n/1000`, `δ < n/4`, `¬ G.Colorable 4`, ordered max-weight edge `uM ~ vM` with
`33n < 200 d(uM)`, `1000 e(G[R_M]) < 43 n^2`, `¬ (G.induce R_M).Colorable 2`; houses `M_22`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun v : V => (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 200 * e < 23 * n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 357 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v : V, 250 * d v < 67 * n) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v : V, let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce R).edgeSet.ncard < 43 * n ^ 2 ∧
      ¬ (G.induce R).Colorable 2) →
    (29 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H2`: Sub-half-edge triple-sub-half 4-colorable sliver (`n^2 < 9e`, `10000e < 1145n^2`,
`¬ G.Colorable 3`, `G.Colorable 4`, `Δ < 257n/1000`, `α < 356n/1000`, `δ < n/4`, `21 ≤ n → ∃ C_4`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun v : V => (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → G.Colorable 4 →
    n ^ 2 < 9 * e → 10000 * e < 1145 * n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 356 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v : V, 1000 * d v < 257 * n) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v : V, let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce R).edgeSet.ncard < 43 * n ^ 2) →
    (21 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H3`: Sub-half-edge triple-covering 4-colorable core (`n^2 < 9e`, `8e ≤ n^2`, `G.Colorable 4`,
`Δ < 312n/1000`, `α < 3n/8`, `δ ≤ n/4`, `3-col → 3n^2 < 25e ∧ Δ < 3n/10 ∧ 200 e(R_M) < 9n^2 ∧ 2n^2 < 125 e(AB)`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun v : V => (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 4 →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v : V, 1000 * d v < 312 * n) →
    (∃ v : V, 4 * d v ≤ n) →
    (∀ x y : V, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v : V, let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce R).edgeSet.ncard < 47 * n ^ 2 ∧
      (G.Colorable 3 → 3 * n ^ 2 < 25 * e ∧ (∀ x : V, 10 * d x < 3 * n) ∧
        200 * (G.induce R).edgeSet.ncard < 9 * n ^ 2 ∧
        2 * n ^ 2 < 125 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard)) →
    (21 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H4`: Sub-half-edge triple-covering non-4-colorable core (`934n^2 < 10000e`, `8e ≤ n^2`,
`¬ G.Colorable 4`, `Δ < 5n/16`, `α < 3n/8`, `δ ≤ n/4`, ordered max-weight edge `uM ~ vM` with
`41n < 250 d(uM)`, `1000 e(R_M) < 47n^2`, `3n^2 < 400 e(AB) < 176n^2/10`, `¬ (G.induce R_M).Colorable 2`;
houses Higman–Sims). -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun v : V => (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v : V, 16 * d v < 5 * n) →
    (∃ v : V, 4 * d v ≤ n) →
    (∀ x y : V, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v : V, let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce R).edgeSet.ncard < 47 * n ^ 2 ∧
      3 * n ^ 2 < 400 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard ∧
      250 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard < 11 * n ^ 2 ∧
      ¬ (G.induce R).Colorable 2) →
    (29 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2


theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1.H1 := by
  intro hH1 hH2 hH3 hH4 V _ G hTF hn12 he934 he8 h2D hmom hα h3col h4col hC5 hCaseB hquad hcub hVNa _ hB1
  classical
  by_contra hno
  push Not at hno
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  have hn : 0 < n := by omega
  have he_pos : 0 < e := by nlinarith
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2 :=
    fun V' hV' => hno V' hV'
  have hα38 : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n :=
    alpha_lt_3_8_of_le_eighth G hn hH hα he8
  have hδ14 : ∃ v : V, 4 * (G.neighborSet v).ncard ≤ n :=
    exists_min_deg_le_quarter G hn he8
  have hdeg38 : ∀ x : V, 8 * ((G.neighborSet x).ncard : ℤ) ≤ 3 * (n : ℤ) := fun x => by
    have hind : G.IsIndepSet (G.neighborSet x) := fun a ha b hb _ hab =>
      not_adj_of_cliqueFree_three hTF ha hab hb
    have := hα38 (G.neighborSet x) hind; omega
  have heAB_le_n2 : ∀ a b : V, ((G.induce (G.neighborSet a ∪ G.neighborSet b)).edgeSet.ncard : ℤ) ≤ (n : ℤ) ^ 2 := by
    intro a b
    have h1 : (G.induce (G.neighborSet a ∪ G.neighborSet b)).edgeSet.ncard ≤ e := by
      let f : (G.induce (G.neighborSet a ∪ G.neighborSet b)).edgeSet → G.edgeSet :=
        fun ⟨s, hs⟩ => ⟨Sym2.map Subtype.val s, by
          induction s using Sym2.ind with | _ x y => exact hs⟩
      have hf : Function.Injective f := by
        rintro ⟨s1, hs1⟩ ⟨s2, hs2⟩ heq
        apply Subtype.ext
        have hmap : Sym2.map Subtype.val s1 = Sym2.map Subtype.val s2 := congrArg Subtype.val heq
        exact Sym2.map.injective Subtype.val_injective hmap
      have hcard := Fintype.card_le_of_injective f hf
      have hc1 : Fintype.card (G.induce (G.neighborSet a ∪ G.neighborSet b)).edgeSet =
          (G.induce (G.neighborSet a ∪ G.neighborSet b)).edgeSet.ncard := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      have hc2 : Fintype.card G.edgeSet = e := by dsimp only [e]; rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      omega
    have h2 : e ≤ n ^ 2 := by omega
    exact_mod_cast le_trans h1 h2
  obtain ⟨uX, vX, huvX, hmaxUX, hmaxVX⟩ := exists_max_deg_max_nbr_pos G hn he_pos
  obtain ⟨uM, vM, huvM, hleM, hmaxM⟩ := exists_max_edge_subhalf G he_pos
  have hmodeX : (if true then
      (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet uX).ncard) ∧
      (∀ w : V, G.Adj uX w → (G.neighborSet w).ncard ≤ (G.neighborSet vX).ncard)
    else (G.neighborSet uX).ncard ≤ (G.neighborSet vX).ncard ∧
      (∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet uX).ncard + (G.neighborSet vX).ncard)) := by simpa using And.intro hmaxUX hmaxVX
  have hmodeM : (if false then
      (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet uM).ncard) ∧
      (∀ w : V, G.Adj uM w → (G.neighborSet w).ncard ≤ (G.neighborSet vM).ncard)
    else (G.neighborSet uM).ncard ≤ (G.neighborSet vM).ncard ∧
      (∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet uM).ncard + (G.neighborSet vM).ncard)) := by simpa using And.intro hleM hmaxM
  have h4e_M : 4 * e ≤ n * ((G.neighborSet uM).ncard + (G.neighborSet vM).ncard) :=
    four_mul_e_le_n_mul_max_edge G uM vM hmaxM
  have hC4_29 : 29 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := fun hn29 =>
    exists_C4_of_four_e_sq_gt G hTF (by
      have h1 : 934 ^ 2 * n ^ 4 < 10000 ^ 2 * e ^ 2 := by nlinarith
      have h2 : n ^ 2 * (n - 1) ≤ n ^ 3 :=
        calc n ^ 2 * (n - 1) ≤ n ^ 2 * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
          _ = n ^ 3 := by ring
      nlinarith)
  have he8z : 8 * (e : ℤ) ≤ 1 * (n : ℤ) ^ 2 := by
    have : 8 * (e : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast he8
    linarith
  have he934z : 934 * (n : ℤ) ^ 2 ≤ 10000 * (e : ℤ) := by
    exact_mod_cast (Nat.le_of_lt he934)
  have hDelta157 : ∀ x : V, 500 * (G.neighborSet x).ncard < 157 * n := by
    have huX : 500 * (G.neighborSet uX).ncard < 157 * n := by
      by_contra hge; push Not at hge
      exact cert_refute G uX vX cert_C1_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvX, hmodeX,
         fun h => absurd h Bool.false_ne_true, fun h => absurd h Bool.false_ne_true,
         he934z, he8z, by simp, by simp, by simpa using heAB_le_n2 uX vX,
         hdeg38, by dsimp; exact_mod_cast hge, hdeg38 uX⟩
        cert_C1_lin cert_C1_sos cert_C1_valid cert_C1_neg
    intro x; have := hmaxUX x; omega
  have hdeg157 : ∀ x : V, 500 * ((G.neighborSet x).ncard : ℤ) ≤ 157 * (n : ℤ) := fun x => by
    have := hDelta157 x; omega
  have hDelta516 : ∀ x : V, 16 * (G.neighborSet x).ncard < 5 * n := by
    have huX : 16 * (G.neighborSet uX).ncard < 5 * n := by
      by_contra hge; push Not at hge
      exact cert_refute G uX vX cert_C2_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvX, hmodeX,
         fun h => absurd h Bool.false_ne_true, fun h => absurd h Bool.false_ne_true,
         he934z, he8z, by simp, by simp, by simpa using heAB_le_n2 uX vX,
         hdeg157, by dsimp; exact_mod_cast hge, hdeg157 uX⟩
        cert_C2_lin cert_C2_sos cert_C2_valid cert_C2_neg
    intro x; have := hmaxUX x; omega
  have hdeg516 : ∀ x : V, 16 * ((G.neighborSet x).ncard : ℤ) ≤ 5 * (n : ℤ) := fun x => by
    have := hDelta516 x; omega
  have hduM41 : 41 * n < 250 * (G.neighborSet uM).ncard := by
    by_contra hle; push Not at hle
    exact cert_refute G uM vM cert_C3_cfg
      ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvM, hmodeM,
       fun h => absurd h Bool.false_ne_true, fun h => absurd h Bool.false_ne_true,
       he934z, he8z, by simp, by simp, by simpa using heAB_le_n2 uM vM,
       hdeg516, by simp, by dsimp; exact_mod_cast hle⟩
      cert_C3_lin cert_C3_sos cert_C3_valid cert_C3_neg
  have heR47 : 1000 * (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).edgeSet.ncard < 47 * n ^ 2 := by
    by_contra hge; push Not at hge
    exact cert_refute G uM vM cert_C4_cfg
      ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvM, hmodeM,
       fun h => absurd h Bool.false_ne_true, fun h => absurd h Bool.false_ne_true,
       he934z, he8z, by dsimp; exact_mod_cast hge, by simp, by simpa using heAB_le_n2 uM vM,
       hdeg516, by simp, hdeg516 uM⟩
      cert_C4_lin cert_C4_sos cert_C4_valid cert_C4_neg
  have heAB3 : 3 * n ^ 2 < 400 * (G.induce (G.neighborSet uM ∪ G.neighborSet vM)).edgeSet.ncard := by
    by_contra hle; push Not at hle
    exact cert_refute G uM vM cert_C5_cfg
      ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvM, hmodeM,
       fun h => absurd h Bool.false_ne_true, fun h => absurd h Bool.false_ne_true,
       he934z, he8z, by simp, by simp, by dsimp; exact_mod_cast hle,
       hdeg516, by simp, hdeg516 uM⟩
      cert_C5_lin cert_C5_sos cert_C5_valid cert_C5_neg
  have heAB11 : 250 * (G.induce (G.neighborSet uM ∪ G.neighborSet vM)).edgeSet.ncard < 11 * n ^ 2 := by
    by_contra hge; push Not at hge
    exact cert_refute G uM vM cert_C6_cfg
      ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvM, hmodeM,
       fun h => absurd h Bool.false_ne_true, fun h => absurd h Bool.false_ne_true,
       he934z, he8z, by simp, by dsimp; exact_mod_cast hge, by simpa using heAB_le_n2 uM vM,
       hdeg516, by simp, hdeg516 uM⟩
      cert_C6_lin cert_C6_sos cert_C6_valid cert_C6_neg
  by_cases hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n
  · have hDelta67 : ∀ x : V, 250 * (G.neighborSet x).ncard < 67 * n := by
      have huX : 250 * (G.neighborSet uX).ncard < 67 * n := by
        by_contra hge; push Not at hge
        exact cert_refute G uX vX cert_C7_cfg
          ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvX, hmodeX,
           fun _ => hB3, fun h => absurd h Bool.false_ne_true,
           he934z, he8z, by simp, by simp, by simpa using heAB_le_n2 uX vX,
           hdeg516, by dsimp; exact_mod_cast hge, hdeg516 uX⟩
          cert_C7_lin cert_C7_sos cert_C7_valid cert_C7_neg
      intro x; have := hmaxUX x; omega
    have hdeg67 : ∀ x : V, 250 * ((G.neighborSet x).ncard : ℤ) ≤ 67 * (n : ℤ) := fun x => by
      have := hDelta67 x; omega
    have he23 : 200 * e < 23 * n ^ 2 := by
      by_contra hge; push Not at hge
      exact cert_refute G uM vM cert_C8_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvM, hmodeM,
         fun _ => hB3, fun h => absurd h Bool.false_ne_true,
         by dsimp; exact_mod_cast hge, he8z,
         by simp, by simp, by simpa using heAB_le_n2 uM vM,
         hdeg67, by simp, hdeg67 uM⟩
        cert_C8_lin cert_C8_sos cert_C8_valid cert_C8_neg
    have hδ14_lt : ∃ v : V, 4 * (G.neighborSet v).ncard < n :=
      exists_min_deg_lt_quarter G hn (by nlinarith)
    have heR43 : 1000 * (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).edgeSet.ncard < 43 * n ^ 2 := by
      by_contra hge; push Not at hge
      exact cert_refute G uM vM cert_C9_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvM, hmodeM,
         fun _ => hB3, fun h => absurd h Bool.false_ne_true,
         he934z, by dsimp; exact_mod_cast (Nat.le_of_lt he23),
         by dsimp; exact_mod_cast hge, by simp, by simpa using heAB_le_n2 uM vM,
         hdeg67, by simp, hdeg67 uM⟩
        cert_C9_lin cert_C9_sos cert_C9_valid cert_C9_neg
    have hduM33 : 33 * n < 200 * (G.neighborSet uM).ncard := by
      by_contra hle; push Not at hle
      exact cert_refute G uM vM cert_C10_cfg
        ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvM, hmodeM,
         fun _ => hB3, fun h => absurd h Bool.false_ne_true,
         he934z, by dsimp; exact_mod_cast (Nat.le_of_lt he23),
         by simp, by simp, by simpa using heAB_le_n2 uM vM,
         hdeg67, by simp, by dsimp; exact_mod_cast hle⟩
        cert_C10_lin cert_C10_sos cert_C10_valid cert_C10_neg
    by_cases h4 : G.Colorable 4
    · have hnot3 : ¬ G.Colorable 3 := fun h3 => by have := h3col h3; omega
      have he9 : n ^ 2 < 9 * e := h4col h4
      have he9z : 1 * (n : ℤ) ^ 2 ≤ 9 * (e : ℤ) := by
        have : (n : ℤ) ^ 2 ≤ 9 * (e : ℤ) := by exact_mod_cast (Nat.le_of_lt he9)
        linarith
      have he1145 : 10000 * e < 1145 * n ^ 2 := by
        by_contra hge; push Not at hge
        exact cert_refute G uM vM cert_C11_cfg
          ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvM, hmodeM,
           fun _ => hB3, fun _ => h4,
           by dsimp; exact_mod_cast hge, by dsimp; exact_mod_cast (Nat.le_of_lt he23),
           by simp, by simp, by simpa using heAB_le_n2 uM vM,
           hdeg67, by simp, hdeg67 uM⟩
          cert_C11_lin cert_C11_sos cert_C11_valid cert_C11_neg
      have hDelta257 : ∀ x : V, 1000 * (G.neighborSet x).ncard < 257 * n := by
        have huX : 1000 * (G.neighborSet uX).ncard < 257 * n := by
          by_contra hge; push Not at hge
          exact cert_refute G uX vX cert_C12_cfg
            ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvX, hmodeX,
             fun _ => hB3, fun _ => h4,
             he9z, by dsimp; exact_mod_cast (Nat.le_of_lt he1145),
             by simp, by simp, by simpa using heAB_le_n2 uX vX,
             hdeg67, by dsimp; exact_mod_cast hge, hdeg67 uX⟩
            cert_C12_lin cert_C12_sos cert_C12_valid cert_C12_neg
        intro x; have := hmaxUX x; omega
      have hα356 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 356 * n :=
        alpha_lt_356_1000_of_e_lt G hn hH hα he1145
      have hC4_21 : 21 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := fun hn21 =>
        exists_C4_of_four_e_sq_gt G hTF (by
          have h1 : n ^ 4 < 81 * e ^ 2 := by nlinarith
          have h2 : n ^ 2 * (n - 1) ≤ n ^ 3 :=
            calc n ^ 2 * (n - 1) ≤ n ^ 2 * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
              _ = n ^ 3 := by ring
          nlinarith)
      obtain ⟨V', hV1, hV2⟩ := hH2 V G hTF hn12 hnot3 h4 he9 he1145 h2D hmom hα356 hC5 hCaseB hB3
        hquad hcub hVNa hDelta257 hδ14_lt hB1 ⟨uM, vM, huvM, hleM, hduM33, h4e_M, hmaxM, heR43⟩ hC4_21
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · have hα357 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 357 * n :=
        alpha_lt_357_1000_of_e_lt G hn hH hα he23
      have hnotBipR : ¬ (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).Colorable 2 :=
        not_bipartite_R_of_not_four_colorable G hTF h4 uM vM
      obtain ⟨V', hV1, hV2⟩ := hH1 V G hTF hn12 h4 he934 he23 h2D hmom hα357 hC5 hCaseB hB3
        hquad hcub hVNa hDelta67 hδ14_lt hB1 ⟨uM, vM, huvM, hleM, hduM33, h4e_M, hmaxM, heR43, hnotBipR⟩ hC4_29
      exact absurd hV2 (not_le.mpr (hH V' hV1))
  · push Not at hB3
    by_cases h4 : G.Colorable 4
    · have he9 : n ^ 2 < 9 * e := h4col h4
      have he9z : 1 * (n : ℤ) ^ 2 ≤ 9 * (e : ℤ) := by
        have : (n : ℤ) ^ 2 ≤ 9 * (e : ℤ) := by exact_mod_cast (Nat.le_of_lt he9)
        linarith
      have hDelta312 : ∀ x : V, 1000 * (G.neighborSet x).ncard < 312 * n := by
        have huX : 1000 * (G.neighborSet uX).ncard < 312 * n := by
          by_contra hge; push Not at hge
          exact cert_refute G uX vX cert_C13_cfg
            ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvX, hmodeX,
             fun h => absurd h Bool.false_ne_true, fun _ => h4,
             he9z, he8z, by simp, by simp, by simpa using heAB_le_n2 uX vX,
             hdeg516, by dsimp; exact_mod_cast hge, hdeg516 uX⟩
            cert_C13_lin cert_C13_sos cert_C13_valid cert_C13_neg
        intro x; have := hmaxUX x; omega
      have hdeg312 : ∀ x : V, 1000 * ((G.neighborSet x).ncard : ℤ) ≤ 312 * (n : ℤ) := fun x => by
        have := hDelta312 x; omega
      have h3extra : G.Colorable 3 →
          3 * n ^ 2 < 25 * e ∧ (∀ x : V, 10 * (G.neighborSet x).ncard < 3 * n) ∧
          200 * (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).edgeSet.ncard < 9 * n ^ 2 ∧
          2 * n ^ 2 < 125 * (G.induce (G.neighborSet uM ∪ G.neighborSet vM)).edgeSet.ncard := by
        intro h3
        have he3 : 3 * n ^ 2 < 25 * e := h3col h3
        have he3z : 3 * (n : ℤ) ^ 2 ≤ 25 * (e : ℤ) := by exact_mod_cast (Nat.le_of_lt he3)
        have hDelta310 : ∀ x : V, 10 * (G.neighborSet x).ncard < 3 * n := by
          have huX : 10 * (G.neighborSet uX).ncard < 3 * n := by
            by_contra hge; push Not at hge
            exact cert_refute G uX vX cert_C14_cfg
              ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvX, hmodeX,
               fun h => absurd h Bool.false_ne_true, fun _ => h4,
               he3z, he8z, by simp, by simp, by simpa using heAB_le_n2 uX vX,
               hdeg312, by dsimp; exact_mod_cast hge, hdeg312 uX⟩
              cert_C14_lin cert_C14_sos cert_C14_valid cert_C14_neg
          intro x; have := hmaxUX x; omega
        have hdeg310 : ∀ x : V, 10 * ((G.neighborSet x).ncard : ℤ) ≤ 3 * (n : ℤ) := fun x => by
          have := hDelta310 x; omega
        have heR9 : 200 * (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).edgeSet.ncard < 9 * n ^ 2 := by
          by_contra hge; push Not at hge
          exact cert_refute G uM vM cert_C15_cfg
            ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvM, hmodeM,
             fun h => absurd h Bool.false_ne_true, fun _ => h4,
             he3z, he8z, by dsimp; exact_mod_cast hge, by simp, by simpa using heAB_le_n2 uM vM,
             hdeg310, by simp, hdeg310 uM⟩
            cert_C15_lin cert_C15_sos cert_C15_valid cert_C15_neg
        have heAB2 : 2 * n ^ 2 < 125 * (G.induce (G.neighborSet uM ∪ G.neighborSet vM)).edgeSet.ncard := by
          by_contra hle; push Not at hle
          exact cert_refute G uM vM cert_C16_cfg
            ⟨hn, hTF, hH, hα, hCaseB, hB1, hVNa, hmom, huvM, hmodeM,
             fun h => absurd h Bool.false_ne_true, fun _ => h4,
             he3z, he8z, by simp, by simp, by dsimp; exact_mod_cast hle,
             hdeg310, by simp, hdeg310 uM⟩
            cert_C16_lin cert_C16_sos cert_C16_valid cert_C16_neg
        exact ⟨he3, hDelta310, heR9, heAB2⟩
      have hC4_21 : 21 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := fun hn21 =>
        exists_C4_of_four_e_sq_gt G hTF (by
          have h1 : n ^ 4 < 81 * e ^ 2 := by nlinarith
          have h2 : n ^ 2 * (n - 1) ≤ n ^ 3 :=
            calc n ^ 2 * (n - 1) ≤ n ^ 2 * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
              _ = n ^ 3 := by ring
          nlinarith)
      obtain ⟨V', hV1, hV2⟩ := hH3 V G hTF hn12 h4 he9 he8 h2D hmom hα38 hC5 hCaseB hB3
        hquad hcub hVNa hDelta312 hδ14 hB1 ⟨uM, vM, huvM, hleM, hduM41, h4e_M, hmaxM, heR47, h3extra⟩ hC4_21
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · have hnotBipR : ¬ (G.induce (Set.univ \ (G.neighborSet uM ∪ G.neighborSet vM))).Colorable 2 :=
        not_bipartite_R_of_not_four_colorable G hTF h4 uM vM
      obtain ⟨V', hV1, hV2⟩ := hH4 V G hTF hn12 h4 he934 he8 h2D hmom hα38 hC5 hCaseB hB3
        hquad hcub hVNa hDelta516 hδ14 hB1 ⟨uM, vM, huvM, hleM, hduM41, h4e_M, hmaxM, heR47, heAB3, heAB11, hnotBipR⟩ hC4_29
      exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1
