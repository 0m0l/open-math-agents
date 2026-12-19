import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1

/-!
# Sub-half non-four-colorable graphs

Split by the presence of a four-cycle. A minimal non-four-colorable induced
subgraph gives a lower bound on the order. Fractional cuts
give density bounds for large sets and a bound for every independent set.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1

/-- Four-cycle-free graphs have at most 27 vertices in this branch. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := fun u v => Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 16 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e → 11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧ n ≤ 2 * S.ncard) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 16 * d v < 5 * n) → (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * E S) →
    (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
    (∃ u v, G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧ 625 * (R u v).ncard < 392 * n ∧
      1000 * E (R u v) < 47 * n ^ 2 ∧ 3 * n ^ 2 < 400 * E (N u ∪ N v) ∧ 250 * E (N u ∪ N v) < 11 * n ^ 2) →
    (∀ x y, G.Adj x y → E (N x ∪ N y) + 1 = d x + d y) →
    n ≤ 27 → (¬ ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- The branch with a four-cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := fun u v => Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 16 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e → 11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧ n ≤ 2 * S.ncard) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 16 * d v < 5 * n) → (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * E S) →
    (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
    (∃ u v, G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧ 625 * (R u v).ncard < 392 * n ∧
      1000 * E (R u v) < 47 * n ^ 2 ∧ 3 * n ^ 2 < 400 * E (N u ∪ N v) ∧ 250 * E (N u ∪ N v) < 11 * n ^ 2) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

section Helpers

private lemma not_adj_of_common_nbr {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
  not_adj_of_cliqueFree_three hTF hab.symm hac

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

/-- When `8 * e ≤ n ^ 2`, `indep_density_coupling` implies `8 * |I| < 3 * n` for every independent set `I`. -/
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

private lemma order_ge_sixteen {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnot4 : ¬ G.Colorable 4)
    (hsum : ∀ x y, G.Adj x y → 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ≤ Fintype.card V) :
    16 ≤ Fintype.card V := by
  classical
  let k := 4
  let P : ℕ → Prop := fun r => ∃ S : Finset V, #S = r ∧ ¬ (G.induce (S : Set V)).Colorable k
  have hexP : ∃ r, P r := by
    refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, fun h => hnot4 ?_⟩
    obtain ⟨c⟩ := h
    refine ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩) ?_⟩
    intro u v huv; exact c.valid (show (G.induce ((Finset.univ : Finset V) : Set V)).Adj _ _ from huv)
  let r := Nat.find hexP
  obtain ⟨S, hScard, hSnot⟩ := Nat.find_spec hexP
  have hdeg_ge : ∀ v ∈ S, k ≤ #(S.filter (G.Adj v)) := by
    intro v hv
    by_contra hlt; push Not at hlt
    let S' : Finset V := S.erase v
    have hS'_lt : #S' < r := by
      change #S' < Nat.find hexP
      rw [← hScard]
      exact Finset.card_erase_lt_of_mem hv
    have hS'_col : (G.induce (S' : Set V)).Colorable k := by
      by_contra hnot'
      exact Nat.find_min hexP hS'_lt ⟨S', rfl, hnot'⟩
    obtain ⟨c'⟩ := hS'_col
    let Nv : Finset V := S.filter (G.Adj v)
    let used : Finset (Fin k) :=
      Nv.attach.image (fun (x : {x // x ∈ Nv}) =>
        have hxS : x.1 ∈ S := (Finset.mem_filter.mp x.2).1
        have hxv : x.1 ≠ v := (G.ne_of_adj (Finset.mem_filter.mp x.2).2).symm
        c' ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hxS⟩)⟩)
    have hused_lt : #used < k := by
      calc #used ≤ #Nv.attach := Finset.card_image_le
        _ = #Nv := Finset.card_attach
        _ < k := hlt
    have hfree_ne : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : used ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨col_v, hcol_v⟩ := hfree_ne
    have hcol_v_not : col_v ∉ used := (Finset.mem_sdiff.mp hcol_v).2
    apply hSnot
    refine ⟨SimpleGraph.Coloring.mk
      (fun u => if h : u.1 = v then col_v else c' ⟨u.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h, Finset.mem_coe.mp u.2⟩)⟩) ?_⟩
    intro a b hab
    by_cases ha : a.1 = v
    · have hb : b.1 ≠ v := by
        intro hb
        have hab' : G.Adj a.1 b.1 := hab
        rw [ha, hb] at hab'
        exact G.loopless.irrefl v hab'
      simp only [ha, hb, ↓reduceDIte]
      intro heq
      apply hcol_v_not
      rw [heq]
      refine Finset.mem_image.mpr ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp b.2, by rwa [← ha]⟩⟩,
        Finset.mem_attach _ _, rfl⟩
    · by_cases hb : b.1 = v
      · simp only [ha, hb, ↓reduceDIte]
        intro heq
        apply hcol_v_not
        rw [← heq]
        refine Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp a.2, (show G.Adj a.1 v by rwa [← hb]).symm⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      · simp only [ha, hb, ↓reduceDIte]
        exact c'.valid (show (G.induce (S' : Set V)).Adj _ _ from hab)

  have hSne : S.Nonempty := by
    by_contra! he
    apply hSnot
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    intro u
    have hbad (x : V) (hx : x ∈ S) : False := by simp [he] at hx
    exact (hbad u.1 (Finset.mem_coe.mp u.2)).elim
  have h16 : 16 ≤ Fintype.card V := by
    obtain ⟨u, hu⟩ := hSne
    have hne : (S.filter (G.Adj u)).Nonempty := Finset.card_pos.mp (by
      have := hdeg_ge u hu
      omega)
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hvS, huv⟩ := Finset.mem_filter.mp hv
    have hdeg (x : V) (hx : x ∈ S) : 4 ≤ (G.neighborSet x).ncard := by
      rw [ncard_neighborSet_eq_card_filter]
      exact (hdeg_ge x hx).trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S)))
    have := hsum u v huv
    have := hdeg u hu
    have := hdeg v hvS
    omega
  exact h16
private lemma remaining_card {V : Type} [Fintype V] {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    (G.neighborSet u).ncard + (G.neighborSet v).ncard +
      (Set.univ \ (G.neighborSet u ∪ G.neighborSet v)).ncard = Fintype.card V := by
  have hdisj : Disjoint (G.neighborSet u) (G.neighborSet v) := by
    rw [Set.disjoint_left]
    intro z huz hvz
    exact not_adj_of_cliqueFree_three hTF huv hvz huz
  have hcard := Set.ncard_add_ncard_compl (G.neighborSet u ∪ G.neighborSet v)
  rw [Set.ncard_union_eq hdisj, Nat.card_eq_fintype_card] at hcard
  simpa only [Set.compl_eq_univ_sdiff] using hcard

private lemma four_cycle_free_union_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hc : ¬ ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    {u v : V} (huv : G.Adj u v) :
    (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard + 1 =
      (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
  let A := (Finset.univ : Finset V).filter (G.Adj u)
  let B := (Finset.univ : Finset V).filter (G.Adj v)
  have hA (x : V) : x ∈ A ↔ G.Adj u x := by simp [A]
  have hB (x : V) : x ∈ B ↔ G.Adj v x := by simp [B]
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact not_adj_of_cliqueFree_three hTF huv ((hB x).mp hy) ((hA x).mp hx)
  have hcA : (A : Set V) = G.neighborSet u := by ext x; exact hA x
  have hcB : (B : Set V) = G.neighborSet v := by ext x; exact hB x
  have hCv : v ∈ A := (hA v).mpr huv
  have hvFilter : B.filter (G.Adj v) = B := Finset.filter_true_of_mem fun x hx => (hB x).mp hx
  have hfilter (x : V) (hx : x ∈ A.erase v) : B.filter (G.Adj x) = {u} := by
    obtain ⟨hxv, hxA⟩ := Finset.mem_erase.mp hx
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨hy, hxy⟩
      by_contra hyu
      exact hc ⟨u, x, y, v, Ne.symm hyu, hxv, (hA x).mp hxA, hxy, ((hB y).mp hy).symm, huv.symm⟩
    · intro hyu
      subst y
      exact ⟨(hB u).mpr huv.symm, ((hA x).mp hxA).symm⟩
  have hcross : crossEdges G A B + 1 = #A + #B := by
    unfold crossEdges
    rw [← Finset.sum_erase_add _ _ hCv, hvFilter]
    rw [Finset.sum_congr rfl (fun x hx => by rw [hfilter x hx, Finset.card_singleton])]
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hCv]
    have := Finset.card_pos.mpr ⟨v, hCv⟩
    omega
  have htotal := crossEdges_self_eq_two_mul_induce G (A ∪ B)
  have hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y :=
    fun x hx y hy => not_adj_of_common_nbr hTF ((hA x).mp hx) ((hA y).mp hy)
  have hBi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y :=
    fun x hx y hy => not_adj_of_common_nbr hTF ((hB x).mp hx) ((hB y).mp hy)
  rw [crossEdges_union_left G hAB, crossEdges_union_right G hAB, crossEdges_union_right G hAB,
    crossEdges_indep_self G hAi, crossEdges_indep_self G hBi, crossEdges_comm G B A,
    Finset.coe_union, hcA, hcB] at htotal
  rw [← hcA, ← hcB, Set.ncard_coe_finset, Set.ncard_coe_finset, hcA, hcB]
  omega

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

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1.H4 := by
  intro h1 h2 V _ G n e d hTF hn h4 he934 he8 hD hmom hα hC5 hpair htriple
    hquad hcub hcomp hdeg hmin hsum hedge hC4
  classical
  by_contra hnone
  have hH : ∀ S : Set V, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * (G.induce S).edgeSet.ncard := by
    intro S hS
    by_contra! hle
    exact hnone ⟨S, hS, hle⟩
  have hnpos : 0 < n := by omega
  have h16 := order_ge_sixteen G h4 hsum
  have hlarge (S : Set V) (hS : n ≤ 2 * S.ncard) :
      2 * S.ncard ^ 2 < 25 * (G.induce S).edgeSet.ncard := by
    have hs := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card] at hs
    change S.ncard + Sᶜ.ncard = n at hs
    have hc := complement_edge_lower_bound G hnpos hH Sᶜ (by omega)
    rw [← Set.compl_eq_univ_sdiff, compl_compl, show n - Sᶜ.ncard = S.ncard by omega] at hc
    exact hc
  have hα' : ∀ I, G.IsIndepSet I →
      8 * I.ncard < 3 * n ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e := by
    intro I hI
    refine ⟨hα I hI, indep_density_coupling G hnpos hH ?_ I hI⟩
    intro J hJ
    have := hα J hJ
    omega
  obtain ⟨a, b, c, hab, hac, hbc, hcover⟩ := htriple
  have hab' : a ≠ b := by
    rintro rfl
    rw [Set.union_self] at hcover
    exact (not_lt_of_ge hcover) (hpair a c hac)
  have hac' : a ≠ c := by
    rintro rfl
    rw [Set.union_assoc, Set.union_comm (G.neighborSet b) (G.neighborSet a),
      ← Set.union_assoc, Set.union_self] at hcover
    exact (not_lt_of_ge hcover) (hpair a b hab)
  have hbc' : b ≠ c := by
    rintro rfl
    rw [Set.union_assoc, Set.union_self] at hcover
    exact (not_lt_of_ge hcover) (hpair a b hab)
  have htriple' :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard :=
    ⟨a, b, c, hab', hac', hbc', hab, hac, hbc, hcover⟩
  obtain ⟨u, v, huv, huvle, hu, h4e, hmax, hR, hABlo, hABhi, _⟩ := hedge
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  have hcard : d u + d v + R.ncard = n := remaining_card hTF huv
  have hs : 233 * n < 625 * (d u + d v) := by
    apply Nat.lt_of_mul_lt_mul_left (a := n)
    nlinarith only [he934, h4e]
  have hrsize : 625 * R.ncard < 392 * n := by omega
  have hRnon (x y : V) : ¬ (G.induce (Set.univ \ (G.neighborSet x ∪ G.neighborSet y))).Colorable 2 :=
    not_bipartite_R_of_not_four_colorable G hTF h4 x y
  have hedge' : ∃ u v, G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
      625 * (Set.univ \ (G.neighborSet u ∪ G.neighborSet v)).ncard < 392 * n ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 47 * n ^ 2 ∧
      3 * n ^ 2 < 400 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard ∧
      250 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard < 11 * n ^ 2 :=
    ⟨u, v, huv, huvle, hu, h4e, hmax, hrsize, hR, hABlo, hABhi⟩
  by_cases hc : (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
  · exact hnone (h2 V G hTF h16 h4 he934 he8 hD hmom hα' hC5 hpair htriple'
      hquad hcub hcomp hdeg hmin hsum hlarge hRnon hedge' hc)
  · have hn28 : n ≤ 28 := by
      by_contra! h
      exact hc (hC4 (by omega))
    have hn27 : n ≤ 27 := by
      by_contra! h
      have hn_eq : n = 28 := by omega
      have he74 : 74 ≤ e := by
        rw [hn_eq] at he934
        norm_num at he934
        omega
      have hsquare : 74 ^ 2 ≤ e ^ 2 := Nat.pow_le_pow_left he74 2
      apply hc (exists_C4_of_four_e_sq_gt G hTF ?_)
      change n ^ 2 * (n - 1) < 4 * e ^ 2
      rw [hn_eq]
      norm_num at hsquare ⊢
      omega
    exact hnone (h1 V G hTF h16 h4 he934 he8 hD hmom hα' hC5 hpair htriple'
      hquad hcub hcomp hdeg hmin hsum hlarge hRnon hedge'
      (fun _ _ h => four_cycle_free_union_edges G hTF hc h) hn27 hc)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1
