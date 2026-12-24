import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1

/-!
Use the degree second moment to constrain the maximum codegree. The small-order
case is four-cycle-free. The other case supplies a pair of opposite vertices of
a four-cycle and the exact global codegree bound.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1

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

private lemma has_large_edge {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnot4 : ¬ G.Colorable 4) :
    ∃ u v, G.Adj u v ∧ 8 ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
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
  obtain ⟨u, hu⟩ := hSne
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < #(S.filter (G.Adj u)) by
    have := hdeg_ge u hu
    omega)
  obtain ⟨hvS, huv⟩ := Finset.mem_filter.mp hv
  have hdeg (x : V) (hx : x ∈ S) : 4 ≤ (G.neighborSet x).ncard := by
    rw [ncard_neighborSet_eq_card_filter]
    exact (hdeg_ge x hx).trans
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S)))
  exact ⟨u, v, huv, by have := hdeg u hu; have := hdeg v hvS; omega⟩

private lemma sq_sum_le_card_mul_sum_sq_int {V : Type} [Fintype V] (f : V → ℤ) :
    (∑ v : V, f v) ^ 2 ≤ (Fintype.card V : ℤ) * ∑ v : V, f v ^ 2 := by
  simpa using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℤ)) f)

private lemma codegree_moment_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (c k : ℕ)
    (hcap : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      c * (G.neighborSet u ∩ G.neighborSet v).ncard ≤ k) :
    c * (∑ v : V, (G.neighborSet v).ncard ^ 2) +
        k * (2 * G.edgeSet.ncard + Fintype.card V) ≤
      c * (2 * G.edgeSet.ncard) + k * (Fintype.card V * Fintype.card V) := by
  classical
  let d (u : V) := (G.neighborSet u).ncard
  let codeg (u v : V) := (G.neighborSet u ∩ G.neighborSet v).ncard
  have hdsum : ∑ u : V, d u = 2 * G.edgeSet.ncard := (two_mul_edgeSet_ncard G).symm
  have hind (z : V) : (∑ u : V, if G.Adj z u then 1 else 0) = d z := by
    change _ = (G.neighborSet z).ncard
    rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
  have hcount : (∑ u : V, ∑ v : V, codeg u v) = ∑ z : V, d z ^ 2 := by
    have hform (u v : V) : codeg u v =
        ∑ z : V, (if G.Adj z u then 1 else 0) * (if G.Adj z v then 1 else 0) := by
      have hs : G.neighborSet u ∩ G.neighborSet v =
          ↑((Finset.univ : Finset V).filter fun z => G.Adj z u ∧ G.Adj z v) := by
        ext z
        simp [SimpleGraph.mem_neighborSet, G.adj_comm u z, G.adj_comm v z]
      change (G.neighborSet u ∩ G.neighborSet v).ncard = _
      rw [hs, Set.ncard_coe_finset, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hu : G.Adj z u <;> by_cases hv : G.Adj z v <;> simp [hu, hv]
    simp only [hform]
    calc
      _ = ∑ u : V, ∑ z : V, ∑ v : V,
          (if G.Adj z u then 1 else 0) * (if G.Adj z v then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z : V, ∑ u : V, ∑ v : V,
          (if G.Adj z u then 1 else 0) * (if G.Adj z v then 1 else 0) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        simp_rw [← Finset.mul_sum, hind]
        rw [← Finset.sum_mul, hind, pow_two]
  have hdiag (u : V) : (∑ v : V, if u = v then d u else 0) = d u := by
    simp
  have hflag (u : V) : (∑ v : V, if u = v ∨ G.Adj u v then 1 else 0) = 1 + d u := by
    have hsplit (v : V) : (if u = v ∨ G.Adj u v then 1 else 0 : ℕ) =
        (if u = v then 1 else 0) + (if G.Adj u v then 1 else 0) := by
      by_cases heq : u = v
      · subst v
        simp
      · simp [heq]
    simp only [hsplit, Finset.sum_add_distrib, hind]
    simp
  have hpoint (u v : V) :
      c * codeg u v + k * (if u = v ∨ G.Adj u v then 1 else 0) ≤
        c * (if u = v then d u else 0) + k := by
    by_cases heq : u = v
    · subst v
      simp [codeg, d]
    · by_cases ha : G.Adj u v
      · have hempty : G.neighborSet u ∩ G.neighborSet v = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz
          exact not_adj_of_cliqueFree_three hTF ha hz.2 hz.1
        simp [heq, ha, codeg, hempty]
      · simpa [heq, ha, codeg] using hcap u v heq ha
  have htotal := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun u _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hpoint u v))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hdiag, hflag,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal
  rw [hcount, hdsum] at htotal
  simpa [add_comm, mul_left_comm, mul_comm, mul_assoc] using htotal

private lemma numeric_codegree (n a D m : ℤ)
    (hn : 16 ≤ n) (ha : 467 * n ^ 2 < 2500 * a)
    (hau : 100 * a < 23 * n ^ 2) (hcs : a ^ 2 ≤ n * D)
    (hm : 1 ≤ m) (hbound : D + m * (a + n) ≤ a + m * (n * n)) :
    (m = 1 → n ≤ 27) ∧ n < 24 * m + 4 := by
  have hnpos : 0 < n := by omega
  have hfloor : 467 ^ 2 * n ^ 3 < 2500 ^ 2 * D := by
    apply lt_of_mul_lt_mul_left (a := n) _ hnpos.le
    have hsq : (467 * n ^ 2) ^ 2 < (2500 * a) ^ 2 :=
      (sq_lt_sq₀ (by positivity) (by linarith [sq_nonneg n])).mpr ha
    have hscaled := mul_le_mul_of_nonneg_left hcs (show 0 ≤ (2500 : ℤ) ^ 2 by norm_num)
    nlinarith only [hsq, hscaled]
  constructor
  · intro h1
    by_contra! h28
    subst m
    have hstep := mul_nonneg (show 0 ≤ n - 28 by omega) hnpos.le
    have hgap : 0 ≤ n * (467 ^ 2 * n ^ 2 - 2500 ^ 2 * (n - 1)) := by
      apply mul_nonneg hnpos.le
      nlinarith only [hstep, h28]
    nlinarith only [hgap, hfloor, hbound]
  · by_contra! hlow
    have h28 : 28 ≤ n := by omega
    have hnonneg : 0 ≤ n ^ 2 - a - n := by
      have hstep := mul_nonneg (show 0 ≤ n - 28 by omega) hnpos.le
      nlinarith only [hstep, hau, h28]
    have hmul := mul_nonneg (show 0 ≤ n - 4 - 24 * m by omega) hnonneg
    have ha' := mul_nonneg (show 0 ≤ n - 28 by omega) (sub_nonneg.mpr ha.le)
    have hupper : 2500 * 24 * D ≤ (n - 4) * (2033 * n ^ 2 - 2500 * n) + 24 * 467 * n ^ 2 := by
      nlinarith only [hmul, ha', hbound]
    have hstep := mul_nonneg (show 0 ≤ n - 28 by omega) hnpos.le
    have hgap : 0 ≤ n * (151636 * n ^ 2 - 1440000 * n - 25000000) := by
      apply mul_nonneg hnpos.le
      nlinarith only [hstep, h28]
    nlinarith only [hupper, hgap, hfloor]

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let d := fun v => (G.neighborSet v).ncard
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 16 ≤ n → n ≤ 27 →
    934 * n ^ 2 < 10000 * e →
    (∀ I, G.IsIndepSet I → 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∃ u v, G.Adj u v ∧ 4 * e ≤ n * (d u + d v) ∧ 8 ≤ d u + d v ∧ 2 * (d u + d v) ≤ n) →
    (¬ ∃ a b c z, a ≠ c ∧ b ≠ z ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c z ∧ G.Adj z a) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * (G.induce S).edgeSet.ncard ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a b : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let c := fun u v => (N u ∩ N v).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let D := ∑ v, d v ^ 2
    G.CliqueFree 3 → 16 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 200 * e < 23 * n ^ 2 →
    2 * D ≤ n * e → 11240 * D + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 1000 * I.ncard < 357 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u v, ¬ G.Adj u v → 2 * (N u ∪ N v).ncard < n) →
    (∀ u v w, ¬ G.Adj u v → ¬ G.Adj u w → ¬ G.Adj v w →
      2 * (N u ∪ N v ∪ N w).ncard < n) →
    10 * n * e < 6 * D + n ^ 3 →
    3 * n * D + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 250 * d v < 67 * n) → (∃ v, 4 * d v < n) →
    (∀ u v, G.Adj u v → 2 * (d u + d v) ≤ n) →
    (∃ u v, let R := Set.univ \ (N u ∪ N v)
      G.Adj u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * E R < 43 * n ^ 2 ∧ ¬ (G.induce R).Colorable 2) →
    a ≠ b → ¬ G.Adj a b → 2 ≤ c a b → n < 28 * c a b → n < 24 * c a b + 4 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → c x y ≤ c a b) →
    D + c a b * (2 * e + n) ≤ 2 * e + c a b * (n * n) →
    (∀ S, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * E S) →
    (∀ S, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * E S) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1.H2 := by
  classical
  intro hsmall hrest V _ G n e d c hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp hdeg hmin hsum hedge hroot _
  by_contra hnone
  have hH : ∀ S : Set V, n ≤ 2 * S.ncard + 1 →
      n ^ 2 < 50 * (G.induce S).edgeSet.ncard := by
    intro S hS
    exact Nat.lt_of_not_ge fun he => hnone ⟨S, hS, he⟩
  obtain ⟨x, y, hxy, h8⟩ := has_large_edge G h4
  change 8 ≤ d x + d y at h8
  have h16 : 16 ≤ n := by have := hsum x y hxy; omega
  have hnpos : 0 < n := by omega
  obtain ⟨a, b, hab, hna, hbig, hmax⟩ := hroot
  let M := c a b
  have hM : 1 ≤ M := by change n < 28 * M at hbig; omega
  have hmom : (∑ v : V, d v ^ 2) + M * (2 * e + n) ≤ 2 * e + M * (n * n) := by
    have h := codegree_moment_bound G hTF 1 M
      (fun x y hxy hnxy => by simpa only [one_mul] using hmax x y hxy hnxy)
    simpa only [one_mul] using h
  have hcs := sq_sum_le_card_mul_sum_sq_int (fun v : V => (d v : ℤ))
  have hdsum : ∑ v : V, d v = 2 * e := (two_mul_edgeSet_ncard G).symm
  have hzsum : (∑ v : V, (d v : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hdsum
  rw [hzsum] at hcs
  have hlo : 467 * (n : ℤ) ^ 2 < 2500 * (2 * (e : ℤ)) := by
    have h : 934 * (n : ℤ) ^ 2 < 10000 * (e : ℤ) := by exact_mod_cast hf
    linarith
  have hhi : 100 * (2 * (e : ℤ)) < 23 * (n : ℤ) ^ 2 := by
    have h : 200 * (e : ℤ) < 23 * (n : ℤ) ^ 2 := by exact_mod_cast hc
    linarith
  obtain ⟨hsm, hstrong⟩ :=
    numeric_codegree (n : ℤ) (2 * (e : ℤ)) (∑ v : V, (d v : ℤ) ^ 2) (M : ℤ)
      (by exact_mod_cast h16) hlo hhi hcs (by exact_mod_cast hM) (by exact_mod_cast hmom)
  by_cases h1 : M = 1
  · have hn27 : n ≤ 27 := by exact_mod_cast hsm (by exact_mod_cast h1)
    have hC4 : ¬ ∃ w x y z : V, w ≠ y ∧ x ≠ z ∧ G.Adj w x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w := by
      rintro ⟨w, x, y, z, hwy, hxz, hwx, hxy, hyz, hzw⟩
      have hnwy := not_adj_of_cliqueFree_three hTF hwx hxy
      have hsub : ({x, z} : Set V) ⊆ G.neighborSet w ∩ G.neighborSet y := by
        intro t ht
        rcases ht with ht | ht
        · subst t
          exact ⟨hwx, hxy.symm⟩
        · have he : t = z := ht
          subst t
          exact ⟨hzw.symm, hyz⟩
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_pair hxz] at hle
      have htop : c w y ≤ M := hmax w y hwy hnwy
      change 2 ≤ c w y at hle
      omega
    have hcouple (I : Set V) (hi : G.IsIndepSet I) :
        2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e :=
      indep_density_coupling G hnpos hH (fun J hj => by have := hI J hj; omega) I hi
    obtain ⟨u, v, huv, _, _, hs, hmaxe, _, _⟩ := hedge
    obtain ⟨S, hS, he⟩ := hsmall V G hTF h16 hn27 hf hcouple
      ⟨u, v, huv, hs, h8.trans (hmaxe x y hxy), hsum u v huv⟩ hC4
    exact hnone ⟨S, hS, he⟩
  · have hlarge (S : Set V) (hS : n ≤ 2 * S.ncard) :
        2 * S.ncard ^ 2 < 25 * (G.induce S).edgeSet.ncard := by
      have hs := Set.ncard_add_ncard_compl S
      rw [Nat.card_eq_fintype_card] at hs
      change S.ncard + Sᶜ.ncard = n at hs
      have h := complement_edge_lower_bound G hnpos hH Sᶜ (by omega)
      rwa [← Set.compl_eq_univ_sdiff, compl_compl, show n - Sᶜ.ncard = S.ncard by omega] at h
    have hM2 : 2 ≤ M := by omega
    have h24 : n < 24 * M + 4 := by exact_mod_cast hstrong
    exact hrest V G a b hTF h16 h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp hdeg hmin hsum hedge
      hab hna hM2 hbig h24 hmax hmom hlarge hH

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1
