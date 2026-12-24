import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-! The weighted cut cost splits into edges inside the selected vertices and edges to the independent fill set. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ u v U i j
  dsimp only
  intro hTF huv hU hi hj hmassU F
  classical
  have fill : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
    intro V _ G _ P Q k t hd hQi hmass F
    classical
    let crossEdges (A B : Finset V) : ℕ := ∑ x ∈ A, #(B.filter (G.Adj x))
    have crossEdges_eq_sum_ite
        (A B : Finset V) :
        crossEdges A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
      simp only [crossEdges, Finset.card_filter]

    have crossEdges_comm
        (A B : Finset V) : crossEdges A B = crossEdges B A := by
      rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      simp [G.adj_comm]

    have crossEdges_self_eq_two_mul_induce (S : Finset V) :
        crossEdges S S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
      (two_mul_induce_edgeSet_ncard G S).symm

    by_cases hz : #Q = 0
    · simp [hz]
    have hq0 : 0 < #Q := Nat.pos_of_ne_zero hz
    have hq : k - #P ≤ #Q := by omega
    let s : ℚ := ((k-#P : ℕ) : ℚ) / #Q
    have hq' : (0 : ℚ) < #Q := by exact_mod_cast hq0
    have ht : s * #Q = ((k-#P : ℕ) : ℚ) := div_mul_cancel₀ _ hq'.ne'
    have ht0 : 0 ≤ s := by dsimp only [s]; positivity
    have ht1 : s ≤ 1 := (div_le_one hq').mpr (by exact_mod_cast hq)
    let C := Finset.univ \ (P ∪ Q)
    let w : V → ℚ := fun x => if x ∈ P then 1 else if x ∈ Q then s else 0
    have hdC : Disjoint (P ∪ Q) C := Finset.disjoint_sdiff
    have hfullC : (P ∪ Q) ∪ C = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hwP : ∀ x ∈ P, w x = 1 := fun _ hx => if_pos hx
    have hwQ : ∀ x ∈ Q, w x = s := fun x hx => by
      have hn : x ∉ P := fun h => Finset.disjoint_left.mp hd h hx
      simp [w, hx, hn]
    have hwC : ∀ x ∈ C, w x = 0 := fun x hx => by
      have hn := (Finset.mem_sdiff.mp hx).2
      have hP : x ∉ P := fun h => hn (Finset.mem_union_left Q h)
      have hQ : x ∉ Q := fun h => hn (Finset.mem_union_right P h)
      simp [w, hP, hQ]
    have hm : (k : ℚ) ≤ ∑ x, w x := by
      rw [← hfullC, Finset.sum_union hdC, Finset.sum_union hd,
        Finset.sum_congr rfl hwP, Finset.sum_congr rfl hwQ, Finset.sum_congr rfl hwC]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
      rw [mul_comm (#Q : ℚ), ht, ← Nat.cast_add]
      exact_mod_cast (show k ≤ #P+(k-#P) by omega)
    have hcst := F w (fun x => by dsimp [w]; split_ifs <;> simp [Set.mem_Icc, ht0, ht1]) hm
    have block (J L : Finset V) (p q : ℚ)
        (hj : ∀ x ∈ J, w x = p) (hl : ∀ x ∈ L, w x = q) :
        (∑ x ∈ J, ∑ y ∈ L, if G.Adj x y then w x*w y else 0) =
          p*q*(crossEdges J L : ℚ) := by
      rw [crossEdges_eq_sum_ite]
      push_cast
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [hj x hx, hl y hy]
      split_ifs <;> ring
    have hQQ : crossEdges Q Q = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hQi x hx y hy)
    rw [← hfullC, Finset.sum_union hdC, Finset.sum_union hd] at hcst
    simp_rw [Finset.sum_union hdC, Finset.sum_union hd, Finset.sum_add_distrib] at hcst
    rw [block P P 1 1 hwP hwP, block P Q 1 s hwP hwQ, block P C 1 0 hwP hwC,
      block Q P s 1 hwQ hwP, block Q Q s s hwQ hwQ, block Q C s 0 hwQ hwC,
      block C P 0 1 hwC hwP, block C Q 0 s hwC hwQ, block C C 0 0 hwC hwC,
      hQQ, crossEdges_comm Q P, crossEdges_self_eq_two_mul_induce] at hcst
    push_cast at hcst
    have hscaled := mul_le_mul_of_nonneg_right hcst hq'.le
    have hh : (50*t : ℚ) * #Q ≤
        50*(((k-#P : ℕ) : ℚ)*crossEdges P Q + #Q*(G.induce (P : Set V)).edgeSet.ncard) := by
      calc
        _ ≤ _ := hscaled
        _ = _ := by
          rw [← ht]
          ring_nf
          ac_rfl
    have hh' : (50*t)*#Q ≤ 50*((k-#P)*crossEdges P Q +
        #Q*(G.induce (P : Set V)).edgeSet.ncard) := by exact_mod_cast hh
    change t*#Q ≤ _
    rw [Nat.mul_assoc] at hh'
    exact (Nat.le_of_mul_le_mul_left hh' (by decide)).trans_eq (Nat.add_comm _ _)
  let crossEdges (A B : Finset V) : ℕ := ∑ x ∈ A, #(B.filter (G.Adj x))
  have crossEdges_eq_sum_ite
      (A B : Finset V) :
      crossEdges A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
    simp only [crossEdges, Finset.card_filter]

  have crossEdges_comm
      (A B : Finset V) : crossEdges A B = crossEdges B A := by
    rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]

  have crossEdges_self_eq_two_mul_induce (S : Finset V) :
      crossEdges S S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
    (two_mul_induce_edgeSet_ncard G S).symm

  have crossEdges_union_left
      {A B C : Finset V} (hAB : Disjoint A B) :
      crossEdges (A ∪ B) C = crossEdges A C + crossEdges B C := by
    simp only [crossEdges, Finset.sum_union hAB]

  have crossEdges_union_right
      {A B C : Finset V} (hBC : Disjoint B C) :
      crossEdges A (B ∪ C) = crossEdges A B + crossEdges A C := by
    rw [crossEdges_comm, crossEdges_union_left hBC, crossEdges_comm, crossEdges_comm C A]

  let A := (G.neighborSet u).toFinset
  let B := (G.neighborSet v).toFinset
  let R := U.toFinset
  let P : Finset V := (if i = 1 then {u} else ∅) ∪ (if j = 1 then {v} else ∅)
  have hPsub : P ⊆ {u,v} := by
    intro x hx
    by_cases hi' : i = 1 <;> by_cases hj' : j = 1 <;>
      simp [P, hi', hj'] at hx ⊢ <;> tauto
  have hiCases : i = 0 ∨ i = 1 := by omega
  have hjCases : j = 0 ∨ j = 1 := by omega
  let Q := A.erase v
  let z := (G.induce (R : Set V)).edgeSet.ncard
  have hA : (A : Set V) = G.neighborSet u := by simp [A]
  have hB : (B : Set V) = G.neighborSet v := by simp [B]
  have hR : (R : Set V) = U := Set.coe_toFinset U
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    exact not_adj_of_cliqueFree_three hTF huv (by simpa [B] using hjB) (by simpa [A] using hjA)
  have hSR : Disjoint (A ∪ B) R := by
    refine Finset.disjoint_left.mpr fun x hx hxR => ?_
    have hxU : x ∈ U := hR ▸ (show x ∈ (R : Set V) from hxR)
    have hxN : x ∈ G.neighborSet u ∪ G.neighborSet v := by
      simpa only [Finset.mem_coe, Finset.coe_union, hA, hB] using
        (show x ∈ (↑(A ∪ B) : Set V) from hx)
    exact (hU hxU).2 hxN
  have hAR : Disjoint A R := hSR.mono_left (fun _ h => Finset.mem_union_left B h)
  have ha : (G.neighborSet u).ncard = #A := Set.ncard_eq_toFinset_card' _
  have hr : U.ncard = #R := Set.ncard_eq_toFinset_card' _
  have hvA : v ∈ A := by simpa [A] using huv
  have huB : u ∈ B := by simpa [B] using huv.symm
  have hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact not_adj_of_cliqueFree_three hTF (by simpa [A] using hx) hxy (by simpa [A] using hy)
  have hAi' : crossEdges A A = 0 := by
    rw [crossEdges_eq_sum_ite]
    exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hAi x hx y hy)
  have hPR : Disjoint P R := by
    apply hSR.mono_left
    intro j hj
    have hj := hPsub hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_union_right A huB
    · exact Finset.mem_union_left B hvA
  have hPQ : Disjoint (P ∪ R) Q := by
    apply Finset.disjoint_left.mpr
    intro j hj hjQ
    have hjA := Finset.mem_of_mem_erase hjQ
    rcases Finset.mem_union.mp hj with hj | hj
    · have hj := hPsub hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.disjoint_left.mp hAB hjA huB
      · exact Finset.notMem_erase _ _ hjQ
    · exact Finset.disjoint_left.mp hAR hjA hj
  have hvR : ∀ j ∈ R, ¬ G.Adj u j ∧ ¬ G.Adj v j := by
    intro j hj
    have hmem : j ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v) :=
      hU (hR ▸ (show j ∈ (R : Set V) from hj))
    exact ⟨fun h => hmem.2 (Or.inl h), fun h => hmem.2 (Or.inr h)⟩
  have hzero : crossEdges P R = 0 := by
    rw [crossEdges_eq_sum_ite]
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => ?_
    have hj := hPsub hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact if_neg (hvR l hl).1
    · exact if_neg (hvR l hl).2
  have htwo : crossEdges P P = 2*(i*j) := by
    rw [crossEdges_eq_sum_ite]
    rcases hiCases with rfl | rfl <;> rcases hjCases with rfl | rfl <;>
      simp [P, Finset.sum_pair huv.ne, huv, huv.symm]
  have hPedge : (G.induce (↑(P ∪ R) : Set V)).edgeSet.ncard = z+i*j := by
    have h := crossEdges_self_eq_two_mul_induce (P ∪ R)
    rw [crossEdges_union_left hPR, crossEdges_union_right (A := P) hPR,
      crossEdges_union_right (A := R) hPR, crossEdges_comm R P, hzero, htwo,
      crossEdges_self_eq_two_mul_induce R] at h
    dsimp only [z]
    omega
  have hPcard : #(P ∪ R) = #R+i+j := by
    rw [Finset.card_union_of_disjoint hPR]
    have h : #P = i+j := by
      rcases hiCases with rfl | rfl <;> rcases hjCases with rfl | rfl <;> simp [P, huv.ne]
    omega
  have hQcard : #Q = #A-1 := Finset.card_erase_of_mem hvA
  have hRA : crossEdges R Q = crossEdges R A := by
    have h := Finset.sum_erase_add A (fun j => #(R.filter (G.Adj j))) hvA
    have hfilter : R.filter (G.Adj v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j hj => (hvR j hj).2
    rw [hfilter, Finset.card_empty, add_zero] at h
    rw [crossEdges_comm R Q, crossEdges_comm R A]
    exact h
  have hrootQ : crossEdges P Q = i*#Q := by
    have hu : Q.filter (G.Adj u) = Q := Finset.filter_eq_self.mpr (by
      intro j hj
      simpa [A] using Finset.mem_of_mem_erase hj)
    have hv : Q.filter (G.Adj v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j hj => hAi v hvA j (Finset.mem_of_mem_erase hj)
    rcases hiCases with rfl | rfl <;> rcases hjCases with rfl | rfl <;>
      simp [crossEdges, P, Finset.sum_pair huv.ne, hu, hv]
  have hAedge : crossEdges R A = (G.induce (↑(A ∪ R) : Set V)).edgeSet.ncard - z := by
    have h := crossEdges_self_eq_two_mul_induce (A ∪ R)
    rw [crossEdges_union_left hAR, crossEdges_union_right (A := A) hAR,
      crossEdges_union_right (A := R) hAR, crossEdges_comm A R, hAi',
      crossEdges_self_eq_two_mul_induce R] at h
    dsimp only [z]
    omega
  have hAQ : (↑(A ∪ R) : Set V) = G.neighborSet u ∪ U := by simp [hA, hR]
  have hmass : Fintype.card V/2 ≤ #(P ∪ R)+#Q := by
    rw [hPcard,hQcard]
    rw [ha, hr] at hmassU
    have haPos : 1 ≤ #A := Finset.card_pos.mpr ⟨v, hvA⟩
    omega
  have hx := fill V G (P ∪ R) Q (Fintype.card V/2) (Fintype.card V^2/50+1)
    hPQ (fun x hx y hy => hAi x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) hmass
    (fun w hw hm => by exact_mod_cast F w hw hm)
  change _ ≤ #Q*(G.induce (↑(P ∪ R) : Set V)).edgeSet.ncard +
    (Fintype.card V/2-#(P ∪ R))*crossEdges (P ∪ R) Q at hx
  rw [crossEdges_union_left hPR, hrootQ, hRA, hAedge, hPedge, hPcard, hQcard, hAQ] at hx
  dsimp only [z] at hx
  rw [hR, ← hr, Nat.add_comm (i*(#A-1))] at hx
  simpa only [ha] using hx
