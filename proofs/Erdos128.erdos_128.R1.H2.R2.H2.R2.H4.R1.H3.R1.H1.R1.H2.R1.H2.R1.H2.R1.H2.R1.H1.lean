import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
      _ = _ := by rw [← ht]; ring_nf <;> ac_rfl
  have hh' : (50*t)*#Q ≤ 50*((k-#P)*crossEdges P Q +
      #Q*(G.induce (P : Set V)).edgeSet.ncard) := by exact_mod_cast hh
  change t*#Q ≤ _
  rw [Nat.mul_assoc] at hh'
  exact (Nat.le_of_mul_le_mul_left hh' (by decide)).trans_eq (Nat.add_comm _ _)
