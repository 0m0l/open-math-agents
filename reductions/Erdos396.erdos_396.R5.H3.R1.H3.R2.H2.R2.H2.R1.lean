import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2

namespace OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2_H2_R1

open Finset

-- Simultaneous power smoothness in the fixed linear forms.
open Classical in
def H1 : Prop :=
  ∀ k d : ℕ, 1 ≤ d → ∃ C : ℕ, 0 < C ∧
    ∀ B m : ℕ, k < B → 2 ≤ B → 2 ≤ m → ∀ N : ℕ, ∃ Y ≥ N,
      let T := Y ^ m
      let s := fun (i t : ℕ) => B.factorial ^ ((k+1)^2) * (t+1) - 1 - i
      let U := (range T).filter fun t =>
        ∀ i ∈ range (k+1), ∀ p ∈ (s i t).primeFactors, p ^ d ≤ T
      T ≤ C * U.card

-- On sufficiently smooth tuples the exceptional fraction at each single
-- shift is small enough for the union bound, even as the cutoff varies.
open Classical in
def H2 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, 1 ≤ d ∧
    ∀ B m : ℕ, k < B → 2 ≤ B → 2 ≤ m → ∃ L : ℕ, ∀ Y ≥ L,
      let T := Y ^ m
      let s := fun (i t : ℕ) => B.factorial ^ ((k+1)^2) * (t+1) - 1 - i
      let U := (range T).filter fun t =>
        ∀ i ∈ range (k+1), ∀ p ∈ (s i t).primeFactors, p ^ d ≤ T
      ∀ i ∈ range (k+1),
        2 * (k+1) * (U.filter fun t => ∃ p ∈ (s i t).primeFactors,
          Y < p ∧ ¬ p ∣ (s i t / p).centralBinom).card ≤ U.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2.H2 := by
  classical
  intro smooth exceptions k
  obtain ⟨d, hd, small⟩ := exceptions k
  obtain ⟨C, hC, dense⟩ := smooth k d hd
  refine ⟨2*C, by positivity, ?_⟩
  intro B m hk hB hm N
  obtain ⟨L, hL⟩ := small B m hk hB hm
  obtain ⟨Y, hY, hU⟩ := dense B m hk hB hm (max N L)
  refine ⟨Y, le_trans (le_max_left N L) hY, ?_⟩
  let T := Y ^ m
  let I := range (k+1)
  let s := fun (i t : ℕ) => B.factorial ^ ((k+1)^2) * (t+1) - 1 - i
  let U := (range T).filter fun t =>
    ∀ i ∈ I, ∀ p ∈ (s i t).primeFactors, p ^ d ≤ T
  let E := fun i => U.filter fun t => ∃ p ∈ (s i t).primeFactors,
    Y < p ∧ ¬ p ∣ (s i t / p).centralBinom
  let S := fun i => (range T).filter fun t =>
    ∀ p ∈ (s i t).primeFactors, Y < p → p ∣ (s i t / p).centralBinom
  let G := (range T).filter fun t => ∀ i ∈ I, t ∈ S i
  change T ≤ C * U.card at hU
  suffices hh : (∏ i ∈ I, (S i).card) ≤ 2*C*T^k*G.card by
    simpa [G, S, s, I, T] using hh
  have he : ∀ i ∈ I, 2*(k+1)*(E i).card ≤ U.card :=
    hL Y (le_trans (le_max_right N L) hY)
  have hs := Finset.sum_le_sum he
  simp only [← Finset.mul_sum, sum_const, I, card_range, nsmul_eq_mul] at hs
  have hsum : 2 * (∑ i ∈ I, (E i).card) ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    simpa [I, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hs
  have cover : U ⊆ G ∪ I.biUnion E := by
    intro t ht
    have htr := (mem_filter.mp (show t ∈ (range T).filter _ from ht)).1
    by_cases h : ∀ i ∈ I, t ∈ S i
    · exact mem_union_left _ (mem_filter.mpr ⟨htr,h⟩)
    · push_neg at h
      obtain ⟨i, hi, hf⟩ := h
      change t ∉ (range T).filter _ at hf
      simp only [mem_filter, htr, true_and] at hf
      push_neg at hf
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ht,hf⟩⟩)
  have hcover := (card_le_card cover).trans (card_union_le _ _)
  have hbad := Finset.card_biUnion_le (s := I) (t := E)
  have hgood : U.card ≤ 2*G.card := by omega
  calc
    (∏ i ∈ I, (S i).card) ≤ ∏ _i ∈ I, T := Finset.prod_le_prod' fun i _ =>
      (card_le_card (filter_subset _ _)).trans_eq (card_range T)
    _ = T^k*T := by simp [I, pow_succ]
    _ ≤ T^k*(C*(2*G.card)) :=
      Nat.mul_le_mul_left _ (hU.trans (Nat.mul_le_mul_left C hgood))
    _ = _ := by ring

end OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2_H2_R1
