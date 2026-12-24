import OMAReductions.R_oeis_a370740_R1_H1_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a370740.R1.H1.R1 at B = 1.
  One greedy step from terms 0 = [1] gives next [1] = 2 (since the least primorial
  not in [1] is primorial 2 = 2, and the least positive k ∉ [1] with rad (k * 1) = 2
  is k = 2). Thus a 2 = 2 = 2^1 witnesses every B ≤ 1. The leftover is every B > 1.
-/

namespace OMA.R_oeis_a370740_R1_H1_R1_H1_R1

open OMA.S_oeis_a370740

private lemma primorial_two : primorial 2 = 2 := by
  unfold primorial
  have h : (Finset.filter Nat.Prime (Finset.range 3)) = {2} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hp⟩
      have h2 := hp.two_le
      omega
    · rintro rfl
      exact ⟨by omega, by norm_num⟩
  rw [h, Finset.prod_singleton]

private lemma sInf_primorial_0 : sInf {q : ℕ | IsPrimorial q ∧ q ∉ ([1] : List ℕ)} = 2 := by
  have h2 : 2 ∈ {q : ℕ | IsPrimorial q ∧ q ∉ ([1] : List ℕ)} :=
    ⟨⟨2, primorial_two.symm⟩, by decide⟩
  apply le_antisymm
  · exact Nat.sInf_le h2
  · refine le_csInf ⟨2, h2⟩ ?_
    rintro q ⟨⟨m, rfl⟩, hnot⟩
    have hpos : 0 < primorial m := primorial_pos m
    simp only [List.mem_singleton] at hnot
    omega

private lemma next_0 : next [1] = 2 := by
  unfold next
  rw [sInf_primorial_0]
  have hrad2 : rad (2 * ([1] : List ℕ).getLastD 1) = 2 := by
    change ∏ p ∈ (2 : ℕ).primeFactors, p = 2
    rw [(by norm_num : (2 : ℕ).Prime).primeFactors, Finset.prod_singleton]
  have h2 : 2 ∈ {k : ℕ | 0 < k ∧ k ∉ ([1] : List ℕ) ∧ rad (k * ([1] : List ℕ).getLastD 1) = 2} :=
    ⟨by omega, by decide, hrad2⟩
  apply le_antisymm
  · exact Nat.sInf_le h2
  · refine le_csInf ⟨2, h2⟩ ?_
    rintro k ⟨hpos, hnot, _⟩
    simp only [List.mem_singleton] at hnot
    omega

private lemma a_2 : a 2 = 2 := by
  have h := PrimorialGreedy.at_index_of_le_succ (i := 2) (n := 1) (by omega)
  rw [← h]
  change ([1] ++ [next [1]]).getD 1 0 = 2
  rw [next_0]
  rfl

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 1 → ∃ i e : ℕ, 1 ≤ i ∧ 1 ≤ e ∧ B < 2 ^ e ∧ a i = 2 ^ e

def H2 : Prop :=
  ∀ B : ℕ, 1 < B → ∃ i e : ℕ, 1 ≤ i ∧ 1 ≤ e ∧ B < 2 ^ e ∧ a i = 2 ^ e

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨2, 1, by omega, by omega, by omega, ?_⟩
  rw [a_2]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a370740_R1_H1_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 1 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a370740_R1_H1_R1_H1_R1
