import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1
import Mathlib

/-!
  Threshold split for H1 of EuclidNumbers.infinite_prime_euclid_numbers.R2.H2.R1 at t = 4.
  For every t ≤ 4, N = 4 gives Euclid 0 = 2, Euclid 1 = 3, Euclid 2 = 7, Euclid 3 = 31,
  all prime, so all 4 elements of range 4 satisfy Euclid n < (Euclid n).minFac^3.
  The leftover is every t > 4.
-/

namespace OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1
open Finset EuclidNumbers

private lemma euclid_0 : Euclid 0 = 2 := by
  simp [Euclid]

private lemma euclid_1 : Euclid 1 = 3 := by
  simp [Euclid, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two]

private lemma euclid_2 : Euclid 2 = 7 := by
  simp [Euclid, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

private lemma euclid_3 : Euclid 3 = 31 := by
  simp [Euclid, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five]

private lemma card_4 :
    ((range 4).filter fun n => Euclid n < (Euclid n).minFac ^ 3).card = 4 := by
  have hsub : ((range 4).filter fun n => Euclid n < (Euclid n).minFac ^ 3) = range 4 := by
    rw [Finset.filter_eq_self]
    intro n hn
    have hlt : n < 4 := Finset.mem_range.mp hn
    interval_cases n
    · rw [euclid_0, Nat.prime_two.minFac_eq]; norm_num
    · rw [euclid_1, Nat.prime_three.minFac_eq]; norm_num
    · rw [euclid_2, (by norm_num : (7 : ℕ).Prime).minFac_eq]; norm_num
    · rw [euclid_3, (by norm_num : (31 : ℕ).Prime).minFac_eq]; norm_num
  rw [hsub, Finset.card_range]

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 4 → ∃ N : ℕ, t ≤
    ((range N).filter fun n => Euclid n < (Euclid n).minFac ^ 3).card

def H2 : Prop :=
  ∀ t : ℕ, 4 < t → ∃ N : ℕ, t ≤
    ((range N).filter fun n => Euclid n < (Euclid n).minFac ^ 3).card

theorem H1_holds : H1 := by
  intro t ht
  exact ⟨4, by rw [card_4]; exact ht⟩

theorem main : H1 → H2 → OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1.H1 := by
  intro h1 h2 t
  rcases Nat.lt_or_ge 4 t with h | h
  · exact h2 t h
  · exact h1 t h

end OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1
