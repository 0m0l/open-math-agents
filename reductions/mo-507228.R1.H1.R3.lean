import OMAReductions.R_mo_507228_R1
import Mathlib

/-!
# Factorial intervals and the first two uncovered lengths

Credit to Zhi-Wei Sun for the problem and Yizhi Jiao for the parent
reduction. The earlier factorial digit argument of @sunidhiashtekar
uses the slots left after reserving the prime powers. Here each
prime p is assigned to digit p-1, which can still vary. This gives
the entire interval up to the sum of k!/i! for i from 0 to k-1.

Two kernel computations extend the LCM coverage through k = 9.
For each k the slope is fixed, and we use a periodic bound on the
mandatory prime powers in the multipliers. This gives a direct
proof of both tails. The maximal valuation observation and finite
searches with different parameters appear also in PR 230227.

The remaining step starts above the factorial interval for k at least 10.
-/

namespace OMA.R_mo_507228_R1_H1_R3
open Finset OMA.S_mo_507228

def H1 : Prop := ∀ k n : ℕ,
    k + (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤ n →
    n ≤ (∑ i ∈ range k, k.factorial / i.factorial) → sumWithLcm k n

def H2 : Prop := ∀ n : ℕ, 5760 ≤ n → sumWithLcm 8 n

def H3 : Prop := ∀ n : ℕ, 14175 ≤ n → sumWithLcm 9 n

def H4 : Prop := ∀ k n : ℕ, 10 ≤ k →
    (∑ i ∈ range k, k.factorial / i.factorial) < n → sumWithLcm k n

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507228_R1.H1 := by
  intro initial eight nine tail k hk
  dsimp only
  intro n hn
  by_cases endpt : n ≤ ∑ i ∈ range k, k.factorial / i.factorial
  · exact initial k n ((Nat.le_add_right _ _).trans hn) endpt
  rcases (show k = 8 ∨ k = 9 ∨ 10 ≤ k by omega) with rfl|rfl|big
  · have bound : 5760 ≤ ∑ i ∈ range 8, Nat.factorial 8 / i.factorial := by decide +kernel
    exact eight n (by omega)
  · have bound : 14175 ≤ ∑ i ∈ range 9, Nat.factorial 9 / i.factorial := by decide +kernel
    exact nine n (by omega)
  · exact tail k n big (lt_of_not_ge endpt)

end OMA.R_mo_507228_R1_H1_R3
