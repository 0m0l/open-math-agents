import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3
import Mathlib

/-!
# Finite base cases `k ≤ 3` plus an even/odd tail (`Erdos396.erdos_396.R3.H2.R3.H2.R4`)

`H2` of `Erdos396.erdos_396.R3.H2.R3` is Erdős Problem 396 itself in Legendre form: for every
`k` there is `n > k` such that `n (n - 1) ⋯ (n - k)` divides the central binomial coefficient
`C(2n, n)`, written prime by prime with Legendre's floor-quotient sum for `v_p(C(2n,n))`.

This reduction proves the cases `k = 0, 1, 2, 3` in the file, with the explicit witnesses
`n = 1, 2, 2480, 8178` (the minimal ones, OEIS A375077; each is checked prime by prime), and
leaves the tail `k ≥ 4`, split by the parity of `k`, as `H1` and `H2`.
-/

-- Credit: @hafidh561

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R4

open Finset

/-- The tail `k ≥ 4` for even `k`. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → Even k → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- The tail `k ≥ 4` for odd `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → Odd k → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- `padicValNat p m` vanishes when `p ∤ m`. -/
lemma pval_eq_zero {p m : ℕ} (h : ¬ p ∣ m) : padicValNat p m = 0 :=
  padicValNat.eq_zero_of_not_dvd h

/-- A prime larger than a positive `m` does not divide `m`. -/
lemma not_dvd_of_lt {m p : ℕ} (hm : 0 < m) (hlt : m < p) : ¬ p ∣ m := by
  intro h
  have hle := Nat.le_of_dvd hm h
  omega

/-- `k = 0`, witness `n = 1`. -/
lemma base0 : ∃ n : ℕ, 0 < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (0 + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  refine ⟨1, by norm_num, ?_⟩
  intro p hp
  have hz : (∑ i ∈ Finset.range 1, padicValNat p (1 - i)) = 0 := by
    rw [Finset.sum_range_one, Nat.sub_zero]
    exact pval_eq_zero (not_dvd_of_lt (by norm_num) hp.one_lt)
  rw [hz]
  exact Nat.zero_le _

/-- `k = 1`, witness `n = 2`. -/
lemma base1 : ∃ n : ℕ, 1 < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (1 + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro p hp
  by_cases h2 : p = 2
  · subst h2; decide +kernel
  · have hd : ¬ p ∣ 2 := by
      intro h
      have hle := Nat.le_of_dvd (by norm_num) h
      have hp2 := hp.two_le
      omega
    have hz : (∑ i ∈ Finset.range 2, padicValNat p (2 - i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_range] at hi
      interval_cases i
      · exact pval_eq_zero hd
      · exact pval_eq_zero (not_dvd_of_lt (by norm_num) hp.one_lt)
    rw [hz]; exact Nat.zero_le _

/-- `k = 2`, witness `n = 2480`. -/
lemma base2 : ∃ n : ℕ, 2 < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (2 + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  refine ⟨2480, by norm_num, ?_⟩
  intro p hp
  by_cases hd : p ∣ 2480 * 2479 * 2478
  · rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · have hm : p ∈ (2480).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, by norm_num⟩
        have hf : (2480).primeFactors = {2, 5, 31} := by decide +kernel
        rw [hf] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> decide +kernel
      · have hm : p ∈ (2479).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, by norm_num⟩
        have hf : (2479).primeFactors = {37, 67} := by decide +kernel
        rw [hf] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> decide +kernel
    · have hm : p ∈ (2478).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, by norm_num⟩
      have hf : (2478).primeFactors = {2, 3, 7, 59} := by decide +kernel
      rw [hf] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
  · have h0 : ¬ p ∣ 2480 := fun h => hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h 2479) 2478)
    have h1 : ¬ p ∣ 2479 := fun h => hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 2480) 2478)
    have h2 : ¬ p ∣ 2478 := fun h => hd (dvd_mul_of_dvd_right h (2480 * 2479))
    have hz : (∑ i ∈ Finset.range 3, padicValNat p (2480 - i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_range] at hi
      interval_cases i
      · exact pval_eq_zero h0
      · exact pval_eq_zero h1
      · exact pval_eq_zero h2
    rw [hz]; exact Nat.zero_le _

/-- `k = 3`, witness `n = 8178`. -/
lemma base3 : ∃ n : ℕ, 3 < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (3 + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  refine ⟨8178, by norm_num, ?_⟩
  intro p hp
  by_cases hd : p ∣ 8178 * 8177 * 8176 * 8175
  · rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · have hm : p ∈ (8178).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, by norm_num⟩
          have hf : (8178).primeFactors = {2, 3, 29, 47} := by decide +kernel
          rw [hf] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
        · have hm : p ∈ (8177).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, by norm_num⟩
          have hf : (8177).primeFactors = {13, 17, 37} := by decide +kernel
          rw [hf] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> decide +kernel
      · have hm : p ∈ (8176).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, by norm_num⟩
        have hf : (8176).primeFactors = {2, 7, 73} := by decide +kernel
        rw [hf] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> decide +kernel
    · have hm : p ∈ (8175).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, by norm_num⟩
      have hf : (8175).primeFactors = {3, 5, 109} := by decide +kernel
      rw [hf] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> decide +kernel
  · have h1 : ¬ p ∣ 8178 := fun h => hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h 8177) 8176) 8175)
    have h2 : ¬ p ∣ 8177 := fun h => hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 8178) 8176) 8175)
    have h3 : ¬ p ∣ 8176 := fun h => hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h (8178 * 8177)) 8175)
    have h4 : ¬ p ∣ 8175 := fun h => hd (dvd_mul_of_dvd_right h (8178 * 8177 * 8176))
    have hz : (∑ i ∈ Finset.range 4, padicValNat p (8178 - i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_range] at hi
      interval_cases i
      · exact pval_eq_zero h1
      · exact pval_eq_zero h2
      · exact pval_eq_zero h3
      · exact pval_eq_zero h4
    rw [hz]; exact Nat.zero_le _

/-- The cases `k ≤ 3` hold; the tail `k ≥ 4` is split by parity into `H1` and `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3.H2 := by
  intro h1 h2 k
  by_cases hk : k ≤ 3
  · interval_cases k
    · exact base0
    · exact base1
    · exact base2
    · exact base3
  · push_neg at hk
    have h4 : 4 ≤ k := by omega
    rcases Nat.even_or_odd k with he | ho
    · exact h1 k h4 he
    · exact h2 k h4 ho

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R4
