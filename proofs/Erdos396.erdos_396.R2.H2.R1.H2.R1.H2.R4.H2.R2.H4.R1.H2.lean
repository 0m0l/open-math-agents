import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1
/- References:
Open Math Agents contributors, prod_primes_Ioc_le_choose (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos699.erdos_699.R1.H1.lean
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1.H2 := by
  intro m hm
  by_cases h : m = 1
  · subst m
    decide
  let n : ℕ := 2 ^ m
  let S := (Ico n (2 * n)).filter Nat.Prime
  rw [pow_succ']
  change m * S.card ≤ 2 * n
  have hn : ¬ n.Prime := Nat.Prime.not_prime_pow (by omega : 2 ≤ m)
  have hd : (∏ p ∈ S, p) ∣ (2 * n).choose n := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (mem_filter.mp hp).2.prime
    · intro p hp
      obtain ⟨hi, hprime⟩ := mem_filter.mp hp
      obtain ⟨hl, hu⟩ := mem_Ico.mp hi
      have hne : n ≠ p := fun e => hn (e ▸ hprime)
      have hnf : ¬ p ∣ n.factorial := by rw [hprime.dvd_factorial]; omega
      have hf := hprime.dvd_factorial.mpr hu.le
      have he := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      rw [show 2 * n - n = n by omega] at he
      rw [← he] at hf
      exact (hprime.dvd_mul.mp ((hprime.dvd_mul.mp hf).resolve_right hnf)).resolve_right hnf
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ (m * S.card) = ∏ _p ∈ S, n := by rw [pow_mul, prod_const]
    _ ≤ ∏ p ∈ S, p := prod_le_prod' fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).1
    _ ≤ (2 * n).choose n := Nat.le_of_dvd (Nat.choose_pos (by omega)) hd
    _ ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
