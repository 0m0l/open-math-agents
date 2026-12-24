import OMAStatements.S_mo_413105
import Mathlib

/-!
A number whose only prime factor is p is a power of p. Part 1: n = 2^a, n + 1 = 3^b. Powers
of 3 are 1, 3, 9, 27 mod 80, and for a at least 4, 2^a is 16, 32, 64, 48 mod 80, so
2^a + 1 is never a power of 3; hence a is at most 3, and only n = 2, 8 work.
Part 2: n = 3^a, n + 1 = 2^b. Powers of 3 are 1, 3 mod 8, so 8 does not divide n + 1,
hence b is at most 2 and n = 3. Part 3: parity, by omega.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413105.main := by
  have hpow : ∀ n p : ℕ, n ≠ 0 → n.primeFactors = {p} → ∃ k, n = p ^ k :=
    fun n p hn h => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn fun hd hdn =>
      Finset.mem_singleton.1 (h ▸ Nat.mem_primeFactors.2 ⟨hd, hdn, hn⟩)⟩
  have h3 : ∀ b : ℕ, 3 ^ b % 80 = 1 ∨ 3 ^ b % 80 = 3 ∨ 3 ^ b % 80 = 9 ∨ 3 ^ b % 80 = 27 := by
    intro b
    induction b with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  have h2 : ∀ s : ℕ, 2 ^ (s + 4) % 80 = 16 ∨ 2 ^ (s + 4) % 80 = 32 ∨
      2 ^ (s + 4) % 80 = 64 ∨ 2 ^ (s + 4) % 80 = 48 := by
    intro s
    induction s with
    | zero => norm_num
    | succ k ih =>
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
      omega
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, ha, hb⟩
      obtain ⟨a, ha'⟩ := hpow n 2 (by omega) ha
      obtain ⟨b, hb'⟩ := hpow (n + 1) 3 (by omega) hb
      have r3 := h3 b
      rw [← hb'] at r3
      rcases Nat.lt_or_ge a 4 with h | h
      · have r : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
          rw [ha']
          interval_cases a <;> decide
        omega
      · obtain ⟨s, rfl⟩ : ∃ s, a = s + 4 := ⟨a - 4, by omega⟩
        have r2 := h2 s
        rw [← ha'] at r2
        omega
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors⟩
      · refine ⟨by norm_num, ?_, ?_⟩
        · rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
          exact Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two
        · rw [show (8 + 1 : ℕ) = 3 ^ 2 by norm_num]
          exact Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, ha, hb⟩
      obtain ⟨a, ha'⟩ := hpow n 3 (by omega) ha
      obtain ⟨b, hb'⟩ := hpow (n + 1) 2 (by omega) hb
      have r3 := h3 a
      rw [← ha'] at r3
      rcases Nat.lt_or_ge b 3 with h | h
      · have r : n + 1 = 1 ∨ n + 1 = 2 ∨ n + 1 = 4 := by
          rw [hb']
          interval_cases b <;> decide
        omega
      · obtain ⟨s, rfl⟩ : ∃ s, b = s + 3 := ⟨b - 3, by omega⟩
        have r : 8 ∣ n + 1 := by
          rw [hb']
          exact pow_dvd_pow 2 (by omega : 3 ≤ s + 3)
        omega
    · rintro rfl
      refine ⟨by norm_num, Nat.prime_three.primeFactors, ?_⟩
      rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num]
      exact Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two
  · intro n hn
    simp only [Nat.mem_primeFactors, Nat.prime_two, true_and]
    omega
