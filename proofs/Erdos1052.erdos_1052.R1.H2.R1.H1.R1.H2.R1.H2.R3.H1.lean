import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H1: an odd prime dividing a and 2^a + 1 squares into n, so it is 5 (shorter proof).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3.H1 := by
  intro n hn hu q hq hq2 ⟨m, hm⟩ hqd
  have := Fact.mk hq
  rw [← Nat.factorization_def n Nat.prime_two] at hm hqd
  rw [hm] at hqd
  have h1 : q ∣ 2 ^ m + 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hqd ⊢
    push_cast at hqd ⊢
    rwa [mul_comm, pow_mul, ZMod.pow_card] at hqd
  have := dvd_sub_pow_of_dvd_sub (p := q) (a := (2 : ℤ) ^ m) (b := -1)
    (by simpa using Int.natCast_dvd_natCast.2 h1) 1
  rw [pow_one, (hq.odd_of_ne_two hq2).neg_one_pow, ← pow_mul, mul_comm m] at this
  refine (hu q).1 ⟨hq, hq2, (((Nat.coprime_primes hq Nat.prime_two).2 hq2).pow_left 2).dvd_of_dvd_mul_left
    ((?_ : q ^ 2 ∣ 1 + 2 ^ n.factorization 2).trans ((Finset.dvd_prod_of_mem
      (fun p => 1 + p ^ n.factorization p) (Nat.mem_primeFactors.2 ⟨Nat.prime_two,
        Nat.dvd_of_factorization_pos ?_, hn.2.ne'⟩)).trans
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn).dvd))⟩
  · rw [hm, add_comm]
    exact_mod_cast (by simpa using this : ((q ^ 2 : ℕ) : ℤ) ∣ ((2 ^ (q * m) + 1 : ℕ) : ℤ))
  · exact fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (by simpa [← hm, h] using hqd))
