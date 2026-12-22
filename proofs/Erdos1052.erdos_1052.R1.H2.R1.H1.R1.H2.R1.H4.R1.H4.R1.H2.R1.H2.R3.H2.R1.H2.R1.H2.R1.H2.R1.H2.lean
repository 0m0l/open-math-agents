import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
The level-twelve residue forces the prime 725041153 to divide the unitary
divisor sum. Its successors force 211 and 53 into the simple odd primes,
but 53 + 1 contains a square factor of 3.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem levelTwelveFactor_prime : Nat.Prime 725041153 := by
  apply lucas_primality 725041153 (13 : ZMod 725041153)
  · change (13 : ZMod 725041153) ^ 725041152 = 1
    reduce_mod_char
  · intro q hq hd
    change q ∣ 2 ^ 14 * 3 ^ 3 * 11 * 149 at hd
    have hqCases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 149 := by
      rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
              (hq.dvd_of_dvd_pow hd))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp
              (hq.dvd_of_dvd_pow hd)))
        · exact Or.inr (Or.inr (Or.inl
            ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp hd)))
      · exact Or.inr (Or.inr (Or.inr
          ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 149)).mp hd)))
    rcases hqCases with rfl | rfl | rfl | rfl
    · change (13 : ZMod 725041153) ^ 362520576 ≠ 1
      have h : (13 : ZMod 725041153) ^ 362520576 = 725041152 := by reduce_mod_char
      rw [h]
      decide
    · change (13 : ZMod 725041153) ^ 241680384 ≠ 1
      have h : (13 : ZMod 725041153) ^ 241680384 = 692985855 := by reduce_mod_char
      rw [h]
      decide
    · change (13 : ZMod 725041153) ^ 65912832 ≠ 1
      have h : (13 : ZMod 725041153) ^ 65912832 = 346871545 := by reduce_mod_char
      rw [h]
      decide
    · change (13 : ZMod 725041153) ^ 4866048 ≠ 1
      have h : (13 : ZMod 725041153) ^ 4866048 = 11836998 := by reduce_mod_char
      rw [h]
      decide

private theorem levelTwelveFactor_dvd : 725041153 ∣ 1 + (23 : ℕ) ^ 4096 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  reduce_mod_char

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hUnique _ _ _ _ _ _ _ _ _ hExponent _
  exfalso
  have h23 : Nat.Prime 23 := by decide
  obtain ⟨h23dvd, hSimple⟩ := simple_of_unique_repeated hn.2.ne' hUnique
  have h23mem : 23 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h23, h23dvd, hn.2.ne'⟩
  obtain ⟨hPrimes, hBalance⟩ := kernel_balance_one hn h23mem (by decide) hSimple
  obtain ⟨child, _, _, _, _, noSquare, seed23, _⟩ :=
    facts hPrimes (prime_dvd_prime_pow h23) hBalance
  have hFactor : 725041153 ∣ 1 + 23 ^ n.factorization 23 :=
    levelTwelveFactor_dvd.trans (one_add_pow_dvd_of_odd_mul hExponent)
  have hRoot := seed23 725041153 levelTwelveFactor_prime (by decide) (by decide) hFactor
  have h211 := child 211 (by norm_num) (by decide) (by decide) 725041153 hRoot (by decide)
  have h53 := child 53 (by decide) (by decide) (by decide) 211 h211 (by decide)
  exact noSquare 3 (by decide) (by decide) (by decide) 53 h53 (by decide)
