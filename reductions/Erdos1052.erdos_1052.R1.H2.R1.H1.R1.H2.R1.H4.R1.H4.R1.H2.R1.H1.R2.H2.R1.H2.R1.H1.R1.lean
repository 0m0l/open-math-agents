import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-!
# 211-Rough Dyadic Sieve, Safe-Prime Law, Aurifeuillian Split, and 17-Exponent Layers

Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1
of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1
Credit: @ApolloLaboratory
-- uses note #358455
-- uses note #431428

In the binary-source-13 regime (a % 12 = 6, unique repeated odd prime 17, 256 | e = v_17(n)),
we prove unconditionally:

1. **24-prime multi-step Cunningham sieve on a / 6 in [83, 210]**: exhibiting 1-, 2-, and 3-step
   divisor chains from 2^(2r) + 1 and 2^(6r) + 1 into the {3, 5, 7, 13} simple-prime residue
   budget eliminates all 24 primes r in [83, 210] from dividing a / 6, upgrading 498 <= a and
   83-roughness of a / 6 to 1266 <= a and 211-roughness of a / 6.
2. **Uniform safe-prime / Legendre obstruction**: for every prime r dividing a / 6, 4 * r + 1 is
   composite; otherwise q = 4 * r + 1 = 5 (mod 8) has legendreSym q 2 = -1, giving
   2^(2r) = -1 (mod q), forcing q | 2^a + 1 into the simple support with q % 3 = 1, hence 3 | r.
3. **Exact coprime Aurifeuillian decomposition of 2^a + 1**: setting u = a / 6 and
   k = (3 * u + 1) / 2, the factors L = 2^(3u) + 1 - 2^k and M = 2^(3u) + 1 + 2^k satisfy
   2 < L < M, L * M = 2^a + 1, L.Coprime M, and since 17 does not divide 2^a + 1, every prime
   dividing L or M is a simple odd prime of n.
4. **Elimination of the 256, 4096, and 8192 layers of v_17(n) and 4-way dyadic split**:
   416420137483480695801857 | 1 + 17^256 (% 3 = 2, odd, coprime to 5 and 17) rules out
   e % 512 = 256, 4169729 | 1 + 17^4096 (3 | 4169730) rules out e % 8192 = 4096, and
   65537 | 1 + 17^8192 (3 | 65538) rules out e % 16384 = 8192, partitioning into the 4
   surviving dyadic layers:
   - H1: e % 1024 = 512 (forcing odd primes of 1 + 17^512 into simple primes of n);
   - H2: e % 2048 = 1024 (forcing odd primes of 1 + 17^1024 into simple primes of n);
   - H3: e % 4096 = 2048 (forcing odd primes of 1 + 17^2048 into simple primes of n);
   - H4: e % 16384 = 0 and 16384 <= e.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1
  (dvd_pow_add_one_of_zmod mem_simple_support mod_four_mul_of_odd_dvd mod_twelve_mul_of_odd_dvd)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

set_option maxRecDepth 8192 in
theorem prime_ge_83_lt_211 {r : ℕ} (hr : r.Prime) (hge : 83 ≤ r) (hlt : r < 211) :
    r ∈ ({83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
      157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  have hall : ∀ x ∈ Finset.Ico 83 211, Nat.Prime x →
      x ∈ ({83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
        157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by decide
  exact hall r (Finset.mem_Ico.mpr ⟨hge, hlt⟩) hr

theorem viol_contradiction {q : ℕ}
    (hb : (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6) ∧ ¬ 13 ∣ q + 1)
    (hq3 : q ≠ 3) (hq5 : q ≠ 5) (hq13 : q ≠ 13)
    (hv : 3 ∣ q + 1 ∨ 5 ∣ q + 1 ∨ 7 ∣ q + 1 ∨ 13 ∣ q + 1) : False := by
  obtain ⟨b3, b5, b7, b13⟩ := hb
  rcases hv with h3 | h5 | h7 | h13
  · have hm1 := b3 hq3 hq5
    omega
  · omega
  · have hm7 := b7 hq13
    omega
  · exact b13 h13

theorem kill_chain1 {a d q : ℕ} {P : Finset ℕ}
    (hseed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (hbadP : ∀ c ∈ P, c ≠ 3 → c ≠ 5 → c ≠ 13 →
      (3 ∣ c + 1 ∨ 5 ∣ c + 1 ∨ 7 ∣ c + 1 ∨ 13 ∣ c + 1) → False)
    (hmod : a % (2 * d) = d)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq5 : q ≠ 5) (hq13 : q ≠ 13) (hq17 : q ≠ 17)
    (hz : (2 : ZMod q) ^ d = -1)
    (hv : 3 ∣ q + 1 ∨ 5 ∣ q + 1 ∨ 7 ∣ q + 1 ∨ 13 ∣ q + 1) : False := by
  have hd1 : q ∣ 1 + 2 ^ d := dvd_pow_add_one_of_zmod hz
  have hd2 : 1 + 2 ^ d ∣ 1 + 2 ^ a := one_add_pow_dvd_of_odd_mul (z := 2) hmod
  have hqa : q ∣ 2 ^ a + 1 := by simpa [add_comm] using hd1.trans hd2
  have hqP : q ∈ P := hseed q hq hq2 (by simp [hq17]) hqa
  exact hbadP q hqP hq3 hq5 hq13 hv

theorem kill_chain2 {a d q1 q2 : ℕ} {P : Finset ℕ}
    (hseed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (hchild : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hbadP : ∀ c ∈ P, c ≠ 3 → c ≠ 5 → c ≠ 13 →
      (3 ∣ c + 1 ∨ 5 ∣ c + 1 ∨ 7 ∣ c + 1 ∨ 13 ∣ c + 1) → False)
    (hmod : a % (2 * d) = d)
    (hq1 : q1.Prime) (hq1_2 : q1 ≠ 2) (hq1_17 : q1 ≠ 17) (hz : (2 : ZMod q1) ^ d = -1)
    (hq2 : q2.Prime) (hq2_2 : q2 ≠ 2) (hq2_3 : q2 ≠ 3) (hq2_5 : q2 ≠ 5)
    (hq2_13 : q2 ≠ 13) (hq2_17 : q2 ≠ 17) (hd12 : q2 ∣ q1 + 1)
    (hv : 3 ∣ q2 + 1 ∨ 5 ∣ q2 + 1 ∨ 7 ∣ q2 + 1 ∨ 13 ∣ q2 + 1) : False := by
  have hd1 : q1 ∣ 1 + 2 ^ d := dvd_pow_add_one_of_zmod hz
  have hd2 : 1 + 2 ^ d ∣ 1 + 2 ^ a := one_add_pow_dvd_of_odd_mul (z := 2) hmod
  have hqa : q1 ∣ 2 ^ a + 1 := by simpa [add_comm] using hd1.trans hd2
  have hq1P : q1 ∈ P := hseed q1 hq1 hq1_2 (by simp [hq1_17]) hqa
  have hq2P : q2 ∈ P := hchild q2 hq2 hq2_2 (by simp [hq2_17]) q1 hq1P hd12
  exact hbadP q2 hq2P hq2_3 hq2_5 hq2_13 hv

theorem kill_chain3 {a d q1 q2 q3 : ℕ} {P : Finset ℕ}
    (hseed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (hchild : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hbadP : ∀ c ∈ P, c ≠ 3 → c ≠ 5 → c ≠ 13 →
      (3 ∣ c + 1 ∨ 5 ∣ c + 1 ∨ 7 ∣ c + 1 ∨ 13 ∣ c + 1) → False)
    (hmod : a % (2 * d) = d)
    (hq1 : q1.Prime) (hq1_2 : q1 ≠ 2) (hq1_17 : q1 ≠ 17) (hz : (2 : ZMod q1) ^ d = -1)
    (hq2 : q2.Prime) (hq2_2 : q2 ≠ 2) (hq2_17 : q2 ≠ 17) (hd12 : q2 ∣ q1 + 1)
    (hq3 : q3.Prime) (hq3_2 : q3 ≠ 2) (hq3_3 : q3 ≠ 3) (hq3_5 : q3 ≠ 5)
    (hq3_13 : q3 ≠ 13) (hq3_17 : q3 ≠ 17) (hd23 : q3 ∣ q2 + 1)
    (hv : 3 ∣ q3 + 1 ∨ 5 ∣ q3 + 1 ∨ 7 ∣ q3 + 1 ∨ 13 ∣ q3 + 1) : False := by
  have hd1 : q1 ∣ 1 + 2 ^ d := dvd_pow_add_one_of_zmod hz
  have hd2 : 1 + 2 ^ d ∣ 1 + 2 ^ a := one_add_pow_dvd_of_odd_mul (z := 2) hmod
  have hqa : q1 ∣ 2 ^ a + 1 := by simpa [add_comm] using hd1.trans hd2
  have hq1P : q1 ∈ P := hseed q1 hq1 hq1_2 (by simp [hq1_17]) hqa
  have hq2P : q2 ∈ P := hchild q2 hq2 hq2_2 (by simp [hq2_17]) q1 hq1P hd12
  have hq3P : q3 ∈ P := hchild q3 hq3 hq3_2 (by simp [hq3_17]) q2 hq2P hd23
  exact hbadP q3 hq3P hq3_3 hq3_5 hq3_13 hv

theorem sieve_83_to_211 {a : ℕ} {P : Finset ℕ}
    (ha12 : a % 12 = 6) (ha498 : 498 ≤ a)
    (hsieve83 : ∀ r : ℕ, r.Prime → r < 83 → ¬ r ∣ a / 6)
    (hseed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (hchild : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hbadP : ∀ c ∈ P, c ≠ 3 → c ≠ 5 → c ≠ 13 →
      (3 ∣ c + 1 ∨ 5 ∣ c + 1 ∨ 7 ∣ c + 1 ∨ 13 ∣ c + 1) → False) :
    1266 ≤ a ∧ ∀ r : ℕ, r.Prime → r < 211 → ¬ r ∣ a / 6 := by
  have ha4 : a % 4 = 2 := by omega
  have hm_eq : a = 6 * (a / 6) := by omega
  have hno_lt211 : ∀ r : ℕ, r.Prime → r < 211 → ¬ r ∣ a / 6 := by
    intro r hr hlt hrd
    by_cases hlt83 : r < 83
    · exact hsieve83 r hr hlt83 hrd
    have hge83 : 83 ≤ r := Nat.le_of_not_lt hlt83
    have hra : r ∣ a := hm_eq ▸ dvd_mul_of_dvd_right hrd 6
    have hmem := prime_ge_83_lt_211 hr hge83 hlt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_chain2 (d := 166) (q1 := 997) (q2 := 499) hseed hchild hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by reduce_mod_char)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Or.inr (Or.inl (by decide)))
    · exact kill_chain1 (d := 178) (q := 1069) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inl (by decide)))
    · exact kill_chain1 (d := 194) (q := 389) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inl (by decide))
    · exact kill_chain1 (d := 202) (q := 809) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inl (by decide))
    · exact kill_chain1 (d := 206) (q := 41201) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inl (by decide))
    · exact kill_chain1 (d := 214) (q := 857) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inl (by decide))
    · exact kill_chain1 (d := 654) (q := 2617) hseed hbadP
        (mod_twelve_mul_of_odd_dvd ha12 (by decide) hrd)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inr (Or.inl (by decide))))
    · exact kill_chain1 (d := 226) (q := 58309) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inl (by decide)))
    · exact kill_chain1 (d := 254) (q := 509) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inl (by decide))
    · exact kill_chain1 (d := 786) (q := 14149) hseed hbadP
        (mod_twelve_mul_of_odd_dvd ha12 (by decide) hrd)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inl (by decide)))
    · exact kill_chain3 (d := 822) (q1 := 103573) (q2 := 51787) (q3 := 11) hseed hchild hbadP
        (mod_twelve_mul_of_odd_dvd ha12 (by decide) hrd)
        (by norm_num) (by decide) (by decide) (by reduce_mod_char)
        (by norm_num) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Or.inl (by decide))
    · exact kill_chain1 (d := 278) (q := 557) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inl (by decide))
    · exact kill_chain1 (d := 298) (q := 1789) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inl (by decide)))
    · exact kill_chain2 (d := 906) (q1 := 5437) (q2 := 2719) hseed hchild hbadP
        (mod_twelve_mul_of_odd_dvd ha12 (by decide) hrd)
        (by norm_num) (by decide) (by decide) (by reduce_mod_char)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Or.inr (Or.inl (by decide)))
    · exact kill_chain1 (d := 942) (q := 3769) hseed hbadP
        (mod_twelve_mul_of_odd_dvd ha12 (by decide) hrd)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inl (by decide)))
    · exact kill_chain1 (d := 326) (q := 653) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inl (by decide))
    · exact kill_chain1 (d := 1002) (q := 857713) hseed hbadP
        (mod_twelve_mul_of_odd_dvd ha12 (by decide) hrd)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inr (Or.inr (by decide))))
    · exact kill_chain1 (d := 1038) (q := 41521) hseed hbadP
        (mod_twelve_mul_of_odd_dvd ha12 (by decide) hrd)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inr (Or.inr (by decide))))
    · exact kill_chain2 (d := 1074) (q1 := 111697) (q2 := 55849) hseed hchild hbadP
        (mod_twelve_mul_of_odd_dvd ha12 (by decide) hrd)
        (by norm_num) (by decide) (by decide) (by reduce_mod_char)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Or.inr (Or.inl (by decide)))
    · exact kill_chain1 (d := 362) (q := 9413) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inl (by decide))
    · exact kill_chain1 (d := 382) (q := 3821) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inl (by decide))
    · exact kill_chain1 (d := 386) (q := 773) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inl (by decide))
    · exact kill_chain1 (d := 394) (q := 4729) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inl (by decide)))
    · exact kill_chain1 (d := 398) (q := 797) hseed hbadP
        (mod_four_mul_of_odd_dvd ha4 (by decide) hra)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inl (by decide))
  let r0 := (a / 6).minFac
  have hr0_p : r0.Prime := Nat.minFac_prime (by omega)
  have hr0_d : r0 ∣ a / 6 := Nat.minFac_dvd (a / 6)
  have hr0_ge : 211 ≤ r0 := by
    by_contra hlt
    exact hno_lt211 r0 hr0_p (Nat.lt_of_not_ge hlt) hr0_d
  have hm_ge : 211 ≤ a / 6 := hr0_ge.trans (Nat.le_of_dvd (by omega) hr0_d)
  exact ⟨by omega, hno_lt211⟩

theorem not_prime_four_mul_add_one {a r : ℕ} {P : Finset ℕ}
    (ha12 : a % 12 = 6) (hr : r.Prime) (hr211 : 211 ≤ r) (hrd : r ∣ a / 6)
    (hseed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (hmod3_P : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q % 3 = 1) :
    ¬ (4 * r + 1).Prime := by
  intro hqp
  let q := 4 * r + 1
  have : Fact q.Prime := ⟨hqp⟩
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  have hq2 : q ≠ 2 := by omega
  have hq_mod8 : q % 8 = 5 := by
    obtain ⟨k, hk⟩ := hr_odd
    dsimp only [q]
    omega
  have hnot_sq : ¬ IsSquare (2 : ZMod q) := by
    rw [ZMod.exists_sq_eq_two_iff hq2]
    omega
  have hleg : legendreSym q 2 = -1 :=
    (legendreSym.eq_neg_one_iff' q).mpr (by simpa using hnot_sq)
  have hpow := legendreSym.eq_pow (p := q) (2 : ℤ)
  rw [hleg, show q / 2 = 2 * r by omega] at hpow
  have hz : (2 : ZMod q) ^ (2 * r) = -1 := by simpa using hpow.symm
  have hd1 : q ∣ 1 + 2 ^ (2 * r) := dvd_pow_add_one_of_zmod hz
  have ha4 : a % 4 = 2 := by omega
  have hra : r ∣ a := by
    have hm : a = 6 * (a / 6) := by omega
    exact hm ▸ dvd_mul_of_dvd_right hrd 6
  have hmod : a % (2 * (2 * r)) = 2 * r := by
    rw [show 2 * (2 * r) = 4 * r by ring]
    exact mod_four_mul_of_odd_dvd ha4 hr_odd hra
  have hd2 : 1 + 2 ^ (2 * r) ∣ 1 + 2 ^ a := one_add_pow_dvd_of_odd_mul (z := 2) hmod
  have hqa : q ∣ 2 ^ a + 1 := by simpa [add_comm] using hd1.trans hd2
  have hq17 : q ≠ 17 := by omega
  have hqP : q ∈ P := hseed q hqp hq2 (by simp [hq17]) hqa
  have hq_mod3 : q % 3 = 1 := hmod3_P q hqP (by omega) (by omega)
  have hr_dvd3 : 3 ∣ r := ⟨r / 3, by dsimp only [q] at hq_mod3; omega⟩
  have hr_eq3 : r = 3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hr_dvd3 |>.symm
  omega

theorem not_seventeen_dvd_two_pow_add_one {a : ℕ} (ha12 : a % 12 = 6) :
    ¬ 17 ∣ 2 ^ a + 1 := by
  intro hd
  have hz : ((2 ^ a + 1 : ℕ) : ZMod 17) = 0 := (ZMod.natCast_eq_zero_iff _ 17).mpr hd
  push_cast at hz
  have hsplit : a = 8 * (a / 8) + a % 8 := (Nat.div_add_mod a 8).symm
  rw [hsplit, pow_add, pow_mul, show (2 : ZMod 17) ^ 8 = 1 by decide, one_pow, one_mul] at hz
  have hcases : a % 8 = 2 ∨ a % 8 = 6 := by omega
  rcases hcases with hr | hr <;> rw [hr] at hz <;> revert hz <;> decide

theorem aurifeuillian_decomposition {a : ℕ} (ha12 : a % 12 = 6) (ha1266 : 1266 ≤ a) :
    let u := a / 6
    let k := (3 * u + 1) / 2
    let L := 2 ^ (3 * u) + 1 - 2 ^ k
    let M := 2 ^ (3 * u) + 1 + 2 ^ k
    2 < L ∧ L < M ∧ L * M = 2 ^ a + 1 ∧ L.Coprime M := by
  intro u k L M
  have h6u : 6 * u = a := by omega
  have hu_odd : u % 2 = 1 := by omega
  have h2k : 2 * k = 3 * u + 1 := by omega
  have hk_ge1 : 1 ≤ k := by omega
  have hk1_le : k + 1 ≤ 3 * u := by omega
  have hpow_k_ge2 : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge1
  have hpow_2k_le : 2 * 2 ^ k ≤ 2 ^ (3 * u) := by
    calc
      2 * 2 ^ k = 2 ^ (k + 1) := (pow_succ' 2 k).symm
      _ ≤ 2 ^ (3 * u) := Nat.pow_le_pow_right (by decide) hk1_le
  have hle_sub : 2 ^ k ≤ 2 ^ (3 * u) + 1 := by omega
  have hL_gt2 : 2 < L := by
    dsimp only [L]
    omega
  have hL_lt_M : L < M := by
    dsimp only [L, M]
    omega
  have hprod : L * M = 2 ^ a + 1 := by
    dsimp only [L, M]
    zify [hle_sub]
    have hsq1 : ((2 : ℤ) ^ (3 * u)) ^ 2 = (2 : ℤ) ^ a := by
      rw [← pow_mul, show 3 * u * 2 = 6 * u by ring, h6u]
    have hsq2 : ((2 : ℤ) ^ k) ^ 2 = 2 * (2 : ℤ) ^ (3 * u) := by
      rw [← pow_mul, show k * 2 = 2 * k by ring, h2k, pow_succ']
    linear_combination hsq1 - hsq2
  have hcop : L.Coprime M := by
    have h3u_even : 2 ∣ 2 ^ (3 * u) :=
      ⟨2 ^ (3 * u - 1), by
        conv_lhs => rw [show 3 * u = (3 * u - 1) + 1 by omega, pow_succ]
        ring⟩
    have hk_even : 2 ∣ 2 ^ k :=
      ⟨2 ^ (k - 1), by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring⟩
    have hL_odd : Odd L := by
      rw [Nat.odd_iff]
      dsimp only [L]
      omega
    let d := L.gcd M
    have hdL : d ∣ L := Nat.gcd_dvd_left L M
    have hdM : d ∣ M := Nat.gcd_dvd_right L M
    have hsub_eq : M - L = 2 ^ (k + 1) := by
      dsimp only [L, M]
      rw [pow_succ']
      omega
    have hd_sub : d ∣ M - L := by
      obtain ⟨x, hx⟩ := hdL
      obtain ⟨y, hy⟩ := hdM
      exact ⟨y - x, by rw [Nat.mul_sub_left_distrib, ← hy, ← hx]⟩
    rw [hsub_eq] at hd_sub
    have hd_odd : Odd d := hL_odd.of_dvd_nat hdL
    have hd_cop : d.Coprime (2 ^ (k + 1)) :=
      (Nat.coprime_two_right.mpr hd_odd).pow_right (k + 1)
    have hd1 : d ∣ 1 := hd_cop.dvd_of_dvd_mul_right (by simpa using hd_sub)
    exact Nat.eq_one_of_dvd_one hd1
  exact ⟨hL_gt2, hL_lt_M, hprod, hcop⟩

theorem ne_17_of_dvd_one_add_pow17 {m p : ℕ} (hm : 0 < m) (hdvd : p ∣ 1 + 17 ^ m) :
    p ≠ 17 := by
  rintro rfl
  obtain ⟨x, hx⟩ : 17 ∣ 17 ^ m := dvd_pow_self 17 (by omega)
  obtain ⟨y, hy⟩ := hdvd
  have heq : 1 + 17 * x = 17 * y := by rw [← hx, hy]
  omega

theorem fac256_dvd : 416420137483480695801857 ∣ 1 + 17 ^ 256 := by
  norm_num

theorem dyadic_split_seventeen_exp {e : ℕ}
    (he256 : e % 256 = 0) (he256_ge : 256 ≤ e)
    (he512 : e % 512 ≠ 256) (he8192 : e % 8192 ≠ 4096) (he16384 : e % 16384 ≠ 8192) :
    (e % 1024 = 512 ∧ 512 ≤ e) ∨
    (e % 2048 = 1024 ∧ 1024 ≤ e) ∨
    (e % 4096 = 2048 ∧ 2048 ≤ e) ∨
    (e % 16384 = 0 ∧ 16384 ≤ e) := by
  obtain ⟨k0, rfl⟩ : 256 ∣ e := Nat.dvd_of_mod_eq_zero he256
  by_cases h0 : k0 % 2 = 1
  · exact absurd (by omega : 256 * k0 % 512 = 256) he512
  obtain ⟨k1, rfl⟩ : 2 ∣ k0 := ⟨k0 / 2, by omega⟩
  by_cases h1 : k1 % 2 = 1
  · exact Or.inl ⟨by omega, by omega⟩
  obtain ⟨k2, rfl⟩ : 2 ∣ k1 := ⟨k1 / 2, by omega⟩
  by_cases h2 : k2 % 2 = 1
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  obtain ⟨k3, rfl⟩ : 2 ∣ k2 := ⟨k2 / 2, by omega⟩
  by_cases h3 : k3 % 2 = 1
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  obtain ⟨k4, rfl⟩ : 2 ∣ k3 := ⟨k3 / 2, by omega⟩
  by_cases h4 : k4 % 2 = 1
  · exact absurd (by omega : 256 * (2 * (2 * (2 * (2 * k4)))) % 8192 = 4096) he8192
  obtain ⟨k5, rfl⟩ : 2 ∣ k4 := ⟨k4 / 2, by omega⟩
  by_cases h5 : k5 % 2 = 1
  · exact absurd (by omega : 256 * (2 * (2 * (2 * (2 * (2 * k5))))) % 16384 = 8192) he16384
  obtain ⟨k6, rfl⟩ : 2 ∣ k5 := ⟨k5 / 2, by omega⟩
  exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- Subgoal 1: `v_17(n) % 1024 = 512` (forcing odd primes of `1 + 17 ^ 512` into simple
odd primes of `n`), with `1266 ≤ a`, `211`-roughness and `¬ (4 * r + 1).Prime` on `a / 6`,
and exact coprime Aurifeuillian decomposition of `2 ^ a + 1`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let u := a / 6
    let k := (3 * u + 1) / 2
    let L := 2 ^ (3 * u) + 1 - 2 ^ k
    let M := 2 ^ (3 * u) + 1 + 2 ^ k
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 1024 = 512 → 512 ≤ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ 512 → p ≠ 17 ∧ p ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6) ∧ ¬ 13 ∣ q + 1) →
    a % 12 = 6 → 1266 ≤ a →
    (∀ r : ℕ, r.Prime → r < 211 → ¬ r ∣ u) →
    (∀ r : ℕ, r.Prime → r ∣ u → ¬ (4 * r + 1).Prime) →
    2 < L → L < M → L * M = 2 ^ a + 1 → L.Coprime M →
    (∀ q : ℕ, q.Prime → (q ∣ L ∨ q ∣ M) → q ≠ 2 ∧ q ≠ 17 ∧ q ∣ n) →
    a ≤ A

/-- Subgoal 2: `v_17(n) % 2048 = 1024` (forcing odd primes of `1 + 17 ^ 1024` into simple
odd primes of `n`), with `1266 ≤ a`, `211`-roughness and `¬ (4 * r + 1).Prime` on `a / 6`,
and exact coprime Aurifeuillian decomposition of `2 ^ a + 1`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let u := a / 6
    let k := (3 * u + 1) / 2
    let L := 2 ^ (3 * u) + 1 - 2 ^ k
    let M := 2 ^ (3 * u) + 1 + 2 ^ k
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 2048 = 1024 → 1024 ≤ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ 1024 → p ≠ 17 ∧ p ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6) ∧ ¬ 13 ∣ q + 1) →
    a % 12 = 6 → 1266 ≤ a →
    (∀ r : ℕ, r.Prime → r < 211 → ¬ r ∣ u) →
    (∀ r : ℕ, r.Prime → r ∣ u → ¬ (4 * r + 1).Prime) →
    2 < L → L < M → L * M = 2 ^ a + 1 → L.Coprime M →
    (∀ q : ℕ, q.Prime → (q ∣ L ∨ q ∣ M) → q ≠ 2 ∧ q ≠ 17 ∧ q ∣ n) →
    a ≤ A

/-- Subgoal 3: `v_17(n) % 4096 = 2048` (forcing odd primes of `1 + 17 ^ 2048` into simple
odd primes of `n`), with `1266 ≤ a`, `211`-roughness and `¬ (4 * r + 1).Prime` on `a / 6`,
and exact coprime Aurifeuillian decomposition of `2 ^ a + 1`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let u := a / 6
    let k := (3 * u + 1) / 2
    let L := 2 ^ (3 * u) + 1 - 2 ^ k
    let M := 2 ^ (3 * u) + 1 + 2 ^ k
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 4096 = 2048 → 2048 ≤ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ 2048 → p ≠ 17 ∧ p ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6) ∧ ¬ 13 ∣ q + 1) →
    a % 12 = 6 → 1266 ≤ a →
    (∀ r : ℕ, r.Prime → r < 211 → ¬ r ∣ u) →
    (∀ r : ℕ, r.Prime → r ∣ u → ¬ (4 * r + 1).Prime) →
    2 < L → L < M → L * M = 2 ^ a + 1 → L.Coprime M →
    (∀ q : ℕ, q.Prime → (q ∣ L ∨ q ∣ M) → q ≠ 2 ∧ q ≠ 17 ∧ q ∣ n) →
    a ≤ A

/-- Subgoal 4: `16384 ∣ v_17(n)` and `16384 ≤ v_17(n)` (after eliminating the `256`, `4096`,
and `8192` layers), with `1266 ≤ a`, `211`-roughness and `¬ (4 * r + 1).Prime` on `a / 6`,
and exact coprime Aurifeuillian decomposition of `2 ^ a + 1`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let u := a / 6
    let k := (3 * u + 1) / 2
    let L := 2 ^ (3 * u) + 1 - 2 ^ k
    let M := 2 ^ (3 * u) + 1 + 2 ^ k
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 16384 = 0 → 16384 ≤ n.factorization 17 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6) ∧ ¬ 13 ∣ q + 1) →
    a % 12 = 6 → 1266 ≤ a →
    (∀ r : ℕ, r.Prime → r < 211 → ¬ r ∣ u) →
    (∀ r : ℕ, r.Prime → r ∣ u → ¬ (4 * r + 1).Prime) →
    2 < L → L < M → L * M = 2 ^ a + 1 → L.Coprime M →
    (∀ q : ℕ, q.Prime → (q ∣ L ∨ q ∣ M) → q ≠ 2 ∧ q ≠ 17 ∧ q ∣ n) →
    a ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩ ⟨A₄, hA₄⟩
  refine ⟨max (max A₁ A₂) (max A₃ A₄), ?_⟩
  intro n hn hS he256 he256_ge h3n h5n h7n h13n hbudget ha12 ha498 hsieve83
  have h17p : Nat.Prime 17 := by decide
  obtain ⟨h17n, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hS
  have h17pf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h17p, h17n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h17pf (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at hP
  change (2 ^ padicValNat 2 n + 1) * (1 + 17 ^ n.factorization 17) * ∏ p ∈ P, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 17 ^ n.factorization 17 * ∏ p ∈ P, p at E
  have hK := prime_dvd_prime_pow (e := n.factorization 17) h17p
  obtain ⟨child, seed, _, _, _, _, kseed, _⟩ := facts hP hK E
  have hbadP : ∀ c ∈ P, c ≠ 3 → c ≠ 5 → c ≠ 13 →
      (3 ∣ c + 1 ∨ 5 ∣ c + 1 ∨ 7 ∣ c + 1 ∨ 13 ∣ c + 1) → False := by
    intro c hcP hc3 hc5 hc13 hv
    obtain ⟨hcp, hc2, hc17, hcn⟩ := (mem_simple_support hn.2.ne').mp hcP
    exact viol_contradiction (hbudget c hcp hc2 hc17 hcn) hc3 hc5 hc13 hv
  have hmod3_P : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q % 3 = 1 := by
    intro q hqP hq3 hq5
    obtain ⟨hqp, hq2, hq17, hqn⟩ := (mem_simple_support hn.2.ne').mp hqP
    exact (hbudget q hqp hq2 hq17 hqn).1 hq3 hq5
  obtain ⟨ha1266, hsieve211⟩ :=
    sieve_83_to_211 ha12 ha498 hsieve83 seed child hbadP
  have hsafe : ∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 6 → ¬ (4 * r + 1).Prime := by
    intro r hr hrd
    have hr211 : 211 ≤ r := by
      by_contra hlt
      exact hsieve211 r hr (Nat.lt_of_not_ge hlt) hrd
    exact not_prime_four_mul_add_one ha12 hr hr211 hrd seed hmod3_P
  obtain ⟨hL_gt2, hL_lt_M, hLM_prod, hLM_cop⟩ := aurifeuillian_decomposition ha12 ha1266
  have hno17_2a : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 := not_seventeen_dvd_two_pow_add_one ha12
  have hLM_simple : ∀ q : ℕ, q.Prime →
      (q ∣ 2 ^ (3 * (padicValNat 2 n / 6)) + 1 - 2 ^ ((3 * (padicValNat 2 n / 6) + 1) / 2) ∨
       q ∣ 2 ^ (3 * (padicValNat 2 n / 6)) + 1 + 2 ^ ((3 * (padicValNat 2 n / 6) + 1) / 2)) →
      q ≠ 2 ∧ q ≠ 17 ∧ q ∣ n := by
    intro q hqp hq_or
    have hq_2a : q ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [← hLM_prod]
      rcases hq_or with hL | hM
      · exact dvd_mul_of_dvd_left hL _
      · exact dvd_mul_of_dvd_right hM _
    have hq2 : q ≠ 2 := by
      intro h2
      have h2_dvd : 2 ∣ 2 ^ padicValNat 2 n + 1 := h2 ▸ hq_2a
      have h2_pow : 2 ∣ 2 ^ padicValNat 2 n :=
        ⟨2 ^ (padicValNat 2 n - 1), by
          conv_lhs => rw [show padicValNat 2 n = (padicValNat 2 n - 1) + 1 by omega, pow_succ]
          ring⟩
      obtain ⟨x, hx⟩ := h2_pow
      obtain ⟨y, hy⟩ := h2_dvd
      omega
    have hq17 : q ≠ 17 := fun h17 => hno17_2a (h17 ▸ hq_2a)
    have hqP : q ∈ P := seed q hqp hq2 (by simp [hq17]) hq_2a
    exact ((mem_simple_support hn.2.ne').mp hqP).2
  have he512 : n.factorization 17 % 512 ≠ 256 := by
    intro hm
    have hd2 : 1 + 17 ^ 256 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul (z := 17) hm
    obtain ⟨r, hr, hrd, hr3⟩ :=
      exists_prime_mod3 416420137483480695801857 (by norm_num)
    have hr2 : r ≠ 2 := by rintro rfl; norm_num at hrd
    have hr3_ne : r ≠ 3 := by rintro rfl; norm_num at hr3
    have hr5 : r ≠ 5 := by rintro rfl; norm_num at hrd
    have hr13 : r ≠ 13 := by rintro rfl; norm_num at hrd
    have hr17 : r ≠ 17 := by rintro rfl; norm_num at hrd
    have hrP : r ∈ P :=
      kseed r hr hr2 (by simp [hr17]) (hrd.trans (fac256_dvd.trans hd2))
    exact hbadP r hrP hr3_ne hr5 hr13 (Or.inl ⟨(r + 1) / 3, by omega⟩)
  have he8192 : n.factorization 17 % 8192 ≠ 4096 := by
    intro hm
    have hd1 : 4169729 ∣ 1 + 17 ^ 4096 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
    have hd2 : 1 + 17 ^ 4096 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul (z := 17) hm
    have hmem : 4169729 ∈ P :=
      kseed 4169729 (by norm_num) (by decide) (by simp) (hd1.trans hd2)
    exact hbadP 4169729 hmem (by decide) (by decide) (by decide) (Or.inl (by decide))
  have he16384 : n.factorization 17 % 16384 ≠ 8192 := by
    intro hm
    have hd1 : 65537 ∣ 1 + 17 ^ 8192 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
    have hd2 : 1 + 17 ^ 8192 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul (z := 17) hm
    have hmem : 65537 ∈ P :=
      kseed 65537 (by norm_num) (by decide) (by simp) (hd1.trans hd2)
    exact hbadP 65537 hmem (by decide) (by decide) (by decide) (Or.inl (by decide))
  have h17_div_simple : ∀ m : ℕ, 0 < m → n.factorization 17 % (2 * m) = m →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ m → p ≠ 17 ∧ p ∣ n := by
    intro m hm_pos hm p hpp hp2 hpm
    have hd2 : 1 + 17 ^ m ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul (z := 17) hm
    have hp_e : p ∣ 1 + 17 ^ n.factorization 17 := hpm.trans hd2
    have hp17 : p ≠ 17 := ne_17_of_dvd_one_add_pow17 hm_pos hpm
    have hpP : p ∈ P := kseed p hpp hp2 (by simp [hp17]) hp_e
    exact ((mem_simple_support hn.2.ne').mp hpP).2.2
  rcases dyadic_split_seventeen_exp he256 he256_ge he512 he8192 he16384 with
      ⟨h1024, he512_ge⟩ | ⟨h2048, he1024_ge⟩ | ⟨h4096, he2048_ge⟩ | ⟨h16384_0, h16384_ge⟩
  · exact (hA₁ n hn hS h1024 he512_ge (h17_div_simple 512 (by decide) h1024)
      h3n h5n h7n h13n hbudget ha12 ha1266 hsieve211 hsafe
      hL_gt2 hL_lt_M hLM_prod hLM_cop hLM_simple).trans
      ((le_max_left A₁ A₂).trans (le_max_left _ _))
  · exact (hA₂ n hn hS h2048 he1024_ge (h17_div_simple 1024 (by decide) h2048)
      h3n h5n h7n h13n hbudget ha12 ha1266 hsieve211 hsafe
      hL_gt2 hL_lt_M hLM_prod hLM_cop hLM_simple).trans
      ((le_max_right A₁ A₂).trans (le_max_left _ _))
  · exact (hA₃ n hn hS h4096 he2048_ge (h17_div_simple 2048 (by decide) h4096)
      h3n h5n h7n h13n hbudget ha12 ha1266 hsieve211 hsafe
      hL_gt2 hL_lt_M hLM_prod hLM_cop hLM_simple).trans
      ((le_max_left A₃ A₄).trans (le_max_right _ _))
  · exact (hA₄ n hn hS h16384_0 h16384_ge
      h3n h5n h7n h13n hbudget ha12 ha1266 hsieve211 hsafe
      hL_gt2 hL_lt_M hLM_prod hLM_cop hLM_simple).trans
      ((le_max_right A₃ A₄).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1
