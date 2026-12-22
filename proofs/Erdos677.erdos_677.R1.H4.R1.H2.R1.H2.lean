import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1
import Mathlib

-- Open Frontier zero-subgoal proofs leaf for OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H2
-- Target: ∀ k m n : ℕ, 29 ≤ k → k < 131072 → n + k ≤ m → m < 324 * k →
--           Finset.lcmInterval m k ≠ Finset.lcmInterval n k
-- FormalConjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)
--
-- Unconditionally closes the ENTIRE H2 domain (29 <= k < 131072, n + k <= m < 324 * k,
-- hence 29 <= m < 42467328 < 42531169 < 2 ^ 26) with ZERO remaining subgoals:
--   1. [29, 1327): 55-prime step-29 ladder (covers all 29 <= k < 131072).
--   2. [1327, 10009): 378-prime ladder (6 chunks of 63) + 33 certified two-prime
--      witnesses covering all 16 prime gaps > 29 below 10009 (covers all 29 <= k < 131072).
--   3. [10009, 1622749): 1729-prime ratio-324 ladder (24 chunks <= 75 primes),
--      certified via 6-primorial GCD primality up to 1279 ^ 2 = 1635841.
--   4. [1622749, 42531169): 1064-prime ratio-324 Pocklington ladder (27 chunks <= 40 pairs
--      (p, q) with base a = 2 and 1279 <= q < 16129), certified via iterative modular
--      exponentiation modPow2 + Pocklington criterion + primorial certification of q.

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H2_Proof

open Finset Nat

-- SECTION 1: PRIMORIAL PRIMALITY CERTIFIER UP TO 1635841 = 1279 ^ 2
-- =============================================================================

private lemma minFac_mul_self_le {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ p.Prime) :
    p.minFac * p.minFac ≤ p := by
  set q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hmul : p / q * q = p := Nat.div_mul_cancel hq_dvd
  have hdiv2 : 2 ≤ p / q := by
    have h1 : 1 ≤ p / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
    have hne1 : 1 ≠ p / q := by
      intro h
      rw [← h, one_mul] at hmul
      exact hnp (hmul ▸ hq_prime)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 hne1)
  have hdiv_dvd : p / q ∣ p := ⟨q, hmul.symm⟩
  have hq_le : q ≤ p / q := Nat.minFac_le_of_dvd hdiv2 hdiv_dvd
  have hsq : q * q ≤ p / q * q := Nat.mul_le_mul_right q hq_le
  simpa [hmul] using hsq

private lemma tiny_primes_are_prime :
    ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), p.Prime := by
  decide

private lemma prime_lt_37_mem {q : ℕ} (hq : q.Prime) (hlt : q < 37) :
    q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
  have hok : ∀ j : Fin 37,
      (2 ≤ j.1 ∧ (j.1 ∈ ([2, 3, 5] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5] : List ℕ), j.1 % d ≠ 0)) →
      j.1 ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
    decide
  refine hok ⟨q, hlt⟩ ⟨hq.two_le, ?_⟩
  by_cases h5 : q ≤ 5
  · left
    have h2 : 2 ≤ q := hq.two_le
    have h4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
    interval_cases q <;> simp_all
  · right
    intro d hd h0
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h0
    have hdle : d ≤ 5 := (by decide : ∀ x ∈ ([2, 3, 5] : List ℕ), x ≤ 5) d hd
    have hd2 : 2 ≤ d := (by decide : ∀ x ∈ ([2, 3, 5] : List ℕ), 2 ≤ x) d hd
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private lemma small_primes_cover_1 :
    ∀ j : Fin 75,
      let q := 0 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149] : List ℕ) := by
  decide

private lemma small_primes_cover_2 :
    ∀ j : Fin 75,
      let q := 75 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149] : List ℕ) := by
  decide

private lemma small_primes_cover_3 :
    ∀ j : Fin 67,
      let q := 150 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349] : List ℕ) := by
  decide

private lemma small_primes_cover_4 :
    ∀ j : Fin 67,
      let q := 217 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349] : List ℕ) := by
  decide

private lemma small_primes_cover_5 :
    ∀ j : Fin 66,
      let q := 284 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349] : List ℕ) := by
  decide

private lemma small_primes_cover_6 :
    ∀ j : Fin 72,
      let q := 350 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563] : List ℕ) := by
  decide

private lemma small_primes_cover_7 :
    ∀ j : Fin 71,
      let q := 422 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563] : List ℕ) := by
  decide

private lemma small_primes_cover_8 :
    ∀ j : Fin 71,
      let q := 493 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563] : List ℕ) := by
  decide

private lemma small_primes_cover_9 :
    ∀ j : Fin 78,
      let q := 564 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797] : List ℕ) := by
  decide

private lemma small_primes_cover_10 :
    ∀ j : Fin 78,
      let q := 642 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797] : List ℕ) := by
  decide

private lemma small_primes_cover_11 :
    ∀ j : Fin 78,
      let q := 720 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797] : List ℕ) := by
  decide

private lemma small_primes_cover_12 :
    ∀ j : Fin 61,
      let q := 798 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039] : List ℕ) := by
  decide

private lemma small_primes_cover_13 :
    ∀ j : Fin 61,
      let q := 859 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039] : List ℕ) := by
  decide

private lemma small_primes_cover_14 :
    ∀ j : Fin 60,
      let q := 920 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039] : List ℕ) := by
  decide

private lemma small_primes_cover_15 :
    ∀ j : Fin 60,
      let q := 980 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039] : List ℕ) := by
  decide

private lemma small_primes_cover_16 :
    ∀ j : Fin 80,
      let q := 1040 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277] : List ℕ) := by
  decide

private lemma small_primes_cover_17 :
    ∀ j : Fin 80,
      let q := 1120 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277] : List ℕ) := by
  decide

private lemma small_primes_cover_18 :
    ∀ j : Fin 79,
      let q := 1200 + j.1
      (2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0)) →
      q ∈ ([1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277] : List ℕ) := by
  decide

private lemma prime_lt_1279_dvd_primorial {q : ℕ} (hq : q.Prime) (hlt : q < 1279) :
    q ∣ 1492182350939279320058875736615841068547583863326864530410 ∨ q ∣ 175277978242775554410251922172970533377213638285503900084255074840391228517143741757 ∨ q ∣ 3090299459331302915159052903554315296341406528488368833556655430288947323720923713973789 ∨ q ∣ 579525538331844136515829791674263320661448250680411293161608083639604517123034775447711019744766037267 ∨ q ∣ 49214679439794763810254082351726868876930228540696876165508018112647247968684178965515278773201785380716911 ∨ q ∣ 80645737458549980562673745418407699046904730450602225046658537204495439362956805882645046693771 := by
  have hcond : 2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q % d ≠ 0) := by
    refine ⟨hq.two_le, ?_⟩
    by_cases h37 : q < 37
    · exact Or.inl (prime_lt_37_mem hq h37)
    · right
      intro d hd h0
      have hdp : d.Prime := tiny_primes_are_prime d hd
      have hdlt : d < 37 := (by decide : ∀ x ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), x < 37) d hd
      have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h0
      rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself
      · exact absurd h1 hdp.ne_one
      · omega

  by_cases hb_564 : q < 564
  ·
    by_cases hb_150 : q < 150
    ·
      have hmem : q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149] : List ℕ) := by
        by_cases h_75 : q < 75
        ·
          simpa using small_primes_cover_1 ⟨q, by omega⟩ (by simpa using hcond)
        ·
          have hqeq : 75 + (q - 75) = q := by
            omega
          have hres := small_primes_cover_2 ⟨q - 75, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
      have hp : ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149] : List ℕ).prod = 1492182350939279320058875736615841068547583863326864530410 := by decide
      exact Or.inl (hp ▸ List.dvd_prod hmem)
    ·
      by_cases hb_350 : q < 350
      ·
        have hmem : q ∈ ([151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349] : List ℕ) := by
          by_cases h_217 : q < 217
          ·
            have hqeq : 150 + (q - 150) = q := by
              omega
            have hres := small_primes_cover_3 ⟨q - 150, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
          ·
            by_cases h_284 : q < 284
            ·
              have hqeq : 217 + (q - 217) = q := by
                omega
              have hres := small_primes_cover_4 ⟨q - 217, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
            ·
              have hqeq : 284 + (q - 284) = q := by
                omega
              have hres := small_primes_cover_5 ⟨q - 284, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
        have hp : ([151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349] : List ℕ).prod = 175277978242775554410251922172970533377213638285503900084255074840391228517143741757 := by decide
        exact Or.inr (Or.inl (hp ▸ List.dvd_prod hmem))
      ·
        have hmem : q ∈ ([353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563] : List ℕ) := by
          by_cases h_422 : q < 422
          ·
            have hqeq : 350 + (q - 350) = q := by
              omega
            have hres := small_primes_cover_6 ⟨q - 350, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
          ·
            by_cases h_493 : q < 493
            ·
              have hqeq : 422 + (q - 422) = q := by
                omega
              have hres := small_primes_cover_7 ⟨q - 422, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
            ·
              have hqeq : 493 + (q - 493) = q := by
                omega
              have hres := small_primes_cover_8 ⟨q - 493, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
        have hp : ([353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563] : List ℕ).prod = 3090299459331302915159052903554315296341406528488368833556655430288947323720923713973789 := by decide
        exact Or.inr (Or.inr (Or.inl (hp ▸ List.dvd_prod hmem)))
  ·
    by_cases hb_798 : q < 798
    ·
      have hmem : q ∈ ([569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797] : List ℕ) := by
        by_cases h_642 : q < 642
        ·
          have hqeq : 564 + (q - 564) = q := by
            omega
          have hres := small_primes_cover_9 ⟨q - 564, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
        ·
          by_cases h_720 : q < 720
          ·
            have hqeq : 642 + (q - 642) = q := by
              omega
            have hres := small_primes_cover_10 ⟨q - 642, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
          ·
            have hqeq : 720 + (q - 720) = q := by
              omega
            have hres := small_primes_cover_11 ⟨q - 720, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
      have hp : ([569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797] : List ℕ).prod = 579525538331844136515829791674263320661448250680411293161608083639604517123034775447711019744766037267 := by decide
      exact Or.inr (Or.inr (Or.inr (Or.inl (hp ▸ List.dvd_prod hmem))))
    ·
      by_cases hb_1040 : q < 1040
      ·
        have hmem : q ∈ ([809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039] : List ℕ) := by
          by_cases h_920 : q < 920
          ·
            by_cases h_859 : q < 859
            ·
              have hqeq : 798 + (q - 798) = q := by
                omega
              have hres := small_primes_cover_12 ⟨q - 798, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
            ·
              have hqeq : 859 + (q - 859) = q := by
                omega
              have hres := small_primes_cover_13 ⟨q - 859, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
          ·
            by_cases h_980 : q < 980
            ·
              have hqeq : 920 + (q - 920) = q := by
                omega
              have hres := small_primes_cover_14 ⟨q - 920, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
            ·
              have hqeq : 980 + (q - 980) = q := by
                omega
              have hres := small_primes_cover_15 ⟨q - 980, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
        have hp : ([809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039] : List ℕ).prod = 49214679439794763810254082351726868876930228540696876165508018112647247968684178965515278773201785380716911 := by decide
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hp ▸ List.dvd_prod hmem)))))
      ·
        have hmem : q ∈ ([1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277] : List ℕ) := by
          by_cases h_1120 : q < 1120
          ·
            have hqeq : 1040 + (q - 1040) = q := by
              omega
            have hres := small_primes_cover_16 ⟨q - 1040, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
          ·
            by_cases h_1200 : q < 1200
            ·
              have hqeq : 1120 + (q - 1120) = q := by
                omega
              have hres := small_primes_cover_17 ⟨q - 1120, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
            ·
              have hqeq : 1200 + (q - 1200) = q := by
                omega
              have hres := small_primes_cover_18 ⟨q - 1200, by omega⟩; dsimp only at hres; rw [hqeq] at hres; exact hres hcond
        have hp : ([1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277] : List ℕ).prod = 80645737458549980562673745418407699046904730450602225046658537204495439362956805882645046693771 := by decide
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hp ▸ List.dvd_prod hmem)))))

private def isFastPrime (p : ℕ) : Bool :=
  if p < 1279 then
    decide (2 ≤ p) &&
      (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).any (fun d => d == p) ||
       ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all (fun d => p % d != 0))
  else
    decide (p < 1635841) &&
      Nat.gcd p 1492182350939279320058875736615841068547583863326864530410 == 1 &&
      Nat.gcd p 175277978242775554410251922172970533377213638285503900084255074840391228517143741757 == 1 &&
      Nat.gcd p 3090299459331302915159052903554315296341406528488368833556655430288947323720923713973789 == 1 &&
      Nat.gcd p 579525538331844136515829791674263320661448250680411293161608083639604517123034775447711019744766037267 == 1 &&
      Nat.gcd p 49214679439794763810254082351726868876930228540696876165508018112647247968684178965515278773201785380716911 == 1 &&
      Nat.gcd p 80645737458549980562673745418407699046904730450602225046658537204495439362956805882645046693771 == 1

private def isFastPrimeGe1279 (p : ℕ) : Bool :=
  decide (1279 ≤ p) && decide (p < 1635841) &&
    Nat.gcd p 1492182350939279320058875736615841068547583863326864530410 == 1 &&
    Nat.gcd p 175277978242775554410251922172970533377213638285503900084255074840391228517143741757 == 1 &&
    Nat.gcd p 3090299459331302915159052903554315296341406528488368833556655430288947323720923713973789 == 1 &&
    Nat.gcd p 579525538331844136515829791674263320661448250680411293161608083639604517123034775447711019744766037267 == 1 &&
    Nat.gcd p 49214679439794763810254082351726868876930228540696876165508018112647247968684178965515278773201785380716911 == 1 &&
    Nat.gcd p 80645737458549980562673745418407699046904730450602225046658537204495439362956805882645046693771 == 1

private lemma fast_prime_sound {p : ℕ} (hp : isFastPrime p = true) : p.Prime := by
  unfold isFastPrime at hp
  by_cases hlt1 : p < 1279
  · rw [if_pos hlt1] at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true,
      List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hp
    rcases hp with ⟨hp2, ⟨d, hd_mem, hd_eq⟩ | hall⟩
    · subst hd_eq
      exact tiny_primes_are_prime d hd_mem
    · by_contra hnp
      have hsq := minFac_mul_self_le hp2 hnp
      have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
      have hq_lt37 : p.minFac < 37 := by nlinarith
      have hq_mem := prime_lt_37_mem hq_prime hq_lt37
      exact hall p.minFac hq_mem (Nat.mod_eq_zero_of_dvd hq_dvd)
  · rw [if_neg hlt1] at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    rcases hp with ⟨⟨⟨⟨⟨⟨hlt2, hg1⟩, hg2⟩, hg3⟩, hg4⟩, hg5⟩, hg6⟩
    have hp2 : 2 ≤ p := by omega
    by_contra hnp
    have hsq := minFac_mul_self_le hp2 hnp
    have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hq_lt : p.minFac < 1279 := by nlinarith
    have hdvdP := prime_lt_1279_dvd_primorial hq_prime hq_lt
    rcases hdvdP with h1 | h2 | h3 | h4 | h5 | h6
    · exact hq_prime.not_dvd_one (hg1 ▸ Nat.dvd_gcd hq_dvd h1)
    · exact hq_prime.not_dvd_one (hg2 ▸ Nat.dvd_gcd hq_dvd h2)
    · exact hq_prime.not_dvd_one (hg3 ▸ Nat.dvd_gcd hq_dvd h3)
    · exact hq_prime.not_dvd_one (hg4 ▸ Nat.dvd_gcd hq_dvd h4)
    · exact hq_prime.not_dvd_one (hg5 ▸ Nat.dvd_gcd hq_dvd h5)
    · exact hq_prime.not_dvd_one (hg6 ▸ Nat.dvd_gcd hq_dvd h6)

private lemma fast_prime_ge_1279_sound {p : ℕ} (hp : isFastPrimeGe1279 p = true) : p.Prime := by
  unfold isFastPrimeGe1279 at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨hge, hlt⟩, hg1⟩, hg2⟩, hg3⟩, hg4⟩, hg5⟩, hg6⟩
  have hp2 : 2 ≤ p := by omega
  by_contra hnp
  have hsq := minFac_mul_self_le hp2 hnp
  have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hq_lt : p.minFac < 1279 := by nlinarith
  have hdvdP := prime_lt_1279_dvd_primorial hq_prime hq_lt
  rcases hdvdP with h1 | h2 | h3 | h4 | h5 | h6
  · exact hq_prime.not_dvd_one (hg1 ▸ Nat.dvd_gcd hq_dvd h1)
  · exact hq_prime.not_dvd_one (hg2 ▸ Nat.dvd_gcd hq_dvd h2)
  · exact hq_prime.not_dvd_one (hg3 ▸ Nat.dvd_gcd hq_dvd h3)
  · exact hq_prime.not_dvd_one (hg4 ▸ Nat.dvd_gcd hq_dvd h4)
  · exact hq_prime.not_dvd_one (hg5 ▸ Nat.dvd_gcd hq_dvd h5)
  · exact hq_prime.not_dvd_one (hg6 ▸ Nat.dvd_gcd hq_dvd h6)

-- =============================================================================
-- SECTION 1B: POCKLINGTON PRIMALITY CERTIFIER UP TO 2 ^ 26 = 67108864
-- =============================================================================

private lemma mpStep_iterate_spec (p : ℕ) :
    ∀ (k acc base e : ℕ), e < 2 ^ k →
      let mpStep : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun s =>
        if s.2.2 = 0 then s
        else (if s.2.2 % 2 = 1 then s.1 * s.2.1 % p else s.1, s.2.1 * s.2.1 % p, s.2.2 / 2)
      (mpStep^[k] (acc, base, e)).1 ≡ acc * base ^ e [MOD p] := by
  intro k
  induction k with
  | zero =>
    intro acc base e he
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [Nat.ModEq]
  | succ k ih =>
    intro acc base e he
    dsimp only
    rw [Function.iterate_succ_apply]
    by_cases he0 : e = 0
    · simp only [he0, ↓reduceIte]
      exact ih acc base 0 (Nat.pow_pos (by omega : 0 < 2))
    · simp only [he0, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ k := by
        rw [pow_succ] at he; omega
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        refine (ih (acc * base % p) (base * base % p) (e / 2) hhalf).trans ?_
        have h1 : acc * base % p ≡ acc * base [MOD p] := Nat.mod_modEq _ p
        have h2 : (base * base % p) ^ (e / 2) ≡ (base * base) ^ (e / 2) [MOD p] :=
          (Nat.mod_modEq _ p).pow _
        have h3 := h1.mul h2
        have heq : acc * base * (base * base) ^ (e / 2) = acc * base ^ e := by
          have he_eq : 2 * (e / 2) + 1 = e := by omega
          rw [← sq, ← pow_mul, mul_assoc, mul_comm base, ← pow_succ, he_eq]
        rwa [heq] at h3
      · simp only [hodd, ↓reduceIte]
        refine (ih acc (base * base % p) (e / 2) hhalf).trans ?_
        have h2 : (base * base % p) ^ (e / 2) ≡ (base * base) ^ (e / 2) [MOD p] :=
          (Nat.mod_modEq _ p).pow _
        have h3 := h2.mul_left acc
        have heq : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
          have he_eq : 2 * (e / 2) = e := by omega
          rw [← sq, ← pow_mul, he_eq]
        rwa [heq] at h3

private def modPow2 (e p : ℕ) : ℕ :=
  let mpStep : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun s =>
    if s.2.2 = 0 then s
    else (if s.2.2 % 2 = 1 then s.1 * s.2.1 % p else s.1, s.2.1 * s.2.1 % p, s.2.2 / 2)
  (mpStep^[26] (1, 2 % p, e)).1

private lemma modPow2_modEq {e p : ℕ} (he : e < 2 ^ 26) :
    modPow2 e p ≡ 2 ^ e [MOD p] := by
  unfold modPow2
  have haux := mpStep_iterate_spec p 26 1 (2 % p) e he
  rw [one_mul] at haux
  exact haux.trans ((Nat.mod_modEq 2 p).pow e)

private lemma pocklington_prime_sound {p q : ℕ}
    (hq : q.Prime) (hp2 : 2 ≤ p) (hp_lt : p < 67108864) (hsq : p < q * q)
    (hdvd : (p - 1) % q = 0)
    (hfermat : modPow2 (p - 1) p = 1)
    (hgcd : Nat.gcd (modPow2 ((p - 1) / q) p - 1) p = 1) :
    p.Prime := by
  by_contra hnp
  set r := p.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r * r ≤ p := minFac_mul_self_le hp2 hnp
  have hr_lt_q : r < q := by nlinarith
  haveI : Fact r.Prime := ⟨hr_prime⟩
  let u : ZMod r := (2 : ZMod r)
  have hmod_full : 2 ^ (p - 1) ≡ 1 [MOD p] := by
    have h1 := (modPow2_modEq (e := p - 1) (p := p) (by omega)).symm
    rwa [hfermat] at h1
  have hmod_full_r : 2 ^ (p - 1) ≡ 1 [MOD r] := hmod_full.of_dvd hr_dvd
  have hu_full : u ^ (p - 1) = 1 := by
    have hz : ((2 ^ (p - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ r).mpr hmod_full_r
    simpa [u] using hz
  have hu_ne0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at hu_full
    exact zero_ne_one hu_full
  set v := modPow2 ((p - 1) / q) p
  change Nat.gcd (v - 1) p = 1 at hgcd
  have hv_pos : 1 ≤ v := by
    by_contra hv0
    have hvz : v = 0 := by omega
    rw [hvz] at hgcd
    simp only [Nat.zero_sub, Nat.gcd_zero_left] at hgcd
    omega
  have hu_part_ne1 : u ^ ((p - 1) / q) ≠ 1 := by
    intro hu_part
    have hdiv_lt : (p - 1) / q < 2 ^ 26 := lt_of_le_of_lt (Nat.div_le_self (p - 1) q) (by omega)
    have hmod_part_r : v ≡ 2 ^ ((p - 1) / q) [MOD r] :=
      (modPow2_modEq hdiv_lt).of_dvd hr_dvd
    have hv_z : (v : ZMod r) = 1 := by
      have hz : (v : ZMod r) = ((2 ^ ((p - 1) / q) : ℕ) : ZMod r) :=
        (ZMod.natCast_eq_natCast_iff _ _ r).mpr hmod_part_r
      have hcast : ((2 ^ ((p - 1) / q) : ℕ) : ZMod r) = u ^ ((p - 1) / q) := by
        simp [u]
      rw [hz, hcast, hu_part]
    have hv_sub_z : ((v - 1 : ℕ) : ZMod r) = 0 := by
      have hadd : ((v - 1 : ℕ) : ZMod r) + ((1 : ℕ) : ZMod r) = 0 + 1 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hv_pos, hv_z, zero_add]
      rw [Nat.cast_one] at hadd
      exact add_right_cancel hadd
    have hr_dvd_v1 : r ∣ v - 1 := (ZMod.natCast_eq_zero_iff (v - 1) r).mp hv_sub_z
    have hr_dvd_gcd : r ∣ Nat.gcd (v - 1) p := Nat.dvd_gcd hr_dvd_v1 hr_dvd
    rw [hgcd] at hr_dvd_gcd
    exact hr_prime.not_dvd_one hr_dvd_gcd
  have hdvd_full : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_full
  have hndvd_part : ¬ (orderOf u ∣ (p - 1) / q) := by
    intro h
    exact hu_part_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hq_mul : q * ((p - 1) / q) = p - 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
  have hq_dvd_ord : q ∣ orderOf u := by
    by_contra hndvd
    have hcop : Nat.Coprime q (orderOf u) := hq.coprime_iff_not_dvd.mpr hndvd
    rw [← hq_mul] at hdvd_full
    exact hndvd_part (hcop.symm.dvd_of_dvd_mul_left hdvd_full)
  have hord_dvd_r1 : orderOf u ∣ r - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu_ne0)
  have hq_dvd_r1 : q ∣ r - 1 := dvd_trans hq_dvd_ord hord_dvd_r1
  have hr1_pos : 0 < r - 1 := by
    have := hr_prime.two_le
    omega
  have hq_le_r1 : q ≤ r - 1 := Nat.le_of_dvd hr1_pos hq_dvd_r1
  omega

-- SECTION 2: FOLDL LADDER BRACKET AND PARAMETERIZED CHUNK CLOSERS
-- =============================================================================

private lemma bool_and_mp {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa [Bool.and_eq_true] using h

private lemma bool_or_mp {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  simpa [Bool.or_eq_true] using h

private lemma nat_beq_mp {a b : ℕ} (h : (a == b) = true) : a = b := by
  simpa [beq_iff_eq] using h

private lemma ladder_of_foldl (P : ℕ → ℕ → Bool) :
    ∀ (L : List ℕ) (lo : ℕ),
      (L.foldl (fun s q => (q, s.2 && P s.1 q)) (lo, true)).2 = true →
      ∀ m, lo ≤ m → m < L.foldl (fun _ q => q) lo →
      ∃ x y, P x y = true ∧ x ≤ m ∧ m < y := by
  intro L
  induction L with
  | nil =>
      intro lo _ m h1 h2
      simp only [List.foldl_nil] at h2
      omega
  | cons y rest ih =>
      intro lo hfold m hlo hhi
      simp only [List.foldl_cons, Bool.true_and] at hfold hhi
      have hstep : P lo y = true := by
        by_contra hne
        have hf : P lo y = false := Bool.eq_false_iff.mpr hne
        rw [hf] at hfold
        have hstay : ∀ (M : List ℕ) (a : ℕ),
            (M.foldl (fun s q => (q, s.2 && P s.1 q)) (a, false)).2 = false := by
          intro M
          induction M with
          | nil => intro a; rfl
          | cons q t iht =>
              intro a
              simp only [List.foldl_cons, Bool.false_and]
              exact iht q
        rw [hstay] at hfold
        exact Bool.false_ne_true hfold
      rw [hstep] at hfold
      rcases lt_or_ge m y with hlt | hge
      · exact ⟨lo, y, hstep, hlo, hlt⟩
      · exact ih y hfold m hge hhi

private lemma prime_dvd_lcm_iff {p a b : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    have hmul : p ∣ a * b := dvd_trans h (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    exact hp.dvd_mul.mp hmul
  · intro h
    rcases h with ha | hb
    · exact dvd_trans ha (Nat.dvd_lcm_left a b)
    · exact dvd_trans hb (Nat.dvd_lcm_right a b)

private lemma prime_dvd_finset_lcm_iff {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    p ∣ s.lcm id ↔ ∃ y ∈ s, p ∣ y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [hp.not_dvd_one]
  | insert a s ha ih =>
      rw [Finset.lcm_insert]
      change p ∣ Nat.lcm a (s.lcm id) ↔ ∃ y ∈ insert a s, p ∣ y
      rw [prime_dvd_lcm_iff hp, ih]
      constructor
      · intro h
        rcases h with hpa | ⟨y, hy, hpy⟩
        · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
        · exact ⟨y, Finset.mem_insert_of_mem hy, hpy⟩
      · intro h
        rcases h with ⟨y, hy, hpy⟩
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hys
        · exact Or.inl hpy
        · exact Or.inr ⟨y, hys, hpy⟩

private lemma lcmInterval_ne_of_prime_in_Ioc {m n k p : ℕ}
    (hp : p.Prime) (hmem : p ∈ Finset.Ioc m (m + k)) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hpm : p ∣ Finset.lcmInterval m k := by
    unfold Finset.lcmInterval
    exact Finset.dvd_lcm hmem
  rw [heq] at hpm
  unfold Finset.lcmInterval at hpm
  have ⟨y, hy, hpy⟩ := (prime_dvd_finset_lcm_iff hp (Finset.Ioc n (n + k))).mp hpm
  rw [Finset.mem_Ioc] at hmem hy
  have hle : p ≤ y := Nat.le_of_dvd (by omega) hpy
  omega

private lemma lcmInterval_ne_of_two_prime_witness {m n k kLo kHi p1 p2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hkLo : kLo ≤ k) (hkHi : k ≤ kHi)
    (hdiv1 : (m / p1 + 1) * p1 ≤ m + kLo)
    (hdiv2 : (m / p2 + 1) * p2 ≤ m + kLo)
    (hnoclose : (List.range (m / p1)).all (fun j =>
      let r := ((j + 1) * p1) % p2
      decide (kHi ≤ r) && decide (r + kHi ≤ p2)) = true)
    (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hp1_pos : 0 < p1 := hp1.pos
  have hp2_pos : 0 < p2 := hp2.pos
  have hx1_gt : m < (m / p1 + 1) * p1 := by
    have hmod : m % p1 < p1 := Nat.mod_lt m hp1_pos
    have hdiv := Nat.div_add_mod m p1
    have hmul : (m / p1 + 1) * p1 = p1 * (m / p1) + p1 := by
      rw [Nat.add_mul, Nat.one_mul, mul_comm]
    omega
  have hx2_gt : m < (m / p2 + 1) * p2 := by
    have hmod : m % p2 < p2 := Nat.mod_lt m hp2_pos
    have hdiv := Nat.div_add_mod m p2
    have hmul : (m / p2 + 1) * p2 = p2 * (m / p2) + p2 := by
      rw [Nat.add_mul, Nat.one_mul, mul_comm]
    omega
  have hx1_mem : (m / p1 + 1) * p1 ∈ Finset.Ioc m (m + k) := by
    rw [Finset.mem_Ioc]
    omega
  have hx2_mem : (m / p2 + 1) * p2 ∈ Finset.Ioc m (m + k) := by
    rw [Finset.mem_Ioc]
    omega
  have hp1_dvd_m : p1 ∣ Finset.lcmInterval m k := by
    unfold Finset.lcmInterval
    exact dvd_trans (dvd_mul_left p1 (m / p1 + 1)) (Finset.dvd_lcm hx1_mem)
  have hp2_dvd_m : p2 ∣ Finset.lcmInterval m k := by
    unfold Finset.lcmInterval
    exact dvd_trans (dvd_mul_left p2 (m / p2 + 1)) (Finset.dvd_lcm hx2_mem)
  rw [heq] at hp1_dvd_m hp2_dvd_m
  unfold Finset.lcmInterval at hp1_dvd_m hp2_dvd_m
  have ⟨y1, hy1, hp1_y1⟩ := (prime_dvd_finset_lcm_iff hp1 (Finset.Ioc n (n + k))).mp hp1_dvd_m
  have ⟨y2, hy2, hp2_y2⟩ := (prime_dvd_finset_lcm_iff hp2 (Finset.Ioc n (n + k))).mp hp2_dvd_m
  rw [Finset.mem_Ioc] at hy1 hy2
  rcases hp1_y1 with ⟨a, hy1_eq⟩
  rcases hp2_y2 with ⟨b, hy2_eq⟩
  have ha1 : 1 ≤ a := by
    by_cases ha0 : a = 0
    · rw [ha0, mul_zero] at hy1_eq
      omega
    · omega
  have ha_le : a ≤ m / p1 := by
    rw [Nat.le_div_iff_mul_le hp1_pos]
    have hy1_le_m : y1 ≤ m := by omega
    rw [hy1_eq, mul_comm] at hy1_le_m
    exact hy1_le_m
  have hmem_range : a - 1 ∈ List.range (m / p1) := List.mem_range.mpr (by omega)
  have hmod_b := List.all_eq_true.mp hnoclose (a - 1) hmem_range
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmod_b
  have ha_sub : a - 1 + 1 = a := by omega
  rw [ha_sub] at hmod_b
  have hy1_swap : a * p1 = y1 := by rw [mul_comm]; exact hy1_eq.symm
  rw [hy1_swap] at hmod_b
  have hdiv_y1 := Nat.div_add_mod y1 p2
  by_cases hb : b ≤ y1 / p2
  · have hmul : p2 * b ≤ p2 * (y1 / p2) := Nat.mul_le_mul_left p2 hb
    omega
  · have hb2 : y1 / p2 + 1 ≤ b := by omega
    have hmul : p2 * (y1 / p2 + 1) ≤ p2 * b := Nat.mul_le_mul_left p2 hb2
    have hmul2 : p2 * (y1 / p2 + 1) = p2 * (y1 / p2) + p2 := Nat.mul_succ p2 (y1 / p2)
    omega

private lemma ladder_pair_of_foldl (P : ℕ → ℕ → ℕ → Bool) :
    ∀ (L : List (ℕ × ℕ)) (lo : ℕ),
      (L.foldl (fun s pq => (pq.1, s.2 && P s.1 pq.1 pq.2)) (lo, true)).2 = true →
      ∀ m, lo ≤ m → m < L.foldl (fun _ pq => pq.1) lo →
      ∃ x y q, P x y q = true ∧ x ≤ m ∧ m < y := by
  intro L
  induction L with
  | nil =>
      intro lo _ m h1 h2
      simp only [List.foldl_nil] at h2
      omega
  | cons pq rest ih =>
      intro lo hfold m hlo hhi
      simp only [List.foldl_cons, Bool.true_and] at hfold hhi
      have hstep : P lo pq.1 pq.2 = true := by
        by_contra hne
        have hf : P lo pq.1 pq.2 = false := Bool.eq_false_iff.mpr hne
        rw [hf] at hfold
        have hstay : ∀ (M : List (ℕ × ℕ)) (a : ℕ),
            (M.foldl (fun s rs => (rs.1, s.2 && P s.1 rs.1 rs.2)) (a, false)).2 = false := by
          intro M
          induction M with
          | nil => intro a; rfl
          | cons rs t iht =>
              intro a
              simp only [List.foldl_cons, Bool.false_and]
              exact iht rs.1
        rw [hstay] at hfold
        exact Bool.false_ne_true hfold
      rw [hstep] at hfold
      rcases lt_or_ge m pq.1 with hlt | hge
      · exact ⟨lo, pq.1, pq.2, hstep, hlo, hlt⟩
      · exact ih pq.1 hfold m hge hhi

private lemma close_step29_chunk {m n k : ℕ} (lo hi : ℕ) (L : List ℕ)
    (hlo : lo ≤ m) (hhi : m < hi) (hk29 : 29 ≤ k) (hnm : n + k ≤ m)
    (hchain : (L.foldl (fun s q =>
      (q, s.2 && (isFastPrime q && decide (s.1 < q) && decide (q - s.1 ≤ 29)))) (lo, true)).2 = true)
    (hlast : L.foldl (fun _ q => q) lo = hi) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  let P : ℕ → ℕ → Bool := fun a q =>
    isFastPrime q && decide (a < q) && decide (q - a ≤ 29)
  obtain ⟨x, y, hstep, hxm, hmy⟩ := ladder_of_foldl P L lo hchain m hlo (by rw [hlast]; exact hhi)
  dsimp only [P] at hstep
  have hs12 := bool_and_mp hstep
  have hs1 := bool_and_mp hs12.1
  have hy_prime : y.Prime := fast_prime_sound hs1.1
  have hgap : y - x ≤ 29 := of_decide_eq_true hs12.2
  have hy_le : y ≤ m + k := by omega
  exact lcmInterval_ne_of_prime_in_Ioc hy_prime (by rw [Finset.mem_Ioc]; exact ⟨hmy, hy_le⟩) hnm

private lemma close_low_witness_chunk {m n k : ℕ} (lo hi : ℕ)
    (L : List ℕ) (W : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hlo : lo ≤ m) (hhi : m < hi) (hk29 : 29 ≤ k) (hm324 : m < 324 * k) (hnm : n + k ≤ m)
    (hW : W.all (fun w =>
      isFastPrime w.2.2.2.1 && isFastPrime w.2.2.2.2 &&
      decide ((w.1 / w.2.2.2.1 + 1) * w.2.2.2.1 ≤ w.1 + w.2.1) &&
      decide ((w.1 / w.2.2.2.2 + 1) * w.2.2.2.2 ≤ w.1 + w.2.1) &&
      (List.range (w.1 / w.2.2.2.1)).all (fun j =>
        let r := ((j + 1) * w.2.2.2.1) % w.2.2.2.2
        decide (w.2.2.1 ≤ r) && decide (r + w.2.2.1 ≤ w.2.2.2.2))) = true)
    (hchain : (L.foldl (fun s q =>
      (q, s.2 && (isFastPrime q && decide (s.1 < q) && decide (q - s.1 ≤ 36) &&
        (decide (q - s.1 ≤ 29) || (List.range (q - 29 - s.1)).all (fun j =>
          let mm := s.1 + j
          let kLo := max 29 (mm / 324 + 1)
          let kHi := q - 1 - mm
          decide (kHi < kLo) ||
          W.any (fun w => w.1 == mm && decide (w.2.1 ≤ kLo) && decide (kHi ≤ w.2.2.1))))))) (lo, true)).2 = true)
    (hlast : L.foldl (fun _ q => q) lo = hi) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  let P : ℕ → ℕ → Bool := fun a q =>
    isFastPrime q && decide (a < q) && decide (q - a ≤ 36) &&
      (decide (q - a ≤ 29) || (List.range (q - 29 - a)).all (fun j =>
        let mm := a + j
        let kLo := max 29 (mm / 324 + 1)
        let kHi := q - 1 - mm
        decide (kHi < kLo) ||
        W.any (fun w => w.1 == mm && decide (w.2.1 ≤ kLo) && decide (kHi ≤ w.2.2.1))))
  obtain ⟨x, y, hstep, hxm, hmy⟩ := ladder_of_foldl P L lo hchain m hlo (by rw [hlast]; exact hhi)
  dsimp only [P] at hstep
  have hs3 := bool_and_mp hstep
  have hs2 := bool_and_mp hs3.1
  have hs1 := bool_and_mp hs2.1
  have hy_prime : y.Prime := fast_prime_sound hs1.1
  by_cases hy_le : y ≤ m + k
  · exact lcmInterval_ne_of_prime_in_Ioc hy_prime (by rw [Finset.mem_Ioc]; exact ⟨hmy, hy_le⟩) hnm
  · rcases bool_or_mp hs3.2 with hgap29 | hall
    · have := of_decide_eq_true hgap29
      omega
    · have hj_mem : m - x ∈ List.range (y - 29 - x) := List.mem_range.mpr (by omega)
      have hrm := List.all_eq_true.mp hall (m - x) hj_mem
      have hmeq : x + (m - x) = m := by omega
      rw [hmeq] at hrm
      set kLo := max 29 (m / 324 + 1)
      set kHi := y - 1 - m
      have hkLo : kLo ≤ k := by omega
      have hkHi : k ≤ kHi := by omega
      rcases bool_or_mp hrm with hlt | hany
      · have := of_decide_eq_true hlt
        omega
      · obtain ⟨w, hw_mem, hw_ok⟩ := List.any_eq_true.mp hany
        have hwo1 := bool_and_mp hw_ok
        have hwo0 := bool_and_mp hwo1.1
        have hw_m : w.1 = m := nat_beq_mp hwo0.1
        have hw_lo : w.2.1 ≤ kLo := of_decide_eq_true hwo0.2
        have hw_hi : kHi ≤ w.2.2.1 := of_decide_eq_true hwo1.2
        have hw_val := List.all_eq_true.mp hW w hw_mem
        have hwv4 := bool_and_mp hw_val
        have hwv3 := bool_and_mp hwv4.1
        have hwv2 := bool_and_mp hwv3.1
        have hwv1 := bool_and_mp hwv2.1
        have hdiv1 := of_decide_eq_true hwv2.2
        have hdiv2 := of_decide_eq_true hwv3.2
        have hnoclose := hwv4.2
        rw [hw_m] at hdiv1 hdiv2 hnoclose
        exact lcmInterval_ne_of_two_prime_witness
          (fast_prime_sound hwv1.1) (fast_prime_sound hwv1.2)
          (le_trans hw_lo hkLo) (le_trans hkHi hw_hi)
          hdiv1 hdiv2 hnoclose hnm

private lemma close_high_chunk {m n k : ℕ} (lo hi : ℕ) (L : List ℕ)
    (hlo : lo ≤ m) (hhi : m < hi) (hm324 : m < 324 * k) (hnm : n + k ≤ m)
    (hchain : (L.foldl (fun s q =>
      (q, s.2 && (isFastPrimeGe1279 q && decide (s.1 < q) && decide (q - s.1 ≤ s.1 / 324 + 1)))) (lo, true)).2 = true)
    (hlast : L.foldl (fun _ q => q) lo = hi) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  let P : ℕ → ℕ → Bool := fun a q =>
    isFastPrimeGe1279 q && decide (a < q) && decide (q - a ≤ a / 324 + 1)
  obtain ⟨x, y, hstep, hxm, hmy⟩ := ladder_of_foldl P L lo hchain m hlo (by rw [hlast]; exact hhi)
  dsimp only [P] at hstep
  have hs12 := bool_and_mp hstep
  have hs1 := bool_and_mp hs12.1
  have hy_prime : y.Prime := fast_prime_ge_1279_sound hs1.1
  have hstep_le : y - x ≤ x / 324 + 1 := of_decide_eq_true hs12.2
  have hdiv_le : x / 324 ≤ m / 324 := Nat.div_le_div_right hxm
  have hy_le : y ≤ m + k := by omega
  exact lcmInterval_ne_of_prime_in_Ioc hy_prime (by rw [Finset.mem_Ioc]; exact ⟨hmy, hy_le⟩) hnm

private def pockStep (a p q : ℕ) : Bool :=
  isFastPrimeGe1279 q &&
  decide (2 ≤ p) && decide (p < 67108864) && decide (p < q * q) &&
  ((p - 1) % q == 0) &&
  (modPow2 (p - 1) p == 1) &&
  (Nat.gcd (modPow2 ((p - 1) / q) p - 1) p == 1) &&
  decide (a < p) && decide (p - a ≤ a / 324 + 1)

private lemma close_pock_chunk {m n k : ℕ} (lo hi : ℕ) (L : List (ℕ × ℕ))
    (hlo : lo ≤ m) (hhi : m < hi) (hm324 : m < 324 * k) (hnm : n + k ≤ m)
    (hchain : (L.foldl (fun s pq => (pq.1, s.2 && pockStep s.1 pq.1 pq.2)) (lo, true)).2 = true)
    (hlast : L.foldl (fun _ pq => pq.1) lo = hi) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  obtain ⟨x, y, q, hstep, hxm, hmy⟩ := ladder_pair_of_foldl pockStep L lo hchain m hlo (by rw [hlast]; exact hhi)
  unfold pockStep at hstep
  have hs8 := bool_and_mp hstep
  have hs7 := bool_and_mp hs8.1
  have hs6 := bool_and_mp hs7.1
  have hs5 := bool_and_mp hs6.1
  have hs4 := bool_and_mp hs5.1
  have hs3 := bool_and_mp hs4.1
  have hs2 := bool_and_mp hs3.1
  have hs1 := bool_and_mp hs2.1
  have hq_prime : q.Prime := fast_prime_ge_1279_sound hs1.1
  have hy2 : 2 ≤ y := of_decide_eq_true hs1.2
  have hy_lt : y < 67108864 := of_decide_eq_true hs2.2
  have hy_sq : y < q * q := of_decide_eq_true hs3.2
  have hy_dvd : (y - 1) % q = 0 := nat_beq_mp hs4.2
  have hy_fermat : modPow2 (y - 1) y = 1 := nat_beq_mp hs5.2
  have hy_gcd : Nat.gcd (modPow2 ((y - 1) / q) y - 1) y = 1 := nat_beq_mp hs6.2
  have hy_prime : y.Prime :=
    pocklington_prime_sound hq_prime hy2 hy_lt hy_sq hy_dvd hy_fermat hy_gcd
  have hstep_le : y - x ≤ x / 324 + 1 := of_decide_eq_true hs8.2
  have hdiv_le : x / 324 ≤ m / 324 := Nat.div_le_div_right hxm
  have hy_le : y ≤ m + k := by omega
  exact lcmInterval_ne_of_prime_in_Ioc hy_prime (by rw [Finset.mem_Ioc]; exact ⟨hmy, hy_le⟩) hnm

-- SECTION 3: COMPLETE CLOSURE OF 29 <= m < 10009 (ALL 29 <= k, m < 324 * k)
-- =============================================================================

private lemma close_29_to_1327 {m n k : ℕ}
    (hlo : 29 ≤ m) (hhi : m < 1327) (hk29 : 29 ≤ k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_step29_chunk 29 1327 [
    53, 79, 107, 131, 157, 181, 199, 227, 251, 277, 293, 317, 337, 359, 383, 409,
    433, 461, 487, 509, 523, 547, 571, 599, 619, 647, 673, 701, 727, 751, 773, 797,
    823, 839, 863, 887, 911, 937, 953, 977, 997, 1021, 1049, 1069, 1097, 1123, 1151, 1171,
    1193, 1217, 1237, 1259, 1283, 1307, 1327
  ]
    hlo hhi hk29 hnm (by decide) (by decide)

private lemma close_1327_to_10009_part1 {m n k : ℕ}
    (hlo : 1327 ≤ m) (hhi : m < 2791) (hk29 : 29 ≤ k) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_low_witness_chunk 1327 2791 [
    1361, 1381, 1409, 1433, 1459, 1487, 1511, 1531, 1559, 1583, 1609, 1637, 1663, 1669, 1697, 1723,
    1747, 1759, 1787, 1811, 1831, 1847, 1873, 1901, 1913, 1933, 1951, 1979, 2003, 2029, 2053, 2081,
    2099, 2113, 2141, 2161, 2179, 2207, 2221, 2243, 2269, 2297, 2311, 2339, 2357, 2383, 2411, 2437,
    2459, 2477, 2503, 2531, 2557, 2579, 2593, 2621, 2647, 2671, 2699, 2719, 2741, 2767, 2791
  ]
    [
    (1327,29,33,677,449), (1328,29,32,677,449), (1329,29,31,677,449), (1330,29,30,677,449),
    (1331,29,29,677,449)
  ]
    hlo hhi hk29 hm324 hnm (by decide) (by decide) (by decide)

private lemma close_1327_to_10009_part2 {m n k : ℕ}
    (hlo : 2791 ≤ m) (hhi : m < 4253) (hk29 : 29 ≤ k) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_low_witness_chunk 2791 4253 [
    2819, 2843, 2861, 2887, 2909, 2927, 2953, 2971, 2999, 3023, 3049, 3067, 3089, 3109, 3137, 3163,
    3191, 3217, 3229, 3257, 3271, 3299, 3323, 3347, 3373, 3391, 3413, 3433, 3461, 3469, 3491, 3517,
    3541, 3559, 3583, 3607, 3631, 3659, 3677, 3701, 3727, 3739, 3767, 3793, 3821, 3847, 3863, 3889,
    3917, 3943, 3967, 3989, 4013, 4027, 4051, 4079, 4099, 4127, 4153, 4177, 4201, 4229, 4253
  ]
    []
    hlo hhi hk29 hm324 hnm (by decide) (by decide) (by decide)

private lemma close_1327_to_10009_part3 {m n k : ℕ}
    (hlo : 4253 ≤ m) (hhi : m < 5693) (hk29 : 29 ≤ k) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_low_witness_chunk 4253 5693 [
    4273, 4297, 4327, 4349, 4373, 4397, 4423, 4451, 4463, 4483, 4507, 4523, 4549, 4567, 4591, 4603,
    4621, 4649, 4673, 4691, 4703, 4729, 4751, 4759, 4787, 4813, 4831, 4861, 4889, 4909, 4937, 4957,
    4973, 4999, 5023, 5051, 5077, 5101, 5119, 5147, 5171, 5197, 5209, 5237, 5261, 5281, 5309, 5333,
    5351, 5381, 5407, 5431, 5449, 5477, 5503, 5531, 5557, 5581, 5591, 5623, 5651, 5669, 5693
  ]
    [
    (4297,29,29,2161,1439), (4831,29,29,2423,1619), (5351,29,29,2689,1789), (5591,29,31,2803,1873),
    (5592,29,30,2803,1873), (5593,29,29,2803,1873)
  ]
    hlo hhi hk29 hm324 hnm (by decide) (by decide) (by decide)

private lemma close_1327_to_10009_part4 {m n k : ℕ}
    (hlo : 5693 ≤ m) (hhi : m < 7151) (hk29 : 29 ≤ k) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_low_witness_chunk 5693 7151 [
    5717, 5743, 5749, 5779, 5807, 5827, 5851, 5879, 5903, 5927, 5953, 5981, 6007, 6029, 6053, 6079,
    6101, 6121, 6143, 6163, 6173, 6199, 6221, 6247, 6271, 6299, 6323, 6343, 6367, 6389, 6397, 6421,
    6449, 6473, 6491, 6521, 6547, 6571, 6599, 6619, 6637, 6661, 6689, 6709, 6737, 6763, 6791, 6803,
    6829, 6857, 6883, 6911, 6917, 6947, 6971, 6997, 7019, 7043, 7069, 7079, 7103, 7129, 7151
  ]
    [
    (5749,29,29,2887,1153), (6491,29,29,3259,1303), (6917,29,29,3469,2311)
  ]
    hlo hhi hk29 hm324 hnm (by decide) (by decide) (by decide)

private lemma close_1327_to_10009_part5 {m n k : ℕ}
    (hlo : 7151 ≤ m) (hhi : m < 8581) (hk29 : 29 ≤ k) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_low_witness_chunk 7151 8581 [
    7177, 7193, 7219, 7247, 7253, 7283, 7309, 7333, 7351, 7369, 7393, 7417, 7433, 7459, 7487, 7507,
    7529, 7549, 7577, 7603, 7621, 7649, 7673, 7699, 7727, 7753, 7759, 7789, 7817, 7841, 7867, 7883,
    7907, 7933, 7951, 7963, 7993, 8017, 8039, 8059, 8087, 8111, 8123, 8147, 8171, 8191, 8219, 8243,
    8269, 8297, 8317, 8329, 8353, 8377, 8389, 8419, 8447, 8467, 8501, 8527, 8543, 8563, 8581
  ]
    [
    (7253,29,29,3637,2423), (7759,29,29,3889,2593), (7963,29,29,3989,2663), (8389,29,29,4201,2803),
    (8467,29,33,4243,1699), (8468,29,32,4243,1699), (8469,29,31,4243,1699), (8470,29,30,4243,2833),
    (8471,29,29,4243,2833)
  ]
    hlo hhi hk29 hm324 hnm (by decide) (by decide) (by decide)

private lemma close_1327_to_10009_part6 {m n k : ℕ}
    (hlo : 8581 ≤ m) (hhi : m < 10009) (hk29 : 29 ≤ k) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_low_witness_chunk 8581 10009 [
    8609, 8629, 8647, 8669, 8693, 8719, 8747, 8761, 8783, 8807, 8831, 8849, 8867, 8893, 8923, 8951,
    8971, 8999, 9013, 9041, 9067, 9091, 9109, 9137, 9161, 9187, 9209, 9227, 9241, 9257, 9283, 9311,
    9337, 9349, 9377, 9403, 9431, 9439, 9467, 9491, 9511, 9539, 9551, 9587, 9613, 9631, 9649, 9677,
    9697, 9721, 9749, 9769, 9791, 9817, 9839, 9859, 9887, 9907, 9931, 9949, 9973, 10007, 10009
  ]
    [
    (8893,29,29,4457,2971), (9551,30,35,4789,3191), (9552,30,34,4789,3191), (9553,30,33,4789,3191),
    (9554,30,32,4789,3191), (9555,30,31,4789,3191), (9556,30,30,4793,3191), (9973,31,33,4999,3331),
    (9974,31,32,4999,3331), (9975,31,31,5003,3331)
  ]
    hlo hhi hk29 hm324 hnm (by decide) (by decide) (by decide)

private lemma close_lt_10009 {m n k : ℕ}
    (hlo : 29 ≤ m) (hhi : m < 10009) (hk29 : 29 ≤ k) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases h1327 : m < 1327
  · exact close_29_to_1327 hlo h1327 hk29 hnm
  ·
    by_cases h_5693 : m < 5693
    ·
      by_cases h_2791 : m < 2791
      ·
        exact close_1327_to_10009_part1 (by omega) (by omega) hk29 hm324 hnm
      ·
        by_cases h_4253 : m < 4253
        ·
          exact close_1327_to_10009_part2 (by omega) (by omega) hk29 hm324 hnm
        ·
          exact close_1327_to_10009_part3 (by omega) (by omega) hk29 hm324 hnm
    ·
      by_cases h_7151 : m < 7151
      ·
        exact close_1327_to_10009_part4 (by omega) (by omega) hk29 hm324 hnm
      ·
        by_cases h_8581 : m < 8581
        ·
          exact close_1327_to_10009_part5 (by omega) (by omega) hk29 hm324 hnm
        ·
          exact close_1327_to_10009_part6 (by omega) (by omega) hk29 hm324 hnm

-- =============================================================================
-- SECTION 4: COMPLETE CLOSURE OF 10009 <= m < 1622749 (1729-PRIME LADDER)
-- =============================================================================

private lemma close_high_part1 {m n k : ℕ}
    (hlo : 10009 ≤ m) (hhi : m < 12163) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 10009 12163 [
    10039, 10069, 10099, 10111, 10141, 10169, 10193, 10223, 10253, 10273, 10303, 10333, 10357, 10369, 10399, 10429,
    10459, 10487, 10513, 10531, 10559, 10589, 10613, 10639, 10667, 10691, 10723, 10753, 10781, 10799, 10831, 10861,
    10891, 10909, 10939, 10973, 11003, 11027, 11059, 11093, 11119, 11149, 11177, 11197, 11213, 11243, 11273, 11299,
    11329, 11353, 11383, 11411, 11447, 11483, 11519, 11551, 11587, 11621, 11657, 11689, 11719, 11743, 11779, 11813,
    11839, 11867, 11903, 11939, 11971, 12007, 12043, 12073, 12109, 12143, 12163
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part2 {m n k : ℕ}
    (hlo : 12163 ≤ m) (hhi : m < 14851) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 12163 14851 [
    12197, 12227, 12263, 12301, 12329, 12347, 12379, 12413, 12451, 12487, 12517, 12553, 12589, 12619, 12653, 12689,
    12721, 12757, 12791, 12829, 12853, 12893, 12923, 12959, 12983, 13009, 13049, 13063, 13103, 13127, 13163, 13187,
    13219, 13259, 13297, 13339, 13381, 13421, 13463, 13499, 13537, 13577, 13619, 13649, 13691, 13729, 13763, 13799,
    13841, 13883, 13921, 13963, 13999, 14033, 14071, 14107, 14149, 14177, 14221, 14251, 14293, 14327, 14369, 14411,
    14449, 14489, 14533, 14563, 14593, 14639, 14683, 14723, 14767, 14813, 14851
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part3 {m n k : ℕ}
    (hlo : 14851 ≤ m) (hhi : m < 18199) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 14851 18199 [
    14897, 14939, 14983, 15017, 15061, 15107, 15149, 15193, 15233, 15277, 15319, 15361, 15401, 15443, 15473, 15511,
    15559, 15607, 15649, 15683, 15731, 15773, 15817, 15859, 15907, 15937, 15973, 16007, 16057, 16103, 16141, 16189,
    16231, 16273, 16319, 16369, 16417, 16453, 16493, 16529, 16573, 16619, 16661, 16703, 16747, 16787, 16831, 16883,
    16931, 16981, 17033, 17077, 17123, 17167, 17209, 17257, 17299, 17351, 17401, 17449, 17497, 17551, 17599, 17627,
    17681, 17729, 17783, 17837, 17891, 17939, 17989, 18043, 18097, 18149, 18199
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part4 {m n k : ℕ}
    (hlo : 18199 ≤ m) (hhi : m < 22369) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 18199 22369 [
    18253, 18307, 18353, 18401, 18457, 18503, 18553, 18593, 18637, 18691, 18749, 18803, 18859, 18917, 18973, 19031,
    19087, 19141, 19183, 19237, 19289, 19333, 19391, 19447, 19507, 19559, 19609, 19661, 19717, 19777, 19819, 19867,
    19927, 19979, 20029, 20089, 20149, 20201, 20261, 20323, 20369, 20431, 20483, 20543, 20599, 20663, 20719, 20773,
    20809, 20873, 20929, 20983, 21031, 21089, 21149, 21211, 21277, 21341, 21407, 21467, 21529, 21589, 21649, 21713,
    21773, 21841, 21893, 21961, 22027, 22093, 22159, 22193, 22259, 22307, 22369
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part5 {m n k : ℕ}
    (hlo : 22369 ≤ m) (hhi : m < 27697) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 22369 27697 [
    22433, 22501, 22571, 22639, 22709, 22777, 22817, 22877, 22943, 23011, 23081, 23143, 23209, 23279, 23339, 23399,
    23459, 23531, 23603, 23671, 23743, 23813, 23887, 23957, 24029, 24103, 24169, 24239, 24281, 24337, 24413, 24481,
    24551, 24623, 24697, 24767, 24841, 24917, 24989, 25057, 25127, 25189, 25261, 25339, 25411, 25471, 25541, 25609,
    25679, 25759, 25819, 25889, 25969, 26041, 26119, 26189, 26267, 26347, 26423, 26501, 26573, 26647, 26729, 26801,
    26881, 26959, 27043, 27127, 27211, 27283, 27367, 27449, 27529, 27611, 27697
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part6 {m n k : ℕ}
    (hlo : 27697 ≤ m) (hhi : m < 34159) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 27697 34159 [
    27779, 27851, 27919, 28001, 28087, 28163, 28229, 28309, 28393, 28477, 28559, 28643, 28729, 28817, 28901, 28979,
    29063, 29153, 29243, 29333, 29423, 29501, 29587, 29671, 29761, 29851, 29927, 30013, 30103, 30187, 30271, 30347,
    30431, 30517, 30593, 30677, 30763, 30853, 30949, 31039, 31123, 31219, 31307, 31397, 31489, 31583, 31667, 31751,
    31849, 31907, 32003, 32099, 32191, 32261, 32359, 32443, 32537, 32633, 32719, 32803, 32887, 32987, 33083, 33181,
    33247, 33349, 33427, 33529, 33629, 33721, 33811, 33911, 33997, 34061, 34159
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part7 {m n k : ℕ}
    (hlo : 34159 ≤ m) (hhi : m < 42473) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 34159 42473 [
    34261, 34367, 34471, 34549, 34651, 34757, 34849, 34949, 35053, 35159, 35267, 35363, 35461, 35569, 35677, 35771,
    35879, 35983, 36083, 36191, 36299, 36389, 36497, 36607, 36713, 36821, 36931, 37039, 37139, 37253, 37363, 37463,
    37579, 37693, 37799, 37907, 38011, 38119, 38237, 38351, 38461, 38569, 38677, 38791, 38903, 39023, 39139, 39251,
    39373, 39461, 39581, 39703, 39821, 39937, 40039, 40163, 40283, 40387, 40507, 40627, 40751, 40867, 40993, 41117,
    41243, 41357, 41479, 41603, 41729, 41851, 41981, 42101, 42227, 42349, 42473
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part8 {m n k : ℕ}
    (hlo : 42473 ≤ m) (hhi : m < 52861) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 42473 52861 [
    42589, 42719, 42841, 42967, 43093, 43223, 43331, 43457, 43591, 43721, 43853, 43987, 44123, 44257, 44389, 44519,
    44657, 44789, 44927, 45061, 45197, 45337, 45439, 45569, 45707, 45841, 45979, 46103, 46237, 46351, 46489, 46633,
    46771, 46901, 47041, 47161, 47303, 47441, 47581, 47717, 47857, 47981, 48121, 48259, 48407, 48541, 48679, 48823,
    48973, 49123, 49261, 49411, 49559, 49711, 49853, 49999, 50153, 50291, 50441, 50593, 50741, 50893, 51047, 51203,
    51361, 51517, 51673, 51829, 51977, 52127, 52267, 52391, 52553, 52711, 52861
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part9 {m n k : ℕ}
    (hlo : 52861 ≤ m) (hhi : m < 65929) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 52861 65929 [
    53017, 53173, 53327, 53479, 53639, 53791, 53951, 54101, 54251, 54419, 54583, 54751, 54919, 55079, 55249, 55411,
    55579, 55733, 55903, 56053, 56209, 56383, 56543, 56713, 56873, 57047, 57223, 57397, 57571, 57737, 57901, 58073,
    58243, 58417, 58579, 58757, 58937, 59119, 59281, 59453, 59629, 59809, 59981, 60167, 60353, 60539, 60719, 60901,
    61057, 61231, 61417, 61603, 61781, 61967, 62143, 62327, 62507, 62687, 62873, 63067, 63247, 63443, 63629, 63823,
    64019, 64217, 64403, 64601, 64793, 64969, 65167, 65357, 65557, 65731, 65929
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part10 {m n k : ℕ}
    (hlo : 65929 ≤ m) (hhi : m < 82307) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 65929 82307 [
    66109, 66301, 66499, 66701, 66889, 67079, 67273, 67481, 67679, 67883, 68087, 68281, 68491, 68699, 68909, 69119,
    69317, 69499, 69709, 69911, 70123, 70327, 70537, 70753, 70969, 71171, 71389, 71597, 71809, 72031, 72253, 72469,
    72689, 72911, 73133, 73351, 73571, 73783, 73999, 74219, 74449, 74653, 74873, 75083, 75307, 75539, 75773, 76003,
    76231, 76463, 76697, 76919, 77153, 77383, 77621, 77849, 78079, 78317, 78553, 78791, 79031, 79273, 79493, 79699,
    79943, 80177, 80407, 80651, 80897, 81131, 81373, 81619, 81869, 82073, 82307
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part11 {m n k : ℕ}
    (hlo : 82307 ≤ m) (hhi : m < 102983) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 82307 102983 [
    82561, 82813, 83063, 83311, 83563, 83813, 84067, 84319, 84559, 84811, 85061, 85313, 85577, 85837, 86083, 86341,
    86599, 86861, 87121, 87383, 87649, 87917, 88177, 88427, 88681, 88951, 89213, 89477, 89753, 90031, 90289, 90547,
    90823, 91099, 91381, 91639, 91921, 92203, 92479, 92761, 93047, 93329, 93607, 93893, 94169, 94447, 94727, 95009,
    95287, 95581, 95873, 96167, 96461, 96757, 97039, 97327, 97613, 97883, 98179, 98479, 98779, 99083, 99377, 99679,
    99971, 100279, 100559, 100853, 101161, 101467, 101771, 102079, 102367, 102679, 102983
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part12 {m n k : ℕ}
    (hlo : 102983 ≤ m) (hhi : m < 129023) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 102983 129023 [
    103291, 103591, 103903, 104207, 104527, 104849, 105173, 105491, 105817, 106129, 106453, 106781, 107101, 107377, 107699, 108023,
    108347, 108677, 109013, 109331, 109663, 109987, 110323, 110651, 110989, 111323, 111667, 111997, 112339, 112663, 113011, 113359,
    113683, 114031, 114377, 114713, 115067, 115421, 115777, 116131, 116483, 116833, 117193, 117541, 117899, 118259, 118621, 118973,
    119321, 119689, 120049, 120413, 120779, 121151, 121523, 121889, 122263, 122611, 122971, 123341, 123719, 124097, 124477, 124853,
    125231, 125617, 126001, 126359, 126743, 127133, 127507, 127877, 128257, 128629, 129023
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part13 {m n k : ℕ}
    (hlo : 129023 ≤ m) (hhi : m < 161659) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 129023 161659 [
    129419, 129803, 130201, 130589, 130987, 131381, 131783, 132173, 132547, 132953, 133351, 133733, 134129, 134513, 134923, 135329,
    135743, 136139, 136559, 136979, 137399, 137803, 138209, 138629, 139033, 139459, 139883, 140297, 140731, 141161, 141587, 142019,
    142453, 142873, 143291, 143729, 144173, 144611, 145043, 145487, 145933, 146383, 146833, 147283, 147727, 148171, 148627, 149077,
    149533, 149993, 150439, 150901, 151357, 151817, 152267, 152729, 153191, 153649, 154111, 154579, 155047, 155521, 155921, 156371,
    156841, 157321, 157799, 158269, 158749, 159233, 159721, 160207, 160697, 161167, 161659
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part14 {m n k : ℕ}
    (hlo : 161659 ≤ m) (hhi : m < 202949) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 161659 202949 [
    162143, 162641, 163129, 163633, 164117, 164623, 165103, 165611, 166099, 166609, 167119, 167633, 168151, 168643, 169159, 169681,
    170197, 170711, 171233, 171761, 172283, 172807, 173309, 173839, 174367, 174901, 175433, 175963, 176507, 177043, 177589, 178127,
    178643, 179173, 179719, 180263, 180811, 181361, 181919, 182473, 183037, 183593, 184157, 184721, 185291, 185849, 186419, 186959,
    187531, 188107, 188687, 189257, 189823, 190409, 190997, 191579, 192161, 192749, 193337, 193891, 194483, 195077, 195677, 196279,
    196879, 197479, 198083, 198689, 199289, 199889, 200483, 201101, 201709, 202327, 202949
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part15 {m n k : ℕ}
    (hlo : 202949 ≤ m) (hhi : m < 254941) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 202949 254941 [
    203569, 204173, 204803, 205433, 206051, 206651, 207287, 207923, 208553, 209189, 209821, 210467, 211097, 211747, 212383, 213029,
    213659, 214309, 214967, 215617, 216263, 216919, 217579, 218249, 218923, 219599, 220243, 220919, 221587, 222269, 222953, 223637,
    224327, 224993, 225683, 226379, 227053, 227743, 228443, 229139, 229847, 230551, 231241, 231947, 232663, 233371, 234089, 234811,
    235523, 236231, 236947, 237673, 238397, 239119, 239857, 240589, 241327, 242069, 242813, 243553, 244303, 245039, 245789, 246539,
    247279, 248041, 248797, 249563, 250307, 251071, 251843, 252617, 253387, 254161, 254941
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part16 {m n k : ℕ}
    (hlo : 254941 ≤ m) (hhi : m < 320431) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 254941 320431 [
    255713, 256499, 257287, 258067, 258847, 259643, 260441, 261241, 262027, 262819, 263621, 264403, 265207, 266023, 266839, 267661,
    268487, 269281, 270097, 270931, 271753, 272581, 273367, 274201, 275047, 275881, 276721, 277567, 278413, 279269, 280129, 280979,
    281839, 282707, 283579, 284447, 285317, 286171, 287047, 287933, 288817, 289669, 290557, 291443, 292343, 293221, 294127, 295033,
    295943, 296843, 297757, 298667, 299569, 300493, 301409, 302329, 303257, 304193, 305131, 306049, 306991, 307939, 308887, 309823,
    310771, 311713, 312673, 313639, 314603, 315569, 316531, 317503, 318473, 319453, 320431
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part17 {m n k : ℕ}
    (hlo : 320431 ≤ m) (hhi : m < 402863) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 320431 402863 [
    321413, 322403, 323383, 324361, 325349, 326353, 327347, 328357, 329347, 330359, 331369, 332317, 333341, 334363, 335383, 336419,
    337457, 338497, 339539, 340583, 341629, 342679, 343727, 344759, 345823, 346891, 347959, 349007, 350039, 351097, 352181, 353263,
    354353, 355441, 356533, 357619, 358723, 359783, 360869, 361979, 363067, 364187, 365303, 366419, 367547, 368653, 369791, 370919,
    372061, 373207, 374359, 375511, 376657, 377809, 378967, 380131, 381301, 382463, 383633, 384817, 385997, 387187, 388373, 389569,
    390763, 391967, 393161, 394369, 395581, 396733, 397951, 399173, 400391, 401627, 402863
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part18 {m n k : ℕ}
    (hlo : 402863 ≤ m) (hhi : m < 506861) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 402863 506861 [
    404099, 405347, 406591, 407843, 409099, 410359, 411617, 412859, 414131, 415409, 416677, 417961, 419249, 420521, 421807, 423109,
    424397, 425701, 427013, 428303, 429599, 430921, 432251, 433577, 434909, 436231, 437557, 438899, 440239, 441587, 442919, 444287,
    445657, 447019, 448397, 449773, 451159, 452549, 453931, 455333, 456737, 458123, 459523, 460937, 462337, 463763, 465187, 466619,
    468059, 469501, 470947, 472399, 473857, 475301, 476759, 478213, 479639, 481109, 482593, 484079, 485567, 487057, 488539, 490033,
    491539, 493049, 494567, 496079, 497603, 499139, 500677, 502217, 503753, 505301, 506861
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part19 {m n k : ℕ}
    (hlo : 506861 ≤ m) (hhi : m < 637883) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 506861 637883 [
    508393, 509963, 511523, 513101, 514681, 516253, 517831, 519427, 521023, 522623, 524231, 525839, 527453, 529051, 530669, 532307,
    533927, 535573, 537221, 538877, 540541, 542207, 543877, 545551, 547229, 548909, 550577, 552271, 553963, 555671, 557377, 559093,
    560803, 562519, 564251, 565979, 567719, 569461, 571211, 572969, 574733, 576493, 578267, 580033, 581821, 583613, 585413, 587219,
    589027, 590839, 592663, 594469, 596293, 598127, 599959, 601807, 603641, 605503, 607363, 609233, 611113, 612977, 614863, 616757,
    618643, 620549, 622423, 624331, 626251, 628183, 630107, 632041, 633991, 635939, 637883
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part20 {m n k : ℕ}
    (hlo : 637883 ≤ m) (hhi : m < 802951) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 637883 802951 [
    639851, 641821, 643781, 645763, 647753, 649751, 651733, 653743, 655757, 657779, 659783, 661777, 663797, 665843, 667883, 669943,
    671999, 674071, 676147, 678229, 680321, 682421, 684527, 686639, 688757, 690871, 692983, 695117, 697261, 699401, 701549, 703711,
    705883, 708061, 710221, 712409, 714601, 716789, 718999, 721219, 723439, 725671, 727891, 730111, 732331, 734567, 736823, 739087,
    741347, 743609, 745903, 748199, 750509, 752821, 755143, 757457, 759763, 762101, 764447, 766807, 769169, 771527, 773909, 776287,
    778681, 781069, 783473, 785879, 788287, 790709, 793139, 795581, 798023, 800483, 802951
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part21 {m n k : ℕ}
    (hlo : 802951 ≤ m) (hhi : m < 1010861) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 802951 1010861 [
    805421, 807907, 810401, 812869, 815351, 817867, 820367, 822893, 825421, 827969, 830513, 833057, 835609, 838171, 840757, 843347,
    845941, 848537, 851153, 853763, 856393, 859037, 861659, 864319, 866969, 869599, 872281, 874967, 877661, 880367, 883073, 885793,
    888499, 891239, 893989, 896723, 899491, 902263, 905011, 907793, 910583, 913373, 916189, 919013, 921841, 924683, 927533, 930389,
    933259, 936127, 939011, 941903, 944803, 947719, 950639, 953567, 956503, 959449, 962363, 965329, 968299, 971281, 974279, 977269,
    980261, 983267, 986287, 989327, 992371, 995431, 998497, 1001569, 1004659, 1007759, 1010861
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part22 {m n k : ℕ}
    (hlo : 1010861 ≤ m) (hhi : m < 1272919) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 1010861 1272919 [
    1013933, 1017061, 1020163, 1023311, 1026457, 1029617, 1032793, 1035977, 1039169, 1042373, 1045573, 1048799, 1052027, 1055269, 1058507, 1061773,
    1065047, 1068329, 1071601, 1074907, 1078219, 1081541, 1084871, 1088209, 1091561, 1094923, 1098301, 1101691, 1105067, 1108477, 1111897, 1115329,
    1118749, 1122181, 1125629, 1129103, 1132583, 1136077, 1139573, 1143091, 1146581, 1150117, 1153643, 1157203, 1160771, 1164343, 1167937, 1171529,
    1175143, 1178767, 1182403, 1186051, 1189709, 1193369, 1197041, 1200701, 1204397, 1208113, 1211827, 1215553, 1219303, 1223059, 1226831, 1230599,
    1234393, 1238201, 1242001, 1245833, 1249669, 1253521, 1257359, 1261223, 1265113, 1269017, 1272919
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part23 {m n k : ℕ}
    (hlo : 1272919 ≤ m) (hhi : m < 1602907) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 1272919 1602907 [
    1276829, 1280767, 1284713, 1288657, 1292633, 1296623, 1300613, 1304627, 1308649, 1312681, 1316729, 1320791, 1324867, 1328953, 1333027, 1337093,
    1341217, 1345349, 1349473, 1353629, 1357801, 1361963, 1366163, 1370377, 1374601, 1378843, 1383089, 1387357, 1391629, 1395923, 1400197, 1404503,
    1408829, 1413173, 1417523, 1421867, 1426247, 1430647, 1435061, 1439447, 1443859, 1448309, 1452779, 1457251, 1461749, 1466261, 1470757, 1475297,
    1479851, 1484419, 1488989, 1493581, 1498153, 1502771, 1507379, 1512029, 1516693, 1521371, 1526053, 1530721, 1535441, 1540177, 1544929, 1549657,
    1554439, 1559227, 1564037, 1568771, 1573613, 1578469, 1583339, 1588211, 1593071, 1597979, 1602907
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_high_part24 {m n k : ℕ}
    (hlo : 1602907 ≤ m) (hhi : m < 1622749) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_high_chunk 1602907 1622749 [
    1607849, 1612781, 1617757, 1622749
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_10009_to_1622749 {m n k : ℕ}
    (hlo : 10009 ≤ m) (hhi : m < 1622749) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases h_129023 : m < 129023
  ·
    by_cases h_34159 : m < 34159
    ·
      by_cases h_18199 : m < 18199
      ·
        by_cases h_12163 : m < 12163
        ·
          exact close_high_part1 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_14851 : m < 14851
          ·
            exact close_high_part2 (by omega) (by omega) hm324 hnm
          ·
            exact close_high_part3 (by omega) (by omega) hm324 hnm
      ·
        by_cases h_22369 : m < 22369
        ·
          exact close_high_part4 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_27697 : m < 27697
          ·
            exact close_high_part5 (by omega) (by omega) hm324 hnm
          ·
            exact close_high_part6 (by omega) (by omega) hm324 hnm
    ·
      by_cases h_65929 : m < 65929
      ·
        by_cases h_42473 : m < 42473
        ·
          exact close_high_part7 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_52861 : m < 52861
          ·
            exact close_high_part8 (by omega) (by omega) hm324 hnm
          ·
            exact close_high_part9 (by omega) (by omega) hm324 hnm
      ·
        by_cases h_82307 : m < 82307
        ·
          exact close_high_part10 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_102983 : m < 102983
          ·
            exact close_high_part11 (by omega) (by omega) hm324 hnm
          ·
            exact close_high_part12 (by omega) (by omega) hm324 hnm
  ·
    by_cases h_506861 : m < 506861
    ·
      by_cases h_254941 : m < 254941
      ·
        by_cases h_161659 : m < 161659
        ·
          exact close_high_part13 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_202949 : m < 202949
          ·
            exact close_high_part14 (by omega) (by omega) hm324 hnm
          ·
            exact close_high_part15 (by omega) (by omega) hm324 hnm
      ·
        by_cases h_320431 : m < 320431
        ·
          exact close_high_part16 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_402863 : m < 402863
          ·
            exact close_high_part17 (by omega) (by omega) hm324 hnm
          ·
            exact close_high_part18 (by omega) (by omega) hm324 hnm
    ·
      by_cases h_1010861 : m < 1010861
      ·
        by_cases h_637883 : m < 637883
        ·
          exact close_high_part19 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_802951 : m < 802951
          ·
            exact close_high_part20 (by omega) (by omega) hm324 hnm
          ·
            exact close_high_part21 (by omega) (by omega) hm324 hnm
      ·
        by_cases h_1272919 : m < 1272919
        ·
          exact close_high_part22 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_1602907 : m < 1602907
          ·
            exact close_high_part23 (by omega) (by omega) hm324 hnm
          ·
            exact close_high_part24 (by omega) (by omega) hm324 hnm

-- =============================================================================
-- =============================================================================
-- SECTION 5: COMPLETE CLOSURE OF 1622749 <= m < 42531169 (1064-PRIME POCKLINGTON LADDER)
-- =============================================================================

private lemma close_pock_part1 {m n k : ℕ}
    (hlo : 1622749 ≤ m) (hhi : m < 1833427) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 1622749 1833427 [
    (1627669,2153), (1632691,6047), (1637723,13879), (1642679,13921), (1647727,5843), (1652771,3373), (1657867,5639), (1662893,5399),
    (1668011,8779), (1673131,1297), (1678219,12161), (1683359,3989), (1688443,5743), (1693649,9623), (1698869,1871), (1704103,1487),
    (1709339,7841), (1714507,7723), (1719667,7349), (1724971,4423), (1730177,1931), (1735507,3571), (1740787,6173), (1745879,4523),
    (1751207,8501), (1756591,5323), (1761941,2381), (1767373,4751), (1772759,1663), (1778219,5261), (1783699,6067), (1789169,1669),
    (1794619,14243), (1800157,2239), (1805653,5573), (1811219,4597), (1816583,2069), (1822181,2939), (1827799,6217), (1833427,14551)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part2 {m n k : ℕ}
    (hlo : 1833427 ≤ m) (hhi : m < 2071471) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 1833427 2071471 [
    (1839059,5441), (1844527,1777), (1850033,2689), (1855603,4909), (1861331,10949), (1867001,1867), (1872589,5381), (1878367,6389),
    (1884121,2243), (1889819,5869), (1895627,3373), (1901429,8969), (1907291,2477), (1913069,3491), (1918921,15991), (1924799,5563),
    (1930679,7369), (1936433,3271), (1942379,4241), (1948327,1877), (1954291,5011), (1960303,2081), (1966337,7681), (1972361,3793),
    (1978433,1627), (1984471,2281), (1990579,3221), (1996721,2269), (2002799,4933), (2008939,1753), (2015063,4643), (2021237,1951),
    (2027447,8971), (2033677,3323), (2039951,3709), (2046169,9473), (2052473,1483), (2058761,4679), (2065111,3623), (2071471,2381)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part3 {m n k : ℕ}
    (hlo : 2071471 ≤ m) (hhi : m < 2341301) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 2071471 2341301 [
    (2077807,11171), (2084209,6203), (2090603,2633), (2097047,3187), (2103503,3881), (2109973,10343), (2116481,3307), (2122963,5281),
    (2129513,3457), (2136083,2833), (2142659,4937), (2149181,9769), (2155799,1747), (2162449,15017), (2169073,5021), (2175451,14503),
    (2182139,1973), (2188831,1489), (2195563,2671), (2202329,14489), (2209013,1847), (2215793,1753), (2222629,8053), (2229379,8641),
    (2236153,4051), (2242979,12601), (2249813,1669), (2256721,9403), (2263633,6737), (2270551,15137), (2277553,2063), (2284573,3121),
    (2291591,1723), (2298577,6841), (2305643,3989), (2312753,11119), (2319887,6073), (2326957,8431), (2334097,1801), (2341301,1801)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part4 {m n k : ℕ}
    (hlo : 2341301 ≤ m) (hhi : m < 2646269) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 2341301 2646269 [
    (2348477,2377), (2355671,8123), (2362819,1999), (2370047,4129), (2377357,10427), (2384659,7793), (2392003,7817), (2399381,7057),
    (2406779,3529), (2414207,1913), (2421641,4657), (2429057,2711), (2436529,2207), (2443963,5737), (2451467,4523), (2458837,7589),
    (2466407,6197), (2473967,10223), (2481461,2341), (2489119,5843), (2496779,6337), (2504479,1663), (2512117,2251), (2519707,3529),
    (2527457,4157), (2535233,5659), (2542951,5651), (2550721,2657), (2558533,2111), (2566427,13229), (2574317,12143), (2582257,2339),
    (2590169,2011), (2598091,7873), (2606053,2749), (2614061,4507), (2622119,14731), (2630143,6353), (2638201,4397), (2646269,11213)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part5 {m n k : ℕ}
    (hlo : 2646269 ≤ m) (hhi : m < 2990707) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 2646269 2990707 [
    (2654389,6703), (2662453,5689), (2670611,9209), (2678789,3299), (2687023,11483), (2695291,6911), (2703473,8893), (2711669,4159),
    (2720009,7907), (2728169,14827), (2736583,7477), (2744933,5009), (2753363,2411), (2761793,3923), (2770237,10993), (2778689,3947),
    (2787259,4111), (2795791,2273), (2804383,2473), (2813011,2287), (2821681,3919), (2830379,15901), (2839099,5701), (2847679,3623),
    (2856461,7517), (2865193,10853), (2873933,1847), (2882801,7207), (2891657,1997), (2900419,3079), (2909369,4723), (2918303,4603),
    (2927303,9091), (2936267,6301), (2945309,7591), (2954299,7349), (2963347,1783), (2972449,10321), (2981543,5501), (2990707,3301)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part6 {m n k : ℕ}
    (hlo : 2990707 ≤ m) (hhi : m < 3379939) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 2990707 3379939 [
    (2999933,1861), (3009157,8647), (3018217,1877), (3027487,6553), (3036739,13679), (3046103,1811), (3055439,3137), (3064741,7297),
    (3074153,1931), (3083513,13291), (3092989,3847), (3102433,1901), (3111973,13649), (3121519,5051), (3131027,5417), (3140507,6857),
    (3149983,5303), (3159577,6269), (3169319,2897), (3179087,3671), (3188819,10559), (3198659,14947), (3208489,3109), (3218323,2137),
    (3228241,13451), (3238199,1801), (3248171,6911), (3258163,5839), (3268219,4289), (3278269,13009), (3288193,8563), (3298297,2593),
    (3308467,2129), (3318631,15803), (3328679,1979), (3338921,6421), (3349211,11549), (3359509,3373), (3369697,3191), (3379939,2357)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part7 {m n k : ℕ}
    (hlo : 3379939 ≤ m) (hhi : m < 3821513) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 3379939 3821513 [
    (3390323,6863), (3400703,4283), (3411047,15647), (3421531,5431), (3432059,5003), (3442597,4703), (3453217,2767), (3463769,5623),
    (3474329,3037), (3484903,5639), (3495623,4337), (3506407,8231), (3517177,11273), (3527969,2689), (3538813,10169), (3549697,2311),
    (3560647,11197), (3571619,7867), (3582637,8069), (3593627,15901), (3604703,10069), (3615811,10957), (3626837,8803), (3638027,4903),
    (3649253,4019), (3660493,2521), (3671761,15299), (3683077,5791), (3694429,2503), (3705769,4679), (3717139,4457), (3728611,2437),
    (3740083,8539), (3751597,11579), (3763169,5113), (3774769,4139), (3786401,4733), (3798071,8081), (3809777,7681), (3821513,9013)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part8 {m n k : ℕ}
    (hlo : 3821513 ≤ m) (hhi : m < 4320097) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 3821513 4320097 [
    (3833239,8087), (3845033,2011), (3856861,3061), (3868717,11117), (3880451,11087), (3892393,7723), (3904333,4457), (3916327,2927),
    (3928391,4733), (3940499,5039), (3952651,2027), (3964841,9011), (3976991,12829), (3989233,2131), (4001483,5279), (4013641,11149),
    (4025941,3947), (4038247,7237), (4050481,2411), (4062923,3449), (4075459,6011), (4088017,9463), (4100627,5113), (4113259,9391),
    (4125941,2267), (4138579,5347), (4151239,7603), (4164047,3511), (4176871,4801), (4189729,2297), (4202657,2153), (4215493,6163),
    (4228501,2819), (4241459,4409), (4254541,3083), (4267619,11789), (4280747,3469), (4293931,3491), (4306847,4861), (4320097,4091)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part9 {m n k : ℕ}
    (hlo : 4320097 ≤ m) (hhi : m < 4884281) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 4320097 4884281 [
    (4333193,3323), (4346467,15413), (4359863,12899), (4373293,4733), (4386787,6833), (4400189,2287), (4413593,4027), (4427173,3967),
    (4440823,3319), (4454521,5303), (4468153,14321), (4481899,11149), (4495727,2399), (4509499,5651), (4523399,5557), (4537229,10601),
    (4551233,10159), (4565189,4547), (4579153,5021), (4593283,3343), (4607423,4933), (4621619,6857), (4635871,3769), (4650077,3331),
    (4664419,2437), (4678721,14621), (4693141,2897), (4707533,5051), (4722049,4099), (4736449,2741), (4751011,4799), (4765583,2543),
    (4780283,3469), (4795013,9439), (4809811,9431), (4824653,4657), (4839529,10613), (4854433,4597), (4869281,2341), (4884281,5309)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part10 {m n k : ℕ}
    (hlo : 4884281 ≤ m) (hhi : m < 5522677) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 4884281 5522677 [
    (4899317,11447), (4914391,12601), (4929511,4441), (4944623,4073), (4959587,9649), (4974793,3911), (4990133,5749), (5005433,4567),
    (5020787,11059), (5036261,8123), (5051747,4943), (5067329,11311), (5082929,2969), (5098573,2777), (5114309,3037), (5130079,3251),
    (5145773,2971), (5161609,4217), (5177467,13697), (5193443,9241), (5209471,8269), (5225509,6311), (5241617,3947), (5257789,4517),
    (5273981,7127), (5290217,3323), (5306419,7559), (5322763,9539), (5339107,6311), (5355563,7459), (5372063,3413), (5388623,7109),
    (5405251,7207), (5421893,2333), (5438599,4337), (5455369,4457), (5472193,2591), (5488843,9431), (5505781,13109), (5522677,6869)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part11 {m n k : ℕ}
    (hlo : 5522677 ≤ m) (hhi : m < 6243817) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 5522677 6243817 [
    (5539577,3191), (5556643,10177), (5573677,14983), (5590873,11093), (5608037,3779), (5625247,2939), (5642597,8447), (5660003,8017),
    (5677289,3677), (5694673,4091), (5712209,9649), (5729747,7039), (5747419,3847), (5765083,14341), (5782697,4787), (5800481,5179),
    (5818321,8081), (5836087,3643), (5854091,2801), (5872127,3181), (5890051,4363), (5908093,4357), (5926307,4787), (5944573,2707),
    (5962909,10141), (5981179,8377), (5999603,4243), (6018107,4139), (6036607,12421), (6055223,3259), (6073657,11003), (6092363,7673),
    (6110981,5009), (6129659,3593), (6148507,11261), (6167461,7907), (6186493,13219), (6205531,3391), (6224639,8389), (6243817,8971)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part12 {m n k : ℕ}
    (hlo : 6243817 ≤ m) (hhi : m < 7060073) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 6243817 7060073 [
    (6263039,8009), (6282347,2753), (6301703,2953), (6321037,2647), (6340423,5651), (6359957,3449), (6379537,4583), (6399059,5683),
    (6418757,5227), (6438557,6679), (6458341,15377), (6478193,8263), (6498181,2777), (6518173,3001), (6538171,4637), (6558337,5693),
    (6578309,3181), (6598517,4219), (6618853,3469), (6639263,4889), (6659677,6379), (6680227,3001), (6700741,3851), (6721343,12401),
    (6742067,2939), (6762797,15511), (6783613,3023), (6804517,4139), (6825437,7517), (6846473,3673), (6867599,5657), (6888793,15107),
    (6909949,7109), (6931147,4111), (6952511,2909), (6973919,8443), (6995399,6637), (7016981,3617), (7038463,7873), (7060073,11171)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part13 {m n k : ℕ}
    (hlo : 7060073 ≤ m) (hhi : m < 7983259) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 7060073 7983259 [
    (7081847,3779), (7103699,5231), (7125617,10357), (7147537,13537), (7169471,9311), (7191533,9413), (7213699,14843), (7235749,15461),
    (7258081,15121), (7280461,3677), (7302739,10771), (7325209,3083), (7347709,3851), (7370323,9377), (7392871,9127), (7415663,10271),
    (7438513,4999), (7461247,4159), (7484159,3121), (7507231,8629), (7530307,4373), (7553467,3253), (7576753,6863), (7599989,3259),
    (7623437,12791), (7646959,3511), (7670539,5261), (7694209,6679), (7717951,5717), (7741717,9629), (7765567,4007), (7789469,6029),
    (7813453,15881), (7837541,13513), (7861673,10799), (7885819,3877), (7910107,9623), (7934477,9491), (7958861,4373), (7983259,7691)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part14 {m n k : ℕ}
    (hlo : 7983259 ≤ m) (hhi : m < 9027167) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 7983259 9027167 [
    (8007851,9421), (8032513,10459), (8057143,5393), (8081803,7877), (8106697,2887), (8131693,3917), (8156669,9227), (8181781,7177),
    (8207027,4027), (8232337,8167), (8257703,5557), (8283101,11833), (8308583,3203), (8334187,3253), (8359831,3203), (8385383,3491),
    (8411171,3673), (8436977,3539), (8462989,3407), (8489003,5059), (8514901,9461), (8541011,4937), (8567243,13513), (8593423,4327),
    (8619937,6907), (8646497,5749), (8673157,8923), (8699923,6277), (8726761,3463), (8753659,12911), (8780677,3677), (8807749,3803),
    (8834933,5101), (8862137,10163), (8889479,6451), (8916899,9547), (8944357,5869), (8971913,12601), (8999429,3499), (9027167,12503)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part15 {m n k : ℕ}
    (hlo : 9027167 ≤ m) (hhi : m < 10208431) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 9027167 10208431 [
    (9055027,11699), (9082903,4931), (9110837,3041), (9138947,10177), (9167027,10163), (9195289,7229), (9223519,9431), (9251971,3389),
    (9280507,15017), (9309119,7307), (9337733,14869), (9366527,11621), (9395357,4457), (9424321,9817), (9453401,4297), (9482573,3533),
    (9511639,15391), (9540991,11779), (9570391,5407), (9599911,4507), (9629413,3631), (9659123,6553), (9688927,4007), (9718831,9817),
    (9748777,6659), (9778753,5659), (9808891,3593), (9838931,4663), (9869263,9733), (9899663,4801), (9930197,4457), (9960773,5449),
    (9991489,4003), (10022191,9029), (10052963,8563), (10083937,4567), (10114913,8543), (10146077,7853), (10177303,12203), (10208431,4201)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part16 {m n k : ℕ}
    (hlo : 10208431 ≤ m) (hhi : m < 11543993) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 10208431 11543993 [
    (10239869,4057), (10271389,4729), (10302979,12911), (10334767,3581), (10366567,14519), (10398419,6761), (10430513,10687), (10462643,4021),
    (10494863,3767), (10527229,9433), (10559657,5477), (10591957,9491), (10624633,9419), (10657403,6397), (10689979,4421), (10722889,4513),
    (10755779,7297), (10788971,6619), (10822271,4211), (10855633,9833), (10889119,8287), (10922707,12911), (10956067,15091), (10989817,4201),
    (11023717,3631), (11057707,5077), (11091481,5437), (11125687,12967), (11159959,11411), (11194361,4177), (11228869,4951), (11263493,4639),
    (11298101,10271), (11332817,3389), (11367677,14281), (11402737,12503), (11437901,4973), (11473087,3433), (11508493,8963), (11543993,5749)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part17 {m n k : ℕ}
    (hlo : 11543993 ≤ m) (hhi : m < 13054981) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 11543993 13054981 [
    (11579609,3539), (11615347,11321), (11651141,4447), (11686901,6151), (11722783,4663), (11758937,3559), (11795183,5233), (11831483,5113),
    (11867941,9419), (11904553,15031), (11941183,6701), (11977883,3769), (12014843,12809), (12051883,4211), (12088991,6679), (12126223,4133),
    (12163609,6257), (12201151,6257), (12238607,6101), (12276233,6701), (12314083,4339), (12352009,11969), (12389981,4729), (12428191,8123),
    (12466469,9473), (12504851,13163), (12543397,9769), (12581963,8467), (12620677,14813), (12659623,15401), (12698687,6343), (12737827,9967),
    (12776989,4111), (12816163,10627), (12855677,7321), (12895327,5641), (12935051,4241), (12974839,9281), (13014821,7151), (13054981,12799)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part18 {m n k : ℕ}
    (hlo : 13054981 ≤ m) (hhi : m < 14762057) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 13054981 14762057 [
    (13095191,9421), (13135301,5711), (13175633,4931), (13216249,9661), (13256959,15451), (13297831,4871), (13338757,13723), (13379893,6229),
    (13421131,6301), (13462531,8467), (13503859,4861), (13545437,5077), (13587229,6397), (13629103,9749), (13670911,4603), (13713097,12157),
    (13755389,14759), (13797577,14741), (13840153,13411), (13882867,10193), (13925701,15473), (13968653,13913), (14011429,5927), (14054231,4027),
    (14097371,5443), (14140823,10729), (14184437,7561), (14228161,14821), (14272039,8009), (14316013,8461), (14359729,13007), (14403889,4349),
    (14448337,6143), (14492447,4733), (14537021,6793), (14581843,7127), (14626753,10883), (14671693,6469), (14716753,3881), (14762057,5821)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part19 {m n k : ℕ}
    (hlo : 14762057 ≤ m) (hhi : m < 16693223) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 14762057 16693223 [
    (14807549,14293), (14853211,5563), (14898617,4691), (14944231,7907), (14990263,5851), (15036103,11443), (15082489,4457), (15128791,4993),
    (15175427,13721), (15221963,5153), (15268577,4919), (15315533,7321), (15362783,4357), (15410119,5147), (15457591,10103), (15505271,4547),
    (15552973,16001), (15600961,5417), (15648977,8219), (15697183,8929), (15745571,4027), (15793699,14543), (15842297,12149), (15891143,7243),
    (15940187,10903), (15989321,6553), (16038571,12433), (16087969,4297), (16137557,5519), (16187359,4157), (16237237,4993), (16287319,11171),
    (16337413,4987), (16387807,4261), (16438349,7001), (16488947,5843), (16539839,6829), (16590887,5647), (16641913,5827), (16693223,13103)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part20 {m n k : ℕ}
    (hlo : 16693223 ≤ m) (hhi : m < 18878581) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 16693223 18878581 [
    (16744291,10531), (16795661,7057), (16847449,9887), (16899283,6301), (16951433,14221), (17003611,14533), (17056057,10607), (17108671,9349),
    (17161387,6047), (17214229,8389), (17267309,6863), (17320601,7873), (17374033,9281), (17427349,4793), (17481077,10093), (17534887,9337),
    (17588833,9643), (17643019,6791), (17697469,7411), (17751983,15383), (17806727,11887), (17861489,7393), (17916611,4513), (17971883,6043),
    (18027271,6907), (18082723,10501), (18138451,10993), (18194431,7307), (18250499,12907), (18306583,10631), (18363047,6857), (18419657,13309),
    (18476477,11519), (18533327,7927), (18590459,5471), (18647789,10069), (18705149,5521), (18762833,6271), (18820573,15227), (18878581,14983)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part21 {m n k : ℕ}
    (hlo : 18878581 ≤ m) (hhi : m < 21350551) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 18878581 21350551 [
    (18936821,5881), (18995233,6823), (19053761,5413), (19112407,10177), (19171367,4729), (19230427,7577), (19289681,5881), (19348937,7307),
    (19408019,6829), (19467719,4673), (19527793,5573), (19588027,12703), (19648207,7853), (19708847,15091), (19769621,5849), (19830521,13399),
    (19891687,5077), (19953041,13127), (20014481,5323), (20076247,5779), (20137963,15187), (20200109,11717), (20262409,12601), (20324921,6599),
    (20387651,5743), (20450467,6277), (20513513,9257), (20576771,13627), (20640247,13597), (20703937,9803), (20767673,9173), (20831621,7951),
    (20895781,6571), (20960189,15101), (21024587,12097), (21089359,8429), (21154339,12637), (21219529,7307), (21285007,5483), (21350551,10949)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part22 {m n k : ℕ}
    (hlo : 21350551 ≤ m) (hhi : m < 24144499) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 21350551 24144499 [
    (21416387,12917), (21482267,4889), (21548173,5737), (21614393,10273), (21680947,6373), (21747277,12853), (21814321,8263), (21881491,10273),
    (21948973,6329), (22016647,9337), (22084451,5591), (22152511,5237), (22220741,10193), (22289191,9649), (22357859,10949), (22426861,12889),
    (22495873,8369), (22565267,5783), (22634863,6277), (22704481,15767), (22774421,7253), (22844189,8147), (22914539,11423), (22985239,13633),
    (23056147,11971), (23127211,8861), (23198551,5333), (23269847,10091), (23341609,12007), (23413433,13487), (23485411,6691), (23557381,5099),
    (23629961,5849), (23702801,5387), (23775953,13633), (23849179,12539), (23922617,5237), (23996327,5749), (24070307,6131), (24144499,5179)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part23 {m n k : ℕ}
    (hlo : 24144499 ≤ m) (hhi : m < 27304663) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 24144499 27304663 [
    (24219007,12269), (24293623,6737), (24368447,13523), (24443219,10883), (24518603,10651), (24594263,5507), (24669919,15061), (24746023,8539),
    (24822253,7577), (24898807,10723), (24975143,15629), (25052177,9973), (25129453,11699), (25206931,13337), (25284673,6271), (25362289,8387),
    (25440529,6709), (25518947,14549), (25597577,11807), (25676447,5881), (25755533,6577), (25834909,10301), (25914521,6679), (25994417,10091),
    (26074523,6983), (26154181,11177), (26234861,9437), (26315759,13523), (26396933,7013), (26477743,13921), (26559209,5939), (26641163,10099),
    (26723369,7823), (26805619,11197), (26888263,9679), (26971097,8243), (27054229,15131), (27137651,14669), (27221221,11633), (27304663,8443)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part24 {m n k : ℕ}
    (hlo : 27304663 ≤ m) (hhi : m < 30881681) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 27304663 30881681 [
    (27388859,8543), (27473153,15331), (27557941,6469), (27642991,5869), (27728303,8287), (27813859,8147), (27899699,15727), (27985807,13759),
    (28072147,6599), (28158721,7333), (28245509,8707), (28332677,11261), (28420081,9109), (28507639,8623), (28595407,7019), (28683541,8387),
    (28771957,15671), (28860551,7907), (28949581,14621), (29038861,5563), (29128481,10709), (29217919,9311), (29307581,15107), (29398001,14699),
    (29488651,6779), (29579647,13217), (29670863,10099), (29762353,7127), (29854129,9283), (29946263,6599), (30038663,8999), (30131317,13721),
    (30224237,16111), (30317237,9277), (30410333,9539), (30503989,7919), (30598133,13883), (30692537,14813), (30786919,9811), (30881681,10433)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part25 {m n k : ℕ}
    (hlo : 30881681 ≤ m) (hhi : m < 34926733) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 30881681 34926733 [
    (30976969,10667), (31072567,6217), (31168453,7001), (31264553,12251), (31360997,10357), (31457717,12269), (31554631,6151), (31651849,7451),
    (31749467,13913), (31847369,9323), (31945369,14627), (32043449,12101), (32142239,5701), (32241283,8543), (32340569,10723), (32440351,9403),
    (32540273,5861), (32640583,13499), (32741209,14669), (32841917,6917), (32943089,12329), (33044657,7621), (33146251,8839), (33248513,11807),
    (33351001,11117), (33453919,11689), (33557143,11119), (33660499,7039), (33763823,11353), (33868001,8467), (33972479,7573), (34076989,7823),
    (34182149,8537), (34287559,7549), (34393199,11321), (34499189,8599), (34605643,11699), (34712369,7507), (34819327,6301), (34926733,11689)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part26 {m n k : ℕ}
    (hlo : 34926733 ≤ m) (hhi : m < 39502369) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 34926733 39502369 [
    (35034163,9433), (35142241,10459), (35250647,7879), (35359397,8761), (35468399,13997), (35577793,6863), (35687461,7529), (35797511,12473),
    (35907919,6967), (36018611,13291), (36129661,12289), (36241003,6689), (36352411,6151), (36464569,9437), (36576913,6991), (36689797,7127),
    (36803027,7411), (36916553,14557), (37030417,12647), (37144661,15607), (37259039,8677), (37374013,6143), (37489043,8111), (37604659,9839),
    (37720469,7673), (37836769,9613), (37953217,9413), (38069909,13577), (38187343,11593), (38304991,11503), (38423197,8969), (38541779,9679),
    (38660387,14633), (38779483,7759), (38899169,15787), (39019129,16097), (39139367,9949), (39260147,9433), (39381269,14629), (39502369,7219)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_pock_part27 {m n k : ℕ}
    (hlo : 39502369 ≤ m) (hhi : m < 42531169) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  close_pock_chunk 39502369 42531169 [
    (39624103,6691), (39746363,12491), (39868991,9337), (39991753,10891), (40115143,10463), (40238843,16057), (40362937,8537), (40487453,7459),
    (40612189,7247), (40737271,11411), (40862533,7109), (40988573,10663), (41115059,14207), (41241929,8093), (41368843,8297), (41496401,9431),
    (41624291,9613), (41752649,12637), (41881381,11443), (42010481,11173), (42140047,13177), (42269951,13859), (42400411,8363), (42531169,15277)
  ]
    hlo hhi hm324 hnm (by decide) (by decide)

private lemma close_1622749_to_42531169 {m n k : ℕ}
    (hlo : 1622749 ≤ m) (hhi : m < 42531169) (hm324 : m < 324 * k) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases h_7983259 : m < 7983259
  ·
    by_cases h_3379939 : m < 3379939
    ·
      by_cases h_2341301 : m < 2341301
      ·
        by_cases h_1833427 : m < 1833427
        ·
          exact close_pock_part1 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_2071471 : m < 2071471
          ·
            exact close_pock_part2 (by omega) (by omega) hm324 hnm
          ·
            exact close_pock_part3 (by omega) (by omega) hm324 hnm
      ·
        by_cases h_2646269 : m < 2646269
        ·
          exact close_pock_part4 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_2990707 : m < 2990707
          ·
            exact close_pock_part5 (by omega) (by omega) hm324 hnm
          ·
            exact close_pock_part6 (by omega) (by omega) hm324 hnm
    ·
      by_cases h_4884281 : m < 4884281
      ·
        by_cases h_3821513 : m < 3821513
        ·
          exact close_pock_part7 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_4320097 : m < 4320097
          ·
            exact close_pock_part8 (by omega) (by omega) hm324 hnm
          ·
            exact close_pock_part9 (by omega) (by omega) hm324 hnm
      ·
        by_cases h_6243817 : m < 6243817
        ·
          by_cases h_5522677 : m < 5522677
          ·
            exact close_pock_part10 (by omega) (by omega) hm324 hnm
          ·
            exact close_pock_part11 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_7060073 : m < 7060073
          ·
            exact close_pock_part12 (by omega) (by omega) hm324 hnm
          ·
            exact close_pock_part13 (by omega) (by omega) hm324 hnm
  ·
    by_cases h_18878581 : m < 18878581
    ·
      by_cases h_11543993 : m < 11543993
      ·
        by_cases h_9027167 : m < 9027167
        ·
          exact close_pock_part14 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_10208431 : m < 10208431
          ·
            exact close_pock_part15 (by omega) (by omega) hm324 hnm
          ·
            exact close_pock_part16 (by omega) (by omega) hm324 hnm
      ·
        by_cases h_14762057 : m < 14762057
        ·
          by_cases h_13054981 : m < 13054981
          ·
            exact close_pock_part17 (by omega) (by omega) hm324 hnm
          ·
            exact close_pock_part18 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_16693223 : m < 16693223
          ·
            exact close_pock_part19 (by omega) (by omega) hm324 hnm
          ·
            exact close_pock_part20 (by omega) (by omega) hm324 hnm
    ·
      by_cases h_27304663 : m < 27304663
      ·
        by_cases h_21350551 : m < 21350551
        ·
          exact close_pock_part21 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_24144499 : m < 24144499
          ·
            exact close_pock_part22 (by omega) (by omega) hm324 hnm
          ·
            exact close_pock_part23 (by omega) (by omega) hm324 hnm
      ·
        by_cases h_34926733 : m < 34926733
        ·
          by_cases h_30881681 : m < 30881681
          ·
            exact close_pock_part24 (by omega) (by omega) hm324 hnm
          ·
            exact close_pock_part25 (by omega) (by omega) hm324 hnm
        ·
          by_cases h_39502369 : m < 39502369
          ·
            exact close_pock_part26 (by omega) (by omega) hm324 hnm
          ·
            exact close_pock_part27 (by omega) (by omega) hm324 hnm

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H2_Proof

-- =============================================================================
-- SECTION 6: SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H2
  intro k m n hk29 hk131072 hnm hm324
  have hm29 : 29 ≤ m := by omega
  have hm_hi : m < 42531169 := by omega
  by_cases hm_low : m < 10009
  · exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H2_Proof.close_lt_10009 hm29 hm_low hk29 hm324 hnm
  · by_cases hm_mid : m < 1622749
    · exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H2_Proof.close_10009_to_1622749 (by omega) hm_mid hm324 hnm
    · exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H2_Proof.close_1622749_to_42531169 (by omega) hm_hi hm324 hnm
