-- Credit: @MBimrose
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Independent short proof of the E1052 H1 class
The explicit simple prime `13` and the prime divisor `670297921` of `2^668 + 1` are both in the
simple-prime set, while `7` divides both `p + 1` terms. The balance-equation uniqueness fact therefore
identifies the two distinct primes, a contradiction.
-/

-- Builds on proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H2.lean (lefttosolve main).
-- Mathematical-idea credit: open PR #95645's forced-prime approach. The formal proof below is
-- independently written and uses a new short collision with the explicit hypothesis 13 | n;
-- no PR helper, proof text, or four-prime chain is restored.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

set_option maxRecDepth 100000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff => ?_⟩
  intro hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7 hh8 hh9 hh10 hh11 hh12 hh13 hh14 hh15 hh16
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hle : n.factorization r ≤ 1 := by
      by_contra hle
      have htwo : 2 ≤ n.factorization r := by omega
      have hrsq : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn0).mpr htwo
      exact hr3 ((hiff r).mp ⟨hrp, hr2, hrsq⟩)
    omega
  have h3sq : 3 ^ 2 ∣ n := ((hiff 3).mpr (by norm_num)).2.2
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans h3sq
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (e := n.factorization 3) Nat.prime_three
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have h13n : 13 ∣ n := hh11 13 (by norm_num)
  have h13pf : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h13n, hn0⟩
  have h13P : 13 ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) := by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨by norm_num, h13pf⟩, by norm_num⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hD : n.factorization 2 % (2 * 668) = 668 := by
    rw [ha]
    norm_num at hh4 ⊢
    omega
  have hbig668 : 670297921 ∣ 2 ^ 668 + 1 := by
    rw [show (2 : ℕ) ^ 668 = (2 ^ 200) ^ 3 * 2 ^ 68 by rw [← pow_mul, ← pow_add]]
    norm_num
  have hbig : 670297921 ∣ 2 ^ n.factorization 2 + 1 :=
    hbig668.trans (two_pow_add_one_dvd_of_odd_mul (d := 668) hD)
  have hbigP := S2 670297921 (by norm_num) (by norm_num) (by norm_num) hbig
  have heq : 13 = 670297921 :=
    S3 7 (by norm_num) (by norm_num) (by norm_num) 13 h13P 670297921 hbigP
      (by norm_num) (by norm_num)
  norm_num at heq