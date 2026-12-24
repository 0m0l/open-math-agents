import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1
-- Credit: @quenzburn
-- Shortened with the forced-prime chain of the twin proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3 (credit there: @ReSparkOS).
-- The class is empty, so A = 0 works: a is an odd multiple of 1688, so 1 + 2^1688 divides 1 + 2^a.
-- Forced simple primes of n: 94529 | 2^1688+1; 137 | 94529+1.
-- Contradiction: 23 divides both 94529+1 and 137+1.
-- 2^1688 is written as (2^200)^8 * 2^88 so that no exponent exceeds the exponentiation threshold of Lean.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.prime_three.mem_primeFactors
    (Nat.dvd_of_pow_dvd (by omega) ((hiff 3).2 rfl).2.2) h.2.ne') (by omega) fun r hr hr2 hr3 => by
    obtain ⟨p, d, n0⟩ := Nat.mem_primeFactors.1 hr
    have := p.factorization_pos_of_dvd n0 d
    have := mt (p.pow_dvd_iff_le_factorization n0).2 fun h => hr3 ((hiff r).1 ⟨p, hr2, h⟩)
    omega
  rw [n.factorization_def Nat.prime_two] at E
  obtain ⟨S1, S2, S3, -⟩ := facts hP prime_dvd_three_pow E
  refine (fun g => absurd (S3 23 ?_ ?_ ?_ _ g 137 (S1 137 ?_ ?_ ?_ _ g ?_) ?_ ?_) ?_) (S2 94529 ?_ ?_ ?_ (by
    rw [add_comm]
    exact dvd_trans (by rw [pow_add, pow_mul]; norm_num)
      (one_add_pow_dvd_of_odd_mul (e0 := 200 * 8 + 88) hcls))) <;> norm_num
