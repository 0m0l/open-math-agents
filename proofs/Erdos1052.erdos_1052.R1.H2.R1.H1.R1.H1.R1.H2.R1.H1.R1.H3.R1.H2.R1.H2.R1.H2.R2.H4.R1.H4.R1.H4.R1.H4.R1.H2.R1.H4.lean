import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1
-- Credit: @quenzburn
-- Structure adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H2 (credit there: @ReSparkOS, PR #59289); new forced-prime chain for d = 1784.
-- The class is empty, so A = 0 works: a is an odd multiple of 1784, so 1 + 2^1784 divides 1 + 2^a, a factor of 2 * n.
-- Chain (as in the merged proof of the sibling step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4):
-- 784961 | 1 + 2^1784, 43609 | 784961 + 1,
-- and 7^2 | 43609 + 1, so 7^2 | n, while 7 is not the repeated prime 3.
-- The product formula for the unitary divisor sum comes from the imported reduction R1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H4 := by
  use 0
  intro n h s c
  have k (q) (d : q ∣ n) (a : q.Prime) : 1 + q ^ n.factorization q ∣ 2 * n :=
    (Finset.dvd_prod_of_mem _ (a.mem_primeFactors d h.2.ne')).trans (R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h).dvd
  have o (q r) (d : q ∣ n) (a : q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ r ∣ 1 + q ∧ Nat.Coprime r 2) : r ∣ n := by
    have := (a.1.pow_dvd_iff_le_factorization h.2.ne').not.mp fun e => a.2.2.1 ((s q).mp ⟨a.1, a.2.1, e⟩)
    have := a.1.factorization_pos_of_dvd h.2.ne' d
    exact a.2.2.2.2.dvd_of_dvd_mul_left (a.2.2.2.1.trans (by simpa [show n.factorization q = 1 by omega] using k q d a.1))
  exact absurd ((s 7).mp ⟨by norm_num, by norm_num, o 43609 _ (o _ _ (Nat.Coprime.dvd_of_dvd_mul_left (m := 2) (by norm_num) ((by norm_num : 784961 ∣ 1 + (2 ^ 8) ^ 223).trans (by
    rw [← pow_mul]
    exact (R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (Nat.factorization_def n Nat.prime_two ▸ c)).trans (k 2 (dvd_of_one_le_padicValNat (by omega)) Nat.prime_two)))) (by norm_num)) (by norm_num)⟩) (by norm_num)
