import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R1
open Nat Finset

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1.R1
-- Credit: @weed1231
-- Kummer's theorem (Mathlib: factorization_choose') counts the positions j at which
-- p ^ j ≤ n % p ^ j + n % p ^ j, and at each such position the quotient difference is at least 1.
-- Adapted from our own proof of Erdos396.erdos_396.R3.H2.R3.H2.R1.H1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R1.H1 := by
  intro p n hp
  have hs : Finset.Icc 1 (log p (2 * n)) = Finset.Ico 1 (log p (2 * n) + 1) := by grind
  have hfac : (centralBinom n).factorization p =
      ((Finset.Ico 1 (log p (2 * n) + 1)).filter
        fun i => p ^ i ≤ n % p ^ i + n % p ^ i).card := by
    rw [centralBinom_eq_two_mul_choose, two_mul]
    exact factorization_choose' hp (lt_succ_self _)
  rw [hfac, hs, card_filter]
  apply sum_le_sum
  intro j _
  split_ifs with hc
  · have hq : 0 < p ^ j := pow_pos hp.pos j
    have hdm := div_add_mod n (p ^ j)
    have hmul : (2 * (n / p ^ j) + 1) * p ^ j ≤ 2 * n := by nlinarith
    have hdiv := (le_div_iff_mul_le hq).mpr hmul
    omega
  · exact zero_le _
