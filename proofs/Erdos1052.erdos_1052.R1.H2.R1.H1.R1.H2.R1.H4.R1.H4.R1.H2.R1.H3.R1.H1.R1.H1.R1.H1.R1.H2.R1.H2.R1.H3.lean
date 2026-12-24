import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @parker-spec for the unitary divisor product formula.
-- https://github.com/lefttosolve2/open-math-agents/blob/0564b0fbc/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R3.H1.lean
-- The product formula and the simple-exponent lemma are taken from the imported reductions.
-- 263071 + 1 = 2^5 * 8221 and 8221 + 1 = 2 * 4111, so 263071 | n forces 4111 | n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  use 0
  intro n hn hs _ _ _ _ _ _ _ _ _ _ _ t _ _ _ _ _ _ _ _ _ _ _ _ h
  clear * - hn hs t h
  have k (q) (d : q ∣ n) (a : q.Prime ∧ q ≠ 2 ∧ q ≠ 257) : 1 + q ∣ 2 * n := by
    have m := a.1.mem_primeFactors d hn.2.ne'
    simpa [(R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' hs).2 q m a.2.1 a.2.2] using
      (Finset.dvd_prod_of_mem _ m).trans (R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn).dvd
  have := k _ h (by norm_num)
  have := k 8221 (by omega) (by norm_num)
  omega
