import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1
import Mathlib
open Nat Finset

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R4.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R4.H1.R1
-- Credit: @weed1231
-- Kummer (factorization_choose): a carry at position j gives a positive valuation.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1.H1 := by
  intro m p j hp hj hc
  have hm := mod_le m (p ^ j)
  have hjl : j ≤ log p (m + m) := le_log_of_pow_le hp.one_lt (by omega)
  have hfac : m.centralBinom.factorization p =
      ((Finset.Ico 1 (log p (m + m) + 1)).filter
        fun i => p ^ i ≤ m % p ^ i + m % p ^ i).card := by
    rw [centralBinom_eq_two_mul_choose, two_mul]
    exact factorization_choose' hp (lt_succ_self _)
  have hpos : 0 < m.centralBinom.factorization p := by
    rw [hfac]
    apply card_pos.mpr
    exact ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, by omega⟩⟩
  exact dvd_of_factorization_pos (ne_of_gt hpos)
