import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3
import Mathlib
open Finset Nat

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R3
-- Credit: @futurum-dev

/-! Kummer: the p-adic valuation of C(2n, n) is the number of carry positions j in [1, log_p(2n)],
and the positions counted in the statement are carry positions. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3.H3 := by
  intro p n hp
  have key := factorization_choose' (p := p) (n := n) (k := n)
    (b := log p (n + n) + 1) hp (by omega)
  rw [centralBinom_eq_two_mul_choose, show 2 * n = n + n from two_mul n, key]
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_Icc, mem_Ico] at hj ⊢
  refine ⟨⟨hj.1.1, by omega⟩, by omega⟩
