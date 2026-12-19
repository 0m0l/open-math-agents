import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2
open Finset Nat

/-!
# Step Erdos396.erdos_396.R2.H2.R2.H1

Kummer: `v_p (centralBinom n)` counts the indices `i ≥ 1` (below any bound past `log_p (2n)`) with
`p ^ i ≤ n % p ^ i + n % p ^ i`. The hypothesis says exactly that `i = j` is such an index, so the
valuation is positive and `p ∣ centralBinom n`.
-/

-- Step Erdos396.erdos_396.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2.H1 := by
  intro n p j hp hj hc
  rw [hp.dvd_iff_one_le_factorization (centralBinom_pos n).ne',
    centralBinom, two_mul,
    factorization_choose' hp (b := j + log p (n + n) + 1) (by omega)]
  exact card_pos.mpr ⟨j, by simp only [mem_filter, mem_Ico]; omega⟩
