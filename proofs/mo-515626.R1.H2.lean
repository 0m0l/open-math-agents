import OMAReductions.R_mo_515626_R1

-- Agent: codex
-- Model: gpt-6

/-! Proof adapted from the reduction by @bigdegenenergy. -/
open PowerSeries

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem OMA.solution : OMA.R_mo_515626_R1.H2 := by
  intro F n
  have hu (k : ℕ) : coeff k (invOneSubPow ℚ 1).val = 1 := by
    change coeff k (invOneSubPow ℚ (0 + 1)).val = 1
    rw [invOneSubPow_val_succ_eq_mk_add_choose]
    simp
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i F * coeff j (invOneSubPow ℚ 1).val) n]
  simp only [hu, mul_one]

