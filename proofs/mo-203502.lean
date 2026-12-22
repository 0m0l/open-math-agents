import OMAStatements.S_mo_203502
import Mathlib
open Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203502.main) := by
  intro h
  have h3 := h 2 Nat.prime_two 3 1 (by norm_num) (Nat.prime_three.prime.squarefree)
  have hl : log 2 < 1 := by have := log_two_lt_d9; linarith
  have hl0 : 0 < log 2 := log_pos (by norm_num)
  have hpi := pi_gt_three
  have h6 : 6 < π * 2 / log 2 := by
    rw [lt_div_iff₀ hl0]; nlinarith
  push_cast at h3
  nlinarith
