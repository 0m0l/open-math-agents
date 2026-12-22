import OMAReductions.R_oeis_a057368_R1_H2_R1
import Mathlib


/-! Each `n ≤ 3000` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a057368_R1_H2_R1.H1 := by
  intro n h0 h1 h2 hN
  interval_cases n
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨44, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨46, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨100, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨38, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨46, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨38, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨44, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨38, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨68, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨70, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨38, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨38, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨118, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨56, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
