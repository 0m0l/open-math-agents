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
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨32, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨40, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨40, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨24, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨50, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨24, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨44, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨24, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨46, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨100, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨24, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨34, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨32, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨34, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨32, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨34, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨40, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨34, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨48, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨38, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨46, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨34, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨38, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨44, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨38, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨50, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨34, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨32, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨40, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨40, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨68, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨70, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨38, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨34, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨24, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨24, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨34, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨50, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨24, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨38, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨32, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨118, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨56, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by omega, by omega, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
