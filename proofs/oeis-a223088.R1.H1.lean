import OMAReductions.R_oeis_a223088_R1
import Mathlib

/-! Finite half: the first 300 iterates of A006368 starting at 82 are computed by `decide +kernel`
and none of them (after the start) equals 82. -/

namespace A223088R1H1

open OMA.S_oeis_a223088

def ok (n : ℕ) : Bool := decide (n < 2) || !(f^[n - 1] 82 == 82)

set_option maxHeartbeats 0 in
theorem hall : (List.range 301).all ok = true := by decide +kernel

end A223088R1H1

open A223088R1H1 OMA.S_oeis_a223088 in
theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  intro n h300 h2
  have h := List.all_eq_true.mp hall n (List.mem_range.mpr (by omega))
  simp only [ok, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  rcases h with h | h
  · omega
  · unfold a
    simpa using h
