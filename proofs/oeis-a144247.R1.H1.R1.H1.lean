import OMAReductions.R_oeis_a144247_R1_H1_R1
import Mathlib

/-! The odd exponents from 23 through 39. For each one the decimal digits of `11^k - 10` are
expanded and compared with their reverse; none is a palindrome, so the primality and
digit-length hypotheses are not needed. Even exponents are excluded by parity. -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem OMA.solution : OMA.R_oeis_a144247_R1_H1_R1.H1 := by
  intro k hk0 hk1 hodd _ _
  interval_cases k <;> first | (cases hodd; omega) | decide
