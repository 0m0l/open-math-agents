import OMAReductions.R_oeis_a273045_R1_H2_R1
import Mathlib

/-! A finite check: for each `40 < n ≤ 100` the kernel evaluates `Nat.fib n`, its decimal
digits, and sees that they are not in nondecreasing order. -/

theorem OMA.solution : OMA.R_oeis_a273045_R1_H2_R1.H1 := by
  intro n h1 h2
  interval_cases n <;> decide +kernel
