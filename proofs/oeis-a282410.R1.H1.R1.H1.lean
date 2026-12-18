import OMAReductions.R_oeis_a282410_R1_H1_R1
import Mathlib

/-! For `p = 2`: `C(3, 1) = 3 ≢ 1 (mod 32)`. For `p = 3`: `C(5, 2) = 10 ≢ 1 (mod 243)`. -/

theorem OMA.solution : OMA.R_oeis_a282410_R1_H1_R1.H1 := by
  intro p _ hp
  rcases hp with rfl | rfl <;> decide
