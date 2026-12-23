import OMAReductions.R_oeis_a078444_R2
import Mathlib

/-!
# Step `oeis-a078444.R2.H2`

With `x = √a`, `y = √b`: `(a + b)/2 - √(ab) = (y - x)^2 / 2`, and `0 ≤ y - x < 1`.
-/

theorem OMA.solution : OMA.R_oeis_a078444_R2.H2 := by
  intro a b ha hab h
  have hx := Real.sq_sqrt ha.le
  have hy := Real.sq_sqrt (ha.le.trans hab)
  have hxy : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hx0 := Real.sqrt_nonneg a
  rw [Real.sqrt_mul ha.le, gt_iff_lt]
  nlinarith
