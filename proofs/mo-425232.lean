import OMAStatements.S_mo_425232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425232.main := by
  intro n α c₁ c₂ r hr
  have hpow := Real.hasDerivAt_rpow_const (p := 2 - n - α) (Or.inl hr.ne')
  rw [((hpow.const_mul c₁).add_const c₂).deriv]
  have h : r ^ (n - 1 + α) * r ^ (2 - n - α - 1) = 1 := by
    rw [← Real.rpow_add hr, show n - 1 + α + (2 - n - α - 1) = 0 by ring, Real.rpow_zero]
  calc
    _ = (c₁ * (2 - n - α)) * (r ^ (n - 1 + α) * r ^ (2 - n - α - 1)) := by ring
    _ = _ := by rw [h, mul_one]
