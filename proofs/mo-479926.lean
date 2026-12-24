import OMAStatements.S_mo_479926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479926.main := by
  intro K _ q hq h2 m
  have key : ∀ x : K, x ≠ 0 → (x = x⁻¹ ↔ x * x = 1) := by
    intro x hx
    constructor
    · intro h
      calc x * x = x * x⁻¹ := congrArg (fun y => x * y) h
        _ = 1 := mul_inv_cancel₀ hx
    · intro h
      exact eq_inv_of_mul_eq_one_left h
  have hd : q - q⁻¹ ≠ 0 := by
    intro h
    apply h2
    rw [pow_two]
    exact (key q hq).mp (sub_eq_zero.mp h)
  rw [div_eq_zero_iff, or_iff_left hd, sub_eq_zero, inv_pow,
    key _ (pow_ne_zero m hq), orderOf_dvd_iff_pow_eq_one,
    ← mul_pow, ← pow_two]
