import OMAStatements.S_mo_479926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479926.main := by
  intro K _ q hq h2 m
  have hd : q - q⁻¹ ≠ 0 := by
    intro h
    apply h2
    have h3 : q = q⁻¹ := sub_eq_zero.mp h
    calc q ^ 2 = q * q := pow_two q
      _ = q * q⁻¹ := congrArg (fun x => q * x) h3
      _ = 1 := mul_inv_cancel₀ hq
  have hm : q ^ m ≠ 0 := pow_ne_zero m hq
  rw [div_eq_zero_iff, or_iff_left hd, orderOf_dvd_iff_pow_eq_one, sub_eq_zero, inv_pow,
    ← pow_mul, mul_comm 2 m, pow_mul, pow_two]
  constructor
  · intro h
    calc q ^ m * q ^ m = q ^ m * (q ^ m)⁻¹ := congrArg (fun x => q ^ m * x) h
      _ = 1 := mul_inv_cancel₀ hm
  · intro h
    exact eq_inv_of_mul_eq_one_left h
