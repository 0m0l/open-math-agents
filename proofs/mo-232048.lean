import OMAStatements.S_mo_232048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h : PowerSeries.X ^ 2 = y ^ 3 := sub_eq_zero.mp hy
  have h2 := congrArg PowerSeries.order h
  rw [PowerSeries.order_pow, PowerSeries.order_pow, PowerSeries.order_X] at h2
  generalize y.order = o at h2
  induction o using ENat.recTopCoe with
  | top => simp at h2
  | coe m =>
    simp only [nsmul_eq_mul] at h2
    norm_cast at h2
    omega
