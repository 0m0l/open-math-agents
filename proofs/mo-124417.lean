import OMAStatements.S_mo_124417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples 1, AddSubgroup.mem_zmultiples 1, ?_⟩
  rintro ⟨n, hn⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  have h : ((2 * n : ℤ) : ℚ) = 1 := by
    push_cast
    linarith
  have h2 : 2 * n = 1 := by exact_mod_cast h
  omega
