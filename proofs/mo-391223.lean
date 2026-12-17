import OMAStatements.S_mo_391223
import Mathlib

/-!
Disproof. Take p = 3, g = 10, D = 3. Since 10^3 = 1000 = 37 * 27 + 1, the residues of 10^0 and 10^3
modulo 27 are both 1, so any decoder gets the same input (3, 10, 1, 3) for n = 0 and n = 3, yet it
would have to return 0 and 3 modulo 3^2 = 9 respectively.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391223.main) := by
  rintro ⟨dlog, h⟩
  have h0 := h 3 10 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h3 := h 3 10 3 3 (by norm_num) (by norm_num) (by norm_num)
  have e0 : (10 : ℕ) ^ 0 % 3 ^ 3 = 1 := by norm_num
  have e3 : (10 : ℕ) ^ 3 % 3 ^ 3 = 1 := by norm_num
  have e9 : (3 : ℕ) ^ (3 - 1) = 9 := by norm_num
  rw [e0, e9] at h0
  rw [e3, e9] at h3
  omega
