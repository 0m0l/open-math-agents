import OMAStatements.S_mo_115039
import Mathlib
-- Credit: @pankajarm

open PowerSeries

theorem OMA.S_mo_115039.solution_aux (m : ℕ) (hm : 2 ≤ m) (hm0 : m ≠ 0) (u : PowerSeries ℝ)
    (h : expand m hm0 u = X ^ m * (1 + u)) : False := by
  have c0 := congrArg (coeff 0) h
  have c1 := congrArg (coeff m) h
  have c2 := congrArg (coeff (m + 1)) h
  rw [coeff_X_pow_mul'] at c0 c1 c2
  rw [coeff_expand] at c0 c1 c2
  have hnd : ¬ m ∣ m + 1 := by
    intro hd
    have : m ∣ 1 := (Nat.dvd_add_right (dvd_refl m)).mp hd
    have := Nat.le_of_dvd one_pos this
    omega
  have hm' : ¬ m ≤ 0 := by omega
  simp only [dvd_refl, if_true, Nat.div_self (by omega : 0 < m), le_refl, Nat.sub_self,
    hnd, if_false, dvd_zero, Nat.zero_div] at c0 c1 c2
  simp only [show m + 1 - m = 1 by omega, (by omega : m ≤ m + 1), if_true, map_add] at c2
  simp only [map_add, coeff_zero_eq_constantCoeff, map_one, hm', if_false] at c1 c0
  rw [c0] at c1
  simp at c2
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_115039.main := by
  intro m hm ⟨u, hu⟩
  exact OMA.S_mo_115039.solution_aux m hm _ u hu
