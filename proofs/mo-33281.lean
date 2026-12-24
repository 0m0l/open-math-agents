import OMAStatements.S_mo_33281
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_33281.main := by
  intro x y
  constructor
  · intro h
    have h1 : (y - x^2) * (y + x^2) = 1 := by linear_combination h
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨a, b⟩ | ⟨a, b⟩
    · have h2 : x^2 = 0 := by omega
      have hx : x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      exact ⟨hx, Or.inl (by omega)⟩
    · have h2 : x^2 = 0 := by omega
      have hx : x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      exact ⟨hx, Or.inr (by omega)⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num
