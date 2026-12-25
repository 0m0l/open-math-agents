import OMAStatements.S_mo_311351
import Mathlib

/-- Freshman's dream in characteristic p for the polynomial ring, and in a domain (a-1)^(p^n) = a^(p^n) - 1 = 0 forces a = 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_311351.main := by
  intro R _ p _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_pow_char, one_pow]
  · intro n
    rw [sub_pow_char_pow, one_pow]
  · intro _ n a ha
    have h : (a - 1) ^ (p ^ n) = 0 := by
      rw [sub_pow_char_pow, one_pow, ha, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos (Fact.out : p.Prime).pos n).ne' |>.1 h)
