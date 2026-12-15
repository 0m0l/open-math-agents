import OMAStatements.S_oeis_a027174
import Mathlib

open OMA.S_oeis_a027174 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027174.main := by
  have h (j : ℕ) : ((2*(j+1)+4).choose (j+1) : ℚ) = (2*j+6)*(2*j+5)/((j+1)*(j+5)) * (2*j+4).choose j := by
    have a := Nat.add_one_mul_choose_eq (2*j+5) j
    have b := Nat.choose_mul_succ_eq (2*j+4) j
    rw [show 2*j+4+1-j = j+5 by omega] at b
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    qify at a b
    linear_combination -(j+5)*a - (2*j+6)*b
  have b (n : ℕ) : (a n : ℚ) = 2*((2*(n+1)+4).choose (n+1) : ℚ) + (2*n+4).choose n - 4 := by
    simp only [a]
    rw [show 2*(n+1)+4 = 2*n+5+1 by ring, Nat.choose_succ_succ' (2*n+5) n]
    push_cast
    ring
  intro n
  simp only
  qify
  rw [b, b, b, h (n+2), h (n+1), h n]
  push_cast
  field_simp
  ring

