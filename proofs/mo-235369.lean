import OMAStatements.S_mo_235369
import Mathlib

open OMA.S_mo_235369 in
theorem OMA.H_rec (k : ℕ) (x : ℝ) :
    H (k + 2) x = 2 * x * H (k + 1) x - 2 * ((k : ℝ) + 1) * H k x := by
  rw [H]

open OMA.S_mo_235369 in
theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_zero]
    rw [OMA.H_rec 0 x, OMA.H_rec 0 y]
    simp only [H]
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e3x : H (n + 1 + 2) x = 2 * x * H (n + 2) x - 2 * ((n : ℝ) + 2) * H (n + 1) x := by
      rw [OMA.H_rec]; push_cast; ring
    have e3y : H (n + 1 + 2) y = 2 * y * H (n + 2) y - 2 * ((n : ℝ) + 2) * H (n + 1) y := by
      rw [OMA.H_rec]; push_cast; ring
    rw [e3x, e3y, OMA.H_rec n x, OMA.H_rec n y]
    rw [show n + 1 + 1 = n + 2 by ring, Nat.factorial_succ (n + 1)]
    have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hf' : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ n]
    push_cast
    rw [pow_succ, pow_succ, pow_succ]
    field_simp
    ring
