import OMAStatements.S_mo_304087
import Mathlib

open OMA.S_mo_304087

theorem gb_zero (t : ℚ) : gbinom t 0 = 1 := by
  simp [gbinom]

theorem gb_succ (t : ℚ) (k : ℕ) : gbinom t (k + 1) = gbinom t k * (t - k) / (k + 1) := by
  unfold gbinom
  rw [descPochhammer_succ_right, Polynomial.eval_mul, Nat.factorial_succ]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem gb1 (t : ℚ) : gbinom t 1 = t := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, gb_succ, gb_zero]
  push_cast
  ring

theorem gb2 (t : ℚ) : gbinom t 2 = t * (t - 1) / 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, gb_succ, gb1]
  push_cast
  ring

theorem gb3 (t : ℚ) : gbinom t 3 = t * (t - 1) * (t - 2) / 6 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, gb_succ, gb2]
  push_cast
  ring

theorem gb4 (t : ℚ) : gbinom t 4 = t * (t - 1) * (t - 2) * (t - 3) / 24 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, gb_succ, gb3]
  push_cast
  ring

theorem gb5 (t : ℚ) : gbinom t 5 = t * (t - 1) * (t - 2) * (t - 3) * (t - 4) / 120 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, gb_succ, gb4]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_304087.main := by
  intro n hn x y z hxy
  have hy : y = -1 - x := by linarith
  subst hy
  interval_cases n <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.reduceSub,
      Nat.reduceAdd, gb_zero, gb1, gb2, gb3, gb4, gb5]
     try ring)

