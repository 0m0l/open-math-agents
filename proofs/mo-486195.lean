import OMAStatements.S_mo_486195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h x y
  have r (z : R) (c : z * z = 0) : z = 0 := by rw [← h z, pow_succ, sq, c, zero_mul]
  have s (z w : R) : z ^ 2 * w = w * z ^ 2 := by
    have i : z ^ 2 * z ^ 2 = z ^ 2 := by rw [← pow_add, pow_succ, h, sq]
    have j t : z ^ 2 * (z ^ 2 * t) = z ^ 2 * t := by rw [← mul_assoc, i]
    rw [sub_eq_zero.1 (r (z ^ 2 * w - z ^ 2 * w * z ^ 2) ?_), sub_eq_zero.1 (r (w * z ^ 2 - z ^ 2 * w * z ^ 2) ?_)] <;> simp [mul_sub, sub_mul, mul_assoc, i, j]
  linear_combination (norm := noncomm_ring) h (x + 1) * y - y * h (x + 1) - h x * y + y * h x - 2 * s x y - s (x + 1) y
