import OMAStatements.S_mo_242206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_242206.main := by
  intro n _ χ hχ f k
  constructor
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_mul, one_mul, hχ, mul_assoc]
  · rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => ?_
    change _ = χ (-k) * (χ (k * (j+1)) * f (j+1))
    rw [← mul_assoc, ← hχ]
    congr 2
    ring
