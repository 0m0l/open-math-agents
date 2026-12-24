import OMAStatements.S_mo_153781
import Mathlib

open OMA.S_mo_153781

theorem OMA.solution : type_of% @OMA.S_mo_153781.main := by
  intro A _ f
  constructor
  · intro h a b c
    have := congrArg Prod.snd (h (a,0) (b,0) (c,0))
    simp only [starMul, mul_zero, zero_mul, add_zero, zero_add] at this
    have e : a * f b c - f (a * b) c + f a (b * c) - f a b * c
        = (a * f b c + f a (b*c)) - (f a b * c + f (a*b) c) := by abel
    rw [e, this, sub_self]
  · intro h x y z
    have H := h x.1 y.1 z.1
    refine Prod.ext (by simp [starMul, mul_assoc]) ?_
    simp only [starMul]
    rw [← sub_eq_zero, ← neg_eq_zero, ← H]
    simp only [mul_add, add_mul, mul_assoc]
    abel
