import OMAStatements.S_mo_426463
import Mathlib
-- Credit: @pankajarm

theorem anti_two (R : Type) [NonUnitalRing R] (h : ∀ x y : R, x * y = -(y * x))
    (x y z : R) : (x * y * z) + (x * y * z) = 0 := by
  have : x * y * z = -(x * y * z) := by
    calc x * y * z = -(y * x) * z := by rw [h x y]
      _ = -(y * (x * z)) := by rw [neg_mul, mul_assoc]
      _ = y * (z * x) := by rw [h x z, mul_neg, neg_neg]
      _ = -(x * (y * z)) := by rw [← mul_assoc, h (y * z) x]
      _ = -(x * y * z) := by rw [mul_assoc]
  rw [add_eq_zero_iff_eq_neg]; exact this

theorem foldl_zero (R : Type) [NonUnitalRing R] (l : List R) :
    l.foldl (· * ·) (0 : R) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.foldl, ih]

theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  refine ⟨fun R _ h => ⟨anti_two R h, fun h2 x y z l => ?_⟩, fun R _ h => ?_⟩
  · rw [h2 _ (anti_two R h x y z)]; exact foldl_zero R l
  · have h1 : (1 : R) = -1 := by simpa using h 1 1
    have h2 : (2 : R) = 0 := by
      calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
        _ = 0 := by nth_rewrite 2 [h1]; exact add_neg_cancel 1
    refine ⟨h2, fun x y => ?_⟩
    have hn : ∀ a : R, -a = a := fun a => by
      rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
    rw [h x y, hn]
