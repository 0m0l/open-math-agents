import OMAStatements.S_mo_43201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_43201.main := by
  intro G A _ _ f hf
  have key : ∀ x y h : G, f (x + y) h - f h (x + y) = (f x h - f h x) + (f y h - f h y) := by
    intro x y h
    have e1 := sub_eq_zero.mpr (hf x y h)
    have e2 := sub_eq_zero.mpr (hf x h y)
    have e3 := sub_eq_zero.mpr (hf h x y)
    rw [add_comm h y] at e2
    rw [add_comm h x] at e3
    rw [← sub_eq_zero]
    calc _ = -(f x (y + h) + f y h - (f (x + y) h + f x y))
            + (f x (y + h) + f h y - (f (x + h) y + f x h))
            - (f h (x + y) + f x y - (f (x + h) y + f h x)) := by abel
      _ = 0 := by rw [e1, e2, e3]; simp
  refine ⟨fun g => sub_self _, key, ?_⟩
  intro g h₁ h₂
  have := key h₁ h₂ g
  rw [← neg_sub (f (h₁ + h₂) g), this]; abel
