import OMAStatements.S_mo_344209
import Mathlib

/-!
Part 1: (u²-1)³+(u²-1)² = ((u²-1)u)², then a square equality splits into two cases.
Part 2: a = -a forces a = 0 in ℂ, and (u²-1)u = u(u-1)(u+1).
Part 3: direct evaluation at 0, 1, -1 (values -1, 2, 2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨fun u y => ?_, fun u => ?_, ?_⟩
  · have h : (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 = ((u ^ 2 - 1) * u) ^ 2 := by ring
    rw [h, sq_eq_sq_iff_eq_or_eq_neg]
  · constructor
    · intro h
      have h3 : u * (u - 1) * (u + 1) = 0 := by linear_combination h / 2
      rcases mul_eq_zero.1 h3 with h4 | h4
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · exact Or.inl h5
        · exact Or.inr (Or.inl (by linear_combination h5))
      · exact Or.inr (Or.inr (by linear_combination h4))
    · rintro (rfl | rfl | rfl) <;> norm_num
  · rintro u (rfl | rfl | rfl) <;> norm_num
