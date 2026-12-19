import OMAStatements.S_mo_470556
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.mo470556_noInt : ¬ ∃ a b c d : ℤ, a*d-b*c = 1 ∧ a = d ∧ 9*b = -19*c-6*d := by
  rintro ⟨a, b, c, d, h1, rfl, h3⟩
  have key : (3*a+c)^2 + 18*c^2 = 9 := by linear_combination 9 * h1 + c * h3
  have hc : c = 0 := by
    have : c^2 ≤ 0 := by nlinarith [sq_nonneg (3*a+c)]
    nlinarith [sq_nonneg c]
  subst hc
  have h1' : a * a = 1 := by simpa using h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1' with rfl | rfl <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_470556.main := by
  refine ⟨OMA.mo470556_noInt, ?_⟩
  intro C _ J _ _ X
  refine ⟨?_, ⟨CategoryTheory.Equivalence.refl⟩, ⟨CategoryTheory.Equivalence.refl⟩⟩
  intro U
  show (X.scalar U) ((starRingEnd ℂ) Complex.I) = _
  rw [Complex.conj_I, map_neg]
