import Mathlib

namespace OMA.S_mo_324281

def IsDifferential (r : ℕ) (P : Type*) [PartialOrder P] [OrderBot P]
    [GradeMinOrder ℕ P] : Prop :=
  0 < r ∧
  (∀ n : ℕ, Set.Finite {x : P | grade ℕ x = n}) ∧
  (∀ x y : P, x ≠ y →
    {z : P | z ⋖ x ∧ z ⋖ y}.ncard = {z : P | x ⋖ z ∧ y ⋖ z}.ncard) ∧
  (∀ x : P, {z : P | x ⋖ z}.ncard = {z : P | z ⋖ x}.ncard + r)

noncomputable def rankSize (P : Type*) [PartialOrder P] [GradeMinOrder ℕ P]
    (n : ℕ) : ℕ :=
  {x : P | grade ℕ x = n}.ncard

-- Stanley and Zanello, Question 14, identified in the first answer's comments.
-- https://arxiv.org/abs/1111.4371
theorem main : ∀ (r : ℕ) (P : Type*) [PartialOrder P] [OrderBot P]
    [GradeMinOrder ℕ P], IsDifferential r P →
    ∀ n : ℕ, 0 < n → rankSize P n < rankSize P (n + 1) := by sorry

end OMA.S_mo_324281
