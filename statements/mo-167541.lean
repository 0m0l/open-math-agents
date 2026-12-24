import Mathlib

open scoped unitInterval

namespace OMA.S_mo_167541

noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def tube (tz : I × Circle) : ℝ × ℂ :=
  (tz.1, (Real.sqrt ((tz.1 : ℝ) * (1 - (tz.1 : ℝ))) : ℂ) * (tz.2 : ℂ))

abbrev X := Set.range tube

def ConjEq {R : Type*} [Monoid R] [StarMul R] (p q : R) : Prop :=
  ∃ u : unitary R, q = (u : R) * p * star (u : R)

def AtMostClasses (R : Type*) [Monoid R] [StarMul R] (n : ℕ) : Prop :=
  ∃ reps : Fin n → R, (∀ i, IsStarProjection (reps i)) ∧
    ∀ p : R, IsStarProjection p → ∃ i, ConjEq (reps i) p

/-- Counterexample to the commutative-factor product bound in Question 2.
For this compact space, continuous matrix functions are the concrete model of
the minimal tensor product of the scalar function algebra with the matrix algebra. -/
theorem main : Nonempty X ∧ CompactSpace X ∧ ConnectedSpace X ∧
    AtMostClasses C(X, ℂ) 2 ∧ AtMostClasses Mat 3 ∧ ¬ AtMostClasses C(X, Mat) 3 := by
  sorry

end
end OMA.S_mo_167541
