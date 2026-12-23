import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Iterating a Diophantine equation over the rationals

Source: https://mathoverflow.net/questions/395188
Question by JoshuaZ. Formalization by @deepqntm.

Question 1 asks for one integer polynomial whose iterates have nonintegral
elements only above an infimum growing faster than every `β ^ (α ^ n)`.
The initial interval of integers is included at every stage.
-/

namespace OMA.S_mo_395188

/-- The variable `none` is the input and the variables `some j` are witnesses. -/
def evalAt {k : ℕ} (P : MvPolynomial (Option (Fin k)) ℤ) (x : ℚ)
    (witnesses : Fin k → ℚ) : ℚ :=
  MvPolynomial.eval₂ (Int.castRingHom ℚ) (fun
    | none => x
    | some j => witnesses j) P

def restrictWitnesses {k : ℕ} (P : MvPolynomial (Option (Fin k)) ℤ) (M : ℤ)
    (allowed : Set ℚ) : Set ℚ :=
  {x | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = x) ∨
    ((M : ℚ) < x ∧ ∃ y : Fin k → ℚ, (∀ j, y j ∈ allowed) ∧ evalAt P x y = 0)}

def stages {k : ℕ} (P : MvPolynomial (Option (Fin k)) ℤ) (M : ℤ) : ℕ → Set ℚ
  | 0 => restrictWitnesses P M Set.univ
  | n + 1 => restrictWitnesses P M (stages P M n)

/-- A strict lower bound on the infimum is expressed by a larger real lower
bound on the nonintegral elements. This also covers an empty nonintegral set,
whose infimum in the question is positive infinity. -/
theorem main :
    ∃ (k : ℕ) (M : ℤ) (P : MvPolynomial (Option (Fin k)) ℤ),
      0 < k ∧
      (∀ x : ℤ, M ≤ x → ∃ y : Fin k → ℕ, evalAt P (x : ℚ) (fun j => (y j : ℚ)) = 0) ∧
      ∀ β α : ℝ, 0 < β → 0 < α →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∃ bound : ℝ, β ^ (α ^ n) < bound ∧
            ∀ x ∈ stages P M n, (∀ z : ℤ, (z : ℚ) ≠ x) → bound ≤ (x : ℝ) := by
  sorry

end OMA.S_mo_395188
