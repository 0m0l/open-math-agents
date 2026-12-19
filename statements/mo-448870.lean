import Mathlib

/-!
# Zeta function associated with a cosine

Source https://mathoverflow.net/questions/448870

For every positive even integer, the normalized integral in the question
is the sum of an explicit convergent series of Bernoulli numbers.
-/

open MeasureTheory Set
open scoped Nat

namespace OMA.S_mo_448870

/-- Euler's Bernoulli expression for the zeta value at a positive even integer. -/
noncomputable def eulerValue (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) *
    bernoulli (2 * n) / (2 * n)!

/-- The Taylor coefficient from the cosine times the corresponding Euler moment. -/
noncomputable def bernoulliTerm (n : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  ((-1 : ℝ) ^ j * a ^ (2 * j) / (2 * j)!) *
    ((2 * (n + j) - 1)! : ℝ) / ((2 * n - 1)! : ℝ) * eulerValue (n + j)

/-- The normalized integral in the question at the positive even argument `2 * n`. -/
noncomputable def cosineZeta (n : ℕ) (a : ℝ) : ℝ :=
  (∫ t : ℝ in Ioi 0, t ^ (2 * n - 1) * Real.cos (a * t) / (Real.exp t - 1)) /
    Real.Gamma (2 * (n : ℝ))

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (a : ℝ), 0 < a → a < 1 →
      HasSum (bernoulliTerm n a) (cosineZeta n a) := by sorry

end OMA.S_mo_448870
