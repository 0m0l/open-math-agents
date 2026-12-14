import Mathlib

/-!
# Is the kissing number in n dimensions always divisible by n?

Source: https://mathoverflow.net/questions/184793
-- Credit: @max-otc

Claim: for every dimension n, the kissing number in n dimensions is divisible by n.
The source asks this as a question; it is stated here in the affirmative.

The source also asks for the base of exponential growth of the kissing number, and why the
kissing numbers in dimensions 1, 2, 3, 4 and 8 are highly composite. The first proposes no
value and the second asks for an explanation, so neither is formalized.

Conventions: the kissing number is the largest number of non-overlapping unit balls in
n-dimensional Euclidean space that can all touch a central unit ball. With the central ball
at the origin, the centres of the touching balls are points of norm 2. Two such balls do not
overlap (their interiors are disjoint) exactly when their centres are at distance at least 2.
Dimensions are n ≥ 1. The supremum is taken in `ℕ`; the set of admissible sizes contains 0
and is bounded in each dimension. The definition is noncomputable because it is a supremum
over finite sets of real points.
-/

namespace OMA.S_mo_184793

/-- `C` is the set of centres of non-overlapping unit balls, each touching the unit ball
centred at the origin. -/
def IsKissingConfiguration (n : ℕ) (C : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x ∈ C, ‖x‖ = 2) ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y)

/-- The kissing number in `n` dimensions: the largest size of a kissing configuration. -/
noncomputable def kissingNumber (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Finset (EuclideanSpace ℝ (Fin n)),
    IsKissingConfiguration n C ∧ C.card = k}

theorem main : ∀ n : ℕ, 1 ≤ n → n ∣ kissingNumber n := by
  sorry

end OMA.S_mo_184793
