import Mathlib

/-!
# A quartic criterion for a rational unit-area triangle

Source: https://oeis.org/A204098

Take the prescribed side n as a horizontal base, so the height is
2/n. Parametrize the first side and its horizontal displacement by
a rational point on a hyperbola. The substitution s=(1+X)/(1-X)
in the condition for the second side gives the quartic in the source.
A positive hyperbola parameter corresponds to -1 < X < 1 and excludes
the marked quartic points where X is 1 or -1.
-/

namespace OMA.S_oeis_a204098

def HasTriangle (n : ℕ) : Prop :=
  ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ a + b > (n : ℚ) ∧
    (n : ℚ) + a > b ∧ (n : ℚ) + b > a ∧
    (a + b + n) * (-a + b + n) * (a - b + n) * (a + b - n) = 16

def quartic (n : ℕ) (x : ℚ) : ℚ :=
  ((n : ℚ) ^ 4 + 4) * x ^ 4 + 8 * (n : ℚ) ^ 2 * x ^ 3 -
    2 * ((n : ℚ) ^ 4 - 4) * x ^ 2 - 8 * (n : ℚ) ^ 2 * x + ((n : ℚ) ^ 4 + 4)

theorem main :
    (∀ n : ℕ, 0 < n →
      (HasTriangle n ↔ ∃ x y : ℚ, -1 < x ∧ x < 1 ∧ y ^ 2 = quartic n x)) ∧
    HasTriangle 5 := by
  sorry

end OMA.S_oeis_a204098
