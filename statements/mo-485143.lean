import Mathlib

/-!
# Positive representations and the oval of a Weierstrass curve

MathOverflow question 485143 by Tomita
https://mathoverflow.net/questions/485143

The displayed Diophantine equation uses strictly positive integers,
as in the linked original question. Fractions are evaluated in ℚ,
so the positivity hypotheses ensure nonzero denominators. We use the
Weierstrass coefficients displayed in the post.

The egg is the bounded real oval. Completing the square in the
Weierstrass equation describes it by the interval between the two
smallest distinct real roots of the resulting cubic, when three such
roots exist. The rational-point formulation interprets the generators
in the post as generators of the whole Mordell–Weil group. Existence
of a rational point on the oval is equivalent to at least one such
generator lying there, since the identity component is a subgroup
and the point at infinity lies in that component. The two directions
of the equivalence express the positive and negative cases asked for
in the post.
-/

namespace OMA.S_mo_485143

def curve (n : ℕ) : WeierstrassCurve ℚ where
  a₁ := -70 * (n : ℚ) - 12
  a₂ := -144 - 420 * (n : ℚ)
  a₃ := 29400 * (n : ℚ) ^ 2 + 5040 * (n : ℚ) - 9800
  a₄ := 117600 - 176400 * (n : ℚ) ^ 2
  a₆ := -16934400 + 25401600 * (n : ℚ) ^ 2 - 49392000 * (n : ℚ) + 74088000 * (n : ℚ) ^ 3

def completedSquareCubic (W : WeierstrassCurve ℚ) (x : ℝ) : ℝ :=
  ((W.a₁ : ℝ) * x + (W.a₃ : ℝ)) ^ 2 +
    4 * (x ^ 3 + (W.a₂ : ℝ) * x ^ 2 + (W.a₄ : ℝ) * x + (W.a₆ : ℝ))

def HasRationalOvalPoint (n : ℕ) : Prop :=
  let W := curve n
  ∃ x y : ℚ, W.toAffine.Equation x y ∧
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      completedSquareCubic W r₁ = 0 ∧ completedSquareCubic W r₂ = 0 ∧
      completedSquareCubic W r₃ = 0 ∧ r₁ ≤ (x : ℝ) ∧ (x : ℝ) ≤ r₂

def HasPositiveRepresentation (n : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    (a : ℚ) / (2 * (b : ℚ) + 3 * (c : ℚ)) +
      (b : ℚ) / (2 * (c : ℚ) + 3 * (a : ℚ)) +
      (c : ℚ) / (2 * (a : ℚ) + 3 * (b : ℚ)) = (n : ℚ)

theorem main :
    ∀ n : ℕ, 0 < n → (HasPositiveRepresentation n ↔ HasRationalOvalPoint n) := by
  sorry

end OMA.S_mo_485143
