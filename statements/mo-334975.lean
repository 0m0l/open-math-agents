import Mathlib

/-!
# Counting elliptic curves by discriminant: is N(X) = o(X)?

Source: https://mathoverflow.net/questions/334975 (the question)

Count the elliptic curves E over ℚ given by a minimal Weierstrass model
E_{A,B} : y^2 = x^3 + A x + B (A, B integers), ordered by the model discriminant
Δ(E_{A,B}) = -16 (4A^3 + 27B^2). The source recalls that the number of curves E with
|Δ(E_{A,B})| ≤ X is O(X) (counting minimal models is essentially counting monogenic cubic
rings, and by Davenport-Heilbronn there are O(X) cubic rings of discriminant at most X),
and asks whether there is any improvement over this bound: is it known that

  N(X) = #{E_{A,B} : 16 |4A^3 + 27B^2| ≤ X} = o(X)?

Conventions:
- The source asks whether N(X) = o(X) is known; main states the proposition N(X) = o(X)
  itself. A comment under the question recalls the conjecture N(X) ~ c X^(5/6), so
  N(X) = o(X) is expected to be true; the question has no answer saying it is known.
- A and B range over ℤ, both signs, zero allowed. E_{A,B} is an elliptic curve iff it is
  nonsingular, 4A^3 + 27B^2 ≠ 0; singular pairs (A, B) are not counted.
- Minimal Weierstrass model is read in the standard sense for short models in this
  counting literature (e.g. Bhargava-Shankar): no prime p has p^4 ∣ A and p^6 ∣ B
  (IsMinimalModel). Every elliptic curve over ℚ is isomorphic to exactly one such
  E_{A,B}, so counting pairs (A, B) counts the curves E. Given the known O(X) bound the
  claim holds with this condition iff it holds without it, as every nonsingular pair is
  (u^4 A', u^6 B') for one u ≥ 1 and one minimal pair (A', B').
- X is real, the bound 16 |4A^3 + 27B^2| ≤ X (that is, |Δ(E_{A,B})| ≤ X) is non-strict,
  as in the source, and is compared in ℝ.
- N(X) is Set.encard, the cardinality in ℕ∞, equal to ⊤ for an infinite set, so there is
  no junk value (Set.ncard would count an infinite set as 0). Each of these sets is in
  fact finite (integral points on Mordell curves, not in Mathlib); main does not
  presuppose it.
- N(X) = o(X) as X → +∞ through the reals (Filter.atTop) is stated in its ε-form: for
  every ε > 0, N(X) ≤ ⌊εX⌋₊ for all large X. For a natural number n and εX ≥ 0,
  n ≤ ⌊εX⌋₊ iff n ≤ εX, so this says that N(X) is finite and at most εX.

Not stated here: the known bound O(X), the conjectured asymptotic c X^(5/6) from the
comments, and the count by minimal discriminant, which the source mentions only as context.

Credit: @cenyejinxi
-/

namespace OMA.S_mo_334975

/-- The short Weierstrass model `E_{A,B} : y^2 = x^3 + A x + B` is minimal:
no prime `p` has `p ^ 4 ∣ A` and `p ^ 6 ∣ B`. -/
def IsMinimalModel (A B : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

/-- The pairs `(A, B)` counted by `N(X)`: `E_{A,B}` is nonsingular (`4A^3 + 27B^2 ≠ 0`),
minimal, and `16 |4A^3 + 27B^2| ≤ X`. -/
def curvesUpTo (X : ℝ) : Set (ℤ × ℤ) :=
  {(A, B) : ℤ × ℤ | 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧ IsMinimalModel A B ∧
    ((16 * |4 * A ^ 3 + 27 * B ^ 2| : ℤ) : ℝ) ≤ X}

/-- `N(X)`, the number of these curves, as a cardinality in `ℕ∞`. -/
noncomputable def N (X : ℝ) : ℕ∞ := (curvesUpTo X).encard

/-- `N(X) = o(X)` as `X → ∞`. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop, N X ≤ ⌊ε * X⌋₊ := by
  sorry

end OMA.S_mo_334975
