import FormalConjectures.Wikipedia.CongruentNumber

-- Reduction CongruentNumber.Tunnell_odd_converse.R2 of Congruent Number — Tunnell odd converse
-- Credit: @Bondyboy2001
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Converse of Tunnell's theorem (odd case): the congruent number curve, split mod 8

The elementary half of the problem is proved here: a rational point `(x, y)` with `y ≠ 0` on
the congruent number curve `y^2 = x^3 - n^2 x` gives the rational right triangle with legs
`(x^2 - n^2)/y` and `2 n x / y`, hypotenuse `(x^2 + n^2)/y`, and area `n` (lemma `congruent_of_point`).
What is left is the existence of such a point. It is split by `n` mod 8, which for odd `n`
is the sign of the root number of that curve.

* `H1`: every squarefree `n ≡ 5, 7 (mod 8)` (root number -1) has such a point. No counting
  hypothesis is needed: for odd values, `2x^2 + y^2 + 8z^2` and `2x^2 + y^2 + 32z^2` are 1 or 3
  mod 8, so both counts are 0 and Tunnell's criterion always holds.
* `H2`: every squarefree `n ≡ 1, 3 (mod 8)` (root number +1) that satisfies Tunnell's criterion
  has such a point.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R2

/-- Odd classes 5 and 7 mod 8: the congruent number curve has a rational point off the 2-torsion. -/
def H1 : Prop := ∀ n : ℕ, Squarefree n → (n % 8 = 5 ∨ n % 8 = 7) →
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

/-- Odd classes 1 and 3 mod 8, under Tunnell's criterion: the same conclusion. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → (n % 8 = 1 ∨ n % 8 = 3) →
    2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard →
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

/-- A rational point with `y ≠ 0` on `y^2 = x^3 - n^2 x` gives a rational right triangle of area `n`. -/
lemma congruent_of_point (n : ℕ) (x y : ℚ) (hy : y ≠ 0) (h : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    CongruentNumber.congruentNumber n := by
  refine ⟨(x ^ 2 - (n : ℚ) ^ 2) / y, 2 * (n : ℚ) * x / y, (x ^ 2 + (n : ℚ) ^ 2) / y, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination (n : ℚ) * h

theorem main : H1 → H2 → type_of% @CongruentNumber.Tunnell_odd_converse := by
  intro h1 h2 n hsqf hodd hc
  have h2n := Nat.odd_iff.mp hodd
  obtain ⟨x, y, hy, hp⟩ : ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
    by_cases h : n % 8 = 1 ∨ n % 8 = 3
    · exact h2 n hsqf h hc
    · exact h1 n hsqf (by omega)
  exact congruent_of_point n x y hy hp

end OMA.R_CongruentNumber_Tunnell_odd_converse_R2
