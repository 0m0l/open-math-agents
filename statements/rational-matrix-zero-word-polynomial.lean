import Mathlib

/-!
# How many factors to reach the zero matrix?

Source: https://hexagonmath.org/2612.05399
Credit: @isturiz

Problem (as stated on the problem page). A finite list of `d × d` matrices with rational entries
generates only finitely many different products, and one of these products is the zero matrix.
Is there a polynomial `p`, the same for all such lists and all `d`, so that some product of at
most `p(d)` matrices from the list (repetitions allowed) is zero?

`main` asserts that such a polynomial exists; a proof of its negation answers the question as
well.

Conventions.
* A finite list of matrices is a family `A : Fin m → Matrix (Fin d) (Fin d) ℚ` (any `m`). A
  product of matrices from the list is `(w.map A).prod` for a nonempty word `w : List (Fin m)`
  (repetitions allowed); its number of factors is `w.length`.
* "Generates only finitely many different products" means that the set of all such products is
  finite.
* The polynomial is taken with natural-number coefficients and evaluated at `d`. This loses
  nothing: every real polynomial is bounded on `ℕ` by a polynomial with natural coefficients.
-/

namespace OMA.S_rational_matrix_zero_word_polynomial

/-- The product of the matrices of the list `A` read along the word `w`. -/
def wordProd {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℚ) (w : List (Fin m)) :
    Matrix (Fin d) (Fin d) ℚ :=
  (w.map A).prod

/-- The set of all products of one or more matrices of the list `A`. -/
def products {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℚ) : Set (Matrix (Fin d) (Fin d) ℚ) :=
  {P | ∃ w : List (Fin m), w ≠ [] ∧ wordProd A w = P}

/-- There is one polynomial `p` such that, for every `d` and every finite list of rational
`d × d` matrices generating finitely many products one of which is zero, some product of at most
`p(d)` matrices of the list is zero. -/
theorem main :
    ∃ p : Polynomial ℕ, ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℚ),
      (products A).Finite → (0 : Matrix (Fin d) (Fin d) ℚ) ∈ products A →
        ∃ w : List (Fin m), w ≠ [] ∧ w.length ≤ p.eval d ∧ wordProd A w = 0 := by
  sorry

end OMA.S_rational_matrix_zero_word_polynomial
