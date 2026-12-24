import Mathlib

/-!
# Can some product of these 3x3 matrices be the identity?

Source: https://arxiv.org/abs/2309.10943
Credit: @isturiz

Problem (the identity problem in dimension three, as stated on the problem page). Given a nonempty
finite list of `3 × 3` integer matrices of determinant `1`, decide whether some product of one or
more of them (repetitions allowed, no inverses) is the identity matrix. Is there an algorithm?

`main` asserts that there is one; a proof of its negation (no algorithm decides the problem)
answers the question as well.

Conventions.
* An input is a list `l` of `3 × 3` integer matrices, each given by its entries
  (`Fin 3 → Fin 3 → ℤ`, turned into a `Matrix` by `Matrix.of`); this is the form in which inputs
  are encoded for Mathlib's computability theory (`Primcodable`).
* A product of one or more matrices of the list, repetitions allowed, is the product of a nonempty
  list `w` all of whose entries occur in `l`.
* "There is an algorithm" means that some `Computable` function `f` (Mathlib's notion: partial
  recursive on the encodings) answers `true` exactly on the inputs having such a product, for every
  valid input (a nonempty list of matrices of determinant `1`). Its answers on other lists are not
  constrained.
-/

namespace OMA.S_identity_problem_sl3z

/-- Some product of one or more matrices of the list `l` (repetitions allowed, no inverses) is
the identity matrix. -/
def HasIdentityProduct (l : List (Fin 3 → Fin 3 → ℤ)) : Prop :=
  ∃ w : List (Fin 3 → Fin 3 → ℤ), w ≠ [] ∧ (∀ M ∈ w, M ∈ l) ∧
    (w.map fun M => Matrix.of M).prod = 1

/-- The identity problem for nonempty finite lists of integer `3 × 3` matrices of determinant `1`
is decidable: some computable function decides it on every valid input. -/
theorem main :
    ∃ f : List (Fin 3 → Fin 3 → ℤ) → Bool, Computable f ∧
      ∀ l : List (Fin 3 → Fin 3 → ℤ), l ≠ [] → (∀ M ∈ l, (Matrix.of M).det = 1) →
        (f l = true ↔ HasIdentityProduct l) := by
  sorry

end OMA.S_identity_problem_sl3z
