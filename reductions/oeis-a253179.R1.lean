import OMAStatements.S_oeis_a253179

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a253179.R1: the sign changes of the partial sums split into the two sides

A253179: `a(n) = μ(n) Σ_{k=1..n} (n/k)` with `(n/k)` the Kronecker symbol, and `S` is the sequence
of its partial sums. The claim is that the partial sums change sign infinitely often, stated as
`(∀ N, ∃ m > N, 0 < S m) ∧ (∀ N, ∃ m > N, S m < 0)`.

The two directions are different mathematics and neither implies the other:

* `H1` (positive side): the partial sums are positive above every bound. The Kronecker symbol
  carries the character at `2` times a Jacobi symbol at the odd part, and the positive excursions
  are controlled by those residues.
* `H2` (negative side): the partial sums are negative above every bound — the mirror statement. The
  Kronecker symbol is not symmetric in the two characters, so neither side follows from the other,
  and the entry records no argument for either.

`main` pairs the two, since the target is their conjunction.
-/

namespace OMA.R_oeis_a253179_R1

open OMA.S_oeis_a253179

/-- The partial sums are positive above every bound. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ m > N, 0 < S m)

/-- The partial sums are negative above every bound. -/
def H2 : Prop :=
  (∀ N : ℕ, ∃ m > N, S m < 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253179.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a253179_R1
