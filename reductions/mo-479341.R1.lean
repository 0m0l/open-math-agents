import OMAStatements.S_mo_479341

/-!
# Schur positivity for the meander matrix: the factors of the determinant, and the entry sum

The target is the conjunction of two independent parts of Stanley's question on the meander
matrix `H_n` (entries: the power sum of the halved cycle type of `u * v`, for noncrossing
perfect matchings `u`, `v`):

* `H1` (the open core): every irreducible factor `g` of the determinant of `H_n` is Schur
  positive up to sign, for every `n`.
* `H2` (Gram-matrix argument): the sum of all entries of `H_n` is Schur positive for every
  `n`. Under the Frobenius characteristic the matrix is a Gram matrix of symmetric group
  characters, so its entry sum is a nonnegative combination of squares, hence Schur positive.

Neither part implies the other, and `main` is exactly the conjunction.
-/

namespace OMA.R_mo_479341_R1

open OMA.S_mo_479341

/-- Every irreducible factor of the determinant of the meander matrix is Schur positive up to
sign. -/
def H1 : Prop := ∀ n : ℕ, ∀ g : Sym, Irreducible g → g ∣ (meander n).det →
  SchurPositive g ∨ SchurPositive (-g)

/-- The sum of all entries of the meander matrix is Schur positive. -/
def H2 : Prop := ∀ n : ℕ, SchurPositive (∑ u : Matching n, ∑ v : Matching n, meander n u v)

theorem main : H1 → H2 → type_of% @OMA.S_mo_479341.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_mo_479341_R1
