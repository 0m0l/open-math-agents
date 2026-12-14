import Mathlib

/-!
# Computing the integral orthogonal group of a tridiagonal form

Source: https://mathoverflow.net/questions/332671

The question asks how to find the integer matrices A satisfying Aᵀ M A = M
when M has diagonal entries x₁, …, xₙ at least 2, adjacent entries −1,
and zeros elsewhere. At least one diagonal entry exceeds 2.

The answer enumerates a finite box of integer matrices and keeps precisely the
matrices satisfying the equation. In column j, the entries are enumerated from
−xⱼ through xⱼ. The theorem states that the resulting finite set is exact.

Formalization notes:
* `Fin n` indexes the rows and columns. Consecutive indices receive the
  adjacent entries regardless of the direction of the pair.
* Each integer in the column-j interval is encoded by an element of
  `Fin (2 * x j + 1)`, translated down by `x j`.
* The filter checks the matrix equation over ℤ. Thus it finds every solution
  of the equation and can also be used when looking for solutions with further
  restrictions on their characteristic polynomials.
-/

namespace OMA.S_mo_332671

def form {n : ℕ} (x : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then (x i : ℤ)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

def candidates {n : ℕ} (x : Fin n → ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  (Finset.univ : Finset ((i j : Fin n) → Fin (2 * x j + 1))).image
    (fun B => Matrix.of fun i j => (B i j : ℤ) - x j)

def solutions {n : ℕ} (x : Fin n → ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  (candidates x).filter fun A => A.transpose * form x * A = form x

theorem main : ∀ (n : ℕ) (x : Fin n → ℕ), (∀ j, 2 ≤ x j) → (∃ j, 2 < x j) →
    ∀ A : Matrix (Fin n) (Fin n) ℤ, A ∈ solutions x ↔ A.transpose * form x * A = form x := by
  sorry

end OMA.S_mo_332671
