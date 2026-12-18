import Mathlib

/-!
# Constructing equivalent algebraic expressions for matrix equations

Source: https://mathoverflow.net/questions/109569
Credit: @harryxo

For a fixed square matrix `A` and vector `x`, the question asks how to replace
`xᵀ (A + k I)⁻¹ A x` on positive `k` by an equivalent expression that can be
evaluated without repeatedly inverting a matrix. The Cramer rule answer gives a
quotient of polynomials of degrees at most the matrix size.

`main` asserts the existence of those two polynomials, with a denominator that
is nonzero on the given domain.

Formalization notes:
* Matrix and vector entries are complex, covering real entries as well. The positive
  parameter `k` is real and is coerced to a complex scalar for the shift and evaluation.
* The source's displayed transpose gives the ordinary bilinear dot product. The vector
  `x` is treated as a column when multiplied by a matrix.
* The assumptions of invertibility, a real value, and monotonic increase are all on
  the positive real ray. Reality is expressed by a zero imaginary part, and monotonicity
  is expressed for the real part.
* The two fixed polynomials can be evaluated at each `k` using scalar polynomial
  arithmetic. The result is real on the domain by its equality with the original expression.
-/

open Matrix

namespace OMA.S_mo_109569

/-- The matrix shifted by `k` times the identity. -/
noncomputable def shifted {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A + (k : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- The scalar expression to be evaluated on the positive real ray. -/
noncomputable def value {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (k : ℝ) :
    ℂ :=
  x ⬝ᵥ ((shifted A k)⁻¹ *ᵥ (A *ᵥ x))

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ),
    (∀ k : ℝ, 0 < k → (shifted A k).det ≠ 0) →
    (∀ k : ℝ, 0 < k → (value A x k).im = 0) →
    MonotoneOn (fun k : ℝ => (value A x k).re) (Set.Ioi 0) →
    ∃ P Q : Polynomial ℂ, P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧
      ∀ k : ℝ, 0 < k → Q.eval (k : ℂ) ≠ 0 ∧
        value A x k = P.eval (k : ℂ) / Q.eval (k : ℂ) := by
  sorry

end OMA.S_mo_109569
