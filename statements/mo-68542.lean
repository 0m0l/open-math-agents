import Mathlib

/-!
# Maximization of a quadratic function with a quadratic constraint

The MathOverflow post asks for the structure of the maximizers of the given quadratic
trace objective under a Frobenius norm constraint.
Source: https://mathoverflow.net/questions/68542

This theorem characterizes every maximizer for arbitrary conforming complex matrices.
The objective and constraint take the real part of the traces in the question, which
are real by Hermitian symmetry and cyclicity of the trace. For positive squared radius,
the structure is given by one real multiplier, its lower bound from the eigenvalue
products, a shifted linear matrix equation, and complementary slackness. In eigenvector
coordinates, each entry with a nonzero shift is a quotient. At a singular shift the
remaining entries lie in the top eigenspace and are subject to the same norm condition.
A nonnegative squared radius always admits a maximizer, with zero the only one at zero.
A negative squared radius has no feasible matrix. The post offers an upper bound as
an alternative to describing the maximizers.

Pait suggests a multiplier in https://mathoverflow.net/a/68607. The global criterion
is the classical trust-region criterion, as in Beck and Vaisbourd, Theorems 2.4–2.5
and Section 2.3 of https://optimization-online.org/wp-content/uploads/2017/10/6242.pdf.
-/

namespace OMA.S_mo_68542

open scoped ComplexOrder Matrix

def frobSq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  (Matrix.trace (X * Xᴴ)).re

def objective {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin m) ℂ) (X : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  (Matrix.trace (A * X * B * Xᴴ) + Matrix.trace (C * X) +
    Matrix.trace (Cᴴ * Xᴴ)).re

def maximizes {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin m) ℂ) (r : ℝ) (X : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  frobSq X ≤ r ∧ ∀ Y : Matrix (Fin m) (Fin n) ℂ,
    frobSq Y ≤ r → objective A B C Y ≤ objective A B C X

theorem main : ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin m) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (r : ℝ),
    ((∃ X, maximizes A B C r X) ↔ 0 ≤ r) ∧
    ∀ X, maximizes A B C r X ↔
      (r = 0 ∧ X = 0) ∨
      (0 < r ∧ frobSq X ≤ r ∧
        ∃ μ : ℝ, 0 ≤ μ ∧
          (∀ i j, hA.isHermitian.eigenvalues i * hB.isHermitian.eigenvalues j ≤ μ) ∧
          ((μ : ℂ) • X - A * X * B = Cᴴ) ∧
          μ * (frobSq X - r) = 0) := by
  sorry

end OMA.S_mo_68542
