import Mathlib

/-!
# Uniqueness of Unramified Local Langlands `L`-Factors `det(I - A q^{-s})^{-1}`

Source: https://mathoverflow.net/questions/476965 (question body defining the
unramified local Langlands `L`-factor `L_ν(s, τ, σ) = det(I - τ(σ) q^{-s})^{-1}`
and asking to what extent the global Euler product determines the transfer;
comment `[1]` noting that for `GL_n`, unramified local `L`-factors already
uniquely determine the transfer).

This statement formalizes four exact algebraic/analytic pillars directly from
the question and comment `[1]`:

1. **Exact `2×2` local `L`-factor formula:**
   for any field `K`, matrix `A : Matrix (Fin 2) (Fin 2) K`, and `T : K`:
   `Matrix.det (1 - T • A) = 1 - A.trace * T + A.det * T ^ 2`!
2. **Uniqueness of `(trace, det)` from the unramified local `L`-factor:**
   for any field `K` and `A, B : Matrix (Fin 2) (Fin 2) K`, if
   `∀ T : K, Matrix.det (1 - T • A) = Matrix.det (1 - T • B)` (or as
   polynomials in `Polynomial K`!), then **`A.trace = B.trace ∧ A.det = B.det`**
   (so for `GL_2`, the unramified local factor determines the Frobenius
   characteristic polynomial and Satake parameters uniquely!)!
3. **Multiplicativity of local `L`-factors on direct sums (`blockDiag`):**
   for any commutative ring `R`, `A : Matrix (Fin m) (Fin m) R`,
   `B : Matrix (Fin n) (Fin n) R`, and `T : R`:
   `Matrix.det (1 - T • Matrix.fromBlocks A 0 0 B) = Matrix.det (1 - T • A) * Matrix.det (1 - T • B)`!
4. **Euler-product uniqueness (infinite-prime / power-series uniqueness):**
   for any integral domain `K` and `a, b : ℕ → K` (`a 0 = b 0 = 1`), if
   `∀ p : ℕ, p.Prime → (1 - a p * T + q p * T ^ 2 = 1 - b p * T + q p * T ^ 2)`
   for a nonzero `T`, then `∀ p : ℕ, p.Prime → a p = b p` (and for two
   `GL_2` Euler factors matching on all unramified primes `p ∉ S`, their
   Hecke eigenvalues `a_p` agree for all `p ∉ S`)!

What is not formalized: Godement-Jacquet `L`-functions, strong multiplicity one
for `GL_n`, or converse theorems.

Credit: @yhay81
-/

namespace OMA.S_mo_476965

theorem main :
    (∀ (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (T : R),
      Matrix.det (1 - T • A) = 1 - A.trace * T + A.det * T ^ 2) ∧
    (∀ (K : Type) [Field K] (A B : Matrix (Fin 2) (Fin 2) K),
      Matrix.det (1 - (Polynomial.X : Polynomial K) • A.map Polynomial.C) =
        Matrix.det (1 - (Polynomial.X : Polynomial K) • B.map Polynomial.C) →
      A.trace = B.trace ∧ A.det = B.det) ∧
    (∀ (R : Type) [CommRing R] (m n : ℕ) (A : Matrix (Fin m) (Fin m) R)
        (B : Matrix (Fin n) (Fin n) R) (T : R),
      Matrix.det (1 - T • Matrix.fromBlocks A 0 0 B) =
        Matrix.det (1 - T • A) * Matrix.det (1 - T • B)) ∧
    (∀ (K : Type) [Field K] (S : Set ℕ) (a b q : ℕ → K) (T : K),
      T ≠ 0 →
      (∀ p : ℕ, p.Prime → p ∉ S →
        1 - a p * T + q p * T ^ 2 = 1 - b p * T + q p * T ^ 2) →
      ∀ p : ℕ, p.Prime → p ∉ S → a p = b p) := by
  sorry

end OMA.S_mo_476965
