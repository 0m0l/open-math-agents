import Mathlib

/-!
# Recovering Characteristic Polynomials from Frobenius Power Traces (Newton Identities)

Source: https://mathoverflow.net/questions/366831 (question body on recovering
the `ℓ'`-adic Galois representation from the `ℓ`-adic one via Frobenius traces;
comment `[0]` highlighting the computation of Frobenius traces).

This statement formalizes four exact invariant-theory / Newton-identity pillars
showing how power traces `tr(Frob^k)` uniquely determine the Frobenius
characteristic polynomial `det(X I - Frob)` (the exact `ℓ`-independent
invariant linking `ρ_ℓ` and `ρ_{ℓ'}`!):

1. **Dimension `2` Newton-trace determination of `charpoly` (`Char ≠ 2`):**
   for any field `K` with `(2 : K) ≠ 0` and any `A, B : Matrix (Fin 2) (Fin 2) K`:
   - `2 * A.det = A.trace ^ 2 - (A ^ 2).trace`,
   - if `A.trace = B.trace` and `(A ^ 2).trace = (B ^ 2).trace`, then
     **`A.charpoly = B.charpoly`**!
2. **Dimension `3` Newton-trace determination of `charpoly` (`Char ≠ 2, 3`):**
   for any field `K` with `(6 : K) ≠ 0` and any `A : Matrix (Fin 3) (Fin 3) K`,
   the determinant satisfies Newton's exact identity:
   **`6 * A.det = A.trace ^ 3 - 3 * A.trace * (A ^ 2).trace + 2 * (A ^ 3).trace`**!
3. **Trace-sum determination of `charpoly` for `2 × 2` matrices (`Char ≠ 2`):**
   `A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det`
   (matching the Euler factor `1 - tr(Frob_p) p^{-s} + det(Frob_p) p^{-2s}`)!
4. **Compatibility of power traces under similarity (`GL_n` conjugacy):**
   for every `n : ℕ`, `g : GL (Fin n) K`, `A : Matrix (Fin n) (Fin n) K`, and `k : ℕ`,
   `(((g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) ^ k).trace = (A ^ k).trace`!

What is not formalized: Tate's conjecture, Faltings' semisimplicity theorem,
or the oracle complexity model over infinite Galois towers.

Credit: @yhay81
-/

namespace OMA.S_mo_366831

theorem main :
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (A B : Matrix (Fin 2) (Fin 2) K),
        2 * A.det = A.trace ^ 2 - (A ^ 2).trace ∧
        (A.trace = B.trace → (A ^ 2).trace = (B ^ 2).trace → A.charpoly = B.charpoly)) ∧
    (∀ (K : Type) [Field K] (A : Matrix (Fin 3) (Fin 3) K),
      6 * A.det = A.trace ^ 3 - 3 * A.trace * (A ^ 2).trace + 2 * (A ^ 3).trace) ∧
    (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K),
      A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det) ∧
    (∀ (K : Type) [Field K] (n k : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) K)
      (A : Matrix (Fin n) (Fin n) K),
      (((g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) ^ k).trace =
        (A ^ k).trace) := by
  sorry

end OMA.S_mo_366831
