import Mathlib

/-!
# Branched cyclic covers of real algebraic varieties

Source: https://mathoverflow.net/questions/473070 (question body asking for the
real analogue of the correspondence between `n`-torsion line bundles with
`L^n = O_X(B)` and `n`-sheeted cyclic branched covers branched along `B`).

## Formalized claims

1. Sign obstruction in the Kummer quotient `K^x / (K^x)^n`:
   - Over an algebraically closed field (such as `ℂ`), every unit is an `n`-th
     power (`c in range (pow n)` for all `n >= 1`), so scaling a defining
     section `s` of `L^n = O_X(B)` by any unit yields an isomorphic cyclic cover.
   - Over `ℝ`, every unit is an `n`-th power if and only if `n` is odd; for even
     `n >= 2`, `-1` is not an `n`-th power, so `ℝ^x / (ℝ^x)^n` has cardinality `2`
     (a genuine sign choice exists for every even cyclic cover of `B`).
2. Cyclic cover algebra isomorphism under `n`-th power scaling: for any
   commutative ring `R`, `f : R`, `c : R^x`, and `u : R^x` with `u^n = c`, the
   cyclic cover algebras `R[y] / (y^n - f)` and `R[y] / (y^n - c * f)` are
   isomorphic as `R`-algebras (sending `y |-> u * y`).
3. Non-isomorphic real double covers with the same `(L, B)`: on `𝔸^1_ℝ` with
   `L = O` and `B = div(x^2 + 1)` (`n = 2`), the two covers
   `A_+ = ℝ[x][y] / (y^2 - (x^2 + 1))` and `A_- = ℝ[x][y] / (y^2 + (x^2 + 1))`
   are not isomorphic as `ℝ[x]`-algebras (indeed `A_-` admits no `ℝ`-algebra
   homomorphism to `ℝ`, i.e., no real points, whereas `A_+` does via `(0, 1)`).
   Similarly, over `ℙ^1_ℝ` with `L = O(1)`, `n = 2`, and `B = {X^2 + Y^2 = 0}`,
   `Z^2 = X^2 + Y^2` has a nontrivial real solution `(1, 0, 1)` while
   `Z^2 = -(X^2 + Y^2)` has no nonzero real solution.
4. Odd-degree uniqueness over `ℝ`: for every odd `n >= 1`, any nonzero `c : ℝ`,
   and any `f : ℝ[x]`, `ℝ[x][y] / (y^n - f)` and `ℝ[x][y] / (y^n - c * f)` are
   isomorphic as `ℝ[x]`-algebras.
5. `μ_n`-grading of the cyclic cover algebra: over any commutative ring `R`,
   `R[y] / (y^n - f)` decomposes as a free `R`-module of rank `n` with basis
   `1, y, ..., y^{n-1}` (modeling `⨁_{j=0}^{n-1} L^{-j}`).

## What is not formalized

Non-trivial line bundles `L` on general smooth real algebraic varieties,
Brauer-group / Galois-cohomology obstructions in `H^1_et(X, μ_n)`, and
singularities / normalization of branched covers over non-reduced divisors are
not formalized.

Credit: @yhay81
-/

namespace OMA.S_mo_473070

noncomputable abbrev cyclicAlg (R : Type) [CommRing R] (n : ℕ) (f : R) : Type :=
  Polynomial R ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C f}

noncomputable def realB : Polynomial ℝ := Polynomial.X ^ 2 + 1

theorem main : (∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ), 1 ≤ n → ∀ c : Kˣ, ∃ u : Kˣ, u ^ n = c) ∧ (∀ n : ℕ, 1 ≤ n → ((∀ c : ℝˣ, ∃ u : ℝˣ, u ^ n = c) ↔ Odd n)) ∧ (∀ n : ℕ, 1 ≤ n → Even n → Nat.card (ℝˣ ⧸ (powMonoidHom n : ℝˣ →* ℝˣ).range) = 2) ∧ (∀ (R : Type) [CommRing R] (n : ℕ) (f : R) (c u : Rˣ), u ^ n = c → Nonempty (cyclicAlg R n f ≃ₐ[R] cyclicAlg R n ((c : R) * f))) ∧ ((¬ ∃ φ : cyclicAlg (Polynomial ℝ) 2 realB →+* ℝ, True) → False) ∧ (¬ ∃ φ : cyclicAlg (Polynomial ℝ) 2 (-realB) →+* ℝ, True) ∧ IsEmpty (cyclicAlg (Polynomial ℝ) 2 realB ≃ₐ[Polynomial ℝ] cyclicAlg (Polynomial ℝ) 2 (-realB)) ∧ ((∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z ^ 2 = x ^ 2 + y ^ 2) ∧ ¬ ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z ^ 2 = -(x ^ 2 + y ^ 2)) ∧ (∀ (n : ℕ), Odd n → ∀ (c : ℝˣ) (f : Polynomial ℝ), Nonempty (cyclicAlg (Polynomial ℝ) n f ≃ₐ[Polynomial ℝ] cyclicAlg (Polynomial ℝ) n (Polynomial.C (c : ℝ) * f))) ∧ (∀ (R : Type) [CommRing R] [Nontrivial R] (n : ℕ), 1 ≤ n → ∀ f : R, ∃ e : (Fin n → R) ≃ₗ[R] cyclicAlg R n f, ∀ i : Fin n, e (Pi.single i 1) = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C f}) (Polynomial.X ^ i.1)) := by sorry

end OMA.S_mo_473070
