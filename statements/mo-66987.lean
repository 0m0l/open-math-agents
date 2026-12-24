import Mathlib

/-!
# Symmetric Power Local Systems `Sym^k R^1 f_* ℚ_ℓ` in Deligne's Construction

Source: https://mathoverflow.net/q/66987 (question body asking why Deligne's
construction of `ℓ`-adic Galois representations for weight-`k + 2` modular
forms uses `H^1_et(M_n, Sym^k R^1 f_{n*} ℚ_ℓ)`; comments `[3]` and `[1]`
explaining that all algebraic `GL_2`-representations are `Sym^k ⊗ det^m` and
the Eichler-Shimura isomorphism links weight `k + 2` modular forms to `Sym^k`).

This statement formalizes four exact algebraic pillars for `GL_2` symmetric
powers `Sym^k` twisted by `det^m`:

1. Trace of a diagonal Frobenius/Hecke matrix `diag(α, β)` on `Sym^k(K^2)`:
   `(α - β) * ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * β ^ j = α ^ (k + 1) - β ^ (k + 1)`,
   and twisting by `det^m` multiplies the trace by `(α * β) ^ m`.
2. Determinant of `diag(α, β)` acting on `Sym^k(K^2) ⊗ det^m`:
   `∏ j ∈ Finset.range (k + 1), ((α * β) ^ m * α ^ (k - j) * β ^ j) = (α * β) ^ (k * (k + 1) / 2 + m * (k + 1))`
   (matching the central character exponent `k + 2m` per weight shift!).
3. Explicit `3×3` matrix representation `sym2 : Matrix (Fin 2) (Fin 2) R → Matrix (Fin 3) (Fin 3) R`
   on the basis `(X^2, XY, Y^2)` of `Sym^2(R^2)`:
   - `sym2 1 = 1`,
   - `sym2 (A * B) = sym2 A * sym2 B`,
   - `det (sym2 A) = (det A) ^ 3`,
   - `trace (sym2 A) = (trace A) ^ 2 - det A` (the exact Satake/Hecke symmetric-square formula!).
4. Central scalar action on `Sym^k(K^2) ⊗ det^m`: `(z • I)` acts as multiplication
   by `z ^ (k + 2 * m)` on every basis vector `α^{k-j} β^j (α β)^m`.

What is not formalized: étale cohomology `H^1_et(M_n, Sym^k R^1 f_{n*} ℚ_ℓ)`,
the Eichler-Shimura isomorphism, or Deligne's theorem on modular Galois representations.

Credit: @yhay81
-/

namespace OMA.S_mo_66987

/-- Explicit `Sym^2` action of a `2×2` matrix `A` on the basis `(X^2, XY, Y^2)`. -/
def sym2 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![A 0 0 ^ 2,         A 0 0 * A 0 1,                 A 0 1 ^ 2;
     2 * A 0 0 * A 1 0, A 0 0 * A 1 1 + A 0 1 * A 1 0, 2 * A 0 1 * A 1 1;
     A 1 0 ^ 2,         A 1 0 * A 1 1,                 A 1 1 ^ 2]

theorem main :
    (∀ (K : Type) [CommRing K] (k m : ℕ) (α β : K),
      (α - β) * ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * β ^ j =
        α ^ (k + 1) - β ^ (k + 1) ∧
      (α - β) * ∑ j ∈ Finset.range (k + 1), (α * β) ^ m * (α ^ (k - j) * β ^ j) =
        (α * β) ^ m * (α ^ (k + 1) - β ^ (k + 1))) ∧
    (∀ (K : Type) [CommRing K] (k m : ℕ) (α β : K),
      ∏ j ∈ Finset.range (k + 1), ((α * β) ^ m * (α ^ (k - j) * β ^ j)) =
        (α * β) ^ (k * (k + 1) / 2 + m * (k + 1))) ∧
    (∀ (R : Type) [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R),
      sym2 (1 : Matrix (Fin 2) (Fin 2) R) = 1 ∧
      sym2 (A * B) = sym2 A * sym2 B ∧
      (sym2 A).det = A.det ^ 3 ∧
      (sym2 A).trace = A.trace ^ 2 - A.det) ∧
    (∀ (K : Type) [CommRing K] (k m : ℕ) (z : K) (j : ℕ), j ≤ k →
      (z * z) ^ m * (z ^ (k - j) * z ^ j) = z ^ (k + 2 * m)) := by
  sorry

end OMA.S_mo_66987
