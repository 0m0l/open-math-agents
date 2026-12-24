import Mathlib

/-!
# Potential Automorphy, Artin `L`-Function Factorization, and Solvable Base Change

Source: https://mathoverflow.net/questions/286482 (question body comparing
potential automorphy (1) with strong potential automorphy (2) for abelian
varieties over `ℚ`; comment `[0]` noting `L(A/K', s) = ∏_χ L(A ⊗ χ, s)^{dim χ}`
via the regular representation of `Gal(K'/K)`; answer `[2]` recalling
Arthur-Clozel solvable base change).

This statement formalizes four exact algebraic pillars directly from the
question, comment `[0]`, and answer `[2]`:

1. **Artin-formalism Euler-product factorization (`comment [0]`):**
   for any finite family of irreducible dimensions `d : Fin k → ℕ` and local
   factors `f, g : Fin k → ℂ`, `∏ i, (f i * g i) ^ d i = (∏ i, f i ^ d i) * (∏ i, g i ^ d i)`
   and `∏ i, (z ^ d i) ^ d i = z ^ (∑ i, d i ^ 2)`.
2. **Cyclic Galois Euler-factor factorization (`K'/K` cyclic of degree `n`):**
   for any `n ≥ 1`, primitive `n`-th root of unity `ζ : ℂ`, and `w : ℂ`,
   `∏ j ∈ Finset.range n, (1 - ζ ^ j * w) = 1 - w ^ n`
   (matching `L(A/K', s)` at an inert prime of degree `n` as the product over
   all `n` characters of `ℤ/nℤ`!).
3. **Solvable-tower induction principle (`answer [2]`):**
   if a property `P` of fields is preserved along every step in a finite tower
   of cyclic prime-degree extensions `K_0 ⊆ K_1 ⊆ ... ⊆ K_r`, then `P K_0 → P K_r`.
4. **Degree multiplicativity along a field tower:**
   `Module.finrank K M = Module.finrank K L * Module.finrank L M`.

What is not formalized: Arthur-Clozel solvable base change, Rankin-Selberg
`L`-functions, or automorphic representations of `GL_n`.

Credit: @yhay81
-/

namespace OMA.S_mo_286482

theorem main :
    (∀ (k : ℕ) (d : Fin k → ℕ) (f g : Fin k → ℂ),
      (∏ i : Fin k, (f i * g i) ^ d i) =
        (∏ i : Fin k, f i ^ d i) * (∏ i : Fin k, g i ^ d i) ∧
      (∀ z : ℂ, (∏ i : Fin k, (z ^ d i) ^ d i) = z ^ (∑ i : Fin k, d i ^ 2))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (ζ w : ℂ), IsPrimitiveRoot ζ n →
      (∏ j ∈ Finset.range n, (1 - ζ ^ j * w)) = 1 - w ^ n) ∧
    (∀ (FieldObj : Type) (step : FieldObj → FieldObj → Prop) (P : FieldObj → Prop),
      (∀ A B : FieldObj, step A B → P A → P B) →
      ∀ (r : ℕ) (tower : Fin (r + 1) → FieldObj),
        (∀ i : Fin r, step (tower i.castSucc) (tower i.succ)) →
        P (tower 0) → P (tower (Fin.last r))) ∧
    (∀ (K L M : Type) [Field K] [Field L] [Field M]
        [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
        [Module.Finite K L] [Module.Finite L M],
      Module.finrank K M = Module.finrank K L * Module.finrank L M) := by
  sorry

end OMA.S_mo_286482
