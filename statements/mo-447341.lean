import Mathlib

/-!
# Symmetric-Power `L`-Factors, Clebsch-Gordan Identity, and Weight Symmetry for `GL_2`

Source: https://mathoverflow.net/questions/447341 (question body explaining
that the `L`-function of a cuspidal automorphic representation depends on an
embedding `r : G^L → GL_n`; comment `[0]` noting the distinguished highest-weight
representation of `Ĝ`).

This statement formalizes four exact representation-theoretic pillars of the
irreducible symmetric-power representations `Sym^m : GL_2 → GL_{m+1}`:

1. **Exact Clebsch-Gordan character identity (`Sym^1 ⊗ Sym^m = Sym^{m+1} ⊕ (det ⊗ Sym^{m-1})`):**
   for any commutative ring `R`, any `α, β : R`, and any `m : ℕ` with `1 ≤ m`,
   defining `symChar m α β := ∑ j ∈ Finset.range (m + 1), α ^ (m - j) * β ^ j`,
   `(α + β) * symChar m α β = symChar (m + 1) α β + α * β * symChar (m - 1) α β`!
2. **Exact geometric/Weyl character formula (`(α - β) * symChar m α β = α^{m+1} - β^{m+1}`):**
   for every `m : ℕ` and `α, β : R`,
   `(α - β) * symChar m α β = α ^ (m + 1) - β ^ (m + 1)`!
3. **Exact `Sym^2` Satake Euler factor expansion:**
   for any commutative ring `R` and `α, β, T : R`, setting `a := α + β` and `q := α * β`,
   `(1 - α ^ 2 * T) * (1 - α * β * T) * (1 - β ^ 2 * T) =
    1 - (a ^ 2 - q) * T + q * (a ^ 2 - q) * T ^ 2 - q ^ 3 * T ^ 3`
   (matching the symmetric-square `L`-factor of a modular form with Hecke
   eigenvalue `a_p = α + β` and determinant `q = α β`!)!
4. **Exact dimension `m + 1` and self-dual weight sum `0`:**
   for every `m : ℕ`, `∑ j ∈ Finset.range (m + 1), ((m : ℤ) - 2 * (j : ℤ)) = 0`!

What is not formalized: Satake isomorphism for general reductive groups `G` or
existence of Galois representations in Shimura-variety cohomology.

Credit: @yhay81
-/

namespace OMA.S_mo_447341

/-- Character of `Sym^m` evaluated at Satake parameters `(α, β)`. -/
def symChar {R : Type} [CommRing R] (m : ℕ) (α β : R) : R :=
  ∑ j ∈ Finset.range (m + 1), α ^ (m - j) * β ^ j

theorem main :
    (∀ (R : Type) [CommRing R] (m : ℕ), 1 ≤ m → ∀ (α β : R),
      (α + β) * symChar m α β = symChar (m + 1) α β + α * β * symChar (m - 1) α β) ∧
    (∀ (R : Type) [CommRing R] (m : ℕ) (α β : R),
      (α - β) * symChar m α β = α ^ (m + 1) - β ^ (m + 1)) ∧
    (∀ (R : Type) [CommRing R] (α β T : R),
      let a : R := α + β; let q : R := α * β;
      (1 - α ^ 2 * T) * (1 - α * β * T) * (1 - β ^ 2 * T) =
        1 - (a ^ 2 - q) * T + q * (a ^ 2 - q) * T ^ 2 - q ^ 3 * T ^ 3) ∧
    (∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), ((m : ℤ) - 2 * (j : ℤ)) = 0) := by
  sorry

end OMA.S_mo_447341
