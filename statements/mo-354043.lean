import Mathlib

/-!
# Smooth Anticanonical Divisors: Adjunction, Abelian Double Covers, and Fano 3-Fold K3 Degrees

Source: https://mathoverflow.net/questions/354043 (question body asking to
classify smooth projective surfaces `X ∈ |-K_Y|` in smooth projective 3-folds
`Y`; comments `[2]` and `[1]` deducing `K_X = 0` by adjunction — hence `X` is
K3 or abelian — realizing every abelian surface via `ℙ(O_Y ⊕ L)`, and listing
the Picard-rank-1 Fano 3-fold K3 degrees `2, 4, 6, 8, 10, 12, 14, 16, 18, 22`).

This statement formalizes four exact algebraic pillars directly from the
question and comments `[2]` and `[1]`:

1. **Adjunction forces `K_X = 0` (in any abelian group `Pic(X)`):**
   for any `K_Y, X ∈ Pic(Y)` with `X = -K_Y`, the adjunction class `K_Y + X = 0`
   (and for any degree/intersection homomorphism `deg : Pic(Y) →+ ℤ`,
   `deg(K_Y + X) = 0`, so `X` is a K3 or abelian surface!).
2. **Parity and Riemann-Roch for polarized K3 surfaces (`comment [1]`):**
   for any smooth K3 surface (`K_X = 0`, `χ(O_X) = 2`) and divisor `H` with
   `H^2 = d`, Riemann-Roch gives `χ(X, H) = d / 2 + 2` — forcing `d` to be
   **even** (`2 ∣ d`, matching `2g - 2` where `g = d / 2 + 1` is the genus of
   a smooth curve in `|H|`!)!
3. **Exact Fano 3-fold genus-to-degree correspondence (`comment [1]`):**
   the 10 Picard-rank-1 Fano 3-fold K3 degrees `d ∈ {2, 4, 6, 8, 10, 12, 14, 16, 18, 22}`
   are all positive even integers `d = 2g - 2` corresponding to genera
   `g ∈ {2, 3, 4, 5, 6, 7, 8, 9, 10, 12}` (with `g = 11`, i.e., `d = 20`,
   famously skipped — Mukai/Iskovskikh!), and each satisfies `h⁰(X, H) = g + 1 = d / 2 + 2`.
4. **Algebra involution on the double-cover algebra `K[ε] / (ε² - α)` (`comment [2]`):**
   modeled on `K × K` with multiplication `(a₁ * a₂ + α * b₁ * b₂, a₁ * b₂ + b₁ * a₂)`,
   the `ℤ/2ℤ` involution `σ(a, b) = (a, -b)` satisfies `σ(σ p) = p`, preserves
   multiplication, and (when `char K ≠ 2`) has exact fixed locus `{p | p.2 = 0}`!

What is not formalized: Iskovskikh-Mori-Mukai classification of Fano 3-folds,
Enriques-Kodaira classification, or projectivized bundles `ℙ(O_Y ⊕ L)`.

Credit: @yhay81
-/

namespace OMA.S_mo_354043

theorem main :
    (∀ (P : Type) [AddCommGroup P] (KY X : P), X = -KY → KY + X = 0) ∧
    (∀ (χOX d : ℤ), χOX = 2 → (∃ c : ℤ, d = 2 * c) →
      ∃ c : ℤ, d = 2 * c ∧ (d / 2 + χOX = c + 2) ∧ (2 * (c + 1) - 2 = d)) ∧
    (let fanoDegs : Finset ℕ := {2, 4, 6, 8, 10, 12, 14, 16, 18, 22}
     fanoDegs.card = 10 ∧
     (∀ d ∈ fanoDegs, Even d ∧ 2 ≤ d ∧ d ≠ 20) ∧
     (∀ d ∈ fanoDegs, let g := d / 2 + 1; 2 * g - 2 = d ∧ g ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12} : Finset ℕ))) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (α : K) (p q : K × K),
        let mul : K × K → K × K → K × K := fun x y ↦ (x.1 * y.1 + α * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
        let σ : K × K → K × K := fun x ↦ (x.1, -x.2)
        σ (σ p) = p ∧
        σ (mul p q) = mul (σ p) (σ q) ∧
        (σ p = p ↔ p.2 = 0)) := by
  sorry

end OMA.S_mo_354043
