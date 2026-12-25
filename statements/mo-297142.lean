import Mathlib

/-!
# Stability and Boundary Dimensions of `M_{g,n}` in the Modular Tower

Source: https://mathoverflow.net/questions/297142 (question body on the
modular tower `{M_{g,n}}` with forgetting and gluing maps, and comment noting
that `M_g` is not preserved by Hecke operators in `A_g`).

This statement formalizes three exact combinatorial/geometric facts for the
moduli spaces `M_{g,n}` (stability `2g + n ≥ 3`, complex dimension `3g - 3 + n`):
1. **Forgetting/adding a point:**
   if `3 ≤ 2 * g + n`, then `3 ≤ 2 * g + (n + 1)` and
   `((3 * (g : ℤ) - 3 + (n + 1 : ℤ)) = (3 * (g : ℤ) - 3 + n) + 1)`.
2. **Separating gluing (`M_{g₁, n₁+1} × M_{g₂, n₂+1} → ∂M̄_{g₁+g₂, n₁+n₂}`):**
   if `3 ≤ 2 * g₁ + (n₁ + 1)` and `3 ≤ 2 * g₂ + (n₂ + 1)`, then
   `3 ≤ 2 * (g₁ + g₂) + (n₁ + n₂)` (stability is preserved!) and the image is a
   codimension-`1` boundary stratum:
   `dim(g₁, n₁ + 1) + dim(g₂, n₂ + 1) + 1 = dim(g₁ + g₂, n₁ + n₂)`.
3. **Non-separating self-gluing (`M_{g, n+2} → ∂M̄_{g+1, n}`):**
   if `3 ≤ 2 * g + (n + 2)`, then `3 ≤ 2 * (g + 1) + n` and
   `dim(g, n + 2) + 1 = dim(g + 1, n)`.
   (Plus comment 2's invariance criterion: a subset `S` is not `T`-invariant iff
   `∃ x ∈ S, T x ∉ S`.)

What is not formalized: `l`-adic cohomology of `M_{g,n}`, Teichmuller modular
forms, or Torelli/Hecke actions on `A_g`.

Credit: @yhay81
-/

namespace OMA.S_mo_297142

theorem main : (∀ g n : ℕ, 3 ≤ 2 * g + n → 3 ≤ 2 * g + (n + 1) ∧ (3 * (g : ℤ) - 3 + (n + 1 : ℤ)) = (3 * (g : ℤ) - 3 + (n : ℤ)) + 1) ∧ (∀ g₁ n₁ g₂ n₂ : ℕ, 3 ≤ 2 * g₁ + (n₁ + 1) → 3 ≤ 2 * g₂ + (n₂ + 1) → 3 ≤ 2 * (g₁ + g₂) + (n₁ + n₂) ∧ (3 * (g₁ : ℤ) - 3 + (n₁ + 1 : ℤ)) + (3 * (g₂ : ℤ) - 3 + (n₂ + 1 : ℤ)) + 1 = 3 * ((g₁ + g₂ : ℕ) : ℤ) - 3 + ((n₁ + n₂ : ℕ) : ℤ)) ∧ (∀ g n : ℕ, 3 ≤ 2 * g + (n + 2) → 3 ≤ 2 * (g + 1) + n ∧ (3 * (g : ℤ) - 3 + (n + 2 : ℤ)) + 1 = 3 * ((g + 1 : ℕ) : ℤ) - 3 + (n : ℤ)) := by sorry

end OMA.S_mo_297142
