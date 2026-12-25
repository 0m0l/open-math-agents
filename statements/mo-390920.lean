import Mathlib

/-!
# Frey Curve Discriminant, Semistability Coprimality, and Level-Lowering Exponents

Source: https://mathoverflow.net/questions/390920 (question body citing
Serre's modularity conjecture, Darmon's notes, and Buzzard-Diamond-Jarvis
applications to generalized Fermat equations `a^p + b^p = c^p`).

This statement formalizes three exact algebraic/arithmetic properties of the
Frey curve `E_{A,B,C} : y^2 = x (x - A) (x + B)` (with `A + B = C`):
1. **Weierstrass invariants `b₂, b₄, c₄, Δ`:**
   expanding `x (x - A) (x + B) = x^3 + (B - A) x^2 - A B x`, we have
   `c₄ = 16 * (A^2 + A * B + B^2)` and `Δ = 16 * (A * B * C)^2` in every
   commutative ring `R` whenever `A + B = C`.
2. **Semistability coprimality criterion:**
   for any coprime integers `A, B : ℤ` with `A + B = C` and any odd prime `ℓ`,
   if `ℓ ∣ A * B * C`, then `¬ (ℓ ∣ 16 * (A^2 + A * B + B^2))` (so the Frey
   curve has multiplicative, not additive, reduction at every odd prime dividing `ABC`).
3. **Level-lowering divisibility for `a^p + b^p = c^p`:**
   if `a, b, c : ℤ` satisfy `a^p + b^p = c^p` and `(A, B, C) = (a^p, b^p, c^p)`,
   then `16 * (A * B * C)^2 = 16 * (a * b * c)^(2 * p)`, and for every odd prime
   `ℓ ∣ a * b * c` (with `a * b * c ≠ 0`), `2 * p ∣ padicValInt ℓ (16 * (A * B * C)^2)`.

What is not formalized: modularity of elliptic curves, Ribet's level lowering,
or the Buzzard-Diamond-Jarvis conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_390920

theorem main : (∀ (R : Type) [CommRing R] (A B C : R), A + B = C → (∀ x : R, x * (x - A) * (x + B) = x ^ 3 + (B - A) * x ^ 2 + (-A * B) * x) ∧ (16 * ((B - A) ^ 2 - 3 * (-A * B)) = 16 * (A ^ 2 + A * B + B ^ 2)) ∧ (16 * ((0 - A) * (0 - (-B)) * (A - (-B))) ^ 2 = 16 * (A * B * C) ^ 2)) ∧ (∀ (A B C : ℤ) (l : ℕ), l.Prime → l ≠ 2 → Int.gcd A B = 1 → A + B = C → (l : ℤ) ∣ A * B * C → ¬ ((l : ℤ) ∣ 16 * (A ^ 2 + A * B + B ^ 2))) ∧ (∀ (a b c : ℤ) (p l : ℕ), l.Prime → l ≠ 2 → a * b * c ≠ 0 → 16 * (a ^ p * b ^ p * c ^ p) ^ 2 = 16 * (a * b * c) ^ (2 * p) ∧ ((2 * p) ∣ padicValInt l (16 * (a ^ p * b ^ p * c ^ p) ^ 2))) := by sorry

end OMA.S_mo_390920
