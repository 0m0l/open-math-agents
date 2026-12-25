import Mathlib

/-!
# Ray Class Subgroups `P(𝔠)`, Principal Ideal Units, and the Narrow-to-Wide Quotient

Source: https://mathoverflow.net/questions/235449 (question body recalling
Silverman ATAoEC II.5.6 on CM ray class fields `L = K(j(E), h(E[𝔠]))`
characterized by `(𝔭, L/K) = 1 ↔ 𝔭 ∈ P(𝔠)` where `P(𝔠) = {(α) : α ≡ 1 mod^* 𝔠}`).

This statement formalizes four exact algebraic-number-theory pillars directly
from the question:

1. **Exact principal congruence subgroup `U_1(I) = {u ∈ Rˣ | u ≡ 1 mod I}`:**
   for any commutative ring `R` and ideal `I : Ideal R`, `U_1(I)` is the kernel
   of `Units.map (Ideal.Quotient.mk I).toMonoidHom` and hence a `Subgroup Rˣ`,
   satisfying antitonicity `I ≤ J → U_1(I) ≤ U_1(J)` and
   `U_1(I * J) ≤ U_1(I) ⊓ U_1(J)`!
2. **Exact kernel of principal-ideal generation (`(α) = (β) ↔ ∃ u ∈ Rˣ, α = u β`):**
   in any integral domain `R`, `Ideal.span {α} = Ideal.span {β} ↔ ∃ u : Rˣ, α = (u : R) * β`!
3. **Exact narrow-vs-wide ray class quotient for `ℚ` (`c ≥ 3`):**
   for every `c : ℕ` with `3 ≤ c`, `Nat.card (ZMod c)ˣ = Nat.totient c`,
   `(-1 : (ZMod c)ˣ) ≠ 1`, and the quotient `Q := (ZMod c)ˣ ⧸ Subgroup.zpowers (-1)`
   (ray class group of `ℚ` modulo `c` vs narrow ray class group `(ZMod c)ˣ`)
   satisfies **`2 * Nat.card Q = Nat.totient c`** (in particular `2 ∣ Nat.totient c`)!
4. **Exact surjection of `(ℤ / c₁ c₂ ℤ)ˣ ≃* (ℤ / c₁ ℤ)ˣ × (ℤ / c₂ ℤ)ˣ` for coprime moduli:**
   multiplicativity of ray-class orders `Nat.totient (c₁ * c₂) = Nat.totient c₁ * Nat.totient c₂`.

What is not formalized: Weber functions on CM elliptic curves or Silverman's
proof of ATAoEC Theorem II.5.6.

Credit: @yhay81
-/

namespace OMA.S_mo_235449

theorem main :
    (∀ (R : Type) [CommRing R] (I J : Ideal R),
      let U1 : Ideal R → Subgroup Rˣ := fun K ↦
        (Units.map (Ideal.Quotient.mk K).toMonoidHom).ker;
      (∀ u : Rˣ, u ∈ U1 I ↔ (u : R) - 1 ∈ I) ∧
      (I ≤ J → U1 I ≤ U1 J) ∧
      U1 (I * J) ≤ U1 I ⊓ U1 J) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (α β : R),
      Ideal.span ({α} : Set R) = Ideal.span ({β} : Set R) ↔ ∃ u : Rˣ, α = (u : R) * β) ∧
    (∀ (c : ℕ), 3 ≤ c →
      Nat.card (ZMod c)ˣ = Nat.totient c ∧
      (-1 : (ZMod c)ˣ) ≠ 1 ∧
      2 * Nat.card ((ZMod c)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod c)ˣ)) = Nat.totient c) ∧
    (∀ c₁ c₂ : ℕ, Nat.Coprime c₁ c₂ →
      Nat.totient (c₁ * c₂) = Nat.totient c₁ * Nat.totient c₂) := by
  sorry

end OMA.S_mo_235449
