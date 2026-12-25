import Mathlib

/-!
# Distinct `ℚ(√-7)` CM Liftings Reducing to `j = 1` over `𝔽₂` and Torsion Parameters

Source: https://mathoverflow.net/questions/214523 (question body giving the two
CM `j`-invariants `j₁ = -3^3 * 5^3` and `j₂ = 3^3 * 5^3 * 17^3` for `ℚ(√-7)`
both reducing to `j = 1` in `𝔽₂`, and comment on Serre-Tate `p`-power roots of
unity giving quasi-canonical liftings).

This statement formalizes two exact arithmetic facts:
1. **The two `ℚ(√-7)` CM `j`-invariants:**
   `j₁ = -3^3 * 5^3 = -3375` and `j₂ = 3^3 * 5^3 * 17^3 = 16581375` are distinct
   integers, both reduce to `1` in `ZMod 2`, and their difference factors as
   `j₂ - j₁ = 2 * 3^6 * 5^3 * 7 * 13` (so `padicValInt 2 (j₂ - j₁) = 1`, meaning
   the two liftings diverge at the first `2`-adic digit!).
2. **Serre-Tate `p`-power torsion parameters in `ℤ_[p]`:**
   for every prime `p`, every `n : ℕ`, and every `ζ : ℤ_[p]` satisfying
   `ζ ^ (p ^ n) = 1`, we have `‖ζ‖ = 1` (`IsUnit ζ`) and `ζ - 1` lies in the
   maximal ideal (`‖ζ - 1‖ < 1`, verified by mod-`p` Frobenius:
   `(ζ - 1)^{p^n} ≡ ζ^{p^n} - 1 = 0 (mod p)`!).

What is not formalized: Serre-Tate deformation theory or Dick Gross's
classification of quasi-canonical liftings.

Credit: @yhay81
-/

namespace OMA.S_mo_214523

theorem main : (let j₁ : ℤ := -(3 ^ 3 * 5 ^ 3); let j₂ : ℤ := 3 ^ 3 * 5 ^ 3 * 17 ^ 3; j₁ ≠ j₂ ∧ (j₁ : ZMod 2) = 1 ∧ (j₂ : ZMod 2) = 1 ∧ j₂ - j₁ = 2 * 3 ^ 6 * 5 ^ 3 * 7 * 13 ∧ padicValInt 2 (j₂ - j₁) = 1) ∧ (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (ζ : ℤ_[p]), ζ ^ (p ^ n) = 1 → ‖ζ‖ = 1 ∧ IsUnit ζ ∧ ‖ζ - 1‖ < 1) := by sorry

end OMA.S_mo_214523
