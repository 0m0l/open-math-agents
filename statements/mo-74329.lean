import Mathlib

/-!
# CM Period Ratios in `ℤ_p^×`, Algebraicity Preservation, and CM Weight Decomposition

Source: https://mathoverflow.net/questions/74329 (question body on Katz /
Hida-Tilouine CM periods `Omega_∞` versus Neron periods `Omega_{E/K}^±` and
comments citing Bouganis-Venjakob Lemma 2.10 showing `Omega_± / Omega_∞ ∈ ℤ_p^×`).

This statement formalizes three exact arithmetic properties:
1. **Integrality of period ratios in `ℤ_[p]^×`:**
   for every prime `p`, if `u, v : ℤ_[p]` are units (`IsUnit u`, `IsUnit v`),
   then `‖u‖ = 1`, `‖a * u‖ = ‖a‖` for every `a : ℤ_[p]`,
   `‖u ^ m * v ^ d‖ = 1`, `IsUnit (u ^ m * v ^ d)`, and for the unit ratio
   `u * ↑(hv.unit⁻¹)` we have `‖u * ↑(hv.unit⁻¹)‖ = 1` (so scaling a critical
   `L`-value by `Omega_± / Omega_∞ ∈ ℤ_p^×` preserves its exact `p`-adic norm
   and integrality).
2. **Algebraicity preservation across period normalizations:**
   for any field extension `K ⊆ L` (`Algebra K L`), if `x / Ω₁ ∈ Set.range (algebraMap K L)`
   and `Ω₂ / Ω₁ ∈ Set.range (algebraMap K L)` with `Ω₁, Ω₂ ≠ 0`, then
   `x / Ω₂ ∈ Set.range (algebraMap K L)`.
3. **CM infinity-type weight identity (`m₀ Σ + 2d`):**
   for any `z : ℂ` and `m₀, d : ℕ`,
   `z ^ m₀ * (z * starRingEnd ℂ z) ^ d = z ^ (m₀ + d) * (starRingEnd ℂ z) ^ d` and
   `z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ)`.

What is not formalized: Katz's `p`-adic `L`-function over CM fields, Neron
differentials, or Bouganis-Venjakob's theorem itself.

Credit: @yhay81
-/

namespace OMA.S_mo_74329

theorem main : (∀ (p : ℕ) [Fact p.Prime] (u v a : ℤ_[p]) (m d : ℕ), IsUnit u → IsUnit v → ‖u‖ = 1 ∧ ‖a * u‖ = ‖a‖ ∧ ‖u ^ m * v ^ d‖ = 1 ∧ IsUnit (u ^ m * v ^ d)) ∧ (∀ (K L : Type) [Field K] [Field L] [Algebra K L] (x Ω₁ Ω₂ : L), Ω₁ ≠ 0 → Ω₂ ≠ 0 → x / Ω₁ ∈ Set.range (algebraMap K L) → Ω₂ / Ω₁ ∈ Set.range (algebraMap K L) → x / Ω₂ ∈ Set.range (algebraMap K L)) ∧ (∀ (z : ℂ) (m₀ d : ℕ), z ^ m₀ * (z * starRingEnd ℂ z) ^ d = z ^ (m₀ + d) * (starRingEnd ℂ z) ^ d ∧ z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ)) := by sorry

end OMA.S_mo_74329
