import Mathlib

/-!
# Klein-4 Group Structure and `±`-Eigenspace Decomposition `X = X⁺ ⊕ X⁻`

Source: https://mathoverflow.net/questions/244110 (question body on a complex
biquadratic field `H / ℚ` with Galois group `V₄`, maximal real subfield `H_+`,
and the `-`-part `X^-` on which `σ ≠ 1 ∈ Gal(H_+ / ℚ)` acts by `-1`).

This statement formalizes three exact algebraic cores:
1. **Klein-4 group (`ZMod 2 × ZMod 2`) structure:**
   it has cardinality `4`, is commutative, every element satisfies `g + g = 0`,
   and there are exactly `3` nonzero elements (corresponding to the `3`
   quadratic subfields of a biquadratic extension `H / ℚ`).
2. **Exact `±`-eigenspace splitting (`X = X⁺ ⊕ X⁻` when `2` is invertible):**
   for any commutative ring `R` in which `(2 : R)` is a unit (such as `ℤ_[p]`
   for every odd prime `p`), any `R`-module `X`, and any involution
   `σ : X →ₗ[R] X` (`σ.comp σ = LinearMap.id`), every `x : X` decomposes
   uniquely as `x = x⁺ + x⁻` with `σ x⁺ = x⁺` and `σ x⁻ = -x⁻`, given by
   `x⁺ = 2⁻¹ • (x + σ x)` and `x⁻ = 2⁻¹ • (x - σ x)`.
3. **Rank additivity (`rk X = rk X⁺ + rk X⁻`):**
   for any finite-dimensional vector space `X` over a field `F` with `(2 : F) ≠ 0`
   and involution `σ`, `Module.finrank F (LinearMap.ker (σ - id)) + Module.finrank F (LinearMap.ker (σ + id)) = Module.finrank F X`.

What is not formalized: Katz's `p`-adic `L`-functions, anticyclotomic Iwasawa
modules, or characteristic ideals.

Credit: @yhay81
-/

namespace OMA.S_mo_244110

theorem main : (Fintype.card (ZMod 2 × ZMod 2) = 4 ∧ (∀ g : ZMod 2 × ZMod 2, g + g = 0) ∧ (Finset.univ.filter (fun g : ZMod 2 × ZMod 2 ↦ g ≠ 0)).card = 3) ∧ (∀ (R X : Type) [CommRing R] [AddCommGroup X] [Module R X] (σ : X →ₗ[R] X), IsUnit (2 : R) → σ.comp σ = LinearMap.id → ∀ x : X, ∃! p : X × X, x = p.1 + p.2 ∧ σ p.1 = p.1 ∧ σ p.2 = -p.2) ∧ (∀ (F X : Type) [Field F] [AddCommGroup X] [Module F X] [Module.Finite F X] (σ : X →ₗ[F] X), (2 : F) ≠ 0 → σ.comp σ = LinearMap.id → Module.finrank F (LinearMap.ker (σ - LinearMap.id)) + Module.finrank F (LinearMap.ker (σ + LinearMap.id)) = Module.finrank F X) := by sorry

end OMA.S_mo_244110
