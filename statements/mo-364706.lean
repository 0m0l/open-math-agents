import Mathlib

/-!
# Special Endomorphisms `s^2 = c·Id` and Real Quadratic Field Norms

Source: https://mathoverflow.net/questions/364706 (question body on special
cycles `T(Dr)` on Hilbert modular surfaces carrying special endomorphisms
`s ∘ s = r · Nm(𝔞) · Id` for a real quadratic field `F`).

This statement formalizes three exact algebraic pillars:
1. **Real quadratic norm multiplicativity & fundamental unit of `ℚ(√5)`:**
   for any commutative ring `R` and any `D : R`, the norm `N_D(a, b) = a^2 - D * b^2`
   is multiplicative (`N_D(a₁a₂ + Db₁b₂, a₁b₂ + b₁a₂) = N_D(a₁,b₁) * N_D(a₂,b₂)`),
   and for `D = 5`, the fundamental unit `ε = (1 + √5) / 2` satisfies `ε^2 = ε + 1`
   and `N(ε) = ε * ((1 - √5) / 2) = -1`.
2. **Invertibility and minimal relation of a special endomorphism `s^2 = c·Id`:**
   for any field `K`, `K`-vector space `V`, and `s : V →ₗ[K] V` satisfying
   `s.comp s = c • LinearMap.id`, if `c ≠ 0` then `s` is invertible with inverse
   `c⁻¹ • s`; and if `lam : K` satisfies `lam ^ 2 = c`, then
   `(s - lam • id) ∘ₗ (s + lam • id) = 0`.
3. **Eigenspace direct-sum decomposition (`char ≠ 2`, `lam ≠ 0`):**
   under `s.comp s = lam^2 • id` with `(2 : K) ≠ 0` and `lam ≠ 0`, every vector
   `v : V` splits uniquely as `v = v_+ + v_-` with `s v_+ = lam • v_+` and
   `s v_- = (-lam) • v_-`.

What is not formalized: Hilbert modular surfaces, Borcherds products, or
Zucker's conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_364706

theorem main : (∀ (R : Type) [CommRing R] (D a₁ b₁ a₂ b₂ : R), (a₁ * a₂ + D * b₁ * b₂) ^ 2 - D * (a₁ * b₂ + b₁ * a₂) ^ 2 = (a₁ ^ 2 - D * b₁ ^ 2) * (a₂ ^ 2 - D * b₂ ^ 2)) ∧ (let ε : ℝ := (1 + Real.sqrt 5) / 2; let ε' : ℝ := (1 - Real.sqrt 5) / 2; ε ^ 2 = ε + 1 ∧ ε * ε' = -1 ∧ ε + ε' = 1) ∧ (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (s : V →ₗ[K] V) (c : K), s.comp s = c • LinearMap.id → (c ≠ 0 → s.comp (c⁻¹ • s) = LinearMap.id ∧ (c⁻¹ • s).comp s = LinearMap.id) ∧ (∀ lam : K, lam ^ 2 = c → (s - lam • LinearMap.id).comp (s + lam • LinearMap.id) = 0)) ∧ (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (s : V →ₗ[K] V) (lam : K), (2 : K) ≠ 0 → lam ≠ 0 → s.comp s = (lam ^ 2) • LinearMap.id → ∀ v : V, ∃! p : V × V, v = p.1 + p.2 ∧ s p.1 = lam • p.1 ∧ s p.2 = (-lam) • p.2) := by sorry

end OMA.S_mo_364706
