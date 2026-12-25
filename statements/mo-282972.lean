import Mathlib

/-!
# Dieudonne Module Relations `FV = VF = p`, Injectivity, and Mod-`p` Exactness

Source: https://mathoverflow.net/questions/282972 (question body comparing
Fontaine's Honda systems `(L, D)` and Grothendieck-Messing lifts over `W_n(k)`).

This statement formalizes three exact algebraic cores of Dieudonne modules:
1. **Power relations (`F^n V^n = V^n F^n = p^n`):**
   for any commutative ring `R`, `R`-module `M`, `p : R`, and `R`-linear maps
   `F, V : M →ₗ[R] M` with `F.comp V = p • LinearMap.id` and
   `V.comp F = p • LinearMap.id`, we have
   `(F ^ n).comp (V ^ n) = (p ^ n) • LinearMap.id` and
   `(V ^ n).comp (F ^ n) = (p ^ n) • LinearMap.id` for every `n : ℕ`.
2. **Injectivity and range containment on `p`-torsion-free modules:**
   if `∀ x : M, p • x = 0 → x = 0`, then both `F` and `V` are injective, and
   `∀ x : M, p • x ∈ LinearMap.range F ∧ p • x ∈ LinearMap.range V`.
3. **Mod-`p` reduction complex (`F̄ ∘ V̄ = 0` and `V̄ ∘ F̄ = 0`):**
   on the quotient `M ⧸ (p • (⊤ : Submodule R M))`, the induced maps `F̄, V̄`
   satisfy `F̄.comp V̄ = 0` and `V̄.comp F̄ = 0`.

What is not formalized: Witt vectors `W(k)`, `p`-divisible groups, or the
comparison between Fontaine's Honda systems and Grothendieck-Messing theory.

Credit: @yhay81
-/

namespace OMA.S_mo_282972

theorem main : (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (p : R) (F V : Module.End R M), F * V = p • 1 → V * F = p • 1 → ∀ n : ℕ, F ^ n * V ^ n = (p ^ n) • 1 ∧ V ^ n * F ^ n = (p ^ n) • 1) ∧ (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (p : R) (F V : Module.End R M), F * V = p • 1 → V * F = p • 1 → (∀ x : M, p • x = 0 → x = 0) → Function.Injective F ∧ Function.Injective V ∧ ∀ x : M, p • x ∈ LinearMap.range F ∧ p • x ∈ LinearMap.range V) ∧ (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (p : R) (F V : Module.End R M), F * V = p • 1 → V * F = p • 1 → let N : Submodule R M := LinearMap.range (p • (LinearMap.id : M →ₗ[R] M)); ∀ x : M, Submodule.Quotient.mk (p := N) (F (V x)) = 0 ∧ Submodule.Quotient.mk (p := N) (V (F x)) = 0) := by sorry

end OMA.S_mo_282972
