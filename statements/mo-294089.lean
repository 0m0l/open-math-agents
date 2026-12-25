import Mathlib

/-!
# Base-Change Equivariance, Tate Twists, and Invariants in Comparison Isomorphisms

Source: https://mathoverflow.net/questions/294089 (question body on the Artin
`ℓ`-adic comparison isomorphism `H^j(X, ℚ(p)) ⊗ ℚ_ℓ ≃ H^j(X̄, ℚ_ℓ(p))`,
Grothendieck de Rham comparison, and compatibility with cycle class maps and
Galois actions).

This statement formalizes three exact Galois-equivariant linear algebra pillars:
1. **Base-change functoriality and dimension preservation:** for a field `k`,
   a `k`-algebra `K` that is a field, a finite-dimensional `k`-vector space `V`,
   and a group representation `ρ : G →* (V →ₗ[k] V)`, base change
   `g ↦ (ρ g).baseChange K` is a monoid homomorphism
   `G →* (K ⊗[k] V →ₗ[K] K ⊗[k] V)` preserving `finrank`
   (`Module.finrank K (TensorProduct k K V) = Module.finrank k V`).
2. **Tate twist group law and additivity:** for a field `K`, a `K`-vector space
   `V`, a group `G`, a representation `ρ : G →* (V →ₗ[K] V)`, and a character
   `χ : G →* Kˣ`, twisting `ρ` by `p : ℤ` via `g ↦ (χ g ^ p : K) • ρ g` defines
   a monoid homomorphism `G →* (V →ₗ[K] V)`, and consecutive twists by `p` and
   `q` compose to twisting by `p + q` (with `p = 0` recovering `ρ`).
3. **Invariants under equivariant linear equivalences:** any `G`-equivariant
   `K`-linear equivalence `e : V ≃ₗ[K] W` maps `G`-invariants bijectively onto
   `G`-invariants.

What is not formalized: étale cohomology, Betti cohomology, algebraic de Rham
cohomology, or the Artin and Grothendieck comparison theorems themselves.

Credit: @yhay81
-/

namespace OMA.S_mo_294089

theorem main : (∀ (k K V G : Type) [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V] [Module.Finite k V] [Group G] (ρ : G →* (V →ₗ[k] V)), (ρ 1).baseChange K = LinearMap.id ∧ (∀ g h : G, (ρ (g * h)).baseChange K = ((ρ g).baseChange K).comp ((ρ h).baseChange K)) ∧ Module.finrank K (TensorProduct k K V) = Module.finrank k V) ∧ (∀ (K V G : Type) [Field K] [AddCommGroup V] [Module K V] [Group G] (ρ : G →* (V →ₗ[K] V)) (χ : G →* Kˣ) (p q : ℤ), ((χ 1 ^ p : Kˣ) : K) • ρ 1 = LinearMap.id ∧ (∀ g h : G, ((χ (g * h) ^ p : Kˣ) : K) • ρ (g * h) = (((χ g ^ p : Kˣ) : K) • ρ g).comp (((χ h ^ p : Kˣ) : K) • ρ h)) ∧ (∀ g : G, ((χ g ^ q : Kˣ) : K) • (((χ g ^ p : Kˣ) : K) • ρ g) = ((χ g ^ (p + q) : Kˣ) : K) • ρ g)) ∧ (∀ (K V W G : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Group G] (ρ : G →* (V →ₗ[K] V)) (σ : G →* (W →ₗ[K] W)) (e : V ≃ₗ[K] W), (∀ g v, e (ρ g v) = σ g (e v)) → ∀ v : V, (∀ g : G, ρ g v = v) ↔ (∀ g : G, σ g (e v) = e v)) := by sorry

end OMA.S_mo_294089
