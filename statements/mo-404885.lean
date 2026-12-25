import Mathlib

/-!
# Tate-Twisted Frobenius Invariants, Rational-Equivalence Factorization, and Cup Products

Source: https://mathoverflow.net/questions/404885 (question body on the
`K`-linear crystalline cycle class map
`cl_X : Z^m(X)_K / ~_rat → (H^{2m}_{crys}(X/W(k))(m) ⊗_{W(k)} K)^{Fr^{2m}}`).

This statement formalizes three exact linear-algebraic pillars underlying the
source, target, and multiplicativity of `cl_X`:
1. **Tate twist vs. Frobenius eigenspace:** for a field `K`, a `K`-vector space
   `V`, a `K`-linear operator `F : V →ₗ[K] V`, and `c ∈ K` with `c ≠ 0`,
   invariants of the twisted operator `c⁻¹ • F` coincide with the `c`-eigenspace
   `LinearMap.ker (F - c • LinearMap.id)`, and every such vector satisfies
   `(F ^ r) v = c ^ r • v` for all `r : ℕ`.
2. **Factorization through rational equivalence:** any `K`-linear map
   `cl : Z →ₗ[K] V` whose image lies in `LinearMap.ker (F - c • LinearMap.id)`
   and whose kernel contains a subspace `R ≤ Z` factors uniquely through a
   `K`-linear map `(Z ⧸ R) →ₗ[K] LinearMap.ker (F - c • LinearMap.id)`.
3. **Multiplicativity of Frobenius eigenvalues:** if a `K`-bilinear map
   `B : V₁ →ₗ[K] V₂ →ₗ[K] V₃` is Frobenius-compatible
   (`F₃ (B v₁ v₂) = B (F₁ v₁) (F₂ v₂)`), then pairing a `c₁`-eigenvector with a
   `c₂`-eigenvector produces a `(c₁ * c₂)`-eigenvector.

What is not formalized: crystalline cohomology, Chow groups of smooth proper
schemes over `𝔽_q`, or the construction of the crystalline cycle class map.

Credit: @yhay81
-/

namespace OMA.S_mo_404885

theorem main : (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (F : V →ₗ[K] V) (c : K), c ≠ 0 → ∀ v : V, (c⁻¹ • F v = v ↔ v ∈ LinearMap.ker (F - c • LinearMap.id)) ∧ (v ∈ LinearMap.ker (F - c • LinearMap.id) → ∀ r : ℕ, (F ^ r) v = c ^ r • v)) ∧ (∀ (K Z V : Type) [Field K] [AddCommGroup Z] [Module K Z] [AddCommGroup V] [Module K V] (F : V →ₗ[K] V) (c : K) (R : Submodule K Z) (cl : Z →ₗ[K] V), R ≤ LinearMap.ker cl → (∀ z : Z, cl z ∈ LinearMap.ker (F - c • LinearMap.id)) → ∃! f : (Z ⧸ R) →ₗ[K] LinearMap.ker (F - c • LinearMap.id), ∀ z : Z, (f (Submodule.Quotient.mk z) : V) = cl z) ∧ (∀ (K V₁ V₂ V₃ : Type) [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃] (F₁ : V₁ →ₗ[K] V₁) (F₂ : V₂ →ₗ[K] V₂) (F₃ : V₃ →ₗ[K] V₃) (B : V₁ →ₗ[K] V₂ →ₗ[K] V₃) (c₁ c₂ : K) (v₁ : V₁) (v₂ : V₂), (∀ a b, F₃ (B a b) = B (F₁ a) (F₂ b)) → F₁ v₁ = c₁ • v₁ → F₂ v₂ = c₂ • v₂ → F₃ (B v₁ v₂) = (c₁ * c₂) • B v₁ v₂) := by sorry

end OMA.S_mo_404885
