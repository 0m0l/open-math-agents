import Mathlib

/-!
# No nontrivial map from an acyclic cdga to a polynomial algebra on even variables
Source: https://mathoverflow.net/questions/395775

The asker observes (assuming a model structure on cdgas over `F_p` with quasi-isomorphisms as
weak equivalences) that there is no nontrivial map `f : E -> P` from an acyclic cdga `E` to a
polynomial algebra `P` on even-degree variables (with zero differential).
We prove this observation: `E` is an `N`-graded, graded-commutative `F_p`-algebra with a degree
`+1` differential satisfying the graded Leibniz rule, acyclic in positive degrees; `P` is a
polynomial ring in any family of variables of even weight (zero differential), graded by weight.
Any differential-graded algebra map `f : E -> P` vanishes in all positive degrees.
-/

namespace OMA.S_mo_395775

theorem main : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [Ring A] [Algebra (ZMod p) A]
    (𝒜 : ℕ → Submodule (ZMod p) A) [GradedAlgebra 𝒜]
    (d : A →ₗ[ZMod p] A),
    (∀ n, ∀ a ∈ 𝒜 n, d a ∈ 𝒜 (n + 1)) →
    (∀ a, d (d a) = 0) →
    (∀ i, ∀ a ∈ 𝒜 i, ∀ b, d (a * b) = d a * b + (-1) ^ i * (a * d b)) →
    (∀ i j, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b = (-1) ^ (i * j) * (b * a)) →
    (∀ n, 0 < n → ∀ a ∈ 𝒜 n, d a = 0 → ∃ b ∈ 𝒜 (n - 1), d b = a) →
    ∀ (σ : Type) (w : σ → ℕ), (∀ s, Even (w s)) →
    ∀ (f : A →ₐ[ZMod p] MvPolynomial σ (ZMod p)),
    (∀ n, ∀ a ∈ 𝒜 n, MvPolynomial.IsWeightedHomogeneous w (f a) n) →
    (∀ a, f (d a) = 0) →
    ∀ n, 0 < n → ∀ a ∈ 𝒜 n, f a = 0 := by
  sorry

end OMA.S_mo_395775
