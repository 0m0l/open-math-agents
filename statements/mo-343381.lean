import Mathlib

/-!
# The Drinfeld double algebra of a finite group: Wedderburn decomposition and number of simples
Source: https://mathoverflow.net/questions/343381

The asker observes that for X = BG (G a finite group) the fundamental loopoid is Morita equivalent
to the algebra D(G) with basis (h,g) in G x G and multiplication
(h1,g1)(h2,g2) = delta(h1 = g1 h2 g1^-1) (h1, g1 g2), that it is semisimple, and that for G = S_3 it has
eight simple representations; he asks for further examples where the category is computed.

Here D(G) is given as any complex algebra A with a basis b indexed by G x G obeying exactly the
asker's multiplication rule. Claim: A is a product of full matrix algebras over the complex numbers
(so A is semisimple), and the number n of factors, that is, the number of simple A-modules, equals
the number of conjugation orbits of commuting pairs in G x G (the number of pairs
(conjugacy class [g], conjugacy class in the centralizer of g)). The matrix sizes d_i satisfy
the dimension count sum d_i^2 = |G|^2.
For S_3 this gives the asker's eight simples.
-/

namespace OMA.S_mo_343381

theorem main : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (A : Type) [Ring A] [Algebra ℂ A] (b : Module.Basis (G × G) ℂ A),
    (∀ h₁ g₁ h₂ g₂ : G,
      b (h₁, g₁) * b (h₂, g₂) = if h₁ = g₁ * h₂ * g₁⁻¹ then b (h₁, g₁ * g₂) else 0) →
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, 0 < d i) ∧
      Nonempty (A ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ∧
      (∑ i, d i ^ 2 = Fintype.card G ^ 2) ∧
      n = Set.ncard {s : Set (G × G) | ∃ p : G × G, p.1 * p.2 = p.2 * p.1 ∧
        s = MulAction.orbit (ConjAct G) p} := by
  sorry

end OMA.S_mo_343381
