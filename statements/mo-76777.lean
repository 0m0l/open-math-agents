import Mathlib

/-!
# Abelian-Variety Torsors and Numerical Reconstruction of Curves

Source: https://mathoverflow.net/questions/76777 (question body asking how
large the set of varieties realizing a given geometric `ℓ`-adic Galois
representation is; comment `[2]` giving the key example that any torsor for
an abelian variety has the same `ℓ`-adic cohomology as the abelian variety,
and comment `[1]` mentioning reconstruction of curves from motives).

This statement formalizes four exact algebraic/combinatorial pillars directly
from the question and comments `[1]`, `[2]`:

1. **Free transitive trivialization of any torsor `AddTorsor A X` (`comment [2]`):**
   for any additive group `A` and any nonempty `AddTorsor A X`, every choice
   of basepoint `x₀ : X` gives a bijection `e : A ≃ X` (`a ↦ a +ᵥ x₀`)
   equivariant for translation (`e (a + b) = a +ᵥ e b`), preserving cardinality
   **`Nat.card X = Nat.card A`**!
2. **Exact isomorphism of two torsors over `A` once both have rational points:**
   for any two `AddTorsor A X` and `AddTorsor A Y` with basepoints `x₀ : X` and
   `y₀ : Y`, there exists an `A`-equivariant bijection `f : X ≃ Y`
   (`∀ a x, f (a +ᵥ x) = a +ᵥ f x`) sending `x₀ ↦ y₀`!
3. **Uniqueness of the twist-class action on `A`-torsor cohomology:**
   if a group `G` acts on `A` by additive automorphisms and `x₀ : X` satisfies a
   `1`-cocycle law `g • x₀ = c g +ᵥ x₀`, then for any `g, h : G`,
   `c (g * h) = g • c h + c g` (exact `H^1(G, A)` Weil-Châtelet cocycle
   relation classifying torsors over a field `K`!)!
4. **Curve genus uniqueness from topological Euler characteristic and `b_1`:**
   for all `g₁, g₂ : ℕ`,
   `((2 : ℤ) - 2 * g₁ = 2 - 2 * g₂ → g₁ = g₂)` AND `(2 * g₁ = 2 * g₂ → g₁ = g₂)`!

What is not formalized: étale cohomology invariance of torsors or the
Weil-Châtelet group `H^1(K, A)` as a scheme-theoretic moduli space.

Credit: @yhay81
-/

namespace OMA.S_mo_76777

theorem main :
    (∀ (A X : Type) [AddCommGroup A] [AddTorsor A X] (x₀ : X),
      ∃ e : A ≃ X, (∀ a b : A, e (a + b) = a +ᵥ e b) ∧ e 0 = x₀ ∧ Nat.card X = Nat.card A) ∧
    (∀ (A X Y : Type) [AddCommGroup A] [AddTorsor A X] [AddTorsor A Y] (x₀ : X) (y₀ : Y),
      ∃ f : X ≃ Y, (∀ (a : A) (x : X), f (a +ᵥ x) = a +ᵥ f x) ∧ f x₀ = y₀) ∧
    (∀ (G A X : Type) [Group G] [AddCommGroup A] [AddTorsor A X]
      (actA : G → A →+ A) (actX : G →* Equiv.Perm X),
      (∀ (g : G) (a : A) (x : X), actX g (a +ᵥ x) = actA g a +ᵥ actX g x) →
      ∀ (x₀ : X) (c : G → A), (∀ g : G, actX g x₀ = c g +ᵥ x₀) →
      ∀ g h : G, c (g * h) = actA g (c h) + c g) ∧
    (∀ g₁ g₂ : ℕ,
      ((2 : ℤ) - 2 * (g₁ : ℤ) = 2 - 2 * (g₂ : ℤ) → g₁ = g₂) ∧
      (2 * g₁ = 2 * g₂ → g₁ = g₂)) := by
  sorry

end OMA.S_mo_76777
