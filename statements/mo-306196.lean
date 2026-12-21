import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Logic.Function.Iterate

/-! # Non-abelian 1-cocycles and 1-coboundaries for an endomorphism action of ℕ
Source: https://mathoverflow.net/questions/306196 (question body and third comment)

Let `G` be a group and `φ : G →* G` a group endomorphism (defining the action of `ℕ`
by iterates `φ^[n]`). Call `α : ℕ → G` a 1-cocycle if
`∀ m n : ℕ, α (m + n) = α m * φ^[m] (α n)`, and a 1-coboundary if there exists
`B : G` such that `∀ n : ℕ, α n = B⁻¹ * φ^[n] B`. Then:
1. Every 1-coboundary `n ↦ B⁻¹ * φ^[n] B` is a 1-cocycle.
2. Every element `A : G` is the value `α 1` of a unique 1-cocycle `α : ℕ → G`.
3. A 1-cocycle `α` is a 1-coboundary if and only if there exists `B : G` with
   `α 1 = B⁻¹ * φ B` (equivalently `∃ C : G, C = α 1 * φ C`).

Credit: @yhay81

This formalizes the monoid 1-cocycle and 1-coboundary characterization of the
vanishing of `H¹(ℕ, G)` from the question body and third comment; it does not address
the question's main problem of determining which linear algebraic groups `𝔾` over a
finite field satisfy `H¹(ℕ, 𝔾(k_E^sep)) = 1`.
-/

namespace OMA.S_mo_306196

def IsOneCocycle {G : Type} [Group G] (φ : G →* G) (α : ℕ → G) : Prop :=
  ∀ m n : ℕ, α (m + n) = α m * φ^[m] (α n)

def IsOneCoboundary {G : Type} [Group G] (φ : G →* G) (α : ℕ → G) : Prop :=
  ∃ B : G, ∀ n : ℕ, α n = B⁻¹ * φ^[n] B

theorem main :
    ∀ (G : Type) [Group G] (φ : G →* G),
      (∀ B : G, IsOneCocycle φ (fun n => B⁻¹ * φ^[n] B)) ∧
      (∀ A : G, ∃! α : ℕ → G, IsOneCocycle φ α ∧ α 1 = A) ∧
      (∀ α : ℕ → G, IsOneCocycle φ α →
        (IsOneCoboundary φ α ↔ ∃ B : G, α 1 = B⁻¹ * φ B)) := by
  sorry

end OMA.S_mo_306196
