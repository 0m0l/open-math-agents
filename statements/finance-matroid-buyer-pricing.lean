import Mathlib

/-!
# Dütting–Végh conjecture: prices that coordinate two matroid buyers

Source: https://arxiv.org/abs/2007.08759 (Bérczi, Kakimura and Kobayashi, Conjecture 1, attributed to Dütting and Végh)
Problem page: https://lefttosolve.com/p/finance-matroid-buyer-pricing
Credit: @nlhoahiep

Let `M₁, M₂` be matroids on a finite ground set `S` such that `S` is the disjoint union of a basis of `M₁` and a basis
of `M₂`. Conjecture: there is a price function `p : S → ℝ` such that for every basis `X` of `M₁` of minimum total price,
`S ∖ X` is a basis of `M₂`, and for every basis `Y` of `M₂` of minimum total price, `S ∖ Y` is a basis of `M₁`.

Formalisation: the elements live in a finite type `α` and `S` is a subset of it, the common ground set of `M₁` and `M₂`.
Prices are given on all of `α`; only their values on `S` matter, since bases lie in `S`.
-/

namespace OMA.S_finance_matroid_buyer_pricing

open scoped Classical

/-- The total price of a set. -/
noncomputable def price {α : Type} [Fintype α] (p : α → ℝ) (X : Set α) : ℝ :=
  ∑ x ∈ Finset.univ.filter (· ∈ X), p x

/-- `X` is a basis of `M` of minimum total price. -/
def IsCheapestBase {α : Type} [Fintype α] (M : Matroid α) (p : α → ℝ) (X : Set α) : Prop :=
  M.IsBase X ∧ ∀ X', M.IsBase X' → price p X ≤ price p X'

/-- The Dütting–Végh conjecture. -/
theorem main : ∀ (α : Type) [Fintype α] (S : Set α) (M₁ M₂ : Matroid α), M₁.E = S → M₂.E = S →
    (∃ B₁ B₂, M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = S) →
    ∃ p : α → ℝ, (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
      ∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y) := by
  sorry

end OMA.S_finance_matroid_buyer_pricing
