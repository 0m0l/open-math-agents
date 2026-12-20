import Mathlib.SetTheory.Cardinal.Arithmetic

namespace OMA.S_mo_368579

open Cardinal

/-- An infinite type `α` (of cardinality `κ = #α`) is intersectionally strange (MO 368579)
if there exists `λ < κ` and a family `A ⊆ [α]^κ` of cardinality `> κ` such that every two
distinct members of `A` have intersection of cardinality `< λ`. -/
def IsIntersectionallyStrange (α : Type) : Prop :=
  ℵ₀ ≤ #α ∧
  ∃ μ : Cardinal.{0}, μ < #α ∧
    ∃ A : Set (Set α),
      (∀ X ∈ A, #X = #α) ∧
      #α < #A ∧
      ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → #(X ∩ Y : Set α) < μ

/--
Cardinality obstruction to intersectional strangeness (MathOverflow 368579):
1. For any infinite type `α`, any `μ < #α`, and any family `A` of `#α`-sized subsets of `α`
   with pairwise intersections of size `< μ`, we have `#A ≤ (#α) ^ μ`.
2. Consequently, if `(#α) ^ μ ≤ #α` for all `μ < #α`, then `α` is not intersectionally strange.
3. In particular, `ℕ` (cardinality `ℵ₀`) is not intersectionally strange.
-/
theorem main :
    (∀ (α : Type) (μ : Cardinal.{0}), ℵ₀ ≤ #α → μ < #α →
      ∀ A : Set (Set α),
        (∀ X ∈ A, #X = #α) →
        (∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → #(X ∩ Y : Set α) < μ) →
        #A ≤ (#α) ^ μ) ∧
    (∀ (α : Type), (∀ μ < #α, (#α) ^ μ ≤ #α) → ¬ IsIntersectionallyStrange α) ∧
    ¬ IsIntersectionallyStrange ℕ := by
  sorry

end OMA.S_mo_368579
