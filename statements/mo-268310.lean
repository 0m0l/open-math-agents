import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

namespace OMA.S_mo_268310

open Cardinal Ordinal

/-- The collection `[α]^ω` of countably infinite subsets of `α`. -/
def CountableSubsets (α : Type) : Type :=
  {S : Set α // #S = ℵ₀}

/-- The family of non-maximal-cardinality subsets of `[α]^ω`, i.e., subsets of cardinality
strictly less than `(#α) ^ ℵ₀`. -/
def NonMaximalFamily (α : Type) : Set (Set (CountableSubsets α)) :=
  {X : Set (CountableSubsets α) | #X < (#α) ^ ℵ₀}

/--
Cardinality of `[α]^ω` and σ-completeness of the non-maximal-cardinality ideal
(MathOverflow 268310):
For every infinite type `α` (`ℵ₀ ≤ #α`):
1. `#[α]^ω = (#α) ^ ℵ₀`.
2. `ℵ₀ < ((#α) ^ ℵ₀).ord.cof` (by König's theorem).
3. The family `NonMaximalFamily α` of subsets of `[α]^ω` of cardinality `< (#α) ^ ℵ₀` is a
   proper, downward-closed, countably additive (σ-complete) ideal on `[α]^ω`.
-/
theorem main :
    ∀ (α : Type), ℵ₀ ≤ #α →
      #(CountableSubsets α) = (#α) ^ ℵ₀ ∧
      ℵ₀ < ((#α) ^ ℵ₀).ord.cof ∧
      Set.univ ∉ NonMaximalFamily α ∧
      (∀ X Y : Set (CountableSubsets α), X ⊆ Y → Y ∈ NonMaximalFamily α → X ∈ NonMaximalFamily α) ∧
      (∀ f : ℕ → Set (CountableSubsets α),
        (∀ n, f n ∈ NonMaximalFamily α) → (⋃ n, f n) ∈ NonMaximalFamily α) := by
  sorry

end OMA.S_mo_268310
