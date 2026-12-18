import Mathlib

/-!
# Almost disjoint sets at higher cardinals

Source: https://mathoverflow.net/questions/501555
Credit: @kent234535

Let `α` be the least limit ordinal admitting a sequence `(X_i : i < (2^ℵ₀)⁺)` of cofinal
subsets of `α` such that `X_i ∩ X_j` is bounded in `α` for all `i < j < (2^ℵ₀)⁺`.
We show that such a least limit ordinal `α` exists (with `α ≤ ((2^ℵ₀)⁺).ord`) and cannot
have countable cofinality (`ℵ₀ < α.cof`).
-/

namespace OMA.S_mo_501555

/-- The cardinal `(2^ℵ₀)⁺`. -/
noncomputable def cSucc : Cardinal.{0} :=
  Order.succ ((2 : Cardinal.{0}) ^ Cardinal.aleph0)

/-- An ordinal `γ` admits a `(2^ℵ₀)⁺`-sequence of cofinal subsets with pairwise bounded
intersections. -/
def HasAlmostDisjointCofinal (γ : Ordinal.{0}) : Prop :=
  ∃ X : Ordinal.{0} → Set Ordinal.{0},
    (∀ i < cSucc.ord, X i ⊆ Set.Iio γ ∧ ∀ β < γ, ∃ x ∈ X i, β ≤ x) ∧
    (∀ i j, i < j → j < cSucc.ord → ∃ δ < γ, ∀ x ∈ X i ∩ X j, x < δ)

/-- The least limit ordinal `α` admitting such a family exists and has uncountable cofinality. -/
theorem main :
    ∃ α : Ordinal.{0},
      IsLeast {γ : Ordinal.{0} | Order.IsSuccLimit γ ∧ HasAlmostDisjointCofinal γ} α ∧
      Cardinal.aleph0 < α.cof := by
  sorry

end OMA.S_mo_501555
