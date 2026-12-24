import Mathlib

/-!
# Does every gross-substitutes market have a welfare-optimal dynamic pricing?

Source: https://arxiv.org/abs/1511.05646
Credit: @SkylerIreland

Prove or disprove: for every finite `M`, every `n ≥ 1` and all gross-substitutes valuations
`v_1, …, v_n` on `M`, there is `p ∈ ℝ≥0^M` such that for every buyer `i` and every `S ∈ D_p(v_i)`
some optimal allocation has `A_i = S`.

* A valuation is `v : 2^M → ℝ≥0` with `v(∅) = 0` and `v(S) ≤ v(T)` for `S ⊆ T`. For prices
  `p ∈ ℝ≥0^M`, `p(S) = ∑_{x ∈ S} p_x` and `D_p(v)` is the set of all `S ⊆ M` maximising
  `v(S) - p(S)`.
* `v` is gross substitutes if for all `p ≤ q` (coordinatewise) and every `A ∈ D_p(v)` there is
  `B ∈ D_q(v)` with `{x ∈ A : p_x = q_x} ⊆ B`.
* An allocation is a tuple `(A_1, …, A_n)` of pairwise disjoint subsets of `M` (items may be left
  over); it is optimal if it maximises `∑_i v_i(A_i)`.

Buyers are `Fin n`, bundles are `Finset M`, and prices are nonnegative real functions on `M`.
-/

namespace OMA.S_finance_gross_substitutes_dynamic_pricing

/-- `p(S) = ∑_{x ∈ S} p_x`. -/
def price {M : Type} (p : M → ℝ) (S : Finset M) : ℝ :=
  ∑ x ∈ S, p x

/-- `D_p(v)`: the bundles maximising `v(S) - p(S)`. -/
def Demand {M : Type} (v : Finset M → ℝ) (p : M → ℝ) : Set (Finset M) :=
  {S | ∀ T, v T - price p T ≤ v S - price p S}

/-- `v` is a valuation. -/
def IsValuation {M : Type} (v : Finset M → ℝ) : Prop :=
  (∀ S, 0 ≤ v S) ∧ v ∅ = 0 ∧ ∀ S T, S ⊆ T → v S ≤ v T

/-- `v` is gross substitutes. -/
def IsGS {M : Type} (v : Finset M → ℝ) : Prop :=
  ∀ p q : M → ℝ, (∀ x, 0 ≤ p x) → (∀ x, p x ≤ q x) → ∀ A ∈ Demand v p,
    ∃ B ∈ Demand v q, ∀ x ∈ A, p x = q x → x ∈ B

/-- An allocation: pairwise disjoint bundles. -/
def IsAllocation {M : Type} {n : ℕ} (A : Fin n → Finset M) : Prop :=
  ∀ i j, i ≠ j → Disjoint (A i) (A j)

/-- An optimal allocation. -/
def IsOptimal {M : Type} {n : ℕ} (v : Fin n → Finset M → ℝ) (A : Fin n → Finset M) : Prop :=
  IsAllocation A ∧ ∀ B, IsAllocation B → ∑ i, v i (B i) ≤ ∑ i, v i (A i)

theorem main : ∀ (M : Type) [Fintype M] [DecidableEq M] (n : ℕ), 1 ≤ n →
    ∀ v : Fin n → Finset M → ℝ, (∀ i, IsValuation (v i) ∧ IsGS (v i)) →
      ∃ p : M → ℝ, (∀ x, 0 ≤ p x) ∧ ∀ i, ∀ S ∈ Demand (v i) p, ∃ A, IsOptimal v A ∧ A i = S := by
  sorry

end OMA.S_finance_gross_substitutes_dynamic_pricing
