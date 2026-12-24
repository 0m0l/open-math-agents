import Mathlib

/-!
# Skewed index-one stable losses: does concentrating weights always lower the absolute loss in stochastic order?

Source: https://arxiv.org/abs/2612.06573
Credit: @SkylerIreland

Let `X` have the stable law `S_1(1, β, 0)`:
`E e^{itX} = exp(-|t| (1 + i β (2/π) sgn(t) ln|t|))`, `t ∈ ℝ`. Let `Y = |X|` and let
`Y_1, Y_2, …` be independent copies of `Y`. For `a, b ∈ ℝ≥0^n` with `∑ a_i = ∑ b_i` write
`a ⪰_M b` if for every `k` the sum of the `k` largest entries of `a` is at least that of `b`.
Write `U ≤_st V` if `P(U ≤ s) ≥ P(V ≤ s)` for every real `s`. Prove or disprove: for every
`β ∈ [-1, 1] \ {0}`, every `n ≥ 2` and all `a, b ∈ ℝ≥0^n` with `a ⪰_M b`,
`∑ a_i Y_i ≤_st ∑ b_i Y_i`.

`μ` is the law of `X`, given by its characteristic function (at `t = 0` the formula gives `1`,
with `log 0 = 0`), and `(Y_1, …, Y_n)` is `(|x_1|, …, |x_n|)` under the product measure `μ^n`. The
sum of the `k` largest entries of `b` is at most that of `a` exactly when every `k` entries of `b`
sum to at most some `k` entries of `a`.
-/

namespace OMA.S_finance_skewed_cauchy_diversification_order

open MeasureTheory

/-- The characteristic function of `S_1(1, β, 0)`. -/
noncomputable def stableChar (β t : ℝ) : ℂ :=
  Complex.exp (-((|t| : ℝ) : ℂ) *
    (1 + Complex.I * β * (2 / Real.pi) * Real.sign t * Real.log |t|))

/-- `a ⪰_M b`. -/
def Majorizes {n : ℕ} (a b : Fin n → ℝ) : Prop :=
  ∑ i, a i = ∑ i, b i ∧ ∀ T : Finset (Fin n), ∃ S : Finset (Fin n), S.card = T.card ∧
    ∑ i ∈ T, b i ≤ ∑ i ∈ S, a i

theorem main : ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → β ≠ 0 → ∀ μ : Measure ℝ,
    IsProbabilityMeasure μ → (∀ t, charFun μ t = stableChar β t) → ∀ n : ℕ, 2 ≤ n →
      ∀ a b : Fin n → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → Majorizes a b → ∀ s : ℝ,
        Measure.pi (fun _ => μ) {x | ∑ i, b i * |x i| ≤ s} ≤
          Measure.pi (fun _ => μ) {x | ∑ i, a i * |x i| ≤ s} := by
  sorry

end OMA.S_finance_skewed_cauchy_diversification_order
