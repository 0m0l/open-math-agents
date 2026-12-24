import Mathlib

/-!
# The k-fold Erdős–Szemerédi sum–product conjecture for integers

Source: https://arxiv.org/abs/math/0309055 (Bourgain and Chang, On the size of k-fold sum and
product sets of integers, Section 1, conjecture (ii))

For a finite set `A ⊆ ℤ` with `|A| = N` and an integer `k ≥ 2`, let
`kA = A + ⋯ + A = {a₁ + ⋯ + aₖ : aᵢ ∈ A}` be the `k`-fold sum set and
`A^(k) = A ⋯ A = {a₁ ⋯ aₖ : aᵢ ∈ A}` the `k`-fold product set; repetitions are allowed (the
`aᵢ` need not be distinct). Erdős and Szemerédi conjectured that
`|2A| + |A^(2)| > c_ε N^(2 - ε)` for all `ε > 0` (conjecture (i)), and more generally, for
`k ≥ 2` an integer, `|kA| + |A^(k)| > c_ε N^(k - ε)` for all `ε > 0` (conjecture (ii)).
The problem page asks: for every integer `k ≥ 2` and real `ε > 0`, is there a constant
`c_{k,ε} > 0` such that every nonempty finite `A ⊆ ℤ` satisfies
`|kA| + |A^(k)| > c_{k,ε} |A|^(k - ε)`?

Conventions:
- The yes/no question is stated as the affirmative proposition, which is conjecture (ii);
  its case `k = 2` is conjecture (i).
- `A` ranges over nonempty `Finset ℤ`, as on the problem page (for `A = ∅` the left side is `0`
  and the right side is not negative, so the strict inequality fails); `A` may contain `0` and
  negative integers.
- `kA` is the iterated pointwise sum `k • A` of Mathlib (`Finset.nsmul`, from the `Pointwise`
  scope): `A + ⋯ + A` with `k` summands, not the dilate `{k * a : a ∈ A}`. `A^(k)` is the
  pointwise power `A ^ k = A * ⋯ * A` (`Finset.npow`). Membership: `Finset.mem_nsmul`,
  `Finset.mem_pow`.
- `k : ℕ` with `2 ≤ k` and `ε : ℝ` with `0 < ε`. The constant `c : ℝ`, `0 < c`, is chosen after
  `k` and `ε` and before `A`, so it depends on `k` and `ε` only (the source writes `c_ε` with
  `k` fixed).
- `|A|^(k - ε)` is the real power `(A.card : ℝ) ^ ((k : ℝ) - ε)` (`Real.rpow`); its base is at
  least `1` because `A` is nonempty. The cardinalities `Finset.card` are cast to `ℝ`.
- The inequality is strict, as in the source.

Credit: @cenyejinxi
-/

open scoped Pointwise

namespace OMA.S_the_k_fold_erdos_szemeredi_sum_product_conjecture_for_intege_p_0090

theorem main :
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ, A.Nonempty →
        ((k • A).card + (A ^ k).card : ℝ) > c * (A.card : ℝ) ^ ((k : ℝ) - ε) := by
  sorry

end OMA.S_the_k_fold_erdos_szemeredi_sum_product_conjecture_for_intege_p_0090
