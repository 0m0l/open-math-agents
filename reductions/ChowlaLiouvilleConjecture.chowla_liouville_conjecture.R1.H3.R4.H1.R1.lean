import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4

-- Credit: @Oceanswave

/-!
# Quadratic-scale sparse Cesàro reduction for even-order Chowla correlations

Reduces `OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4.H1` (even-order
Cesàro Chowla correlations for `k + 1 ≥ 4` points) from arbitrary cutoffs `N → ∞` to the sparse
quadratic subsequence `N = m ^ 2`.

* `H1` (quadratic-scale Cesàro criterion): for any bounded sequence `f : ℕ → ℝ` with `|f n| ≤ 1`,
  cancellation of the Cesàro averages along perfect squares `N = m ^ 2` implies cancellation along
  all `N → ∞`, since intermediate intervals `(m ^ 2, (m + 1) ^ 2)` have length `≤ 2 m = o(m ^ 2)`.
* `H2`: the even-order Chowla conjecture evaluated only at quadratic cutoffs `N = m ^ 2`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H1_R1

def H1 : Prop :=
  ∀ f : ℕ → ℝ, (∀ n : ℕ, |f n| ≤ 1) →
    Filter.Tendsto
      (fun m : ℕ => (∑ n ∈ Finset.Icc 1 (m ^ 2), f n) / ((m ^ 2 : ℕ) : ℝ))
      Filter.atTop (nhds 0) →
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ))
      Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i : Fin k, 0 < g i) →
    Filter.Tendsto
      (fun m : ℕ =>
        (∑ n ∈ Finset.Icc 1 (m ^ 2),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / ((m ^ 2 : ℕ) : ℝ))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4.H1 := by
  intro h1 h2 k hk hodd g hmono hpos
  have hliouv : ∀ m : ℕ, |(ArithmeticFunction.liouville m : ℝ)| ≤ 1 := by
    intro m
    by_cases hm : m = 0
    · rw [hm, ArithmeticFunction.map_zero, Int.cast_zero, abs_zero]
      norm_num
    · rw [ArithmeticFunction.liouville_apply hm]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
  have hbd : ∀ n : ℕ,
      |(ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)| ≤ 1 := by
    intro n
    rw [abs_mul, Finset.abs_prod]
    have hprod : ∏ i : Fin k, |(ArithmeticFunction.liouville (n + g i) : ℝ)| ≤ 1 :=
      Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hliouv (n + g i))
    exact mul_le_one₀ (hliouv n) (Finset.prod_nonneg (fun i _ => abs_nonneg _)) hprod
  exact h1 _ hbd (h2 k hk hodd g hmono hpos)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H1_R1
