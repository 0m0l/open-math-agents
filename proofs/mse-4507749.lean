import OMAStatements.S_mse_4507749
import Mathlib

/-!
Expand each zeta value as its (summable, nonnegative) Dirichlet series and push `ofReal` inside.
Similarly exp x - 1 - x is the tail of the exponential series, a nonnegative summable series.
Both sides become double sums of the same nonnegative terms, which commute in `ℝ≥0∞`.
-/

theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := by
  have hs : ∀ n : ℕ, Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^(n+2)) := by
    intro n
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega : 1 < n+2))
    simpa using h
  have hL : ∀ n : ℕ, ENNReal.ofReal (OMA.S_mse_4507749.zeta (n+2) / (Nat.factorial (n+2) : ℝ)) =
      ∑' k : ℕ, ENNReal.ofReal (1/((k:ℝ)+1)^(n+2) / (Nat.factorial (n+2) : ℝ)) := by
    intro n
    rw [OMA.S_mse_4507749.zeta, ← tsum_div_const]
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((hs n).div_const _)
  have he : ∀ x : ℝ, Real.exp x - 1 - x = ∑' n : ℕ, x^(n+2) / (Nat.factorial (n+2) : ℝ) := by
    intro x
    have h1 := (Real.summable_pow_div_factorial x).sum_add_tsum_nat_add 2
    rw [Real.exp_eq_exp_ℝ, congr_fun NormedSpace.exp_eq_tsum_div x, ← h1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one, zero_add]
    ring
  have hR : ∀ k : ℕ, ENNReal.ofReal (Real.exp (1/((k:ℝ)+1)) - 1 - 1/((k:ℝ)+1)) =
      ∑' n : ℕ, ENNReal.ofReal (1/((k:ℝ)+1)^(n+2) / (Nat.factorial (n+2) : ℝ)) := by
    intro k
    rw [he, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_nat_add_iff 2).2 (Real.summable_pow_div_factorial _))]
    exact tsum_congr fun n => by rw [one_div_pow]
  rw [tsum_congr hL, tsum_congr hR]
  exact ENNReal.tsum_comm
