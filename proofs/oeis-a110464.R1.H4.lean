import OMAReductions.R_oeis_a110464_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a110464_R1.H4 := by
  intro q hq a
  have hrec : ∀ k : ℕ, ArithmeticFunction.sigma 1 (q ^ (k + 1)) =
      q * ArithmeticFunction.sigma 1 (q ^ k) + 1 := by
    intro k
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq, ArithmeticFunction.sigma_one_apply_prime_pow hq,
      Finset.sum_range_succ' _ (k + 1), Finset.mul_sum, pow_zero]
    first
      | (congr 1; exact Finset.sum_congr rfl fun i _ => pow_succ' q i)
      | (congr 1; exact Finset.sum_congr rfl fun i _ => by ring)
      | simp [pow_succ, mul_comm]
  have h0 : ArithmeticFunction.sigma 1 (q ^ 0) = 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]; simp
  have hge : ∀ k : ℕ, 1 ≤ ArithmeticFunction.sigma 1 (q ^ k) := by
    intro k
    cases k with
    | zero => exact le_of_eq h0.symm
    | succ n => rw [hrec n]; exact Nat.le_add_left 1 _
  have hpos : ∀ k : ℕ, (0 : ℝ) < (ArithmeticFunction.sigma 1 (q ^ k) : ℝ) := by
    intro k
    have h := hge k
    have h' : (1 : ℝ) ≤ (ArithmeticFunction.sigma 1 (q ^ k) : ℝ) := by exact_mod_cast h
    linarith
  have hrecR : ∀ k : ℕ, (ArithmeticFunction.sigma 1 (q ^ (k + 1)) : ℝ) =
      (q : ℝ) * (ArithmeticFunction.sigma 1 (q ^ k) : ℝ) + 1 := by
    intro k
    have h := hrec k
    exact_mod_cast h
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  refine ⟨?_, ?_, ?_⟩
  · rw [hrecR 0, h0]
    simp
  · have hp := hpos a
    first
      | rw [lt_div_iff₀ hp, hrecR a]
      | rw [lt_div_iff hp, hrecR a]
    linarith
  · have hp0 := hpos a
    have hp1 := hpos (a + 1)
    first
      | rw [div_lt_div_iff₀ hp1 hp0, hrecR (a + 1), hrecR a]
      | rw [div_lt_div_iff hp1 hp0, hrecR (a + 1), hrecR a]
    nlinarith [mul_pos (sub_pos.mpr hq1) hp0]
