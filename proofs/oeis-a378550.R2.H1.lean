import OMAReductions.R_oeis_a378550_R2
import Mathlib

-- Step oeis-a378550.R2.H1: For n = 2^k the divisor sum is 2^(k+1) - 1, so sigma(n) + 1 = 2n: the first indicator is 1, the power-of-two indicator is 1 because k < 2^k, and the nondeficient indicator is 0.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_oeis_a378550_R2.H1 := by
  show ∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, n = 2 ^ k) → OMA.S_oeis_a378550.a n = OMA.S_oeis_a378550.pow2Ind n + OMA.S_oeis_a378550.nondefInd n
  rintro n hn ⟨k, rfl⟩
  have hgeo : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 ^ i + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hs : ArithmeticFunction.sigma 1 (2 ^ k) + 1 = 2 * 2 ^ k := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, hgeo (k + 1), pow_succ]
    ring
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have hno : ¬ 2 * 2 ^ k ≤ ArithmeticFunction.sigma 1 (2 ^ k) := by
    intro h
    linarith
  unfold OMA.S_oeis_a378550.a OMA.S_oeis_a378550.pow2Ind OMA.S_oeis_a378550.nondefInd
  rw [if_pos hs.ge, if_pos ⟨k, Nat.lt_succ_of_lt hlt, rfl⟩, if_neg hno]
