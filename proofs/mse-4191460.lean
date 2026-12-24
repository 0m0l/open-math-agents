import OMAStatements.S_mse_4191460

-- Shorter proof by @MMexicann. Clear denominators and bound the partial sums inductively.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mse-4191460.lean#L6-L38 (via LTS Wiki)
open OMA.S_mse_4191460 ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem OMA.solution : type_of% @OMA.S_mse_4191460.main := by
  intro p k m hp h5
  have L : 4 * σ 1 (p ^ k) < 5 * p ^ k := by
    rw [sigma_one_apply_prime_pow hp]
    induction k with
    | zero => norm_num
    | succ k h =>
      rw [Finset.sum_range_succ]
      nlinarith [pow_succ p k, Nat.mul_le_mul_left (p^k) h5]
  unfold abundancy
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num), mul_comm]
    exact_mod_cast L
  intro hc hm e
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow k 2)] at e
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  have l := Nat.mul_lt_mul_of_pos_right L (sigma_pos 1 (m^2) (by positivity))
  have g : 8 * m^2 < σ 1 (m^2) * 5 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p^k))
    nlinarith only [e, l]
  exact_mod_cast g
