import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R1
import Mathlib

open Real
-- Step PartitionParity.bellaiche_nicolas.even.R1.H2: hypothesis H2 of reduction PartitionParity.bellaiche_nicolas.even.R1
-- Credit: @ivillar (original proof).
-- Strategy. For X >= e both sides are nonnegative and sqrt X log log X <= (1/c) F X.

open Filter Asymptotics in
theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_R1.H2 := by
  intro c F hc hF
  apply IsBigO.of_bound (1 / c)
  filter_upwards [eventually_ge_atTop (exp 1)] with X hX
  have := hF X (by linarith [add_one_le_exp 1])
  have h : 0 ≤ sqrt X * log (log X) :=
    mul_nonneg (sqrt_nonneg X) (log_nonneg ((le_log_iff_exp_le (by linarith [exp_pos 1])).2 hX))
  rw [norm_of_nonneg h, norm_of_nonneg (by nlinarith), div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
  linarith
