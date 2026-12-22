import OMAStatements.S_mo_239682
import Mathlib

/-!
The sum equals r^s (r^n - 1)/(r - 1) by the geometric sum formula. Since |r| = 1, its norm is
at most 2/|r - 1|, and dividing by n gives the bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hr1 _
  have hsum : ∑ j ∈ Finset.range n, r ^ (s + j) = r ^ s * ((r ^ n - 1) / (r - 1)) := by
    rw [← geom_sum_eq hr1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => pow_add r s j
  have hnorm : ‖r ^ n - 1‖ ≤ 2 := by
    calc ‖r ^ n - 1‖ ≤ ‖r ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hr, one_pow, norm_one]; norm_num
  rw [hsum, norm_div, norm_mul, norm_div, norm_pow, hr, one_pow, one_mul, Complex.norm_natCast,
    div_div]
  calc ‖r ^ n - 1‖ / (‖r - 1‖ * n) ≤ 2 / (‖r - 1‖ * n) := by gcongr
    _ = 2 / (n * ‖r - 1‖) := by rw [mul_comm]
