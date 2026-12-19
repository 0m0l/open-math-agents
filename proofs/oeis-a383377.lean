import OMAStatements.S_oeis_a383377
import Mathlib

open PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a383377.main := by
  intro A h n _
  have k : Even (coeff n ((1 - X * A⁻¹.1) * (A.1 - ∑ j ∈ range (n + 1), (X * A⁻¹.1) ^ j))) := by
    rw [coeff_mul]
    refine even_sum _ fun p q => .mul_left ?_ _
    simp [mul_pow, coeff_X_pow_mul'] at q ⊢
    rw [eventually_constant_sum (N := p.2 + 1), h, ← sum_sub_distrib]
    apply even_sum
    all_goals grind [even_abs]
  rw [mul_sub, mul_neg_geom_sum] at k
  simp [sub_mul, mul_assoc, mul_pow, coeff_X_pow_mul'] at k
  grind [coeff_X, coeff_one]
