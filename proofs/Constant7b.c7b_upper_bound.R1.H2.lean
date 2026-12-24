import OMAReductions.R_Constant7b_c7b_upper_bound_R1

/-!
Proof of `OMA.R_Constant7b_c7b_upper_bound_R1.H2`.

Write `q = 10 ^ 143` and `δ = p - q > 0`. Since `n ^ δ → ∞`, eventually `C / c < n ^ δ`.
For such `n ≥ 1`, `n ^ p = n ^ q * n ^ δ`, and `C / n ^ p < c / n ^ q` is
`C * n ^ q < c * n ^ q * n ^ δ`.
-/

open Filter

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1.H2 := by
  intro c C hc hC p hp
  generalize (10 : ℝ) ^ 143 = q at *
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_rpow_atTop (by linarith : 0 < p - q)).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop (C / c))
  refine ⟨max N 1, fun n hn => ?_⟩
  have h0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have key : C / c < (n : ℝ) ^ (p - q) := hN n (le_of_max_le_left hn)
  have hp' : (n : ℝ) ^ p = n ^ q * n ^ (p - q) := by rw [← Real.rpow_add h0]; ring
  rw [div_lt_iff₀ hc] at key
  rw [div_lt_div_iff₀ (by rw [hp']; positivity) (by positivity), hp']
  nlinarith [mul_lt_mul_of_pos_right key (Real.rpow_pos_of_pos h0 q)]
