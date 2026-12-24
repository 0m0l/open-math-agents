import OMAReductions.R_oeis_a005432_R1_H2_R1

open Filter OMA.S_oeis_a005432

theorem OMA.solution : OMA.R_oeis_a005432_R1_H2_R1.H1 := by
  intro bound b hb
  have hgap : 0 < 16 * b - Real.log 2 := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log 2 / (16 * b - Real.log 2))
  have hkpos : 0 < (k : ℝ) := lt_trans (div_pos hlog hgap) hk
  have hcoeff : ((k : ℝ) + 1) * Real.log 2 < 16 * k * b := by
    have := (div_lt_iff₀ hgap).mp hk
    linarith only [this]
  obtain ⟨N, hN⟩ := bound k (by exact_mod_cast hkpos)
  apply eventually_atTop.2
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn))
  apply (div_lt_iff₀ (sq_pos_of_pos hnpos)).2
  by_cases ha : a n = 0
  · rw [ha, Nat.cast_zero, Real.log_zero]
    have hbpos : 0 < b := by linarith
    positivity
  have hpow : (a n : ℝ) ^ (16 * k) ≤ (2 : ℝ) ^ ((k + 1) * n ^ 2) := by
    exact_mod_cast hN n ((le_max_left N 1).trans hn)
  have hapos : 0 < (a n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  have H := Real.log_le_log (pow_pos hapos _) hpow
  rw [Real.log_pow, Real.log_pow] at H
  push_cast at H
  have hstrict := mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos hnpos)
  apply lt_of_mul_lt_mul_left (a := 16 * (k : ℝ)) _ (by positivity)
  linarith only [H, hstrict]
