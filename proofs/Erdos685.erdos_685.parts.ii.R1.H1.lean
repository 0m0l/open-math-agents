import OMAReductions.R_Erdos685_erdos_685_parts_ii_R1

open Filter
open scoped ArithmeticFunction.omega

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_ii_R1.H1 := by
  rintro ⟨m, hm1, hH⟩
  refine ⟨m, by exact_mod_cast hm1, fun ε hε δ hδ => ?_⟩
  obtain ⟨a, ha⟩ := exists_nat_gt (1 / ε + 2)
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / δ + 1)
  have hb0 : (0:ℝ) < b := by linarith [one_div_pos.2 hδ]
  have ha0 : (0:ℝ) < a := by linarith [one_div_pos.2 hε]
  have := (one_div_le hb0 hδ).2 (by linarith)
  obtain ⟨N, hN⟩ := hH a b (by exact_mod_cast (show (1:ℝ) < a by linarith [one_div_pos.2 hε])) (by exact_mod_cast hb0)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn k hk1 hk2
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have := hN n ((le_max_left _ _).trans hn) k (by rwa [← Real.rpow_natCast]) ?_
  · have : ω (n.choose k) = (n.choose k).primeFactors.card := rfl
    rw [this]
    nlinarith [abs_nonneg (((n.choose k).primeFactors.card : ℝ) - k * Erdos685.primeRecipSum k n), one_div_pos.2 hb0]
  have h1 := Real.rpow_le_rpow_of_exponent_le hnR (show 1 - ε ≤ 1 - 1 / (a:ℝ) by linarith [(one_div_le ha0 hε).2 (by linarith)])
  have := pow_le_pow_left₀ (Nat.cast_nonneg k) (hk2.trans h1) a
  rw [← Real.rpow_natCast ((n:ℝ) ^ (1 - 1 / (a:ℝ))) a, ← Real.rpow_mul (by positivity), show (1 - 1 / (a : ℝ)) * a = ((a - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by exact_mod_cast (show (1:ℝ) ≤ a by linarith [one_div_pos.2 hε]))]; field_simp; simp, Real.rpow_natCast] at this
  exact_mod_cast this
