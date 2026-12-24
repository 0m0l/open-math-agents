import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1
open Real

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R4.H2.R1.H1
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1.H1 := by
  intro C c A hc hA
  have htend : Filter.Tendsto (fun j : ℕ => exp ((c / 2) * log (j : ℝ) ^ A))
      Filter.atTop Filter.atTop := by
    apply tendsto_exp_atTop.comp
    apply Filter.Tendsto.const_mul_atTop (by positivity)
    exact (tendsto_rpow_atTop hA).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [htend.eventually_ge_atTop C] with j hj
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hpos := exp_pos (-(c / 2) * log (j : ℝ) ^ A)
  have he : exp (-c * log (j : ℝ) ^ A) =
      exp (-(c / 2) * log (j : ℝ) ^ A) * exp (-(c / 2) * log (j : ℝ) ^ A) := by
    rw [← exp_add]
    congr 1
    ring
  have hinv : exp ((c / 2) * log (j : ℝ) ^ A) *
      exp (-(c / 2) * log (j : ℝ) ^ A) = 1 := by
    rw [← exp_add, show (c / 2) * log (j : ℝ) ^ A + -(c / 2) * log (j : ℝ) ^ A = 0 by ring,
      exp_zero]
  have hCe : C * exp (-(c / 2) * log (j : ℝ) ^ A) ≤ 1 := by
    calc C * exp (-(c / 2) * log (j : ℝ) ^ A)
        ≤ exp ((c / 2) * log (j : ℝ) ^ A) * exp (-(c / 2) * log (j : ℝ) ^ A) :=
          mul_le_mul_of_nonneg_right hj hpos.le
      _ = 1 := hinv
  rw [he]
  calc C * 2 ^ j * (exp (-(c / 2) * log (j : ℝ) ^ A) * exp (-(c / 2) * log (j : ℝ) ^ A))
      = (2 ^ j * exp (-(c / 2) * log (j : ℝ) ^ A)) *
          (C * exp (-(c / 2) * log (j : ℝ) ^ A)) := by ring
    _ ≤ (2 ^ j * exp (-(c / 2) * log (j : ℝ) ^ A)) * 1 :=
        mul_le_mul_of_nonneg_left hCe (mul_nonneg h2.le hpos.le)
    _ = 2 ^ j * exp (-(c / 2) * log (j : ℝ) ^ A) := by ring
