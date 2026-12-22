import OMAReductions.R_oeis_a165660_R1

-- Reduction oeis-a165660.R1.H2.R1 of step oeis-a165660.R1.H2.
-- Credit: @MBimrose
--
-- Step `H2` asks for a two-sided *relative* Chebyshev estimate with constant `1/1000`:
--   `∀ t ≥ 4e7/11, (1 - 1/1000) t ≤ theta t ≤ (1 + 1/1000) t`.
-- Both sides are one-line corollaries of explicit estimates of Dusart
-- (`Estimates of Some Functions Over Primes without R.H.`, arXiv:1002.0442, 2010):
--   * Theorem 5.2, row `k = 2`, `eta = 0.2`:  `|theta x - x| < 0.2 x / (log x)^2` for `x ≥ 3 594 641`;
--   * Proposition 5.1:                        `theta x - x < x / 36260` for `x > 0`.
-- The threshold `4e7/11 = 3636363.63…` is above `3 594 641`, and `log(4e7/11) > 15`, so
-- `0.2/(log x)^2 < 1/1000` on the whole range: the relative constant `1/1000` is the routine
-- numerical part, and the two published estimates are the real input. Each is one step.

namespace OMA.R_oeis_a165660_R1_H2_R1

/-- Dusart 2010, Theorem 5.2 (`k = 2`, `eta = 0.2`), lower side: the deficit `x - theta x` is
below `0.2 x/(log x)^2` from `3 594 641` on. -/
def H1 : Prop :=
  ∀ x : ℝ, 3594641 ≤ x → x - 0.2 * x / (Real.log x) ^ 2 ≤ Chebyshev.theta x

/-- Dusart 2010, Proposition 5.1: the excess `theta x - x` is below `x/36260` for every `x > 0`. -/
def H2 : Prop :=
  ∀ x : ℝ, 0 < x → Chebyshev.theta x ≤ x + x / 36260

lemma A_ge : (3594641 : ℝ) ≤ 40000000 / 11 := by norm_num

lemma A_pos : (0 : ℝ) < 40000000 / 11 := by norm_num

lemma exp15_lt_A : Real.exp 15 < (40000000 : ℝ) / 11 := by
  have h15 : Real.exp 15 = (Real.exp 1) ^ 15 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h1 : (Real.exp 1) ^ 15 < (2.7182818286 : ℝ) ^ 15 := by
    gcongr
  have h2 : (2.7182818286 : ℝ) ^ 15 < 3269018 := by norm_num
  have h3 : (3269018 : ℝ) < (40000000 : ℝ) / 11 := by norm_num
  linarith

lemma logA_gt : (15 : ℝ) < Real.log (40000000 / 11 : ℝ) :=
  (Real.lt_log_iff_exp_lt A_pos).mpr exp15_lt_A

theorem main : H1 → H2 → OMA.R_oeis_a165660_R1.H2 := by
  intro h1 h2 t ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le A_pos ht
  have hlog : (15 : ℝ) < Real.log t :=
    lt_of_lt_of_le logA_gt (Real.log_le_log A_pos ht)
  have hsq : (225 : ℝ) < (Real.log t) ^ 2 := by nlinarith
  have hsmall : 0.2 / (Real.log t) ^ 2 < 1 / 1000 := by
    have hpos : (0 : ℝ) < (Real.log t) ^ 2 := by positivity
    rw [div_lt_iff₀ hpos]
    nlinarith
  have hlo := h1 t (le_trans A_ge ht)
  have hhi := h2 t ht0
  constructor
  · have hdeficit : 0.2 * t / (Real.log t) ^ 2 < t / 1000 := by
      calc 0.2 * t / (Real.log t) ^ 2 = (0.2 / (Real.log t) ^ 2) * t := by ring
        _ < (1 / 1000) * t := by
            exact mul_lt_mul_of_pos_right hsmall ht0
        _ = t / 1000 := by ring
    nlinarith
  · have hmono : t / 36260 ≤ t / 1000 :=
      div_le_div_of_nonneg_left ht0.le (by norm_num) (by norm_num)
    linarith

end OMA.R_oeis_a165660_R1_H2_R1
