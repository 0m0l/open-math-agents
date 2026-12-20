import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1_H2_R1
open Real
-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R3.H2.R1.H2.R1
-- Credit: @muhuuh

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1_H2_R1.H1 := by
  intro N S A B hA hB hS hpos hN4
  have hcard : S.card ≤ N := by
    have h := Finset.card_le_card hS
    rw [Nat.card_Icc] at h
    omega
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
  have hx : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hSpos]
    have h : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
    linarith
  have hlog4 : (1 : ℝ) < log 4 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have h := exp_one_lt_d9
    linarith
  have hlogx : log 4 ≤ log (4 * (N : ℝ) / (S.card : ℝ)) :=
    log_le_log (by norm_num) hx
  have hL1 : 1 ≤ log (4 * (N : ℝ) / (S.card : ℝ)) := by linarith
  have hpow : log (4 * (N : ℝ) / (S.card : ℝ)) ≤
      log (4 * (N : ℝ) / (S.card : ℝ)) ^ B := by
    calc log (4 * (N : ℝ) / (S.card : ℝ))
        = log (4 * (N : ℝ) / (S.card : ℝ)) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ log (4 * (N : ℝ) / (S.card : ℝ)) ^ B :=
          rpow_le_rpow_of_exponent_le hL1 hB
  have hP1 : 1 ≤ log (4 * (N : ℝ) / (S.card : ℝ)) ^ B := le_trans hL1 hpow
  have hAx : log 4 ≤ A * log (4 * (N : ℝ) / (S.card : ℝ)) ^ B := by
    nlinarith
  have hE : (4 : ℝ) ≤ exp (A * log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) := by
    calc (4 : ℝ) = exp (log 4) := (exp_log (by norm_num)).symm
      _ ≤ exp (A * log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) := exp_le_exp.mpr hAx
  have hEpos : (0 : ℝ) < exp (A * log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) :=
    exp_pos _
  rw [div_le_iff₀ hEpos]
  have hfloor : (N : ℝ) ≤ 4 * (((N - 1) / 2 : ℕ) : ℝ) := by
    have h : N ≤ 4 * ((N - 1) / 2) := by omega
    exact_mod_cast h
  have hM : (0 : ℝ) ≤ (((N - 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith
