import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3
import Mathlib

/-!
`s ≤ N` gives `4N / s ≥ 4`, so `L = log (4N / s) ≥ log 4 ≥ 1` and `L ^ B ≥ L` for `B ≥ 1`.
Hence `A * L ^ B ≥ 5 * log 4 = log 1024` and `E = exp (A * L ^ B) ≥ 1024`. From `E ≤ N` we get
`N ≥ 1024 ≥ 128`, and `N / E ≤ N / 1024 ≤ (N - 3) / 4 ≤ ⌊N / 4⌋`.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3.H1 := by
  intro N s A B hA hB hs hsN hE
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsN' : (s : ℝ) ≤ N := by exact_mod_cast hsN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le hs0 hsN'
  have hx : (4 : ℝ) ≤ 4 * (N : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs0]
    linarith
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp 1 ≤ 4 := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) h2
  have hL : Real.log 4 ≤ Real.log (4 * (N : ℝ) / (s : ℝ)) :=
    Real.log_le_log (by norm_num) hx
  set L := Real.log (4 * (N : ℝ) / (s : ℝ)) with hLdef
  have hL1 : 1 ≤ L := le_trans hlog4 hL
  have hLB : L ≤ L ^ B := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 hB
    rwa [Real.rpow_one] at h
  have hAL : Real.log 1024 ≤ A * L ^ B := by
    have h1024 : Real.log 1024 = 5 * Real.log 4 := by
      rw [show (1024 : ℝ) = 4 ^ 5 by norm_num, Real.log_pow]
      norm_num
    rw [h1024]
    have hlog4pos : 0 ≤ Real.log 4 := by linarith
    nlinarith
  have hE1024 : (1024 : ℝ) ≤ Real.exp (A * L ^ B) := by
    calc (1024 : ℝ) = Real.exp (Real.log 1024) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (A * L ^ B) := Real.exp_le_exp.mpr hAL
  have hN1024 : (1024 : ℝ) ≤ N := le_trans hE1024 hE
  refine ⟨?_, ?_⟩
  · have : (1024 : ℕ) ≤ N := by exact_mod_cast hN1024
    omega
  · have hEpos : 0 < Real.exp (A * L ^ B) := Real.exp_pos _
    have h1 : (N : ℝ) / Real.exp (A * L ^ B) ≤ (N : ℝ) / 1024 := by
      rw [div_le_div_iff₀ hEpos (by norm_num)]
      nlinarith
    have h2 : N ≤ 4 * (N / 4) + 3 := by omega
    have h3 : (N : ℝ) ≤ 4 * ((N / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h2
    linarith
