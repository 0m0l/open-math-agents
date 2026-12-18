import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2
import Mathlib

/-! Test proof of the elementary logarithmic arithmetic hypothesis. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2.H1 := by
  intro N s K A hK hA hs hsN h
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hsNR : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hsnpos : (0 : ℝ) < (s : ℝ) / (N : ℝ) := div_pos hsR hNR
  have hsnle : (s : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNR]
    exact hsNR
  have hbase3 : (3 : ℝ) ≤ 3 / ((s : ℝ) / (N : ℝ)) := by
    rw [le_div_iff₀ hsnpos]
    nlinarith
  have hxge : Real.log 3 ≤ Real.log (3 / ((s : ℝ) / (N : ℝ))) :=
    Real.log_le_log (by norm_num) hbase3
  have hlog3 : (1 : ℝ) < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three
  have hx1 : (1 : ℝ) < Real.log (3 / ((s : ℝ) / (N : ℝ))) := lt_of_lt_of_le hlog3 hxge
  have hxpow : Real.log (3 / ((s : ℝ) / (N : ℝ))) ≤
      Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A := by
    have hh := Real.rpow_le_rpow_of_exponent_le hx1.le hA
    simpa using hh
  have hy1 : (1 : ℝ) < Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A := lt_of_lt_of_le hx1 hxpow
  have hKpos : (0 : ℝ) < K := by linarith
  have hbig : (3 : ℝ) < K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A := by
    have hh := mul_lt_mul_of_pos_left hy1 hKpos
    nlinarith
  have hlogN4 : (4 : ℝ) < Real.log (N : ℝ) := by linarith
  have hbaseexp : (1 + 4 / 16 : ℝ) ≤ Real.exp (4 / 16 : ℝ) := by
    simpa [add_comm] using Real.add_one_le_exp (4 / 16 : ℝ)
  have hpowexp : (1 + 4 / 16 : ℝ) ^ 16 ≤ (Real.exp (4 / 16 : ℝ)) ^ 16 :=
    pow_le_pow_left₀ (by norm_num) hbaseexp 16
  have hexp4eq : (Real.exp (4 / 16 : ℝ)) ^ 16 = Real.exp 4 := by
    rw [← Real.exp_nat_mul (4 / 16 : ℝ) 16]
    norm_num
  have hnum : (32 : ℝ) < (1 + 4 / 16 : ℝ) ^ 16 := by norm_num
  have h32exp : (32 : ℝ) < Real.exp 4 := by
    calc (32 : ℝ) < (1 + 4 / 16 : ℝ) ^ 16 := hnum
      _ ≤ (Real.exp (4 / 16 : ℝ)) ^ 16 := hpowexp
      _ = Real.exp 4 := hexp4eq
  have hexpN : Real.exp 4 < (N : ℝ) := (Real.lt_log_iff_exp_lt hNR).mp hlogN4
  have h32NR : (32 : ℝ) < (N : ℝ) := h32exp.trans hexpN
  have h32N : 32 < N := by exact_mod_cast h32NR
  constructor
  · omega
  · have hnegarg : (3 : ℝ) < K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A := hbig
    have hneg : -(K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A) < -3 := by linarith
    have hltneg3 : Real.exp (-K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A) < Real.exp (-3) := by
      rw [neg_mul]
      exact Real.exp_lt_exp.mpr hneg
    have h8exp : (8 : ℝ) < Real.exp 3 := by
      have h2e : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have hp := pow_lt_pow_left₀ h2e (by norm_num) (show 3 ≠ 0 by norm_num)
      have heq : (Real.exp 1) ^ 3 = Real.exp 3 := by
        rw [← Real.exp_nat_mul (1 : ℝ) 3]
        norm_num
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := hp
        _ = Real.exp 3 := heq
    have hexpneg3 : Real.exp (-3) < 1 / 8 := by
      rw [Real.exp_neg]
      have hpos : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
      rw [inv_lt_comm₀ hpos (by norm_num)]
      norm_num
      exact h8exp
    have hsmall : Real.exp (-K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A) < 1 / 8 :=
      hltneg3.trans hexpneg3
    have hscaled : (N : ℝ) * Real.exp (-K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A) <
        (N : ℝ) * (1 / 8) := mul_lt_mul_of_pos_left hsmall hNR
    have hdiv : N ≤ 2 * ((N - 1) / 2) + 2 := by
      have hdm := Nat.div_add_mod (N - 1) 2
      have hm : (N - 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    have hdivR : (N : ℝ) ≤ 2 * (((N - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hdiv
    have hqbound : (N : ℝ) / 8 ≤ (((N - 1) / 2 : ℕ) : ℝ) := by nlinarith
    nlinarith
