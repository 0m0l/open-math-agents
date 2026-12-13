import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1

lemma oma_cube_bound (a b c d : ℝ) (hb0 : 0 ≤ b) (hba : b ≤ a) (hac : a ≤ c)
    (hd : a - b ≤ d) : a ^ 3 - b ^ 3 ≤ d * (3 * c ^ 2) := by
  have ha0 : 0 ≤ a := le_trans hb0 hba
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have h_a2 : a * a ≤ c * c := mul_le_mul hac hac ha0 hc0
  have h_ab : a * b ≤ a * a := mul_le_mul_of_nonneg_left hba ha0
  have h_b2 : b * b ≤ a * a := mul_le_mul hba hba hb0 ha0
  have hq : a ^ 2 + a * b + b ^ 2 ≤ 3 * c ^ 2 := by nlinarith
  have hq0 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    have := mul_nonneg ha0 hb0
    nlinarith [sq_nonneg a, sq_nonneg b]
  have key : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [key]
  have hd0 : 0 ≤ d := by linarith
  exact mul_le_mul hd hq hq0 hd0

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1.H2
  refine ⟨3, by norm_num, ?_⟩
  intro j n h1 h2
  have hn : (2:ℝ) ^ j ≤ (n:ℝ) := by exact_mod_cast h1
  have h2' : n + 1 ≤ 2 ^ (j + 1) := h2
  have hn1 : (n:ℝ) + 1 ≤ (2:ℝ) ^ (j + 1) := by exact_mod_cast h2'
  have h2j : (0:ℝ) < 2 ^ j := pow_pos (by norm_num) j
  have h1j : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hpos : (0:ℝ) < n := lt_of_lt_of_le h2j hn
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt hpos
  have hcast : ((n + 1 : ℕ) : ℝ) = (n:ℝ) + 1 := by norm_num
  rw [hcast]
  have hb0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by linarith)
  have hba : Real.log (n:ℝ) ≤ Real.log ((n:ℝ) + 1) := Real.log_le_log hpos (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have haj : Real.log ((n:ℝ) + 1) ≤ (j:ℝ) + 1 := by
    have h3 : Real.log ((n:ℝ) + 1) ≤ Real.log ((2:ℝ) ^ (j + 1)) :=
      Real.log_le_log (by linarith) hn1
    rw [Real.log_pow] at h3
    push_cast at h3
    have hj0 : (0:ℝ) ≤ (j:ℝ) + 1 := by positivity
    have h8 := mul_le_mul_of_nonneg_left hl2 hj0
    linarith
  have hdiff : Real.log ((n:ℝ) + 1) - Real.log (n:ℝ) ≤ 1 / 2 ^ j := by
    have h4 : Real.log ((n:ℝ) + 1) - Real.log (n:ℝ) = Real.log (((n:ℝ) + 1) / n) :=
      (Real.log_div (by linarith) hn0).symm
    have h5 : Real.log (((n:ℝ) + 1) / n) ≤ ((n:ℝ) + 1) / n - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h6 : ((n:ℝ) + 1) / n - 1 = 1 / n := by
      rw [div_sub_one hn0]
      ring
    have h7 : (1:ℝ) / n ≤ 1 / 2 ^ j := one_div_le_one_div_of_le h2j hn
    linarith
  have hfin := oma_cube_bound _ _ _ _ hb0 hba haj hdiff
  calc Real.log ((n:ℝ) + 1) ^ 3 - Real.log (n:ℝ) ^ 3
        ≤ 1 / 2 ^ j * (3 * ((j:ℝ) + 1) ^ 2) := hfin
    _ = 3 * (((j:ℝ) + 1) ^ 2 / 2 ^ j) := by ring
