import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2

theorem L1 : (1 : ℝ) ≤ Real.log 4 := by
  have he : Real.exp 1 ≤ (4 : ℝ) :=
    Real.exp_one_lt_d9.le.trans (by norm_num)
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he

theorem L2 : ∀ (N s : ℕ), 0 < s → s ≤ N → (4 : ℝ) ≤ 4 * (N : ℝ) / (s : ℝ) := by
  intro N s hs hle
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hleR : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
  apply (le_div_iff₀ hsR).2
  exact mul_le_mul_of_nonneg_left hleR (by norm_num)

theorem L3 : ∀ (x A B : ℝ), 4 ≤ x → 4 ≤ A → 1 ≤ B → (256 : ℝ) ≤ Real.exp (A * Real.log x ^ B) := by
  intro x A B hx hA hB
  have hlog4 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog : 1 ≤ Real.log x := L1.trans hlog4
  have hp : Real.log x ≤ Real.log x ^ B := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hlog hB)
  have hp0 : 0 ≤ Real.log x ^ B :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (hlog.trans hp)
  have hexponent : 4 * Real.log 4 ≤ A * Real.log x ^ B := by
    calc
      4 * Real.log 4 ≤ 4 * Real.log x := mul_le_mul_of_nonneg_left hlog4 (by norm_num)
      _ ≤ 4 * Real.log x ^ B := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ A * Real.log x ^ B := mul_le_mul_of_nonneg_right hA hp0
  calc
    (256 : ℝ) = Real.exp (4 * Real.log 4) := by
      have hnat : Real.exp (4 * Real.log 4) = Real.exp (Real.log 4) ^ (4 : ℕ) := by
        rw [← Real.exp_nat_mul] <;> norm_num
      rw [hnat, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      norm_num
    _ ≤ Real.exp (A * Real.log x ^ B) := Real.exp_le_exp.mpr hexponent

theorem L4 : ∀ (N : ℕ), 48 ≤ N → N ≤ 4 * ((N - 2) / 3) := by
  intro N hN
  omega

theorem L5 : ∀ (N : ℕ) (D : ℝ), 48 ≤ N → 256 ≤ D → (N : ℝ) / D ≤ (((N - 2) / 3 : ℕ) : ℝ) := by
  intro N D hN hD
  have hN' : (N : ℝ) ≤ 4 * (((N - 2) / 3 : ℕ) : ℝ) := by
    exact_mod_cast (L4 N hN)
  have hDpos : 0 < D := by linarith
  have h4D : (4 : ℝ) ≤ D := by linarith
  apply (div_le_iff₀ hDpos).2
  calc
    (N : ℝ) ≤ 4 * (((N - 2) / 3 : ℕ) : ℝ) := hN'
    _ = (((N - 2) / 3 : ℕ) : ℝ) * 4 := mul_comm _ _
    _ ≤ (((N - 2) / 3 : ℕ) : ℝ) * D :=
      mul_le_mul_of_nonneg_left h4D (Nat.cast_nonneg _)

theorem L6 : ∀ (N s : ℕ) (A B : ℝ), 4 ≤ A → 1 ≤ B → 0 < s → s ≤ N → Real.exp (A * Real.log (4 * (N : ℝ) / (s : ℝ)) ^ B) ≤ (N : ℝ) → 48 ≤ N ∧ (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (s : ℝ)) ^ B) ≤ (((N - 2) / 3 : ℕ) : ℝ) := by
  intro N s A B hA hB hs hle hexp
  have hD := L3 (4 * (N : ℝ) / (s : ℝ)) A B (L2 N s hs hle) hA hB
  have h48 : (48 : ℝ) ≤ 256 := by norm_num
  have hNr : (48 : ℝ) ≤ (N : ℝ) := h48.trans (hD.trans hexp)
  have hN : 48 ≤ N := by exact_mod_cast hNr
  exact ⟨hN, L5 N _ hN hD⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H1 := by
  intro N s A B hA hB hs hle hexp
  exact L6 N s A B hA hB hs hle hexp
