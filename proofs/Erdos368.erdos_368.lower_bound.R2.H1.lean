import OMAReductions.R_Erdos368_erdos_368_lower_bound_R2

-- Step Erdos368.erdos_368.lower_bound.R2.H1: hypothesis H1 of reduction Erdos368.erdos_368.lower_bound.R2
-- Credit: @chrisneeley
-- H1 := (∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ^ 2 ≤ C * Erdos368.F n) → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * Real.log n ^ 2 ≤ (Erdos368.F n : ℝ)

theorem OMA.solution : OMA.R_Erdos368_erdos_368_lower_bound_R2.H1 := by
  rintro ⟨C, hC, hbound⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  refine ⟨1 / (4 * Real.log 2 ^ 2 * (C : ℝ)), by positivity, ?_⟩
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · have hn2 : 2 ≤ n := hgt
    have hlog1 : 1 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ n)
    have hlt_nat : n < 2 ^ (Nat.log 2 n + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hlt_real : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast hlt_nat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn)
    have hlog_le : Real.log (n : ℝ) ≤ (2 * (Nat.log 2 n : ℝ)) * Real.log 2 := by
      have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
        Real.log_le_log hn_pos hlt_real.le
      rw [Real.log_pow] at h1
      have h2 : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
        have : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog1
        push_cast
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hlog2.le)
    have hsq : Real.log (n : ℝ) ^ 2 ≤ 4 * Real.log 2 ^ 2 * (Nat.log 2 n : ℝ) ^ 2 := by
      have h := mul_self_le_mul_self hlog_nonneg hlog_le
      nlinarith
    have hF : (Nat.log 2 n : ℝ) ^ 2 ≤ (C : ℝ) * (Erdos368.F n : ℝ) := by
      exact_mod_cast hbound n hn
    have h4 : 0 < 4 * Real.log 2 ^ 2 * (C : ℝ) := by positivity
    rw [one_div, inv_mul_le_iff₀ h4]
    calc Real.log (n : ℝ) ^ 2
        ≤ 4 * Real.log 2 ^ 2 * (Nat.log 2 n : ℝ) ^ 2 := hsq
      _ ≤ 4 * Real.log 2 ^ 2 * ((C : ℝ) * (Erdos368.F n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hF (by positivity)
      _ = 4 * Real.log 2 ^ 2 * (C : ℝ) * (Erdos368.F n : ℝ) := by ring
