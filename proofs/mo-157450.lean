import OMAStatements.S_mo_157450

theorem OMA.solution : type_of% @OMA.S_mo_157450.main := by
  refine ⟨fun k d => 1 / (((k : ℝ) + 1) * (2 : ℝ) ^ (k + d)), ?_, ?_, ?_, ?_⟩
  · intro k d
    positivity
  · intro k d
    apply one_div_le_one_div_of_le
    · positivity
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ (k + d))
  · intro k
    have hlim : Filter.Tendsto (fun d : ℕ => (1 / 2 : ℝ) ^ d) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Filter.Tendsto (fun d : ℕ => (1 / (((k : ℝ) + 1) * (2 : ℝ) ^ k)) * (1 / 2 : ℝ) ^ d)
        Filter.atTop (nhds 0) := by
      simpa using hlim.const_mul (1 / (((k : ℝ) + 1) * (2 : ℝ) ^ k))
    refine hmul.congr (fun d => ?_)
    dsimp only
    rw [pow_add, one_div_pow]
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hd : (2 : ℝ) ^ d ≠ 0 := by positivity
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h2, hd, hk]
  · intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    calc
      ∑ d ∈ Finset.Icc 2 k, (k.choose d : ℝ) * (1 / (((k : ℝ) + 1) * (2 : ℝ) ^ (k + d)))
          ≤ ∑ d ∈ Finset.Icc 2 k, (k.choose d : ℝ) * (1 / (((k : ℝ) + 1) * (2 : ℝ) ^ k)) := by
            apply Finset.sum_le_sum
            intro d _
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply one_div_le_one_div_of_le (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k d)
      _ ≤ ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) * (1 / (((k : ℝ) + 1) * (2 : ℝ) ^ k)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro d hd
              rw [Finset.mem_Icc] at hd
              exact Finset.mem_range.mpr (by omega)
            · intro _ _ _
              positivity
      _ = (∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ)) * (1 / (((k : ℝ) + 1) * (2 : ℝ) ^ k)) := by
            rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ k * (1 / (((k : ℝ) + 1) * (2 : ℝ) ^ k)) := by
            have hsum : ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) = (2 : ℝ) ^ k := by
              exact_mod_cast Nat.sum_range_choose k
            rw [hsum]
      _ = 1 / ((k : ℝ) + 1) := by
            have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [h2ne, hk1]
      _ ≤ 1 / (k : ℝ) := by
            apply one_div_le_one_div_of_le hk_pos
            linarith
