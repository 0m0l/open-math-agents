import OMAStatements.S_mo_157450

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_157450.main := by
  have r (k : ℕ) : (1 : ℝ) / ((k : ℝ) + 2) ^ 2 < 1 := (div_lt_one (by positivity)).2 (by nlinarith [k.cast_nonneg (α := ℝ)])
  refine ⟨fun k d => (1 / ((k : ℝ) + 2) ^ 2) ^ d, fun k d => by positivity,
    fun k d => pow_le_pow_of_le_one (by positivity) (r k).le d.le_succ,
    fun k => tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (r k), fun k hk => ?_⟩
  have h : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h1 : (k : ℝ) * (1 / ((k : ℝ) + 2) ^ 2) ≤ 1 / k := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc _ ≤ (Icc 2 k).card • (1 / (k : ℝ)) ^ 2 := sum_le_card_nsmul _ _ _ fun d hd => ?_
    _ ≤ k * (1 / (k : ℝ)) ^ 2 := by
      rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast (by simp : (Icc 2 k).card ≤ k)
    _ = 1 / k := by field_simp
  calc _ ≤ (k : ℝ) ^ d * (1 / ((k : ℝ) + 2) ^ 2) ^ d := by gcongr; exact_mod_cast k.choose_le_pow d
    _ = (k * (1 / ((k : ℝ) + 2) ^ 2)) ^ d := (mul_pow ..).symm
    _ ≤ (1 / k) ^ d := by gcongr
    _ ≤ (1 / k) ^ 2 := pow_le_pow_of_le_one (by positivity) (div_le_one (by positivity) |>.2 h) (mem_Icc.1 hd).1
