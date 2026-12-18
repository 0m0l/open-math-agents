import OMAStatements.S_mo_378145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378145.main := by
  intro h
  rcases h with ⟨_, hconv⟩
  have hx : (1, 1) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_prod]
    norm_num
  have hy : (1, 3) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_prod]
    norm_num
  have hineq : Real.log 3 ≤ (Real.log 2 + Real.log 4) / 2 := by
    have hmain := hconv hx hy (show (0 : ℝ) ≤ (1 / 2 : ℝ) by norm_num)
        (show (0 : ℝ) ≤ (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num)
    have hmid : (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ)) +
          (1 / 2 : ℝ) • ((1 : ℝ), (3 : ℝ)) = ((1 : ℝ), (2 : ℝ)) := by
      ext <;> norm_num [smul_eq_mul]
    rw [hmid] at hmain
    norm_num [smul_eq_mul] at hmain
    linarith
  have hlog : Real.log 8 < Real.log 9 := by
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlog8 : Real.log 8 = Real.log 2 + Real.log 4 := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
      rw [Real.log_pow]
      norm_num
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      rw [Real.log_pow]
      norm_num
    rw [h8, h4]
    ring
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
    rw [Real.log_pow]
    norm_num
  have hstrict : (Real.log 2 + Real.log 4) / 2 < Real.log 3 := by
    rw [hlog8, hlog9] at hlog
    linarith
  linarith
