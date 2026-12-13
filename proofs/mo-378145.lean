import OMAStatements.S_mo_378145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378145.main := by
  intro ⟨_, h⟩
  have hx : ((1 : ℝ), (1 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by simp
  have hy : ((1 : ℝ), (3 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by simp
  have hmid :
      (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (3 : ℝ)) =
        ((1 : ℝ), (2 : ℝ)) := by
    ext <;> norm_num
  have hJ :=
    h hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)
  rw [hmid] at hJ
  simp [smul_eq_mul] at hJ
  have hlt : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  have : (Real.log 2 + Real.log 4) / 2 < Real.log 3 := by
    have h8 : Real.log 8 = Real.log 2 + Real.log 4 := by
      calc
        Real.log 8 = Real.log (2 * 4) := by norm_num
        _ = Real.log 2 + Real.log 4 := Real.log_mul (by norm_num) (by norm_num)
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [hlt, h8, h9]
  linarith
