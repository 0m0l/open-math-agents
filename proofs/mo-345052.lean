import OMAStatements.S_mo_345052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345052.main := by
  refine ⟨fun p hp L => ⟨fun h => ?_, fun h s => ?_⟩, fun n p hp hn h1 h2 => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have := h (-1)
    simp only [neg_neg, Real.rpow_one, one_mul] at this
    rw [this, Real.log_exp]
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [Real.rpow_def_of_pos hp0, h]; ring_nf
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have : ((10 : ℝ) ^ (n - 1)) ≤ p := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) this
    rw [Real.log_pow] at h3
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    rw [this] at h3; exact h3
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have : (p : ℝ) < (10 : ℝ) ^ n := by exact_mod_cast h2
    have h3 := Real.log_lt_log hp0 this
    rwa [Real.log_pow] at h3
  · have key : 3 * Real.log 10 = 10 * Real.log 2 - Real.log 1.024 := by
      rw [← Real.log_rpow (by norm_num), ← Real.log_rpow (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hl : Real.log 1.024 ≤ 1.024 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have := Real.log_two_gt_d9
    linarith
  · have key : 3 * Real.log 10 = 10 * Real.log 2 - Real.log 1.024 := by
      rw [← Real.log_rpow (by norm_num), ← Real.log_rpow (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hl : 0 ≤ Real.log 1.024 := Real.log_nonneg (by norm_num)
    have := Real.log_two_lt_d9
    linarith
