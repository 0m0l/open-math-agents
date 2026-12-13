import OMAStatements.S_oeis_a144611

open OMA.S_oeis_a144611

-- The two words first disagree at 40, as observed by Danny Rorabaugh on OEIS.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a144611.main) := by
  intro h
  have h40 := h 40
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hslope : slopeFloor 40 = 23 ∧ slopeFloor 41 = 24 := by
    constructor <;> rw [slopeFloor, Int.floor_eq_iff] <;> push_cast <;>
      constructor <;> nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logarithm (n k : ℕ) (lo : (2 : ℝ) ^ k ≤ 3 ^ n)
      (hi : (3 : ℝ) ^ n < 2 ^ (k + 1)) : logFloor n = k := by
    apply Real.log_le_log (by positivity) at lo
    apply Real.log_lt_log (by positivity) at hi
    rw [Real.log_pow, Real.log_pow] at lo hi
    rw [logFloor, Int.floor_eq_iff, le_div_iff₀ hl2, div_lt_iff₀ hl2]
    push_cast at lo hi ⊢
    exact ⟨lo, hi⟩
  rw [hslope.1, hslope.2, logarithm 40 63 (by norm_num) (by norm_num),
    logarithm 41 64 (by norm_num) (by norm_num)] at h40
  norm_num at h40
