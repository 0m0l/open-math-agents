import OMAStatements.S_mo_444936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_444936.main := by
  intro R _ _ c
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h0, h⟩
    refine ⟨c 1, fun n => ?_⟩
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have h1 := h n 1
      rw [Nat.choose_succ_self_right, ih, ← map_natCast (algebraMap ℚ R)] at h1
      have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h2 : algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * algebraMap ℚ R ((n + 1 : ℕ) : ℚ) = 1 := by
        rw [← map_mul, one_div_mul_cancel hn, map_one]
      have h3 : (1 / ((n + 1).factorial : ℚ)) = 1 / ((n + 1 : ℕ) : ℚ) * (1 / (n.factorial : ℚ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, one_div_mul_one_div]
      rw [h3, map_mul, pow_succ]
      linear_combination algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * h1 - c (n + 1) * h2
  · rintro ⟨a, h⟩
    refine ⟨by simp [h], fun m n => ?_⟩
    have h1 : (((m + n).choose m : ℕ) : ℚ) * (1 / ((m + n).factorial : ℚ))
        = 1 / (m.factorial : ℚ) * (1 / (n.factorial : ℚ)) := by
      have h2 : (((m + n).choose m : ℕ) : ℚ) * m.factorial * n.factorial = (m + n).factorial := by
        rw [Nat.choose_symm_add]
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m n
      have a1 : (m.factorial : ℚ) ≠ 0 := by positivity
      have a2 : (n.factorial : ℚ) ≠ 0 := by positivity
      have a3 : ((m + n).factorial : ℚ) ≠ 0 := by positivity
      field_simp
      linear_combination h2
    have h3 := congrArg (algebraMap ℚ R) h1
    rw [map_mul, map_mul, map_natCast] at h3
    rw [h, h m, h n, pow_add]
    linear_combination a ^ m * a ^ n * h3
  · intro a b h
    simpa using h 1
