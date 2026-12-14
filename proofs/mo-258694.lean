import OMAStatements.S_mo_258694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258694.main := by
  rintro ⟨p, hp, h1, h2⟩
  have h : ((126:ℝ)^(0.525:ℝ))^(40:ℕ) = 126^(21:ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (0.525:ℝ) * ((40:ℕ):ℝ) = ((21:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hlt : (126:ℝ)^(0.525:ℝ) < 13 := by
    by_contra hc
    rw [not_lt] at hc
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13) hc 40
    rw [h] at this
    norm_num at this
  have h3 : (113:ℝ) < p := by linarith
  have h4 : 113 < p := by exact_mod_cast h3
  have h5 : p ≤ 126 := by exact_mod_cast h2
  interval_cases p <;> norm_num at hp
