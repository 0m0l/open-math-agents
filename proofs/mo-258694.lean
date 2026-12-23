import OMAStatements.S_mo_258694
import Mathlib

private lemma power_bound : (126 : ℝ) ^ (0.525 : ℝ) < 13 := by
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13) h 40
  rw [← Real.rpow_natCast ((126 : ℝ) ^ (0.525 : ℝ)) 40, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 126)] at hh
  norm_num at hh

theorem OMA.solution : type_of% @OMA.S_mo_258694.main := by
  rintro ⟨p, hp, hl, hu⟩
  have h : (113 : ℝ) < p := by linarith [power_bound]
  have lo : 113 < p := by exact_mod_cast h
  have hi : p ≤ 126 := by exact_mod_cast hu
  interval_cases p <;> norm_num at hp
