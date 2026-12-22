import OMAStatements.S_mo_392481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392481.main := by
  intro p hp hp2
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hk1 : 1 ≤ k := by have := hp.two_le; omega
  subst hk
  have e : (((2 * k + 1 : ℕ) : ℤ) - 1) / 2 = (k : ℤ) := by push_cast; omega
  rw [e]
  constructor
  · refine ⟨k, by omega, by push_cast; exact dvd_refl _, ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact (max_eq_right (by exact_mod_cast hk1)).symm
  · rintro m ⟨x, hx0, ⟨t, ht⟩, rfl⟩
    push_cast at ht
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hx0 ht
    apply le_max_of_le_right
    rcases lt_or_gt_of_ne ht0 with h | h
    · have : 2 * x + 1 ≤ -(2 * (k : ℤ) + 1) := by nlinarith
      rw [abs_of_neg (by omega)]; omega
    · have : 2 * x + 1 ≥ 2 * (k : ℤ) + 1 := by nlinarith
      rw [abs_of_nonneg (by omega)]; omega
