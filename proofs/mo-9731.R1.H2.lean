import OMAReductions.R_mo_9731_R1
import Mathlib

-- Credit: @jeonbik

open MvPolynomial

theorem OMA.solution : OMA.R_mo_9731_R1.H2 := by
  refine ⟨(X 0 - X 1) ^ 2 + X 1, ?_, ?_⟩
  · intro a b
    refine ⟨(a - b) ^ 2 + (b - a) ^ 2 + b, ?_⟩
    have hsq : ((a : ℚ) - b) ^ 2 = ((a - b) ^ 2 + (b - a) ^ 2 : ℕ) := by
      by_cases h : b ≤ a
      · have h2 : b - a = 0 := Nat.sub_eq_zero_of_le h
        simp [h2, Nat.cast_sub h]
      · push_neg at h
        have h2 : a - b = 0 := Nat.sub_eq_zero_of_le h.le
        simp [h2, Nat.cast_sub h.le]
        ring
    simp [hsq]
  · intro n
    exact ⟨n, n, le_refl n, by simp⟩
