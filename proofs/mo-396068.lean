import OMAStatements.S_mo_396068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX hsum hC j
  have hterm : ∀ i, ‖a i j * X i‖ ≤ |a i j| := by
    intro i
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hX i)
  have h : ‖∑' i, a i j * X i‖ ≤ ∑' i, |a i j| :=
    tsum_of_norm_bounded (hsum j).hasSum hterm
  rw [Real.norm_eq_abs] at h
  exact le_trans h (hC j)
