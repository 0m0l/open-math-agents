import OMAStatements.S_mo_431768
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_431768.main := by
  intro E _ _ m n M hM
  refine ⟨fun x y hx hy => ?_, fun u hu => ?_, by simp⟩
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h := real_inner_le_norm (x i) (y j)
    rw [hx i, hy j, one_mul] at h
    calc M i j * ⟪x i, y j⟫_ℝ ≤ M i j * 1 := mul_le_mul_of_nonneg_left h (hM i j)
      _ = M i j := mul_one _
  · rw [real_inner_self_eq_norm_sq, hu]
    simp
