import OMAStatements.S_mo_121134
import Mathlib

/-!
On (1/2, 3/2) we have -(1 + k) * (1 / (1 - k^2)) = (k - 1)⁻¹ (also at k = 1,
where both sides are 0). Multiplying by the continuous function -(1 + k)
preserves interval integrability, so integrability of the kernel would give
integrability of (k - 1)⁻¹ on [1/2, 3/2], which contains 1: impossible by
intervalIntegrable_sub_inv_iff.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  intro h
  have h2 : IntervalIntegrable (fun k : ℝ => (k - 1)⁻¹) volume (1 / 2) (3 / 2) :=
    (h.continuousOn_mul (g := fun k : ℝ => -(1 + k)) (by fun_prop)).congr_uIoo
      (fun k hk => by
        have hk0 : (1 / 2 : ℝ) < k :=
          lt_of_le_of_lt (le_inf le_rfl (by norm_num)) hk.1
        have hk1 : 1 + k ≠ 0 := (by linarith : (0 : ℝ) < 1 + k).ne'
        show -(1 + k) * (1 / (1 - k ^ 2)) = (k - 1)⁻¹
        calc -(1 + k) * (1 / (1 - k ^ 2)) = -((1 + k) * (1 + k)⁻¹) * (1 - k)⁻¹ := by
              rw [show 1 - k ^ 2 = (1 - k) * (1 + k) by ring, one_div, mul_inv]
              ring
          _ = (k - 1)⁻¹ := by
              rw [mul_inv_cancel₀ hk1, ← neg_sub 1 k, inv_neg]
              ring)
  rcases intervalIntegrable_sub_inv_iff.1 h2 with h3 | h3
  · norm_num at h3
  · exact h3 (by rw [Set.mem_uIcc]; left; constructor <;> norm_num)
