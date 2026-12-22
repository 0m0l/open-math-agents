import OMAStatements.S_arxiv_2609_17321
import Mathlib

/-!
Weighted AM-GM with weights α / (α + β) and β / (α + β) applied to q ^ (i / α) and
q ^ (j / β): the geometric mean is q ^ ((i + j) / (α + β)). Multiplying by α + β gives
the claim.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_17321.main := by
  intro q α β i j hq hα hβ
  have hs : 0 < α + β := add_pos hα hβ
  have hw : α / (α + β) + β / (α + β) = 1 := by
    linear_combination (mul_inv_cancel₀ hs.ne')
  have h := Real.geom_mean_le_arith_mean2_weighted (div_pos hα hs).le (div_pos hβ hs).le
    (Real.rpow_pos_of_pos hq (i / α)).le (Real.rpow_pos_of_pos hq (j / β)).le hw
  rw [← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, ← Real.rpow_add hq] at h
  have hexp : i / α * (α / (α + β)) + j / β * (β / (α + β)) = (i + j) / (α + β) := by
    linear_combination (i / (α + β)) * (inv_mul_cancel₀ hα.ne') +
      (j / (α + β)) * (inv_mul_cancel₀ hβ.ne')
  rw [hexp] at h
  have h2 := mul_le_mul_of_nonneg_left h hs.le
  have h3 : (α + β) * (α / (α + β) * q ^ (i / α) + β / (α + β) * q ^ (j / β))
      = α * q ^ (i / α) + β * q ^ (j / β) := by
    linear_combination (α * q ^ (i / α) + β * q ^ (j / β)) * (mul_inv_cancel₀ hs.ne')
  rw [h3] at h2
  exact h2
