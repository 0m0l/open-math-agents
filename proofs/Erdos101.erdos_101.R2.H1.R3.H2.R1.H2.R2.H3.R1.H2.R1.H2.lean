import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2: the three ratio hypotheses give (q - z)/(q - x) = 1 - t and (p - x)/(y - p) = t/(1 - t), after which both sides agree
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1.H2 := by
  show ∀ x y z p q r t : ℝ, x ≠ y → x ≠ q → r ≠ y → (p - x) / (y - x) = t → (z - x) / (q - x) = t → (z - r) / (y - r) = t → (q - z) / (q - x) * ((p - x) / (y - p)) / ((z - r) / (y - r)) = (1 - t) * (t / (1 - t)) / t
  intro x y z p q r t hxy hxq hry h1 h2 h3
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hqx : q - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxq)
  have e0 : (q - z) / (q - x) = (q - x) / (q - x) - (z - x) / (q - x) := by
    rw [← sub_div]; congr 1; ring
  have e1 : (q - z) / (q - x) = 1 - t := by
    rw [e0, div_self hqx, h2]
  have hp : p - x = t * (y - x) := by
    rw [← h1, div_mul_cancel₀ _ hyx]
  have hyp : y - p = (1 - t) * (y - x) := by linarith
  have e2 : (p - x) / (y - p) = t / (1 - t) := by
    rw [hp, hyp, mul_div_mul_right _ _ hyx]
  rw [e1, e2, h3]
