import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1.H1 := by
  intro A B U V
  dsimp only
  intro h
  zify at h ⊢
  have h4 : ((B : ℤ) * (V : ℤ) ^ 3 - (A : ℤ) * (U : ℤ) ^ 3) ^ 4 = 1 := by
    linear_combination h
  have h2 : ((B : ℤ) * (V : ℤ) ^ 3 - (A : ℤ) * (U : ℤ) ^ 3) ^ 2 = 1 := by
    set m := ((B : ℤ) * (V : ℤ) ^ 3 - (A : ℤ) * (U : ℤ) ^ 3)
    have hm : (m ^ 2 - 1) * (m ^ 2 + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp hm with h | h
    · linarith
    · nlinarith [sq_nonneg m]
  linear_combination
    (((B : ℤ) * (V : ℤ) ^ 3 - (A : ℤ) * (U : ℤ) ^ 3) ^ 4 +
      ((B : ℤ) * (V : ℤ) ^ 3 - (A : ℤ) * (U : ℤ) ^ 3) ^ 2 + 1) * h2
