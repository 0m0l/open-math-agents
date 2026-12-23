import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H2.R1
-- Credit: @josusanmartin
-- z is the affine combination a x + b y of x and y, so it lies on the line and its first coordinate gives a, b and their ratio d by solving linear equations.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H2_R1.H1 := by
  intro x y z hxy hxz hyz a b d hab hz hd
  have hz0 : z 0 = (a : ℝ) * x 0 + (b : ℝ) * y 0 := by
    rw [← hz]
    simp
  have ha0 : (a : ℝ) ≠ 0 := a.ne_zero
  have hb0 : (b : ℝ) ≠ 0 := b.ne_zero
  have hxy' : x 0 - y 0 ≠ 0 := sub_ne_zero.mpr hxy
  have hyx' : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hzy' : z 0 - y 0 ≠ 0 := sub_ne_zero.mpr hyz.symm
  have hb' : (b : ℝ) = 1 - (a : ℝ) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hl : AffineMap.lineMap x y (b : ℝ) = z := by
      rw [AffineMap.lineMap_apply_module, ← hz, hb']
      congr 1
      congr 1
      ring
    rw [← hl]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [eq_div_iff hxy', hz0, hb']
    ring
  · rw [eq_div_iff hyx', hz0, hb']
    ring
  · rw [hd, Units.val_div_eq_div_val, eq_div_iff hzy', hz0, hb']
    field_simp
    ring
