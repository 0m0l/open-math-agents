import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R1

theorem L1 : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), (a • x + b • y) 0 = a * x 0 + b * y 0 := by
  intro x y a b
  first
    | simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    | simp
    | rfl

theorem L2 : ∀ (x0 y0 z0 a b : ℝ), x0 ≠ y0 → b ≠ 0 → a + b = 1 → z0 = a * x0 + b * y0 → x0 ≠ z0 := by
  intro x0 y0 z0 a b hxy hb hab hz h
  exact mul_ne_zero hb (sub_ne_zero.mpr (Ne.symm hxy)) (by linear_combination -h - hz - x0 * hab)

theorem L3 : ∀ (x0 y0 z0 a b : ℝ), x0 ≠ y0 → a ≠ 0 → a + b = 1 → z0 = a * x0 + b * y0 → y0 ≠ z0 := by
  intro x0 y0 z0 a b hxy ha hab hz h
  exact mul_ne_zero ha (sub_ne_zero.mpr hxy) (by linear_combination -h - hz - y0 * hab)

theorem L4 : ∀ (x0 y0 z0 a b : ℝ), x0 ≠ y0 → a + b = 1 → z0 = a * x0 + b * y0 → a = (z0 - y0) / (x0 - y0) := by
  intro x0 y0 z0 a b hxy hab hz
  rw [eq_div_iff (sub_ne_zero.mpr hxy)]
  linear_combination -hz - y0 * hab

theorem L5 : ∀ (x0 y0 z0 a b : ℝ), x0 ≠ y0 → a + b = 1 → z0 = a * x0 + b * y0 → b = (z0 - x0) / (y0 - x0) := by
  intro x0 y0 z0 a b hxy hab hz
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hxy))]
  linear_combination -hz - x0 * hab

theorem L6 : ∀ (x0 y0 z0 a b : ℝ), x0 ≠ y0 → a ≠ 0 → b ≠ 0 → a + b = 1 → z0 = a * x0 + b * y0 → b / a = (x0 - z0) / (z0 - y0) := by
  intro x0 y0 z0 a b hxy ha hb hab hz
  have hxy' : x0 - y0 ≠ 0 := sub_ne_zero.mpr hxy
  have heq : z0 - y0 = a * (x0 - y0) := by
    linear_combination hz + y0 * hab
  have hzy : z0 - y0 ≠ 0 := by
    rw [heq]
    exact mul_ne_zero ha hxy'
  rw [div_eq_div_iff ha hzy]
  linear_combination (a + b) * hz + (a * x0 + b * y0) * hab

theorem L7 : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), a + b = 1 → a • x + b • y ∈ line[ℝ, x, y] := by
  intro x y a b hab
  obtain rfl : a = 1 - b := by linarith
  have h : ((1:ℝ) - b) • x + b • y = AffineMap.lineMap x y b := by
    rw [AffineMap.lineMap_apply_module]
  rw [h]
  exact AffineMap.lineMap_mem_affineSpan_pair b x y

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R1.H1 := by
  intro x y z hxy a b d hab hz hd
  have hz0 : z 0 = (a:ℝ) * x 0 + (b:ℝ) * y 0 := by
    rw [← hz]; exact L1 x y (a:ℝ) (b:ℝ)
  have ha0 : (a:ℝ) ≠ 0 := Units.ne_zero a
  have hb0 : (b:ℝ) ≠ 0 := Units.ne_zero b
  refine ⟨L2 _ _ _ _ _ hxy hb0 hab hz0, L3 _ _ _ _ _ hxy ha0 hab hz0, ?_, L4 _ _ _ _ _ hxy hab hz0, L5 _ _ _ _ _ hxy hab hz0, ?_⟩
  · rw [← hz]; exact L7 x y (a:ℝ) (b:ℝ) hab
  · rw [hd, Units.val_div_eq_div_val]; exact L6 _ _ _ _ _ hxy ha0 hb0 hab hz0
