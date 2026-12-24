import OMAStatements.S_mo_245458

-- Problem: Existence and non-uniqueness of foot points to a compact set (MathOverflow 245458)
-- Upstream: statements/mo-245458.lean (OMA.S_mo_245458.main)
-- Credit: @yhay81

theorem OMA.solution : type_of% @OMA.S_mo_245458.main := by
  refine ⟨fun M _ K hK hne x _ => hK.exists_infDist_eq_dist hne x, ?_⟩
  refine ⟨({(-1 : ℝ), 1} : Set ℝ), 0, ?_, ⟨1, by simp⟩, by norm_num,
    -1, by simp, 1, by simp, by norm_num, ?_, ?_⟩
  · exact (Set.toFinite _).isCompact
  · have hle : Metric.infDist (0 : ℝ) {(-1 : ℝ), 1} ≤ dist (0 : ℝ) (-1) :=
      Metric.infDist_le_dist_of_mem (by simp)
    have hge : dist (0 : ℝ) (-1) ≤ Metric.infDist (0 : ℝ) {(-1 : ℝ), 1} := by
      rw [Metric.le_infDist ⟨1, by simp⟩]
      intro y hy
      rcases hy with rfl | rfl <;> simp [Real.dist_eq]
    exact le_antisymm hle hge
  · have hle : Metric.infDist (0 : ℝ) {(-1 : ℝ), 1} ≤ dist (0 : ℝ) 1 :=
      Metric.infDist_le_dist_of_mem (by simp)
    have hge : dist (0 : ℝ) 1 ≤ Metric.infDist (0 : ℝ) {(-1 : ℝ), 1} := by
      rw [Metric.le_infDist ⟨1, by simp⟩]
      intro y hy
      rcases hy with rfl | rfl <;> simp [Real.dist_eq]
    exact le_antisymm hle hge
