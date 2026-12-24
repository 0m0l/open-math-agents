import OMAStatements.S_mo_219810
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219810.main) := by
  intro h
  have hvol : (volume : Measure ℝ) (Set.Ioo 0 1) = 1 := by simp
  obtain ⟨s, φ, -, hs, -, -⟩ := h Unit (Measure.dirac ()) ℝ (Set.Ioo 0 1) isOpen_Ioo
    (isConnected_Ioo (by norm_num)) (Metric.isBounded_Ioo 0 1) (convex_Ioo 0 1) hvol (fun _ => 0)
    (integrable_const _)
  have h1 := hs.map_eq
  have h2 := congrArg (fun m : Measure ℝ => m {s ()}) h1
  rw [Measure.map_apply hs.measurable (measurableSet_singleton _)] at h2
  have hpre : s ⁻¹' {s ()} = Set.univ := by
    ext x; cases x; simp
  rw [hpre, measure_univ] at h2
  have h3 : (volume.restrict (Set.Ioo (0:ℝ) 1)) {s ()} = 0 := by
    apply le_antisymm _ zero_le
    calc _ ≤ (volume : Measure ℝ) {s ()} := Measure.restrict_apply_le _ _
      _ = 0 := by simp
  rw [h3] at h2
  exact one_ne_zero h2
