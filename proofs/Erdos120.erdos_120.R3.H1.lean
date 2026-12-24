import OMAReductions.R_Erdos120_erdos_120_R3
import Mathlib

open MeasureTheory Set

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R3.H1 := by
  intro U hU hsum
  have hm : MeasurableSet (Icc (0 : ℝ) 1 \ ⋃ m, U m) :=
    measurableSet_Icc.diff (MeasurableSet.iUnion fun m => (hU m).measurableSet)
  refine ⟨hm, ?_⟩
  by_contra hcon
  have h0 : volume (Icc (0 : ℝ) 1 \ ⋃ m, U m) = 0 := by
    simpa using hcon
  have hsub : Icc (0 : ℝ) 1 ⊆ (Icc (0 : ℝ) 1 \ ⋃ m, U m) ∪ ⋃ m, U m := by
    intro x hx
    by_cases h : x ∈ ⋃ m, U m
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have h1 : volume (Icc (0 : ℝ) 1) ≤
      volume (Icc (0 : ℝ) 1 \ ⋃ m, U m) + ∑' m, volume (U m) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_iUnion_le _)))
  rw [h0, zero_add, Real.volume_Icc] at h1
  norm_num at h1
  exact absurd hsum (not_lt.mpr h1)
