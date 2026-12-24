import OMAStatements.S_mo_176860
import Mathlib

open MeasureTheory Set
open scoped ENNReal MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_176860.main := by
  intro D _ _ _ _ ω hfin hω
  have key : ∀ x y : D, dist x y ≤ (μH[1] (univ : Set D)).toReal := by
    intro x y
    have hf : LipschitzWith 1 (fun z : D => dist x z) := LipschitzWith.dist_right x
    have hsub : Icc (0:ℝ) (dist x y) ⊆ (fun z : D => dist x z) '' univ := by
      have := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y)
        hf.continuous.continuousOn
      simpa using this
    have h1 := hf.hausdorffMeasure_image_le (d := 1) zero_le_one (univ : Set D)
    have h2 := (measure_mono (μ := μH[1]) hsub).trans h1
    rw [hausdorffMeasure_real, Real.volume_Icc] at h2
    simp at h2
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2
  refine ⟨fun x y => ?_, ?_, ?_⟩
  · have := key x y
    linarith
  · intro h
    refine ⟨fun x y => ?_⟩
    have := key x y
    have h0 : dist x y ≤ 0 := by linarith
    exact dist_le_zero.1 h0
  · intro h
    have := Measure.nullSingletonClass_hausdorff D (d := 1) one_pos
    have h0 : μH[1] (univ : Set D) = 0 := Set.subsingleton_univ.measure_zero _
    rw [h0] at hω
    simpa using hω
