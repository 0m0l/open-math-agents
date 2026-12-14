import OMAStatements.S_mo_75689
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_75689.main := by
  intro n s _ A hA hpos hfin
  let H : Measure (EuclideanSpace ℝ (Fin n)) := Measure.hausdorffMeasure s
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := (H A)⁻¹ • H.restrict A
  have hne0 : H A ≠ 0 := ne_of_gt hpos
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hne0 hfin
  · simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  · intro B hB hBA
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB,
      Set.inter_eq_left.mpr hBA]
    rfl
  · intro f hfA B hB
    have hfB : MeasurableSet (f '' B) :=
      f.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hB
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hfB,
      Measure.restrict_apply hB]
    have hinter : f '' B ∩ A = f '' (B ∩ A) := by
      calc f '' B ∩ A = f '' B ∩ f '' A := by rw [hfA]
        _ = f '' (B ∩ A) := (Set.image_inter f.injective).symm
    rw [hinter]
    congr 1
    exact f.isometry.hausdorffMeasure_image (B ∩ A)
