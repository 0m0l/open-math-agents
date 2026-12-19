import OMAStatements.S_mo_75689

open MeasureTheory
open scoped ENNReal

-- MathOverflow 75689, first question only. Restrict the Borel Hausdorff
-- measure to the given set and divide by its positive finite total mass.
theorem OMA.solution : type_of% @OMA.S_mo_75689.main := by
  intro n s _ A hA hpos hfin
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := Measure.hausdorffMeasure s
  let μ := (ν A)⁻¹ • ν.restrict A
  have applyμ (B : Set (EuclideanSpace ℝ (Fin n))) :
      μ B = (ν A)⁻¹ * ν (B ∩ A) := by
    rw [show μ = (ν A)⁻¹ • ν.restrict A from rfl, Measure.smul_apply,
      Measure.restrict_apply' hA, smul_eq_mul]
  refine ⟨μ, ⟨?_⟩, ?_, ?_, ?_⟩
  · rw [applyμ, Set.univ_inter, ENNReal.inv_mul_cancel hpos.ne' hfin]
  · rw [applyμ, Set.compl_inter_self, measure_empty, mul_zero]
  · intro B _ hBA
    rw [applyμ, Set.inter_eq_self_of_subset_left hBA]
  · intro f hf B _
    have h : f '' (B ∩ A) = (f '' B) ∩ A := by rw [Set.image_inter f.injective, hf]
    rw [applyμ, applyμ, ← h]
    exact congrArg (fun z => (ν A)⁻¹ * z) (f.hausdorffMeasure_image s (B ∩ A))
