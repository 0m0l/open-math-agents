import OMAStatements.S_mo_69590
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hν, hmap⟩
  have h0 : ((volume : Measure ℝ).comap Subtype.val) {f 0} = 0 := by
    rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Icc)]
    simp
  have h1 := hν h0
  rw [← hmap, Measure.map_apply_of_aemeasurable hf (measurableSet_singleton _)] at h1
  rw [Measure.dirac_apply_of_mem (by simp)] at h1
  exact one_ne_zero h1
