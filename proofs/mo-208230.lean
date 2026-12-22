import OMAStatements.S_mo_208230
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_208230.main := by
  intro α _ μ f s hm hd he
  calc μ s + μ s = μ s + μ (f ⁻¹' s) := by rw [he]
    _ = μ (s ∪ f ⁻¹' s) := (MeasureTheory.measure_union hd hm).symm
    _ ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
