import OMAStatements.S_mo_472093
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_472093.main := by
  intro d _ v K _ hK
  haveI : PolishSpace (OMA.S_mo_472093.PathSpace d) := inferInstance
  haveI : StandardBorelSpace (OMA.S_mo_472093.PathSpace d) := inferInstance
  haveI : Nonempty (OMA.S_mo_472093.PathSpace d) := ⟨ContinuousMap.const ℝ 0⟩
  obtain ⟨F, hF, hFK⟩ := K.exists_measurable_map_eq_unitInterval
  refine ⟨F, hF, fun x => ⟨hFK x, ?_⟩⟩
  have hmeas : Measurable (F x) := hF.comp measurable_prodMk_left
  apply ae_of_ae_map hmeas.aemeasurable
  rw [hFK x]
  exact hK x
