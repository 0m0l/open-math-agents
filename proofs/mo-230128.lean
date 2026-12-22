import OMAStatements.S_mo_230128
import Mathlib
open MeasureTheory OMA.S_mo_230128
theorem OMA.solution : type_of% @OMA.S_mo_230128.main := by
  intro Ω m P hP U hU hpos hnull W
  have ht (t : ℝ) : ∀ᵐ ω ∂P, spike U t ω = 0 := (measure_eq_zero_iff_ae_notMem.1 (hnull t)).mono fun ω h => if_neg h
  refine ⟨Measurable.ite (measurableSet_eq_fun (hU.comp measurable_snd) measurable_fst) measurable_const measurable_const, fun k ts => Measure.map_congr ((ae_all_iff.2 fun i => ht (ts i)).mono fun ω h => funext fun i => by simp [h i]), ht, ht 0, fun t ω => tendsto_const_nhds, fun h => ?_⟩
  obtain ⟨ω, hω, hp⟩ := (h.and hpos).exists
  simpa [spike] using hω _ hp.le
