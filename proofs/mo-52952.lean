import OMAStatements.S_mo_52952
import Mathlib

/-!
The frontier is closed and bounded, so its thickenings have finite volume and their volumes tend
to the volume of the frontier itself as the radius decreases to zero. Both directions follow by
uniqueness of limits.
-/

theorem OMA.solution : type_of% @OMA.S_mo_52952.main := by
  intro d Ω hΩ
  have hb : Bornology.IsBounded (frontier Ω) := hΩ.closure.subset frontier_subset_closure
  have ht : Filter.Tendsto (fun r => MeasureTheory.volume (Metric.thickening r (frontier Ω)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (MeasureTheory.volume (frontier Ω))) :=
    tendsto_measure_thickening_of_isClosed ⟨1, one_pos, hb.thickening.measure_lt_top.ne⟩
      isClosed_frontier
  constructor
  · intro h
    rwa [h] at ht
  · intro h
    exact tendsto_nhds_unique ht h
