import OMAStatements.S_mo_370884
import Mathlib
open OMA.S_mo_370884 MeasureTheory Set

theorem D {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace E M] [MeasurableSpace M] [BorelSpace M] {μ ν : Measure M} (hm : SmoothVolume μ) (hn : SmoothVolume ν) : μ ≪ ν := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => measure_null_of_locally_null s fun x _ => ⟨_, inter_mem_nhdsWithin _ ((chartAt E x).open_source.mem_nhds (mem_chart_source E x)), ?_⟩
  obtain ⟨f, -, -, hf⟩ := hm x
  obtain ⟨g, hg, hgpos, hgval⟩ := hn x
  have h := hs.inter (chartAt E x).open_source.measurableSet
  rw [hf _ h inter_subset_right]
  have o := (chartAt E x).open_target.measurableSet
  exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous' (hg.continuousOn.aemeasurable o).ennreal_ofReal ((ae_restrict_mem o).mono fun y hy => (ENNReal.ofReal_pos.2 (hgpos y hy)).ne')) (by rw [← hgval _ h inter_subset_right]; exact measure_mono_null inter_subset_left hz)

theorem OMA.solution : type_of% @OMA.S_mo_370884.main := fun μ ν hm hn => ⟨D hm hn, D hn hm⟩
