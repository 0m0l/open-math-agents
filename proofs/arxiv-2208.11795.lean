import OMAStatements.S_arxiv_2208_11795
import Mathlib

open MeasureTheory

private theorem sub {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (U V : Set X)
    (hU : interior (closure U) = U) (hV : interior (closure V) = V)
    (h : μ (U \ V) = 0) : U ⊆ V := by
  have hUo : IsOpen U := hU ▸ isOpen_interior
  have hsub : U \ closure V ⊆ U \ V := Set.diff_subset_diff_right subset_closure
  have hz : μ (U \ closure V) = 0 := measure_mono_null hsub h
  have he : U \ closure V = ∅ :=
    (hUo.sdiff isClosed_closure).measure_eq_zero_iff μ |>.mp hz
  have hc : U ⊆ closure V := Set.diff_eq_empty.mp he
  rw [← hV]
  exact interior_maximal hc hUo

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV h1 h2
  exact Set.Subset.antisymm (sub μ U V hU hV h1) (sub μ V U hV hU h2)
