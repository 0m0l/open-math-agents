import OMAStatements.S_mo_375062
import Mathlib

open Filter MeasureTheory
open scoped Topology NNReal

open OMA.S_mo_375062 in
theorem OMA.solution : type_of% @OMA.S_mo_375062.main := by
  intro Ω _ μ _ Xn X _ _ hAn hA hconv hdich
  refine tendsto_measure_of_ae_tendsto_indicator atTop hA hAn MeasurableSet.univ
    (measure_ne_top μ _) (Eventually.of_forall fun _ => Set.subset_univ _) ?_
  filter_upwards [hconv, hdich] with ω h1 h2
  rcases h2 with ⟨c, hc, hX⟩ | ⟨t0, ht0⟩
  · filter_upwards [h1 (c / 2) (by positivity)] with n hn
    have hA' : ω ∈ NeverHits X := by
      intro t
      have ht : (0 : ℝ) ≤ t := t.2
      have := hX t
      nlinarith
    have hAn' : ω ∈ NeverHits (Xn n) := by
      intro t
      have ht : (0 : ℝ) ≤ t := t.2
      have h := hn t
      have h' := hX t
      rw [abs_le] at h
      nlinarith [h.1]
    exact iff_of_true hAn' hA'
  · have ht : (0 : ℝ) ≤ t0 := t0.2
    have hpos : 0 < 1 + (t0 : ℝ) := by linarith
    have heps : 0 < -(X ω t0) / (2 * (1 + (t0 : ℝ))) := by
      apply div_pos
      · linarith
      · positivity
    filter_upwards [h1 _ heps] with n hn
    have hA' : ω ∉ NeverHits X := fun h => lt_irrefl _ ((h t0).trans ht0)
    have hAn' : ω ∉ NeverHits (Xn n) := by
      intro h
      have h3 := hn t0
      rw [abs_le] at h3
      have he : -(X ω t0) / (2 * (1 + (t0 : ℝ))) * (1 + t0) = -(X ω t0) / 2 := by
        field_simp
      have h4 := h t0
      linarith [h3.2]
    exact iff_of_false hAn' hA'
