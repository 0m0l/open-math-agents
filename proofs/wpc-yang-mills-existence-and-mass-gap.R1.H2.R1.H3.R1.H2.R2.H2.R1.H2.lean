import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2_H2_R1

open MeasureTheory Set
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

theorem OMA.solution :
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2_H2_R1.H2 := by
  intro K hK z hz
  obtain ⟨R, hR, M, -, hbound⟩ := hK z hz
  let s : Set (Points 2) := Metric.ball (0 : Points 2) 1
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hfin : volume s ≠ ⊤ :=
    (measure_ball_lt_top (μ := (volume : Measure (Points 2))) (x := (0 : Points 2)) (r := 1)).ne
  refine ⟨R, hR, s.indicator (fun _ => M), ?_, ?_⟩
  · rw [integrable_indicator_iff hs]
    exact integrableOn_const hfin (by simp)
  · filter_upwards [hbound] with x hx hx1 w hw
    have hxs : x ∈ s := by
      simpa [s, Metric.mem_ball, dist_zero_right] using hx1
    simpa [Set.indicator_of_mem hxs] using hx hx1 w hw
