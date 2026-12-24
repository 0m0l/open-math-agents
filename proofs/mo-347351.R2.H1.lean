import OMAReductions.R_mo_347351_R2

-- Step mo-347351.R2.H1: hypothesis H1 of reduction mo-347351.R2
-- Credit: @Survex
-- Proof: an infinite set in the compact sphere has an accumulation point x. For ε > 0 pick a
-- support point y ≠ x with dist y x < ε/2; the ball about y of radius dist y x / 2 has positive
-- mass and lies in the annulus dist y x / 2 ≤ dist · x ≤ ε.

open MeasureTheory OMA.S_mo_347351

theorem OMA.solution : OMA.R_mo_347351_R2.H1 := by
  intro μ hμ hinf
  obtain ⟨x, hx⟩ := hinf.exists_accPt_principal
  refine ⟨x, fun ε hε => ?_⟩
  rw [accPt_iff_nhds] at hx
  obtain ⟨y, ⟨hyU, hyS⟩, hyx⟩ := hx (Metric.ball x (ε / 2)) (Metric.ball_mem_nhds x (by linarith))
  have hd : 0 < dist y x := dist_pos.mpr hyx
  have hd2 : dist y x < ε / 2 := hyU
  refine ⟨dist y x / 2, by linarith, ?_⟩
  have hpos : 0 < μ (Metric.ball y (dist y x / 2)) :=
    (Measure.mem_support_iff_forall y).mp hyS _ (Metric.ball_mem_nhds y (by linarith))
  have hsub : Metric.ball y (dist y x / 2) ⊆ {z | dist y x / 2 ≤ dist z x ∧ dist z x ≤ ε} := by
    intro z hz
    have hz' : dist z y < dist y x / 2 := hz
    have t1 := dist_triangle y z x
    have t2 := dist_triangle z y x
    rw [dist_comm y z] at t1
    constructor <;> linarith
  have hle := measure_mono (μ := μ) hsub
  rw [measureReal_def]
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos hle).ne' (measure_ne_top _ _)
