import OMAStatements.S_arxiv_2102_09040

-- Problem: Scaling limits of external multi-particle DLA on the plane and the supercooled Stefan problem
-- Upstream: formal-conjectures statements/arxiv-2102.09040.lean:0 (declaration OMA.S_arxiv_2102_09040.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2102_09040 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09040.main := by
  intro γ z hz h01
  unfold windingAngle
  rw [← Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  have hl := (AddCircle.isCoveringMap_coe (2 * Real.pi : ℝ)).liftPath_lifts
    (direction γ z hz) (γ 0 - z).arg rfl
  have h1 := congrFun hl 1
  have h0 := congrFun hl 0
  have hd : direction γ z hz 1 = direction γ z hz 0 := by
    show ((γ 1 - z).arg : Real.Angle) = ((γ 0 - z).arg : Real.Angle)
    rw [h01]
  have e1 : ((liftedAngle γ z hz 1 : ℝ) : Real.Angle) = direction γ z hz 1 := h1
  have e0 : ((liftedAngle γ z hz 0 : ℝ) : Real.Angle) = direction γ z hz 0 := h0
  rw [e1, e0, hd]
