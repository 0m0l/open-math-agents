import OMAStatements.S_mo_401977

open OMA.S_mo_401977

theorem OMA.solution : type_of% @OMA.S_mo_401977.main := by
  intro f h hf hh a b U hU hbU hba
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU b hbU
  have hab : 0 < dist a b := dist_pos.mpr (Ne.symm hba)
  set R : ℝ := min (ε / 2) (dist a b / 2) with hRdef
  have hR : 0 < R := lt_min (by linarith) (by linarith)
  have hR1 : R ≤ ε / 2 := min_le_left _ _
  have hR2 : R ≤ dist a b / 2 := min_le_right _ _
  let φ : ContDiffBump b := ⟨R / 2, R, by linarith, by linarith⟩
  refine ⟨fun x => f x + φ x * (h x - f x), ?_, ?_, ?_, ?_⟩
  · exact hf.add ((φ.contDiff).mul (hh.sub hf))
  · filter_upwards [Metric.ball_mem_nhds b (half_pos hR)] with x hx
    have : φ x = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp [this]
  · intro x hx
    have hxb : ε ≤ dist x b := by
      by_contra hcon
      exact hx (hball (Metric.mem_ball.mpr (lt_of_not_ge hcon)))
    have : φ x = 0 := φ.zero_of_le_dist (by show R ≤ dist x b; linarith)
    simp [this]
  · intro n
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [Metric.ball_mem_nhds a (half_pos hab)] with x hx
    have hxa : dist x a < dist a b / 2 := hx
    have htri : dist a b ≤ dist a x + dist x b := dist_triangle a x b
    rw [dist_comm a x] at htri
    have : φ x = 0 := φ.zero_of_le_dist (by show R ≤ dist x b; linarith)
    simp [this]
