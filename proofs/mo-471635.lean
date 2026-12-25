import OMAStatements.S_mo_471635

open OMA.S_mo_471635

theorem OMA.solution : type_of% @OMA.S_mo_471635.main := by
  constructor
  · intro M _ _ _ _ u
    exact CStarRing.norm_coe_unitary u
  · intro 𝕜 E _ _ _ _ S r hClosed hBound
    refine (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) r).of_isClosed_subset hClosed ?_
    intro f hf
    change WeakDual.toStrongDual f ∈ Metric.closedBall (0 : StrongDual 𝕜 E) r
    simpa only [Metric.mem_closedBall, dist_zero_right] using hBound f hf
