import OMAStatements.S_mo_471635

theorem OMA.solution : type_of% @OMA.S_mo_471635.main := by
  constructor
  · intro M _ _ _ _ u
    have h1 : ‖(1 : M)‖ = 1 := by
      have hsq : ‖(1 : M)‖ * ‖(1 : M)‖ = ‖(1 : M)‖ * 1 := by
        simpa [star_one] using (CStarRing.norm_star_mul_self (x := (1 : M))).symm
      have hne : ‖(1 : M)‖ ≠ 0 := norm_ne_zero_iff.mpr one_ne_zero
      exact mul_left_cancel₀ hne hsq
    have hu : ‖(u : M)‖ * ‖(u : M)‖ = 1 := by
      have hmul : star (u : M) * (u : M) = 1 := u.2.1
      rw [← h1, ← hmul, CStarRing.norm_star_mul_self]
    have hnn : 0 ≤ ‖(u : M)‖ := norm_nonneg _
    nlinarith
  · intro 𝕜 E _ _ _ _ S r hS hbdd
    have hcomp : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) r) :=
      WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) r
    refine hcomp.of_isClosed_subset hS ?_
    intro f hf
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact hbdd f hf
