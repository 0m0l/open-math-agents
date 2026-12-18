import OMAStatements.S_mo_435194


open Set

theorem OMA.solution : type_of% @OMA.S_mo_435194.main := by
  intro n H _ _ ρ _
  let d := Module.finrank ℝ ρ.invariants
  let : Invertible (Nat.card H : ℝ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.card_pos (α := H).ne')
  refine ⟨d, (ρ.card_inv_mul_sum_char_eq_finrank).symm, ?_⟩
  let e : ρ.invariants ≃L[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [d])).toContinuousLinearEquiv
  let s := Metric.closedBall (0 : ρ.invariants) 1
  let t := Metric.closedBall (0 : Fin d → ℝ) 1
  have hs : IsCompact (e '' s) := (isCompact_closedBall _ _).image e.continuous
  have ht : IsCompact t := isCompact_closedBall _ _
  have hs₀ : (interior (e '' s)).Nonempty := by
    refine ⟨0, ?_⟩
    change 0 ∈ interior (e.toHomeomorph '' s)
    rw [← e.toHomeomorph.image_interior]
    exact ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one), e.map_zero⟩
  have ht₀ : (interior t).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)⟩
  obtain ⟨f, -, hf, -⟩ := exists_homeomorph_image_eq
    ((convex_closedBall _ _).linear_image e.toLinearMap) hs₀ (hs.isVonNBounded ℝ)
    (convex_closedBall _ _) ht₀ (ht.isVonNBounded ℝ)
  change f '' closure (e '' s) = closure t at hf
  rw [hs.isClosed.closure_eq, ht.isClosed.closure_eq] at hf
  exact ⟨(e.toHomeomorph.image s).trans ((f.image _).trans (Homeomorph.setCongr hf))⟩

