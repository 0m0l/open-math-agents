import OMAStatements.S_mo_332858

-- f p = p.1 * p.2 is a bounded bilinear map, so fderiv f is the continuous linear map deriv₂;
-- K reads off both coordinates of v from a vanishing linear form, used for all three nondegeneracy clauses.
theorem OMA.solution : type_of% @OMA.S_mo_332858.main := by
  have h := isBoundedBilinearMap_mul (𝕜 := ℂ) (A := ℂ)
  have e : fderiv ℂ _ = h.toContinuousLinearMap.deriv₂ := funext h.fderiv
  have K (v : ℂ × ℂ) (L : ℂ × ℂ →L[ℂ] ℂ) (H : L = 0) (h : v = (L (0,1), L (1,0))) : v = 0 := by
    simp_all
  refine ⟨_, h.differentiable, Set.ext fun p => ?_, isCompact_singleton, by simp [e],
    fun v H => K v _ (ContinuousLinearMap.ext H) (by simp [e]), ?_⟩ <;> rw [e]
  · exact ⟨fun H => K p _ H (by simp), fun H => by simp_all⟩
  · rintro ⟨U, V, hU, h0, hV, hne, ht⟩
    exact hne (K _ _ ((ContinuousLinearMap.hasFDerivAt _).clm_apply (hV.hasFDerivAt (hU.mem_nhds h0))
      |>.unique ((hasFDerivAt_const 0 0).congr_of_eventuallyEq ((hU.eventually_mem h0).mono ht))) (by simp))
