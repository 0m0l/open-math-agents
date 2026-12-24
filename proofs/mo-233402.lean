import OMAStatements.S_mo_233402

/-!
Source: https://mathoverflow.net/questions/233402
Credit: @Kay0k1

Local axial ansatz A = diag(F,-F,0) dy on three-space for arbitrary continuous one-variable coefficient f(x). The sole curvature coefficient is computed entrywise by FTC; no generic noncommuting existence claim.
-/

open OMA.S_mo_233402

theorem OMA.solution : type_of% @OMA.S_mo_233402.main := by
  intro f hf
  let F := fun x => ∫ t in (0 : ℝ)..x, f t
  refine ⟨fun x => ![F x, -F x, 0], ?_, ?_⟩
  · intro x; change F x + -F x + 0 = 0; simp
  · intro x
    have h : HasDerivAt F (f x) x := intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 x) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
    exact ⟨h,h.neg,hasDerivAt_const x (0 : ℝ)⟩
