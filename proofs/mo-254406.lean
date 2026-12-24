import OMAStatements.S_mo_254406

/-!
Source: https://mathoverflow.net/questions/254406
Credit: @Kay0k1

Fixed stable domain, constant maps to a compact target. The constant-map locus is compact in the uniform metric model (bounded continuous maps). No varying domains or bubbling.
-/

open OMA.S_mo_254406

theorem OMA.solution : type_of% @OMA.S_mo_254406.main := by
  intro X Y _ _ _
  apply isCompact_range
  apply continuous_iff_continuousAt.mpr
  intro y
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro z hz
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_le dist_nonneg |>.mpr
    (fun _ => le_rfl)) hz
