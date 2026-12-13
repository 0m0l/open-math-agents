import OMAStatements.S_mo_366629

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  have hF : ∀ s, HasDerivAt (fun s => ∫ u in (0:ℝ)..s, x u) (x s) s :=
    fun s => (hx.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hu : ∀ s : ℝ, HasDerivAt (fun s : ℝ => t - s) (-1) s := fun s => by
    simpa using (hasDerivAt_id s).const_sub t
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := t)
    (fun s _ => hu s) (fun s _ => hF s) (by simp) (hx.intervalIntegrable _ _)
  rw [h]
  simp
