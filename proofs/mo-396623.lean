import OMAStatements.S_mo_396623

-- Problem: Nonlinear variation of constants formula
-- Upstream: formal-conjectures statements/mo-396623.lean:0 (declaration OMA.S_mo_396623.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t hφ0 hD hinv hx hint
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun s => φ (x s, t - s)) (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have hc : HasDerivAt (fun s => (x s, t - s)) (f (x s) + g (x s), (-1 : ℝ)) s :=
      (hx s hs).prodMk ((hasDerivAt_id s).const_sub t)
    have h := (hD (x s, t - s)).comp_hasDerivAt s hc
    convert h using 1
    · rfl
    have e : ((f (x s) + g (x s), (-1 : ℝ)) : E × ℝ) =
        (f (x s), 0) + (g (x s), 0) - (0, 1) := by
      ext <;> simp
    rw [e, map_sub, map_add, hinv]
    abel
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  simp [hφ0]
