import OMAStatements.S_mo_424663

/-!
Proof of `OMA.S_mo_424663.main` (MathOverflow 424663).
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_424663.main := by
  intro ψ hcont hmono hψ0
  dsimp only
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, ψ s) (ψ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact intervalIntegral.integral_nonneg ht fun s hs => hψ0 ▸ hmono hs.1
  · exact monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        exact hψ0 ▸ hmono (interior_subset ht))
  · exact MonotoneOn.convexOn_of_deriv (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun x _ y _ hxy => by
        rw [(hderiv x).deriv, (hderiv y).deriv]
        exact hmono hxy)
  · intro t ht
    calc ∫ s in (0 : ℝ)..t, ψ s
        ≤ ∫ _ in (0 : ℝ)..t, ψ t :=
          intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
            intervalIntegrable_const fun s hs => hmono hs.2
      _ = t * ψ t := by simp
