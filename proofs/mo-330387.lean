import OMAStatements.S_mo_330387
import Mathlib

/-!
On [0,1] the integrand is 1 on the whole interval of integration, so the integral is t.
For t ≥ 1 the indicator cuts the integral down to the integral over [0,1], which is 1.
If the function were differentiable at 1, its derivative within [0,1] would be 1 and its
derivative within [1,∞) would be 0; both sets have unique derivatives at 1, contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = t := by
    intro t ht
    have e : (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s)
        = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_congr (fun s hs => by
        rw [Set.uIcc_of_le ht.1] at hs
        exact Set.indicator_of_mem (show s ∈ Set.Iic (1 : ℝ) from hs.2.trans ht.2) _)
    rw [e]
    simp
  have h2 : ∀ t ≥ (1 : ℝ),
      (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = 1 := by
    intro t ht
    exact (intervalIntegral.integral_indicator (f := fun _ : ℝ => (1 : ℝ)) (a₂ := 1)
      ⟨zero_le_one, ht⟩).trans (by simp)
  refine ⟨h1, h2, fun hd => ?_⟩
  have hl : HasDerivWithinAt
      (fun t : ℝ => ∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s)
      1 (Set.Icc 0 1) 1 :=
    (hasDerivWithinAt_id (x := (1 : ℝ)) (s := Set.Icc 0 1)).congr (fun t ht => h1 t ht)
      (h1 1 ⟨zero_le_one, le_rfl⟩)
  have hr : HasDerivWithinAt
      (fun t : ℝ => ∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s)
      0 (Set.Ici 1) 1 :=
    (hasDerivWithinAt_const (x := (1 : ℝ)) (s := Set.Ici 1) (c := (1 : ℝ))).congr
      (fun t ht => h2 t ht) (h2 1 le_rfl)
  have e1 := (uniqueDiffOn_Icc_zero_one 1 ⟨zero_le_one, le_rfl⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hl
  have e2 := (uniqueDiffWithinAt_Ici 1).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hr
  rw [e1] at e2
  exact one_ne_zero e2
