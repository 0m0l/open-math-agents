import OMAStatements.S_mo_306825
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open OMA.S_mo_306825

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306825.main) := by
  rintro ⟨u₀, _, hkg⟩
  have hd : HasDerivAt pseudosphereRadius (-Real.exp (-u₀)) u₀ := by
    have h1 := (hasDerivAt_neg u₀).exp
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u₀)) u₀ := by
      simpa using h1
    exact h2
  have hkg1 : parallelGeodesicCurvature pseudosphereRadius u₀ = 1 := by
    unfold parallelGeodesicCurvature
    rw [hd.deriv, neg_neg]
    exact div_self (ne_of_gt (Real.exp_pos (-u₀)))
  rw [hkg1] at hkg
  exact one_ne_zero hkg
