import Mathlib

/-!
Source: https://mathoverflow.net/questions/233402
Credit: @Kay0k1

Local axial ansatz A = diag(F,-F,0) dy on three-space for arbitrary continuous one-variable coefficient f(x). The sole curvature coefficient is computed entrywise by FTC; no generic noncommuting existence claim.
-/

namespace OMA.S_mo_233402

theorem main :
  ∀ f : ℝ → ℝ, Continuous f →
    ∃ A : ℝ → Fin 3 → ℝ, (∀ x, A x 0 + A x 1 + A x 2 = 0) ∧
      ∀ x, HasDerivAt (fun t => A t 0) (f x) x ∧
        HasDerivAt (fun t => A t 1) (-f x) x ∧ HasDerivAt (fun t => A t 2) 0 x := by
  sorry

end OMA.S_mo_233402
