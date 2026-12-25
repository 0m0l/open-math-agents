import Mathlib

/-!
Source: https://mathoverflow.net/questions/346777
Credit: @Kay0k1

Cellular approximation for maps of the interval with endpoint vertices: move both vertex images to nearest vertices by a straight homotopy, using affine interpolation at the final time. Not a historical attribution.
-/

namespace OMA.S_mo_346777

theorem main :
  ∀ f : ℝ → ℝ, Continuous f → Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) →
    ∃ H : ℝ × ℝ → ℝ, Continuous H ∧ (∀ x, H (0,x) = f x) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ Set.Icc (0:ℝ) 1, H (t,x) ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ x ∈ ({0,1} : Set ℝ), H (1,x) ∈ ({0,1} : Set ℝ)) := by
  sorry

end OMA.S_mo_346777
