import Mathlib

/-!
# Density of functions with simple (finitely valued) gradient in W^{1,infinity}, C^2 case
Source: https://mathoverflow.net/questions/212470
The asker asks whether, in a 2D domain, the functions whose partial derivatives are simple functions are
dense in W^{1,infinity}. Here: for every C^2 function u on the plane and every bounded set Omega (for
example a bounded domain) and every eps > 0, there is a globally Lipschitz function v (so v is in
W^{1,infinity}) whose gradient takes only finitely many values almost everywhere (so both partial
derivatives are simple functions), and which is eps-close to u on Omega in the full W^{1,infinity} norm:
|v - u| <= eps on Omega and |grad v - grad u| <= eps almost everywhere on Omega.
This is a positive partial answer for C^2 functions; the general Lipschitz case is not treated.
-/

namespace OMA.S_mo_212470

theorem main : ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ 2 u →
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))), Bornology.IsBounded Ω → ∀ (ε : ℝ), 0 < ε →
    ∃ v : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∃ K : NNReal, LipschitzWith K v) ∧
      (∃ S : Finset (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
        ∀ᵐ p : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ v p ∧ fderiv ℝ v p ∈ S) ∧
      (∀ p ∈ Ω, |v p - u p| ≤ ε) ∧
      (∀ᵐ p : EuclideanSpace ℝ (Fin 2), p ∈ Ω → ‖fderiv ℝ v p - fderiv ℝ u p‖ ≤ ε) := by
  sorry

end OMA.S_mo_212470
