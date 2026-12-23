import Mathlib

/-!
# generalizations of the interplay between Cauchy Riemann equations and complex-linearity

Source: https://mathoverflow.net/questions/103121
Credit: @marcusbuffett

In a real normed unital algebra, the algebra derivative is the
coefficient c in the first-order approximation h ↦ h*c. The real
differential has this form exactly when it commutes with left
multiplication. In any basis it suffices to check that its i-th column
is the coordinate vector of the i-th basis element times T(1).
No division by a nonzero algebra element is needed.
-/

open scoped Topology Asymptotics

namespace OMA.S_mo_103121

theorem main : ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {ι : Type*} (b : Module.Basis ι ℝ A) (f : A → A) (x : A)
    (T : A →L[ℝ] A), HasFDerivAt f T x →
    let L := ∀ v w, T (v * w) = v * T w
    let D := ∃ c : A, (fun h ↦ f (x + h) - f x - h * c) =o[𝓝 0] (fun h ↦ h)
    let C := ∀ i j, (b.repr (T (b i))) j = (b.repr (b i * T 1)) j
    (L ↔ D) ∧ (L ↔ C) := by
  sorry

end OMA.S_mo_103121
