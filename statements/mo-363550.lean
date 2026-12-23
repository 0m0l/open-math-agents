import Mathlib

/-!
# Boundedness of an integral operator with Bessel kernel on L^2(0, +∞)

Source: https://mathoverflow.net/questions/363550
Credit: @kent234535

For `x, y ≥ 0`, let `k(x, y) = J₁(2 √(xy)) / √(xy)` (extended by `1` when `xy = 0`), where
`J₁(z) = ∑_{k=0}^∞ (-1)^k (z/2)^{2k+1} / (k! (k+1)!)` is the Bessel function of the first kind.
Then the integral operator `(A f)(x) = ∫₀^∞ k(x, y) f(y) dy` defines a bounded linear operator
on `L²(0, +∞)`.
-/

namespace OMA.S_mo_363550

open MeasureTheory

noncomputable def besselJ1 (z : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (z / 2) ^ (2 * k + 1) /
    ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

noncomputable def besselKernel (x y : ℝ) : ℝ :=
  if x * y = 0 then 1
  else besselJ1 (2 * Real.sqrt (x * y)) / Real.sqrt (x * y)

noncomputable abbrev muPos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

theorem main :
    ∃ T : Lp ℝ 2 muPos →L[ℝ] Lp ℝ 2 muPos,
      ∀ f : Lp ℝ 2 muPos, ∀ᵐ x ∂muPos,
        Integrable (fun y => besselKernel x y * f y) muPos ∧
        (T f) x = ∫ y, besselKernel x y * f y ∂muPos := sorry

end OMA.S_mo_363550
