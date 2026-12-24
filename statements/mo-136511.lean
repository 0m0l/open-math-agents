import Mathlib

/-!
# Averaging lengths and distances
Source: https://mathoverflow.net/questions/136511

Question 3 asks whether averaging the distance of a Riemannian torus by
Haar translations gives the flat metric of the stable norm. A counterexample
is the pullback of the flat metric by the shear (x,y) ↦ (x + cos(2πy)/8,y).
Lean identifies the lift with the complex plane, records the smooth shear
and inverse and the lattice equivariance, and uses the Euclidean distances
of sheared points for the pulled back Riemannian distance. The difference
from Euclidean distance is uniformly bounded. Interpreting that bound
as identifying the stable norm uses Burago's theorem, external to the Lean
statement. The iterated integral over the unit square is the Haar average.
Its values at unit and half-unit vertical displacements directly violate
norm homogeneity.
The page's comment concerns Question 2. Questions 1 and 2 are left open here.
-/

namespace OMA.S_mo_136511

noncomputable def shear (z : ℂ) : ℂ := z + (Real.cos (2 * Real.pi * z.im) / 8 : ℝ)

noncomputable def unshear (z : ℂ) : ℂ := z - (Real.cos (2 * Real.pi * z.im) / 8 : ℝ)

def latticePoint (m n : ℤ) : ℂ := (m : ℂ) + (n : ℂ) * Complex.I

noncomputable def liftedDist (z w : ℂ) : ℝ := ‖shear z - shear w‖

noncomputable def haarAverage (z w : ℂ) : ℝ :=
  ∫ v : ℝ in (0 : ℝ)..1, ∫ u : ℝ in (0 : ℝ)..1,
    liftedDist (z + (u : ℂ) + (v : ℂ) * Complex.I)
      (w + (u : ℂ) + (v : ℂ) * Complex.I)

theorem main :
    ContDiff ℝ ⊤ shear ∧ ContDiff ℝ ⊤ unshear ∧
    Function.LeftInverse unshear shear ∧ Function.RightInverse unshear shear ∧
    (∀ z m n, shear (z + latticePoint m n) = shear z + latticePoint m n) ∧
    (∀ z w, |liftedDist z w - ‖z - w‖| ≤ 1 / 4) ∧
    haarAverage 0 Complex.I = 1 ∧
    1 / 2 < haarAverage 0 (Complex.I / 2) := by
  sorry

end OMA.S_mo_136511
