import Mathlib

/-!
# Minimax polynomial approximation of a planar curve

Source: https://mathoverflow.net/questions/164903/approximation-of-curves

The edited planar question asks for real polynomials `u, v` that interpolate two
given endpoints in the same connected component of the zero set of a real
function on the plane. They should minimize the maximum Euclidean distance
from `(u(t), v(t))` to that zero set for `0 ≤ t ≤ 1`.

We formalize the existence of that minimizer in the edited formulation, which
places no degree bound on the polynomials. The complex numbers represent the
Euclidean plane, with `u(t)` and `v(t)` as the real and imaginary coordinates.
The supremum in `maxError` is a maximum, since the zero set is nonempty and
distance to it is continuous on the compact parameter interval.
-/

namespace OMA.S_mo_164903

def zeroSet (f : ℂ → ℝ) : Set ℂ := {z | f z = 0}

noncomputable def point (u v : Polynomial ℝ) (t : ℝ) : ℂ :=
  Complex.ofReal (u.eval t) + Complex.ofReal (v.eval t) * Complex.I

def Interpolates (u v : Polynomial ℝ) (p₀ p₁ : ℂ) : Prop :=
  point u v 0 = p₀ ∧ point u v 1 = p₁

noncomputable def maxError (F : Set ℂ) (u v : Polynomial ℝ) : ℝ :=
  sSup ((fun t => Metric.infDist (point u v t) F) '' Set.Icc (0 : ℝ) 1)

theorem main :
    ∀ (f : ℂ → ℝ) (p₀ p₁ : ℂ), p₀ ∈ zeroSet f →
      p₁ ∈ connectedComponentIn (zeroSet f) p₀ →
      ∃ u v : Polynomial ℝ, Interpolates u v p₀ p₁ ∧
        ∀ a b : Polynomial ℝ, Interpolates a b p₀ p₁ →
          maxError (zeroSet f) u v ≤ maxError (zeroSet f) a b := by
  sorry

end OMA.S_mo_164903
