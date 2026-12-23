import Mathlib

/-!
# Newtonian potential for continuous $f$

Source: https://mathoverflow.net/questions/178127
Credit: @bufoproover

Let $N$ be a natural number with $N \ge 3$, and let $f : \mathbb{R}^N \to \mathbb{R}$
be continuous and compactly supported. Its Newtonian potential is
$v(x) = \int_{\mathbb{R}^N} (C_N / |x-y|^{N-2}) f(y)\,dy$, where
$C_N = 1 / ((N-2)|S^{N-1}|)$ and $|S^{N-1}|$ is the surface area of the unit sphere.
The integral is with respect to Lebesgue measure, and the integrand is set to zero
at $y=x$, which does not affect the integral. The coordinates of $\mathbb{R}^N$
are indexed by `Fin N`, from $0$ through $N-1$.

Does $-\Delta v(x) = f(x)$ hold at every $x$ without requiring $v$ to be $C^2$?
Since the question leaves the pointwise meaning of the Laplacian open, use the
spherical-mean convention: for $r>0$, let $M_r v(x)$ be the average of $v$ on the
sphere of radius $r$ centered at $x$, taken with normalized surface measure.
The affirmative statement is that $2N(v(x)-M_r v(x))/r^2$ tends to $f(x)$ as
$r$ tends to zero through positive radii, for every $x$.
-/

namespace OMA.S_mo_178127

open MeasureTheory

noncomputable def unitSphereMeasure (N : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere

noncomputable def newtonianPotential {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  let C : ℝ := 1 / (((N : ℝ) - 2) * (unitSphereMeasure N Set.univ).toReal)
  ∫ y, (C / ‖x - y‖ ^ (N - 2)) * f y

noncomputable def sphericalMean {N : ℕ}
    (v : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) : ℝ :=
  average (unitSphereMeasure N) (fun ω => v (x + r • ω.val))

theorem main :
    ∀ (N : ℕ), 3 ≤ N →
      ∀ (f : EuclideanSpace ℝ (Fin N) → ℝ), Continuous f → HasCompactSupport f →
        ∀ x : EuclideanSpace ℝ (Fin N),
          let v := newtonianPotential f
          Filter.Tendsto
            (fun r : ℝ => 2 * (N : ℝ) * (v x - sphericalMean v x r) / r ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by
  sorry

end OMA.S_mo_178127
