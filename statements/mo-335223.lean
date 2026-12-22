import Mathlib

/-!
# Spherical monotonicity in the simplicial density question

Source: https://mathoverflow.net/questions/335223
Credit: @Cameron-Lyons

Analytic continuation by itself does not propagate a sign. We prove the
missing spherical estimate for all sufficiently large dimensions, uniformly
up to both ends. Marshall treats the hyperbolic side in Ann. Acad. Sci.
Fenn. Math. 24 (1999), Theorem 2.

First-variation formulation. Put c = cos(edge length) in (0,1] and let
t² = c/(1+nc), u = nt². Thus t² ≤ 1-u and c = t²/(1-u). In terms of
Z(a,c) in m variables, the integral on the positive orthant of
exp(-(a Σ xᵢ² + c (Σ xᵢ)²)/2), the regular simplex density is proportional to

  H(c) Z_n(1,c) / Z_{n+1}(1-c,c),
  H(c) = ∫₀¹ r^(n-1) (1-(1-c)r²/2)^(-1/2) dr.

This follows by radial projection of the simplex and of its vertex link.
Differentiating and using homogeneity, 2c times the logarithmic derivative
of the Z ratio is 1 + U₀ - U₁, where U is the mean of Σ xᵢ². The cost
-2c H'/H is at most c/(1+c). We prove the stronger strict inequality against
that upper bound. Since cos(dihedral) = c/(1+(n-1)c), this gives the
required direction in the dihedral angle.

We use an exact one-dimensional Fourier quadrature for U, with xᵢ scaled
by √(1-u). Complete the square at n*m in the sum, use the Gaussian Fourier
formula on the centered sum, and single out one variable to insert its
second moment. The remaining n-1+d powers give the function bulk below.
The centering m is selected by the first-moment equation.
-/

namespace OMA.S_mo_335223

open MeasureTheory Filter Set
open scoped Topology Real

noncomputable section

def wt (a b x : ℝ) := Real.exp (-a*x^2/2 - b*x)

def mass (a b : ℝ) := ∫ x in Ioi (0:ℝ), wt a b x

def moment (a b : ℝ) (k : ℕ) :=
  (∫ x in Ioi (0:ℝ), x^k * wt a b x) / mass a b

def phase (r : ℝ) : ℂ := Complex.exp (↑r * Complex.I)

def phi (a b m t w : ℝ) (k : ℕ) : ℂ :=
  (∫ x in Ioi (0:ℝ), (↑(x^k * wt a b x) : ℂ) * phase (t*w*(x-m))) / ↑(mass a b)

def coef (u t : ℝ) (d : ℕ) := 1-u-(d:ℝ)*t^2

def bulk (n d : ℕ) (u m t w : ℝ) : ℂ :=
  phi (coef u t d) (u*m) m t w 0 ^ (n-1+d) * phase (t*w*((d:ℝ)*m))

def quadrature (n d : ℕ) (u m t : ℝ) (k : ℕ) : ℝ :=
  ∫ w : ℝ, Real.exp (-w^2/2) *
    (bulk n d u m t w * phi (coef u t d) (u*m) m t w k).re

def meanNorm (n d : ℕ) (u m t : ℝ) :=
  ((n:ℝ)+d) * (1-u) * (quadrature n d u m t 2 / quadrature n d u m t 0)

theorem main :
    ∀ᶠ n : ℕ in atTop, ∀ u t : ℝ, 0 < t → (n:ℝ)*t^2 = u → t^2 ≤ 1-u →
      ∃ m ∈ Set.Icc (1/4:ℝ) 1, moment (1-u) (u*m) 1 = m ∧
        0 < quadrature n 0 u m t 0 ∧ 0 < quadrature n 1 u m t 0 ∧
        t^2/(1-u+t^2) < 1 + meanNorm n 0 u m t - meanNorm n 1 u m t := by
  sorry

end

end OMA.S_mo_335223
