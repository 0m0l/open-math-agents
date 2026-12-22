import Mathlib

/-!
# Angular derivatives of a polar metric

Source: https://mathoverflow.net/questions/501997 by mathusername
Credit: @asieke

The proposed control from curvature bounds alone fails even on compact
positively curved two-spheres. We also give a quantitative replacement
on surfaces in terms of angular differences of curvature.

Robert Bryant's answer to https://mathoverflow.net/questions/375009
uses radial localization of an angular oscillation in a related question
on normal coordinates. Here we prescribe the entire angular profile
of a parallel on a closed sphere, with any chosen positive pinching
around 1. The same amplitude works for every smooth profile bounded
by one. We pair this flexibility with a comparison theorem for two
radial Jacobi equations under only a lower curvature bound.

Write the surface metric as dr² + J(r,θ)² dθ². Its Gaussian curvature
is −J_rr/J. Indeed Γ^r_{θθ} = −JJ_r, Γ^θ_{rθ} = J_r/J and
Γ^θ_{θθ} = J_θ/J, giving R_{rθrθ} = −JJ_rr. The coefficient in the
question after removing r² is (J/r)². Round collars at both ends of
[0,π] make a smooth metric on S² on collapsing the endpoint circles.
The meridians are radial unit geodesics and the radial distance lower
bound follows by dropping the angular term. Thus these are normal
polar coordinates from the north pole. The injectivity radius of the
whole surface is at least π/√(1+ε) by Klingenberg's injectivity radius
estimate for compact orientable even-dimensional positive curvature
manifolds. The radii used below are all less than 1.

For the positive comparison, take two rays whose curvature difference
at t is at most L t. If L = B |θ₁−θ₂|, the bound after division by
|θ₁−θ₂| controls the angular derivative. In particular a gradient bound
on curvature supplies such a B by integration along the intervening arc,
using J(t) ≤ t / (1−c r²/6), where K ≥ −c. The last part gives the resulting angular derivative
bound, with constant 1/6 in the nonnegative curvature case.
-/

namespace OMA.S_mo_501997

open Real Set Function
open scoped ContDiff

abbrev Curve := ℝ → ℝ
abbrev Polar := ℝ → ℝ → ℝ

noncomputable def K (J : Polar) (r θ : ℝ) :=
  -deriv (deriv (fun t => J t θ)) r / J r θ

noncomputable def coefficient (J : Polar) (r θ : ℝ) := (J r θ / r)^2

def Pinched (J : Polar) (ε : ℝ) :=
  ContDiff ℝ ∞ (uncurry J) ∧ (∀ r, Periodic (J r) (2*π)) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∀ r θ, r ≤ δ ∨ π-δ ≤ r → J r θ = sin r) ∧
  ∀ r ∈ Ioo (0:ℝ) π, ∀ θ : ℝ, 0 < J r θ ∧ |K J r θ - 1| ≤ ε

def Ray (j k : Curve) (c r : ℝ) :=
  ContDiff ℝ ∞ j ∧ j 0 = 0 ∧ deriv j 0 = 1 ∧
  ∀ t ∈ Ioc (0:ℝ) r, 0 < j t ∧ -c ≤ k t ∧ deriv (deriv j) t = -k t * j t

noncomputable def gain (c r : ℝ) := (1-c*r^2/6)⁻¹

theorem main :
    (∀ r ε : ℝ, r ∈ Ioo (0:ℝ) 1 → ε ∈ Ioo (0:ℝ) 1 →
      ∃ d : ℝ, 0 < d ∧ ∀ f : Curve, ContDiff ℝ ∞ f →
        Periodic f (2*π) → (∀ θ, |f θ| ≤ 1) →
        ∃ J : Polar, Pinched J ε ∧ ∀ θ, J r θ = sin r + d * f θ) ∧
    (∀ r ε M : ℝ, r ∈ Ioo (0:ℝ) 1 → ε ∈ Ioo (0:ℝ) 1 →
      ∃ J : Polar, Pinched J ε ∧ (∃ t ∈ Ioo (0:ℝ) π, ∃ θ, K J t θ ≠ 1) ∧
        M < deriv (coefficient J r) 0) ∧
    (∀ j k u v : Curve, ∀ c r L : ℝ, 0 ≤ c → 0 < r → c*r^2 < 6 → 0 ≤ L →
      Ray j k c r → Ray u v c r → (∀ t ∈ Ioc (0:ℝ) r, |k t - v t| ≤ L*t) →
      (∀ t ∈ Ioc (0:ℝ) r, j t ≤ gain c r*t) ∧
      |(j r / r)^2 - (u r / r)^2| ≤
        2 * L * (gain c r)^2 * r^3 / (12-c*r^2)) ∧
    (∀ J : Polar, ∀ c r B : ℝ, 0 ≤ c → 0 < r → c*r^2 < 6 → 0 ≤ B →
      (∀ θ, Ray (fun t => J t θ) (fun t => K J t θ) c r) →
      (∀ t ∈ Ioc (0:ℝ) r, Differentiable ℝ (K J t) ∧
        ∀ θ, |deriv (K J t) θ| ≤ B * J t θ) →
      ∀ θ, |deriv (coefficient J r) θ| ≤ 2 * B * (gain c r)^3 * r^3 / (12-c*r^2)) := by
  sorry

end OMA.S_mo_501997
