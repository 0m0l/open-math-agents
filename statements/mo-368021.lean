import Mathlib

/-!
# The shape and location of an SEIR prevalence peak

Source: https://mathoverflow.net/questions/368021 (including the author's initial-data comment)
Credit: @dr-jun

The question specifies no norm or time window for comparing fitted curves. We interpret the
fit locally at a nondegenerate interior maximum, for the constant-rate SEIR equations. Write
b = beta/M, k = 1/lambda, g = 1/delta. The curvature fixes the matching Gaussian and hence
the local power two. Even when the leading odd derivative vanishes, the fifth derivative is
strictly negative. The empirical exponent sqrt(2) cannot describe the local quadratic drop.
The last part gives an implicit one-dimensional second-order initial value problem for peak
time and height with the initial conditions specified by the author. It makes no assertion
about the best regression exponent on an unspecified finite interval.
-/

namespace OMA.S_mo_368021

open Set Filter
open scoped Topology Asymptotics

def Flow (U : Set ℝ) (b k g : ℝ) (S E I R : ℝ → ℝ) : Prop :=
  ∀ t ∈ U, HasDerivAt S (-b * S t * I t) t ∧
    HasDerivAt E (b * S t * I t - k * E t) t ∧
    HasDerivAt I (k * E t - g * I t) t ∧ HasDerivAt R (g * I t) t

def curvature (b k g s i : ℝ) : ℝ := k * (b*s-g)*i

def cubic (b k g s i : ℝ) : ℝ :=
  -k*b^2*s*i^2 - (k+g)*curvature b k g s i

theorem main : ∀ (U : Set ℝ) (hU : IsOpen U) (hconn : IsPreconnected U)
    (b k g M : ℝ) (hb : 0 < b) (hk : 0 < k) (hg : 0 < g)
    (S E I R : ℝ → ℝ), Flow U b k g S E I R →
    0 ∈ U → S 0 = M-1 → E 0 = 0 → I 0 = 1 → R 0 = 0 →
    (deriv R 0 = g ∧ ∀ t ∈ U,
      S t = (M-1)*Real.exp (-(b/g)*R t) ∧
      deriv (deriv R) t = k*g*(M-R t-(M-1)*Real.exp (-(b/g)*R t)) - (k+g)*deriv R t ∧
      I t = deriv R t / g ∧ (deriv I t = 0 ↔ deriv (deriv R) t = 0)) ∧
    ∀ t ∈ U, 0 < S t → 0 < I t → deriv I t = 0 → b*S t < g →
      deriv (deriv I) t = curvature b k g (S t) (I t) ∧
      deriv (deriv (deriv I)) t = cubic b k g (S t) (I t) ∧
      (deriv (deriv (deriv I)) t = 0 →
        deriv (deriv (deriv (deriv (deriv I)))) t < 0) ∧
      (fun z => I z - (I t + curvature b k g (S t) (I t) / 2 * (z-t)^2))
        =o[𝓝 t] (fun z => (z-t)^2) := by
  sorry

end OMA.S_mo_368021
