import Mathlib

/-!
Source: https://mathoverflow.net/questions/101498
Credit: @Kay0k1

One spatial dimension, quadratic profiles with arbitrary time offset and
arbitrary uniformly elliptic scalar F. The equation determines the offset
derivative and the spatial gradient is globally Lipschitz with exact modulus.
Classical structured solutions only, not general viscosity regularity.
-/

namespace OMA.S_mo_101498

theorem main :
  ∀ (F : ℝ → ℝ) (a b : ℝ) (g : ℝ → ℝ),
    (∀ t, HasDerivAt g (F (2*a)) t) →
    let u := fun t x => a*x^2+b*x+g t
    (∀ t x, deriv (fun s => u s x) t = F (deriv (deriv (u t)) x)) ∧
    (∀ t s x y, |deriv (u t) x - deriv (u s) y| = |2*a| * |x-y|) := by
  sorry

end OMA.S_mo_101498
