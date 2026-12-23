import Mathlib

/-!
# Closed geodesics are dense on the modular surface (finite area, non-compact)
Source: https://mathoverflow.net/questions/308792

The asker knows that closed geodesics are dense on a closed hyperbolic surface and asks
whether this persists for finite-area hyperbolic surfaces (and orbifolds).  The standard
non-compact finite-area orbifold is the modular surface `ℍ / PSL₂(ℤ)`.

A closed geodesic on it is the image of the axis of a hyperbolic `γ = [[a,b],[c,d]] ∈ SL₂(ℤ)`
(`|a+d| > 2`).  The axis is the semicircle in `ℍ` joining the two real fixed points `p ≠ q`
of `γ`, i.e. the real roots of `c x² + (d-a) x - b = 0`; it is the geodesic with these endpoints.
The union of all such axes is `PSL₂(ℤ)`-invariant, so it is dense in the surface exactly when it
is dense in `ℍ`.

Claim: every point `z0` of `ℍ` is within any `ε > 0` of a point lying on the axis of some
hyperbolic element of `SL₂(ℤ)`.  So the answer is yes for the modular surface; this settles
only this example (not all finite-area surfaces).
-/

namespace OMA.S_mo_308792

theorem main :
    ∀ z0 : ℂ, 0 < z0.im → ∀ ε : ℝ, 0 < ε →
      ∃ a b c d : ℤ, a * d - b * c = 1 ∧ 2 < |a + d| ∧
        ∃ p q : ℝ, p ≠ q ∧ (c : ℝ) * p ^ 2 + ((d : ℝ) - a) * p - b = 0 ∧
          (c : ℝ) * q ^ 2 + ((d : ℝ) - a) * q - b = 0 ∧
          ∃ z : ℂ, 0 < z.im ∧ dist z z0 < ε ∧
            (z.re - (p + q) / 2) ^ 2 + z.im ^ 2 = ((p - q) / 2) ^ 2 := by
  sorry

end OMA.S_mo_308792
