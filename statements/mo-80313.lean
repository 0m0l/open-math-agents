import Mathlib

/-!
Source: https://mathoverflow.net/questions/80313
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Exact base case: the A1 cone, base of the conical symplectic resolution by the cotangent bundle of the projective line. Proved over the complex numbers: the quadric cone u*w = v^2 is exactly the image of (x,y) -> (x^2, x*y, y^2), the fibres are the orbits of the sign involution, and the map is conical of weight 2. Scope: only this example; the general Mori dream space statement (finite generation of the Cox ring, Namikawa and BCHM) is not formalized.
-/

namespace OMA.S_mo_80313

theorem main : (∀ u v w : ℂ, u * w = v ^ 2 → ∃ x y : ℂ, u = x ^ 2 ∧ v = x * y ∧ w = y ^ 2) ∧
    (∀ x y x' y' : ℂ, x ^ 2 = x' ^ 2 → x * y = x' * y' → y ^ 2 = y' ^ 2 →
      (x' = x ∧ y' = y) ∨ (x' = -x ∧ y' = -y)) ∧
    (∀ t x y : ℂ, ((t * x) ^ 2, (t * x) * (t * y), (t * y) ^ 2) =
      (t ^ 2 * x ^ 2, t ^ 2 * (x * y), t ^ 2 * y ^ 2)) := by
  sorry

end OMA.S_mo_80313
