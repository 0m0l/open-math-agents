import Mathlib

/-!
Source: https://mathoverflow.net/questions/468341
Credit: @Kay0k1

U(2) at level two: single positive-frequency particle shell of four fermions. The two-particle character splits into the flavor triplet times the color determinant and the color triplet times the flavor determinant. This is a torus character identity, not the affine branching theorem.
-/

namespace OMA.S_mo_468341

theorem main :
  ∀ a b u v : ℂ,
    (a*u)*(a*v) + (a*u)*(b*u) + (a*u)*(b*v) +
    (a*v)*(b*u) + (a*v)*(b*v) + (b*u)*(b*v) =
    (a^2+a*b+b^2)*(u*v) + (a*b)*(u^2+u*v+v^2) := by
  sorry

end OMA.S_mo_468341
