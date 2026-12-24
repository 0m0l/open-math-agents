import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/248065
Credit: @Kay0k1

Equivariant small resolution of the determinantal threefold xy = zw,
in arbitrary characteristic. Record a common projective row direction
[u:v] for the rows (x,z) and (w,y). The closed incidence equations in
the product with the projective line give the projective modification.

We verify its two affine three-space charts, the full projective line
over the vertex, and existence and projective uniqueness of the lift
off the vertex (the inverse uses any nonzero row). We also prove stability
under all row operations by two-by-two matrices, hence in particular
equivariance for the positive dimensional group GL2 acting on the left.
The formalization is in homogeneous coordinates over fields, not a
general equivariant resolution algorithm or a scheme-theoretic proof
of properness.
-/

namespace OMA.S_mo_248065

def Inc {K : Type} [Field K] (x z w y u v : K) : Prop :=
  (u ≠ 0 ∨ v ≠ 0) ∧ x*v = z*u ∧ w*v = y*u

theorem main :
    ∀ (K : Type) [Field K] (x z w y : K),
      (∀ t, Inc x z w y 1 t ↔ z = x*t ∧ y = w*t) ∧
      (∀ t, Inc x z w y t 1 ↔ x = z*t ∧ w = y*t) ∧
      (∀ u v : K, Inc 0 0 0 0 u v ↔ u ≠ 0 ∨ v ≠ 0) ∧
      (x*y = z*w ↔ ∃ u v, Inc x z w y u v) ∧
      ((x ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0 ∨ y ≠ 0) →
        ∀ u v r s, Inc x z w y u v → Inc x z w y r s → u*s = v*r) ∧
      ∀ u v, Inc x z w y u v → ∀ a b c d : K,
        Inc (a*x+b*w) (a*z+b*y) (c*x+d*w) (c*z+d*y) u v := by
  sorry

end OMA.S_mo_248065
