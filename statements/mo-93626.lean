import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs

/-!
Source: https://mathoverflow.net/questions/93626
Credit: @Kay0k1

The rank two Miura refactorization question. Over a differential field the
monic operator (D - a)(D - b) has coefficients -(a+b) and ab - D b.
Equality means equality of formal differential operators, not just equality
of their actions on field elements.

All other ordered factorizations are parametrized by nonzero solutions
of one inhomogeneous linear differential equation. On the simple-pole
slice t = 1/z, D t = -t^2, the fibres on constant residues are exactly
the orbits of the shifted reflection (a,b) ↦ (b-1,a+1). This identifies
the symmetry in the proposed two-factor model, without asserting an
affine Weyl action on the entire critical-level center.
-/

namespace OMA.S_mo_93626

def miura {F : Type} [Field F] (D : F →+ F) (a b : F) : F × F :=
  (-(a + b), a * b - D b)

theorem main :
    ∀ (F : Type) [Field F] (D : F →+ F),
      (∀ x y, D (x * y) = D x * y + x * D y) →
      (∀ a b c d : F, miura D a b = miura D c d ↔
        (c = a ∧ d = b) ∨ ∃ u : F, u ≠ 0 ∧ D u = (b - a) * u - 1 ∧
          c = a + u⁻¹ ∧ d = b - u⁻¹) ∧
      (∀ t : F, t ≠ 0 → D t = -(t ^ 2) →
        ∀ a b c d : F, D a = 0 → D b = 0 → D c = 0 → D d = 0 →
          (miura D (a*t) (b*t) = miura D (c*t) (d*t) ↔
            (c = a ∧ d = b) ∨ (c = b - 1 ∧ d = a + 1))) := by
  sorry

end OMA.S_mo_93626
