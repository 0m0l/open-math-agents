import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/264672
Credit: @Kay0k1

Diagonal resolution in the regular rank-two section case. On an affine
chart of the product of a smooth moduli surface with itself, let a,b be
the components of a section cutting out the diagonal scheme-theoretically
and q the restriction to its coordinate ring. The hypotheses spell out
generation of its kernel and regularity of a and of b modulo a.

We prove exactness of the entire augmented free complex of ranks 1,2,1
with exterior (Koszul) differentials, including uniqueness of the lift of
every first syzygy. This gives the local resolution, not just its cycle.
For the moduli of length-one points of the projective plane the universal
line to universal quotient map has this form on coordinate charts, with
components the two coordinate differences. Construction of a global
section from an arbitrary universal family is not asserted.
-/

namespace OMA.S_mo_264672

theorem main :
    ∀ (R S : Type) [CommRing R] [CommRing S] (q : R →+* S) (a b : R),
    Function.Surjective q →
    (∀ x, q x = 0 ↔ ∃ u v, x = a*u + b*v) →
    (∀ x : R, a*x = 0 → x = 0) →
    (∀ x y : R, b*x = a*y → ∃ t, x = a*t) →
    let d₂ : R → R × R := fun t => (-b*t, a*t)
    let d₁ : R × R → R := fun p => a*p.1 + b*p.2
    Function.Injective d₂ ∧
    (∀ p, d₁ p = 0 ↔ ∃! t, d₂ t = p) ∧
    (∀ x, q x = 0 ↔ ∃ p, d₁ p = x) ∧ Function.Surjective q := by
  sorry

end OMA.S_mo_264672
