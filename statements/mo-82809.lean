import Mathlib

/-!
# Torsion points of CM elliptic curves
Source: https://mathoverflow.net/questions/82809

The curve and its marked point descend together to the real subfield. This
uses the conjugation-stability of the ideal lattice and the triviality of the
marked automorphism group. The latter is the unit condition in the question.
The known model over the ray class field is an input, as in the question.

`HasMarkedModel` uses short Weierstrass coordinates of the lattice quotient
with its point represented by 1. A short Weierstrass isomorphism in
characteristic zero is a scaling, so a field contains a model exactly when
it contains the two coefficients and two point coordinates at some nonzero
scale. Taking `F` to be the ray class field proves the requested descent. The
page contains a tentative positive answer without a proof of marked descent.
-/

namespace OMA.S_mo_82809

open Complex
open scoped ComplexConjugate

noncomputable def curve (L : PeriodPair) (u : ℂ) : WeierstrassCurve ℂ :=
  ⟨0, 0, 0, u ^ 4 * (-L.g₂ / 4), u ^ 6 * (-L.g₃ / 4)⟩

noncomputable def markX (L : PeriodPair) (u : ℂ) : ℂ := u ^ 2 * L.weierstrassP 1

noncomputable def markY (L : PeriodPair) (u : ℂ) : ℂ := u ^ 3 * (L.derivWeierstrassP 1 / 2)

def HasMarkedModel (L : PeriodPair) (F : Subfield ℂ) : Prop :=
  ∃ u : ℂ, u ≠ 0 ∧ (curve L u).IsElliptic ∧
    (curve L u).toAffine.Equation (markX L u) (markY L u) ∧
    (curve L u).a₄ ∈ F ∧ (curve L u).a₆ ∈ F ∧ markX L u ∈ F ∧ markY L u ∈ F

theorem main :
    ∀ (L : PeriodPair) (F : Subfield ℂ),
      (1 : ℂ) ∉ L.lattice →
      (∀ z ∈ L.lattice, conj z ∈ L.lattice) →
      (∀ u : ℂ, u ≠ 0 → curve L u = curve L 1 → markX L u = markX L 1 →
        markY L u = markY L 1 → u = 1) →
      HasMarkedModel L F → HasMarkedModel L (F ⊓ Complex.ofRealHom.fieldRange) := by
  sorry

end OMA.S_mo_82809
