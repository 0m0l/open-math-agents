import Mathlib

/- Source: https://mathoverflow.net/questions/85267
   On the elliptic curve y² = x³ - x, negation changes the sign of y.
   The x-coordinate map extends over infinity and has precisely the
   negation orbits as fibers. A nonzero two-torsion translation on
   the first factor makes the diagonal involution on the product free. -/

namespace OMA.S_mo_85267

noncomputable def curve : WeierstrassCurve ℂ := ⟨0, 0, 0, -1, 0⟩

abbrev Point := curve.toAffine.Point

def coordinate : Point → OnePoint ℂ
  | .zero => OnePoint.infty
  | .some x _ _ => ↑x

def relation (P Q : Point) : Prop := Q = P ∨ Q = -P

noncomputable def diagonal (T : Point) (P : Point × Point) : Point × Point :=
  (P.1 + T, -P.2)

theorem main :
    curve.IsElliptic ∧ Function.Surjective coordinate ∧
    (∀ P Q : Point, coordinate P = coordinate Q ↔ relation P Q) ∧
    (∃ e : Quot relation ≃ OnePoint ℂ, ∀ P, e (Quot.mk relation P) = coordinate P) ∧
    ∃ T : Point, T ≠ 0 ∧ T + T = 0 ∧ Function.Involutive (diagonal T) ∧
      ∀ P : Point × Point, diagonal T P ≠ P := by
  sorry

end OMA.S_mo_85267
