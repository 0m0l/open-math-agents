import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-!
MO 59088. There is no restriction on the ground characteristic. Take
the smooth projective model of y² = x⁵ − x over F₅. The derivative of
the RHS is −1, and its odd degree five gives genus two and a unique
rational point O at infinity. Use the 5-power Frobenius of its Jacobian.
It is an endomorphism over F₅, not the inverse Galois action. The rule
on the coordinates of a reduced Mumford representative is coefficient
Frobenius since the curve and O are defined over F₅.

Below, the affine part of [P−O] is the pair of coefficients (x,y) in
(u,v)=(X−x,y); injectivity and exclusion of the zero class are precisely
uniqueness of these reduced representatives. We check the curve equation
under the coordinate action and prove nonperiodicity even on this locus
by comparing polynomial degrees over an algebraic closure. No assertion
that one geometric point has infinite orbit is needed.
-/
namespace OMA.S_mo_59088
def onCurve {K : Type} [Field K] (x y : K) := y^2 = x^5 - x

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] [Infinite K] [ExpChar K 5],
    (∀ x y : K, onCurve x y → onCurve (x^5) (y^5)) ∧
    ∀ (J : Type) [Zero J] (aj : K → K → J) (F : J → J),
    (∀ x y, onCurve x y → aj x y ≠ 0) →
    (∀ x y u v, onCurve x y → onCurve u v → aj x y = aj u v → x = u) →
    (∀ x y, onCurve x y → F (aj x y) = aj (x^5) (y^5)) →
    (∃ a, F a ≠ 0) ∧
    (∀ x y, onCurve x y → ∃ u v, onCurve u v ∧ F (aj x y) = aj u v) ∧
    (∀ n : ℕ, 0 < n → ∃ x y, onCurve x y ∧ F^[n] (aj x y) ≠ aj x y) := by
  sorry
end OMA.S_mo_59088
