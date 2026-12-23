import Mathlib.Algebra.Field.Basic
import Mathlib.Logic.ExistsUnique

/-!
MO 176295, Kummer question including isotriviality. In characteristic
zero take the blow-up D of an abelian surface at its sixteen two-torsion
points. D → Km is the double cover ramified along the exceptional curves:
in a blow-up chart (z,w) the involution is (-z,w), so u=z² is the
normal coordinate downstairs. Form (D × E)/⟨(ι,+τ)⟩ for a nonzero
two-torsion point τ on an elliptic curve E. The diagonal action is
free, hence the projective quotient is smooth and its atlas finite
étale. Flatness follows by étale descent from the double cover times E
(the local quadratic algebra is free with basis 1,z).

Here we compute the geometric fibres in this presentation. The two
sheets over a nonzero u are separated by evaluation at ±√u. The
diagonal orbit quotient of these two copies of E is E itself, by
translation on one component. At u=0 there is a nonzero square-zero
element on the étale atlas, so the quotient fibre cannot be smooth.
-/

namespace OMA.S_mo_176295

def prodQuad {K : Type} [Field K] (u : K) (x y : K × K) : K × K :=
  (x.1*y.1 + u*x.2*y.2, x.1*y.2 + x.2*y.1)

def sheets {K : Type} [Field K] (s : K) (x : K × K) : K × K :=
  (x.1+s*x.2, x.1-s*x.2)

def flip {E : Type} (t : E → E) (p : Bool × E) : Bool × E := (!p.1, t p.2)

def down {E : Type} (t : E → E) (p : Bool × E) : E := if p.1 then t p.2 else p.2

theorem main : ∀ {E K : Type} [Field K] (t : E → E),
    (∀ a, t (t a) = a) → (∀ a, t a ≠ a) →
    (∀ x : K, ∀ a : E, (-x, t a) ≠ (x,a)) ∧
    (∀ a, ∃ p, down t p = a) ∧
    (∀ p q, down t p = down t q ↔ p = q ∨ flip t p = q) ∧
    (∃ x : K × K, x ≠ (0,0) ∧ prodQuad 0 x x = (0,0)) ∧
    (∀ s : K, 2 ≠ (0 : K) → s ≠ 0 →
      (∀ x y, sheets s (prodQuad (s*s) x y) =
        ((sheets s x).1 * (sheets s y).1, (sheets s x).2 * (sheets s y).2)) ∧
      (∀ y, ∃! x, sheets s x = y) ∧
      (∀ x, prodQuad (s*s) x x = (0,0) → x = (0,0))) := by
  sorry

end OMA.S_mo_176295
