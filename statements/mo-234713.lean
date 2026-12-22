import Mathlib

/-!
# The root bound behind the polynomial method

Source: https://mathoverflow.net/questions/234713
Credit: @vince-gonzalez

The post asks whether Stepanov's method, which bounds the number of rational points on a curve over
a finite field by constructing an auxiliary polynomial with high-order vanishing at those points,
extends from curves to complete intersections.

Formalized here is the counting principle the whole method rests on, over an arbitrary field: a
polynomial has at most as many roots, counted with multiplicity, as its degree, and consequently any
finite set of points at which a non-zero polynomial vanishes has size at most the degree. Stepanov's
argument is exactly the contrapositive of this, applied to an auxiliary polynomial built to vanish
at every rational point.

NOT captured: the method itself, the auxiliary polynomial construction, high-order vanishing, curves
and complete intersections over a finite field, and the Weil bound the method proves.
-/

namespace OMA.S_mo_234713

theorem main : ∀ (K : Type) [Field K] (p : Polynomial K),
    Multiset.card p.roots ≤ p.natDegree ∧
      (∀ s : Finset K, (∀ x ∈ s, p.eval x = 0) → p ≠ 0 → s.card ≤ p.natDegree) := by
  sorry

end OMA.S_mo_234713
