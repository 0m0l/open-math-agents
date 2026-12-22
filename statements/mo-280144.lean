import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A Fano obstruction to a hyperkähler covering (MO 280144)

As clarified in the comments, a covering means a *finite surjective*
map. Use the algebraic geometry convention of an irreducible holomorphic
symplectic manifold for hyperkähler. Take X = P¹ × P². This is Fano
(the anticanonical line bundle is O(2,3)), so also has negative Kodaira
dimension. We exclude covers of Xⁿ for all n ≥ 1.

Here are the standard cohomological inputs, independent of the proposed
obstruction. In the rational even cohomology ring C of Xⁿ let A be the
hyperplane class on the first P¹ and B the sum of the hyperplane classes
on the remaining factors. By dimension, A² = 0 and B^(3n) = 0. The top
degree of (A+B)^(3n) is positive by ampleness. On a purported cover let
R be rational even cohomology and V its second cohomology, with inclusion
ι. Pullback f is a ring map, degree-two classes pull back to degree two,
and integration after pullback is multiplication by the positive degree.
We use the Beauville–Bogomolov–Fujiki formula on V with its parallelogram
law. The degree functionals are extended by zero off top degree.

We prove incompatibility of these data in rings: doubling just the first
class scales the actual top intersection by 2, but Fujiki forces scaling
by 2^m, where 2m = 3n. In particular no assumption about fundamental
groups or about an already-known obstruction to fibrations is needed.
-/

namespace OMA.S_mo_280144

theorem main : ∀ (n m : ℕ), 1 ≤ n → 2*m = 3*n →
    ∀ (C R V : Type) [CommRing C] [CommRing R] [AddCommGroup V]
      (target : C →+ ℚ) (source : R →+ ℚ) (f : C →+* R)
      (ι : V →+ R) (q : V → ℚ) (c degree : ℚ) (A B : C) (a b : V),
    A^2 = 0 → B^(3*n) = 0 → target ((A+B)^(3*n)) ≠ 0 →
    degree ≠ 0 → (∀ x, source (f x) = degree * target x) →
    f A = ι a → f B = ι b →
    c ≠ 0 → (∀ x, source ((ι x)^(2*m)) = c * q x ^ m) →
    (∀ x y, q (x+y) + q (x-y) = 2*q x + 2*q y) → False := by
  sorry

end OMA.S_mo_280144
