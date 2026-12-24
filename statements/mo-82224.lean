import Mathlib.Data.Finite.Sum
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# MO 82224. The proposed recovery of complex geometry is impossible

Take the projective plane hypersurfaces X_a : xy = a z² over ℤ, for
a = 1,p,0. All are connected and have one-dimensional fibres.
When a is nonzero in a field this is a smooth conic with a rational
point, isomorphic to P¹. For a=0 it is two projective lines crossing
in one point. In particular over ℂ the top Betti numbers are respectively
one and two, by the fundamental classes of the irreducible components.
The same counts hold for top intersection cohomology.

Count rational points using the unique homogeneous representative
with first nonzero coordinate 1. The three summands below are precisely
[1:y:z], [0:1:z] and [0:0:1], subject to the equation.

We give factorizations via the positive-degree coefficients of
T Z'(T)/Z(T). For Z=∏(1-αT)^(-m_α), coefficient r is ∑ m_α α^r.
Conversely these coefficients determine the factorization as a rational
function, since Z(0)=1 and the coefficient field has characteristic zero.
In the definition of Z these coefficients are #X(𝔽_{p^r}).

The integral change y ↦ p y is invertible over ℂ, identifying X_1 with
X_p there, yet their zetas are 1/((1-T)(1-pT)) and
1/((1-T)(1-pT)^2). Conversely X_p and X_0 have identical reductions,
hence identical zetas, despite different complex top Betti numbers.
Thus even the number of poles of weight two cannot play the requested
role, already for degree two. No good reduction assumption is made.
-/

namespace OMA.S_mo_82224

def points (K : Type) [Field K] (a : K) :=
  {q : K × K // q.1 = a * q.2 ^ 2} ⊕ {z : K // a * z ^ 2 = 0} ⊕ {_pt : Unit // a = 0}

def hasSingularity (a : ℂ) : Prop :=
  ∃ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x*y = a*z^2 ∧
    y = 0 ∧ x = 0 ∧ 2*a*z = 0

def poleSum (p m r : ℕ) := 1 ^ r + m * p ^ r

theorem main : ∀ p : ℕ, p.Prime →
    ((p : ℂ) ≠ 0 ∧ ∀ x y z : ℂ, x*y = z^2 ↔ x*(p*y) = p*z^2) ∧
    (¬ hasSingularity p) ∧ hasSingularity 0 ∧
    (∀ (r : ℕ), 0 < r → ∀ (K : Type) [Field K] [CharP K p] [Finite K],
      Nat.card K = p ^ r →
      Nat.card (points K 1) = poleSum p 1 r ∧
      Nat.card (points K p) = poleSum p 2 r ∧
      poleSum p 1 r ≠ poleSum p 2 r ∧ points K p = points K 0) := by
  sorry

end OMA.S_mo_82224
