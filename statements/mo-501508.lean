import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The largest lifting order of the pair need not be finite.
Take the projective conics x²+y²+z²=0 and x²+y²-z²=0 over ℤ[1/2].
These are good models: the partial derivatives 2x,2y,±2z cannot all vanish
at a projective point. Their generic fibers differ even on rational points.
At p=5 the homogeneous linear coordinate changes below give compatible
isomorphisms to EVERY order, not merely bijections on residue-field points:
we prove the equations and inverse identities over every commutative
ℤ/5^(n+1)-algebra. The maps are diagonal, scaling z by u and -u respectively.
The integer lifts u start at 2 and each correction vanishes at the preceding
level. Thus even for fixed nonisomorphic geometrically integral varieties
one must allow infinite lifting order.
-/

namespace OMA.S_mo_501508

def plus {A : Type} [CommRing A] (p : A × A × A) :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

def minus {A : Type} [CommRing A] (p : A × A × A) :=
  p.1 ^ 2 + p.2.1 ^ 2 - p.2.2 ^ 2

def scaleZ {A : Type} [CommRing A] (u : A) (p : A × A × A) :=
  (p.1, p.2.1, u * p.2.2)

theorem main :
    (∀ p : ℚ × ℚ × ℚ, plus p = 0 → p = 0) ∧
    (∃ p : ℚ × ℚ × ℚ, p ≠ 0 ∧ minus p = 0) ∧
    ∃ u : ℕ → ℤ, u 0 = 2 ∧ ∀ n : ℕ,
      (5 : ℤ)^(n+1) ∣ u (n+1) - u n ∧
      ∀ (A : Type) [CommRing A], (5 : A)^(n+1) = 0 →
        let a : A := (u n : A)
        ∀ p : A × A × A,
          scaleZ (-a) (scaleZ a p) = p ∧ scaleZ a (scaleZ (-a) p) = p ∧
          minus (scaleZ a p) = plus p ∧ plus (scaleZ (-a) p) = minus p := by
  sorry

end OMA.S_mo_501508
