import Mathlib.Init

/-!
Algebraic question. In the completed normal crossing surface xy=0
take C=(x,y), D=(x,z). On the smooth branch x=0 they are transverse.
The naive length is one (the sum of the ideals is the maximal ideal).
But the ambient Serre Tor intersection number is NOT defined: every
positive Tor is nonzero. Here is the free resolution computation in
coefficients over an arbitrary field K.

In K[[x,y,z]]/(xy), use i>0 for x^i, i<0 for y^(−i), i=0 for 1, and
a second index for the power of z. X,Y below are actual multiplications
by x,y. The resolution of C starts [X Y], with succeeding differentials
alternately diag(Y,X), diag(X,Y). We prove exactness coefficientwise.
Tensoring with D sets X=0 and Y=multiplication by y on K[[y]].
The displayed cycles are not boundaries in either parity (nor degree
one). Thus length on a branch must not be confused with an ambient
alternating Tor sum on a singular surface.
-/

namespace OMA.S_mo_431956
abbrev A (K : Type) := Int → Nat → K
abbrev B (K : Type) := Nat → K
variable {K : Type} [Zero K]

def X (a : A K) : A K := fun i n => if 0 < i then a (i-1) n else 0
def Y (a : A K) : A K := fun i n => if i < 0 then a (i+1) n else 0
def first (a b : A K) : A K := fun i n => if i < 0 then b (i+1) n else X a i n
def O : A K := fun _ _ => 0

def z : B K := fun _ => 0
def shift (a : B K) : B K
  | 0 => 0
  | n+1 => a n

theorem main : ∀ (K : Type) [Zero K] (u : K), u ≠ 0 →
    (∀ c : A K, (∀ j, c 0 j = 0) ↔ ∃ a b, c = first a b) ∧
    (∀ a b : A K, first a b = O ↔ ∃ p q, a = Y p ∧ b = X q) ∧
    (∀ a : A K, X a = O ↔ ∃ p, a = Y p) ∧
    (∀ a : A K, Y a = O ↔ ∃ p, a = X p) ∧
    (∃ a b : B K, shift b = z ∧ ¬ ∃ p : B K, a = shift p ∧ b = z) ∧
    (∃ a b : B K, shift a = z ∧ ¬ ∃ q : B K, a = z ∧ b = shift q) ∧
    (∀ a : B K, a 0 = 0 ↔ ∃ b, a = shift b) := by
  sorry
end OMA.S_mo_431956
