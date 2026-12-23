import Mathlib.Init

/-!
A negative answer to the proposed additive description in positive
characteristic. In characteristic two compare the smooth plane cubics

    E : Y²Z + XYZ = X³ + Z³       and       D : Y²Z + YZ² = X³.

Both have the marked flex [0:1:0]. The formal completion at this point
can be tested on k[e]/(e³). Write x = X/Y, z = Z/Y. Its points on this
test algebra are exactly solutions in the nilpotent ideal (e), so only
the coefficients of e and e² are needed. Products below are truncated
polynomial products in this ideal. The chart equations are obtained by
setting Y = 1.

We use the Weierstrass inverse [X : -Y - a₁X - a₃Z : Z]. In characteristic
two, normalization in the chart divides x,z by 1+x on E and by 1+z on D.
The graph below clears this unit denominator. On E inversion moves the
point x=e, whereas on D and the additive group it fixes every test point.
Hence there cannot even be an injection respecting inverses on this test
algebra. Every formal group isomorphism would give such an injection.
-/

namespace OMA.S_mo_156577

structure Field2 where
  K : Type
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  inv_exists : ∀ a, a ≠ zero → ∃ b, mul b a = one
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

def SmoothCubics (k : Field2) : Prop :=
  (∀ x y z, k.add (k.mul y z) (k.mul x x) = k.zero →
    k.mul x z = k.zero →
    k.add (k.mul y y) (k.add (k.mul x y) (k.mul z z)) = k.zero →
    x = k.zero ∧ y = k.zero ∧ z = k.zero) ∧
  (∀ x y z, k.mul x x = k.zero → k.mul z z = k.zero → k.mul y y = k.zero →
    x = k.zero ∧ y = k.zero ∧ z = k.zero)

abbrev Jet (k : Field2) := k.K × k.K
abbrev Point (k : Field2) := Jet k × Jet k

def plus (k : Field2) (a b : Jet k) : Jet k := (k.add a.1 b.1, k.add a.2 b.2)
def times (k : Field2) (a b : Jet k) : Jet k := (k.zero, k.mul a.1 b.1)

def onE (k : Field2) (p : Point k) : Prop :=
  plus k p.2 (times k p.1 p.2) =
    plus k (times k (times k p.1 p.1) p.1) (times k (times k p.2 p.2) p.2)

def onD (k : Field2) (p : Point k) : Prop :=
  plus k p.2 (times k p.2 p.2) = times k (times k p.1 p.1) p.1

def invertWith (k : Field2) (d : Jet k) (p q : Point k) : Prop :=
  plus k q.1 (times k d q.1) = p.1 ∧ plus k q.2 (times k d q.2) = p.2

def invE (k : Field2) (p q : Point k) : Prop :=
  onE k p ∧ onE k q ∧ invertWith k p.1 p q

def invD (k : Field2) (p q : Point k) : Prop :=
  onD k p ∧ onD k q ∧ invertWith k p.2 p q

theorem main :
    Nonempty Field2 ∧
    ∀ k : Field2, SmoothCubics k ∧
      (∀ p q, invD k p q → p = q) ∧
      (∃ p q, invE k p q ∧ p ≠ q) ∧
      (¬ ∃ f : Point k → Jet k,
        (∀ p q, onE k p → onE k q → f p = f q → p = q) ∧
        (∀ p q, invE k p q → plus k (f p) (f q) = (k.zero, k.zero))) ∧
      (¬ ∃ f : Point k → Point k,
        (∀ p q, onE k p → onE k q → f p = f q → p = q) ∧
        (∀ p q, invE k p q → invD k (f p) (f q))) := by
  sorry

end OMA.S_mo_156577
