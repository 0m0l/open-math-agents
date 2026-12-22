import Mathlib.Init

/-!
# Nonreduced automorphism scheme of a projective double point

Source: https://mathoverflow.net/questions/286864

Question 1, allowing X itself to be nonreduced. Take the closed subscheme
T² = 0 in the projective line over F₂, entirely in its affine chart.
Over a test algebra A its coordinate algebra is A[t]/(t²). We use the
basis (1,t) and model its automorphisms by mutually inverse A-algebra
maps, without any restriction on the form of the maps.

The constant coefficient of the image of t is a regular function on
the automorphism scheme: it is a natural scalar operation on its points,
given by an entry in the universal matrix. Its square is identically zero
but its value on translation t ↦ t + ε over the dual numbers is nonzero.
Thus this is a nonzero nilpotent on the entire automorphism scheme, not
merely a nonreduced subgroup.
-/

namespace OMA.S_mo_286864

/-- A commutative unital `𝔽₂`-algebra (characteristic `2`: `x + x = 0`). -/
structure F2Alg where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ x y z : carrier, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : carrier, add x y = add y x
  zero_add : ∀ x : carrier, add zero x = x
  add_self : ∀ x : carrier, add x x = zero
  mul_assoc : ∀ x y z : carrier, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y : carrier, mul x y = mul y x
  one_mul : ∀ x : carrier, mul one x = x
  left_distrib : ∀ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z)

/-- An `𝔽₂`-algebra `A` is reduced if `x² = 0 → x = 0`. -/
def IsReduced (A : F2Alg) : Prop :=
  ∀ x : A.carrier, A.mul x x = A.zero → x = A.zero

/-- Dual-number `𝔽₂`-algebra `𝔽₂[ε]/(ε²)` with elements `c0 + c1 ε`. -/
structure DualF2 where
  c0 : Bool
  c1 : Bool

/-- The non-reduced `𝔽₂`-algebra `𝔽₂[ε]/(ε²)`. -/
def dualF2Alg : F2Alg where
  carrier := DualF2
  zero := ⟨false, false⟩
  one := ⟨true, false⟩
  add x y := ⟨xor x.c0 y.c0, xor x.c1 y.c1⟩
  mul x y := ⟨x.c0 && y.c0, xor (x.c0 && y.c1) (x.c1 && y.c0)⟩
  add_assoc := fun ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩ => by
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;> rfl
  add_comm := fun ⟨a0, a1⟩ ⟨b0, b1⟩ => by
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl
  zero_add := fun ⟨a0, a1⟩ => by cases a0 <;> cases a1 <;> rfl
  add_self := fun ⟨a0, a1⟩ => by cases a0 <;> cases a1 <;> rfl
  mul_assoc := fun ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩ => by
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;> rfl
  mul_comm := fun ⟨a0, a1⟩ ⟨b0, b1⟩ => by
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl
  one_mul := fun ⟨a0, a1⟩ => by cases a0 <;> cases a1 <;> rfl
  left_distrib := fun ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩ => by
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;> rfl

/-- The nilpotent generator `ε ∈ 𝔽₂[ε]/(ε²)`. -/
def dualEps : DualF2 := ⟨false, true⟩


abbrev D (A : F2Alg) := A.carrier × A.carrier

def plus (A : F2Alg) (x y : D A) : D A :=
  (A.add x.1 y.1, A.add x.2 y.2)

def times (A : F2Alg) (x y : D A) : D A :=
  (A.mul x.1 y.1, A.add (A.mul x.1 y.2) (A.mul x.2 y.1))

def gen (A : F2Alg) : D A := (A.zero, A.one)

structure Auto (A : F2Alg) where
  f : D A → D A
  inv : D A → D A
  left : ∀ x, inv (f x) = x
  right : ∀ x, f (inv x) = x
  scalar : ∀ a, f (a, A.zero) = (a, A.zero)
  add : ∀ x y, f (plus A x y) = plus A (f x) (f y)
  mul : ∀ x y, f (times A x y) = times A (f x) (f y)

structure Map₂ (A B : F2Alg) where
  f : A.carrier → B.carrier
  zero : f A.zero = B.zero
  one : f A.one = B.one
  add : ∀ a b, f (A.add a b) = B.add (f a) (f b)
  mul : ∀ a b, f (A.mul a b) = B.mul (f a) (f b)

def entry (A : F2Alg) (g : Auto A) := (g.f (gen A)).1

theorem main :
    (∀ (A : F2Alg) (g : Auto A), A.mul (entry A g) (entry A g) = A.zero) ∧
    (∀ (A B : F2Alg) (u : Map₂ A B) (g : Auto A) (h : Auto B),
      (∀ x : D A, h.f (u.f x.1, u.f x.2) = (u.f (g.f x).1, u.f (g.f x).2)) →
      u.f (entry A g) = entry B h) ∧
    (∃ g : Auto dualF2Alg, entry dualF2Alg g ≠ dualF2Alg.zero) := by
  sorry

end OMA.S_mo_286864
