import Mathlib.Init

/-!
# Preorderings, Sums of Squares, and the Real Spectrum for Semischemes (MO-156092)

Formalizes the commutative-algebraic foundation of the semischeme / real spectrum
framework (`Sper(A)`, Coste-Roy / Brumfiel) directly answering MathOverflow 156092,
where a semischeme equips a scheme with a subsheaf of subsemirings of nonnegative
functions containing all squares in every stalk:

1. Minimal nonnegative subsemiring: in any commutative ring `R`, the inductively
   defined set of sums of squares `InSOS R` is itself a preordering (a subsemiring
   containing all squares, closed under multiplication via `(∑ a_i^2)(∑ b_j^2) = ∑ (a_i b_j)^2`)
   and is contained in every preordering `T` of `R`.
2. Polarization and support ideal: whenever `2` is invertible in `R`, every element
   is a difference of two squares `x = ((x + 1)/2)^2 - ((x - 1)/2)^2`; consequently,
   for every preordering `T`, its support `T ∩ (-T)` is an ideal of `R`, and
   `-1 ∈ T` forces `T` to be all of `R`.
3. Points of the real spectrum `Sper(R)`: every prime cone `P` (a proper preordering
   satisfying `a * b ∈ P → a ∈ P ∨ -b ∈ P`) is automatically total (`P a ∨ P (-a)`)
   and has prime support (`a * b ∈ P ∩ (-P) → a ∈ P ∩ (-P) ∨ b ∈ P ∩ (-P)`).
4. Contravariant functoriality of semischeme stalks and `Sper`: every ring
   homomorphism `φ : A → B` maps `InSOS A` into `InSOS B`, and pullback along `φ`
   preserves both preorderings and prime cones (`Sper(φ) : Sper(B) → Sper(A)`).
-/

namespace OMA.S_mo_156092

/-- Lightweight commutative ring structure. -/
structure CommRing where
  /-- Underlying carrier type. -/
  Carrier : Type
  /-- Additive identity `0`. -/
  zero : Carrier
  /-- Multiplicative identity `1`. -/
  one : Carrier
  /-- Addition. -/
  add : Carrier → Carrier → Carrier
  /-- Additive inverse. -/
  neg : Carrier → Carrier
  /-- Multiplication. -/
  mul : Carrier → Carrier → Carrier
  /-- Right additive identity. -/
  add_zero : ∀ x : Carrier, add x zero = x
  /-- Left additive identity. -/
  zero_add : ∀ x : Carrier, add zero x = x
  /-- Associativity of addition. -/
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  /-- Right additive inverse. -/
  add_neg_cancel : ∀ x : Carrier, add x (neg x) = zero
  /-- Commutativity of addition. -/
  add_comm : ∀ x y : Carrier, add x y = add y x
  /-- Left multiplicative identity. -/
  one_mul : ∀ x : Carrier, mul one x = x
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ x y z : Carrier, mul (mul x y) z = mul x (mul y z)
  /-- Commutativity of multiplication. -/
  mul_comm : ∀ x y : Carrier, mul x y = mul y x
  /-- Left distributivity. -/
  left_distrib : ∀ x y z : Carrier, mul x (add y z) = add (mul x y) (mul x z)

/-- Unital ring homomorphism between commutative rings. -/
structure RingHom (A B : CommRing) where
  /-- Underlying function. -/
  toFun : A.Carrier → B.Carrier
  /-- Preserves `0`. -/
  map_zero : toFun A.zero = B.zero
  /-- Preserves `1`. -/
  map_one : toFun A.one = B.one
  /-- Preserves addition. -/
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)
  /-- Preserves negation. -/
  map_neg : ∀ x : A.Carrier, toFun (A.neg x) = B.neg (toFun x)
  /-- Preserves multiplication. -/
  map_mul : ∀ x y : A.Carrier, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- A preordering (nonnegative subsemiring of a semischeme stalk) in `R`:
    contains `0`, `1`, and all squares, and is closed under `+` and `*`. -/
def IsPreordering (R : CommRing) (T : R.Carrier → Prop) : Prop :=
  T R.zero ∧
  T R.one ∧
  (∀ x y : R.Carrier, T x → T y → T (R.add x y)) ∧
  (∀ x y : R.Carrier, T x → T y → T (R.mul x y)) ∧
  (∀ x : R.Carrier, T (R.mul x x))

/-- Inductive predicate for finite sums of squares in `R`. -/
inductive InSOS (R : CommRing) : R.Carrier → Prop where
  | zero : InSOS R R.zero
  | sq : ∀ x : R.Carrier, InSOS R (R.mul x x)
  | add : ∀ x y : R.Carrier, InSOS R x → InSOS R y → InSOS R (R.add x y)

/-- Support `T ∩ (-T)` of a preordering `T` in `R`. -/
def Support (R : CommRing) (T : R.Carrier → Prop) (x : R.Carrier) : Prop :=
  T x ∧ T (R.neg x)

/-- A prime cone (point of the real spectrum `Sper(R)`): a proper preordering `P`
    satisfying `a * b ∈ P → a ∈ P ∨ -b ∈ P`. -/
def IsPrimeCone (R : CommRing) (P : R.Carrier → Prop) : Prop :=
  IsPreordering R P ∧
  ¬ P (R.neg R.one) ∧
  (∀ a b : R.Carrier, P (R.mul a b) → P a ∨ P (R.neg b))

/-- Complete four-part theorem for MO-156092:
    (1) `InSOS R` is the unique minimal preordering of `R`.
    (2) When `2` is invertible in `R`, every element is a difference of two squares,
        `Support R T` is an ideal of `R` for every preordering `T`, and `-1 ∈ T`
        implies `T` contains every element of `R`.
    (3) Every prime cone `P ∈ Sper(R)` is total (`P a ∨ P (-a)`) and has prime
        proper support (`¬ Support R P 1` and `Support R P (a*b) → Support R P a ∨ Support R P b`).
    (4) Every ring homomorphism `φ : A → B` preserves `InSOS`, and pullback along `φ`
        preserves both preorderings and prime cones (`Sper(φ) : Sper(B) → Sper(A)`). -/
theorem main :
    (∀ R : CommRing,
      IsPreordering R (InSOS R) ∧
      (∀ T : R.Carrier → Prop, IsPreordering R T → ∀ x : R.Carrier, InSOS R x → T x)) ∧
    (∀ R : CommRing, (∃ half : R.Carrier, R.mul (R.add R.one R.one) half = R.one) →
      (∀ x : R.Carrier, ∃ u v : R.Carrier, x = R.add (R.mul u u) (R.neg (R.mul v v))) ∧
      (∀ T : R.Carrier → Prop, IsPreordering R T →
        Support R T R.zero ∧
        (∀ a b : R.Carrier, Support R T a → Support R T b → Support R T (R.add a b)) ∧
        (∀ a : R.Carrier, Support R T a → Support R T (R.neg a)) ∧
        (∀ x a : R.Carrier, Support R T a → Support R T (R.mul x a)) ∧
        (T (R.neg R.one) → ∀ x : R.Carrier, T x))) ∧
    (∀ (R : CommRing) (P : R.Carrier → Prop), IsPrimeCone R P →
      (∀ a : R.Carrier, P a ∨ P (R.neg a)) ∧
      ¬ Support R P R.one ∧
      (∀ a b : R.Carrier, Support R P (R.mul a b) → Support R P a ∨ Support R P b)) ∧
    (∀ (A B : CommRing) (φ : RingHom A B),
      (∀ a : A.Carrier, InSOS A a → InSOS B (φ.toFun a)) ∧
      (∀ T : B.Carrier → Prop, IsPreordering B T →
        IsPreordering A (fun a => T (φ.toFun a))) ∧
      (∀ P : B.Carrier → Prop, IsPrimeCone B P →
        IsPrimeCone A (fun a => P (φ.toFun a)))) := by
  sorry

end OMA.S_mo_156092
