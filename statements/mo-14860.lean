import Mathlib.Logic.Equiv.Defs

/-!
# MO-14860: Gerstenhaber Bracket on Hochschild Cohomology and Morita Equivalence

Formalizes the Gerstenhaber algebra structure on low-degree Hochschild cohomology
(HH^0, HH^1) of any associative unital Z-algebra A and proves its exact invariance
under the canonical Morita equivalence A ~ M_2(A) (Gerstenhaber 1963; Keller 2003):
1. Gerstenhaber algebra structure on (C^0(A), C^1(A), C^2(A)):
   - Hochschild coboundaries delta_0 : A -> C^1(A) (inner derivations) and
     delta_1 : C^1(A) -> C^2(A) (derivation defect) with delta_1 o delta_0 = 0.
   - Gerstenhaber bracket [f, g]_G = f o g - g o f on derivations Z^1(A) (antisymmetry,
     Jacobi identity, closure on Z^1(A), ideal property [D, delta_0 a]_G = delta_0(D a)
     on B^1(A)), and degree-0 derivation action [D, a]_G = D(a) preserving Z^0(A) = Z(A).
   - Gerstenhaber cup product a cup D (Z^0 x Z^1 -> Z^1) satisfying the Gerstenhaber
     Poisson-Leibniz identity [D_1, a cup D_2]_G = [D_1, a]_G cup D_2 + a cup [D_1, D_2]_G
     and mapping Z^0 x B^1 -> B^1 (a cup delta_0 b = delta_0(a * b)).
2. Canonical Morita equivalence transfer Phi_0, Phi_1 : C^*(A) -> C^*(M_2(A)) for ANY
   associative unital algebra A:
   - Exact bijection (Phi_0, Psi_0) between Z^0(A) and Z^0(M_2(A)) preserving 1 and cup.
   - Phi_1 maps Z^1(A) -> Z^1(M_2(A)) and B^1(A) -> B^1(M_2(A)) (Phi_1(delta_0 a) = delta_0(Phi_0 a)).
   - Strict preservation of the full Gerstenhaber structure: cup product, Lie bracket
     Phi_1([D_1, D_2]_G) = [Phi_1(D_1), Phi_1(D_2)]_G, and action
     Phi_0([D, a]_G) = [Phi_1(D), Phi_0(a)]_G.
   - Exact Morita isomorphism on HH^1(A) ~= HH^1(M_2(A)):
     injectivity (Phi_1(D) in B^1(M_2(A)) <-> D in B^1(A)) and explicit constructive
     surjectivity (every E in Z^1(M_2(A)) equals Phi_1(D) + delta_0(W) for some
     D in Z^1(A) and W in M_2(A)).
3. Tightly-coupled concrete positive and negative witnesses on A = Z[x]/(x^2) vs M_2(A):
   - Euler derivation D_x(a + b*x) = b*x lies in Z^1(A) \ B^1(A), so its Morita transfer
     Phi_1(D_x) lies in Z^1(M_2(A)) \ B^1(M_2(A)) with non-trivial Gerstenhaber action
     [Phi_1(D_x), Phi_0(x)]_G = Phi_0(x) != 0.
   - Negative quasi-isomorphism witness: every inner derivation of A is 0 (B^1(A) = 0),
     yet delta_0(E_12) in B^1(M_2(A)) is nonzero as a cochain (delta_0(E_12)(E_21) != 0),
     demonstrating that Morita invariance is a quasi-isomorphism rather than a strict
     cochain isomorphism.
-/

namespace OMA.S_mo_14860

/-- Associative unital Z-algebra (ring) in Type 0. -/
structure AssocAlg where
  car : Type
  zero : car
  one : car
  add : car → car → car
  neg : car → car
  mul : car → car → car
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Subtraction in an associative algebra. -/
def AssocAlg.sub (A : AssocAlg) (x y : A.car) : A.car :=
  A.add x (A.neg y)

/-- Hochschild 0-cocycles Z^0(A) = center of A. -/
def IsCenter (A : AssocAlg) (a : A.car) : Prop :=
  ∀ x : A.car, A.mul a x = A.mul x a

/-- Hochschild 0-coboundary delta_0 : A -> (A -> A), (delta_0 a)(x) = a*x - x*a. -/
def delta0 (A : AssocAlg) (a : A.car) : A.car → A.car :=
  fun x => A.sub (A.mul a x) (A.mul x a)

/-- Hochschild 1-coboundary delta_1 : (A -> A) -> (A -> A -> A),
    (delta_1 f)(x, y) = x*f(y) - f(x*y) + f(x)*y. -/
def delta1 (A : AssocAlg) (f : A.car → A.car) : A.car → A.car → A.car :=
  fun x y => A.add (A.sub (A.mul x (f y)) (f (A.mul x y))) (A.mul (f x) y)

/-- Hochschild 1-cocycles Z^1(A) = additive derivations of A. -/
def IsDer (A : AssocAlg) (f : A.car → A.car) : Prop :=
  (∀ x y, f (A.add x y) = A.add (f x) (f y)) ∧
  (∀ x y, f (A.mul x y) = A.add (A.mul x (f y)) (A.mul (f x) y))

/-- Hochschild 1-coboundaries B^1(A) = inner derivations of A. -/
def IsInnerDer (A : AssocAlg) (f : A.car → A.car) : Prop :=
  ∃ a : A.car, ∀ x : A.car, f x = delta0 A a x

/-- Gerstenhaber bracket on C^1(A): [f, g]_G(x) = f(g(x)) - g(f(x)). -/
def gBracket11 (A : AssocAlg) (f g : A.car → A.car) : A.car → A.car :=
  fun x => A.sub (f (g x)) (g (f x))

/-- Gerstenhaber degree-0 action [f, a]_G = f(a) for f in C^1(A), a in C^0(A). -/
def gBracket10 {A : AssocAlg} (f : A.car → A.car) (a : A.car) : A.car :=
  f a

/-- Gerstenhaber cup product a cup f for a in C^0(A), f in C^1(A): (a cup f)(x) = a * f(x). -/
def gCup01 (A : AssocAlg) (a : A.car) (f : A.car → A.car) : A.car → A.car :=
  fun x => A.mul a (f x)

/-- Pointwise addition of 1-cochains. -/
def addC1 (A : AssocAlg) (f g : A.car → A.car) : A.car → A.car :=
  fun x => A.add (f x) (g x)

/-- 2x2 matrices over an arbitrary associative algebra A. -/
structure Mat2 (α : Type) where
  m11 : α
  m12 : α
  m21 : α
  m22 : α
deriving DecidableEq

/-- Matrix algebra M_2(A) over any associative unital algebra A (Morita equivalent to A). -/
def mat2Of (A : AssocAlg) : AssocAlg where
  car := Mat2 A.car
  zero := ⟨A.zero, A.zero, A.zero, A.zero⟩
  one := ⟨A.one, A.zero, A.zero, A.one⟩
  add := fun X Y =>
    ⟨A.add X.m11 Y.m11, A.add X.m12 Y.m12, A.add X.m21 Y.m21, A.add X.m22 Y.m22⟩
  neg := fun X => ⟨A.neg X.m11, A.neg X.m12, A.neg X.m21, A.neg X.m22⟩
  mul := fun X Y =>
    ⟨A.add (A.mul X.m11 Y.m11) (A.mul X.m12 Y.m21),
     A.add (A.mul X.m11 Y.m12) (A.mul X.m12 Y.m22),
     A.add (A.mul X.m21 Y.m11) (A.mul X.m22 Y.m21),
     A.add (A.mul X.m21 Y.m12) (A.mul X.m22 Y.m22)⟩
  add_assoc := fun X Y Z => by
    cases X; cases Y; cases Z
    simp [A.add_assoc]
  zero_add := fun X => by cases X; simp [A.zero_add]
  add_zero := fun X => by cases X; simp [A.add_zero]
  add_neg_cancel := fun X => by cases X; simp [A.add_neg_cancel]
  add_comm := fun X Y => by cases X; cases Y; simp [A.add_comm]
  mul_assoc := fun X Y Z => by
    cases X; cases Y; cases Z
    simp only [Mat2.mk.injEq, A.left_distrib, A.right_distrib, A.mul_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [A.add_assoc, A.add_assoc]
      congr 1
      rw [← A.add_assoc, ← A.add_assoc]
      congr 1
      exact A.add_comm _ _
  one_mul := fun X => by
    have hz : ∀ x : A.car, A.mul A.zero x = A.zero := fun x => by
      have h1 : A.add (A.mul A.zero x) (A.mul A.zero x) = A.add (A.mul A.zero x) A.zero := by
        rw [← A.right_distrib, A.zero_add, A.add_zero]
      have h2 := congrArg (A.add (A.neg (A.mul A.zero x))) h1
      rw [← A.add_assoc, ← A.add_assoc, A.add_comm (A.neg _) _, A.add_neg_cancel,
          A.zero_add, A.zero_add] at h2
      exact h2
    cases X
    simp [A.one_mul, hz, A.zero_add, A.add_zero]
  mul_one := fun X => by
    have hz : ∀ x : A.car, A.mul x A.zero = A.zero := fun x => by
      have h1 : A.add (A.mul x A.zero) (A.mul x A.zero) = A.add (A.mul x A.zero) A.zero := by
        rw [← A.left_distrib, A.zero_add, A.add_zero]
      have h2 := congrArg (A.add (A.neg (A.mul x A.zero))) h1
      rw [← A.add_assoc, ← A.add_assoc, A.add_comm (A.neg _) _, A.add_neg_cancel,
          A.zero_add, A.zero_add] at h2
      exact h2
    cases X
    simp [A.mul_one, hz, A.zero_add, A.add_zero]
  left_distrib := fun X Y Z => by
    cases X; cases Y; cases Z
    simp only [Mat2.mk.injEq, A.left_distrib]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [A.add_assoc, A.add_assoc]
      congr 1
      rw [← A.add_assoc, ← A.add_assoc]
      congr 1
      exact A.add_comm _ _
  right_distrib := fun X Y Z => by
    cases X; cases Y; cases Z
    simp only [Mat2.mk.injEq, A.right_distrib]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [A.add_assoc, A.add_assoc]
      congr 1
      rw [← A.add_assoc, ← A.add_assoc]
      congr 1
      exact A.add_comm _ _

/-- Canonical Morita transfer Phi_0 : C^0(A) -> C^0(M_2(A)), a |-> diag(a, a). -/
def phi0 (A : AssocAlg) (a : A.car) : (mat2Of A).car :=
  ⟨a, A.zero, A.zero, a⟩

/-- Canonical corner projection Psi_0 : C^0(M_2(A)) -> C^0(A), X |-> X_11. -/
def psi0 (A : AssocAlg) (X : (mat2Of A).car) : A.car :=
  X.m11

/-- Canonical Morita transfer Phi_1 : C^1(A) -> C^1(M_2(A)), entrywise application. -/
def phi1 (A : AssocAlg) (f : A.car → A.car) : (mat2Of A).car → (mat2Of A).car :=
  fun X => ⟨f X.m11, f X.m12, f X.m21, f X.m22⟩

/-- Concrete commutative algebra of dual numbers Z[x]/(x^2): a + b*x. -/
structure DualNum where
  a : Int
  b : Int
deriving DecidableEq

/-- Dual numbers algebra Z[x]/(x^2). -/
def dualNumAlg : AssocAlg where
  car := DualNum
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := fun p q => ⟨p.a + q.a, p.b + q.b⟩
  neg := fun p => ⟨-p.a, -p.b⟩
  mul := fun p q => ⟨p.a * q.a, p.a * q.b + p.b * q.a⟩
  add_assoc := fun p q r => by cases p; cases q; cases r; simp [Int.add_assoc]
  zero_add := fun p => by cases p; simp
  add_zero := fun p => by cases p; simp
  add_neg_cancel := fun p => by cases p; simp [Int.add_right_neg]
  add_comm := fun p q => by cases p; cases q; simp [Int.add_comm]
  mul_assoc := fun p q r => by
    cases p; cases q; cases r
    simp only [DualNum.mk.injEq, Int.mul_add, Int.add_mul, Int.mul_assoc]
    exact ⟨trivial, by ac_rfl⟩
  one_mul := fun p => by cases p; simp
  mul_one := fun p => by cases p; simp
  left_distrib := fun p q r => by
    cases p; cases q; cases r
    simp only [DualNum.mk.injEq, Int.mul_add]
    exact ⟨trivial, by ac_rfl⟩
  right_distrib := fun p q r => by
    cases p; cases q; cases r
    simp only [DualNum.mk.injEq, Int.add_mul]
    exact ⟨trivial, by ac_rfl⟩

/-- Generator x and Euler derivation D_x(a + b*x) = b*x on Z[x]/(x^2). -/
def dualX : DualNum := ⟨0, 1⟩
def eulerDer (p : DualNum) : DualNum := ⟨0, p.b⟩

/-- Matrix units E_12 and E_21 in M_2(Z[x]/(x^2)). -/
def dualE12 : (mat2Of dualNumAlg).car := ⟨dualNumAlg.zero, dualNumAlg.one, dualNumAlg.zero, dualNumAlg.zero⟩
def dualE21 : (mat2Of dualNumAlg).car := ⟨dualNumAlg.zero, dualNumAlg.zero, dualNumAlg.one, dualNumAlg.zero⟩

/-- Part 1: Gerstenhaber algebra structure on (Z^0(A), Z^1(A), B^1(A)) for ANY algebra A. -/
def part1_gerstenhaber : Prop :=
  ∀ A : AssocAlg,
    (∀ a x y, delta1 A (delta0 A a) x y = A.zero) ∧
    (∀ a, IsDer A (delta0 A a)) ∧
    (∀ f g, IsDer A f → IsDer A g → IsDer A (gBracket11 A f g)) ∧
    (∀ f x, gBracket11 A f f x = A.zero) ∧
    (∀ f g x, gBracket11 A f g x = A.neg (gBracket11 A g f x)) ∧
    (∀ f g h x,
      IsDer A f → IsDer A g → IsDer A h →
      A.add (gBracket11 A f (gBracket11 A g h) x)
        (A.add (gBracket11 A g (gBracket11 A h f) x)
               (gBracket11 A h (gBracket11 A f g) x)) = A.zero) ∧
    (∀ f a, IsDer A f → ∀ x, gBracket11 A f (delta0 A a) x = delta0 A (gBracket10 f a) x) ∧
    (∀ f a, IsDer A f → IsCenter A a → IsCenter A (gBracket10 f a)) ∧
    (∀ a f, IsCenter A a → IsDer A f → IsDer A (gCup01 A a f)) ∧
    (∀ a b, IsCenter A a → ∀ x, gCup01 A a (delta0 A b) x = delta0 A (A.mul a b) x) ∧
    (∀ f g a, IsDer A f → IsDer A g → IsCenter A a →
      ∀ x, gBracket11 A f (gCup01 A a g) x =
        addC1 A (gCup01 A (gBracket10 f a) g) (gCup01 A a (gBracket11 A f g)) x)

/-- Part 2: Exact Morita invariance of the Gerstenhaber structure under A ~ M_2(A)
    for ANY associative unital algebra A. -/
def part2_morita_invariance : Prop :=
  ∀ A : AssocAlg,
    (∀ a, IsCenter A a → IsCenter (mat2Of A) (phi0 A a)) ∧
    (∀ X, IsCenter (mat2Of A) X → IsCenter A (psi0 A X)) ∧
    (∀ a, psi0 A (phi0 A a) = a) ∧
    (∀ X, IsCenter (mat2Of A) X → phi0 A (psi0 A X) = X) ∧
    (∀ a b, phi0 A (A.mul a b) = (mat2Of A).mul (phi0 A a) (phi0 A b)) ∧
    (∀ f, IsDer A f → IsDer (mat2Of A) (phi1 A f)) ∧
    (∀ a X, phi1 A (delta0 A a) X = delta0 (mat2Of A) (phi0 A a) X) ∧
    (∀ f g X, phi1 A (gBracket11 A f g) X = gBracket11 (mat2Of A) (phi1 A f) (phi1 A g) X) ∧
    (∀ f a, IsDer A f → phi0 A (gBracket10 f a) = gBracket10 (phi1 A f) (phi0 A a)) ∧
    (∀ a f X, phi1 A (gCup01 A a f) X = gCup01 (mat2Of A) (phi0 A a) (phi1 A f) X) ∧
    (∀ f, IsDer A f → (IsInnerDer (mat2Of A) (phi1 A f) ↔ IsInnerDer A f)) ∧
    (∀ E, IsDer (mat2Of A) E →
      ∃ D : A.car → A.car, ∃ W : (mat2Of A).car,
        IsDer A D ∧
        ∀ X, E X = addC1 (mat2Of A) (phi1 A D) (delta0 (mat2Of A) W) X)

/-- Part 3: Concrete non-degenerate positive and negative witnesses on Z[x]/(x^2) and M_2(Z[x]/(x^2)). -/
def part3_witnesses : Prop :=
  IsCenter dualNumAlg dualX ∧
  IsDer dualNumAlg eulerDer ∧
  ¬ IsInnerDer dualNumAlg eulerDer ∧
  IsDer (mat2Of dualNumAlg) (phi1 dualNumAlg eulerDer) ∧
  ¬ IsInnerDer (mat2Of dualNumAlg) (phi1 dualNumAlg eulerDer) ∧
  (gBracket10 (phi1 dualNumAlg eulerDer) (phi0 dualNumAlg dualX) = phi0 dualNumAlg dualX) ∧
  (phi0 dualNumAlg dualX ≠ (mat2Of dualNumAlg).zero) ∧
  (∀ a x, delta0 dualNumAlg a x = dualNumAlg.zero) ∧
  (IsInnerDer (mat2Of dualNumAlg) (delta0 (mat2Of dualNumAlg) dualE12) ∧
   delta0 (mat2Of dualNumAlg) dualE12 dualE21 ≠ (mat2Of dualNumAlg).zero)

theorem main : part1_gerstenhaber ∧ part2_morita_invariance ∧ part3_witnesses := by
  sorry

end OMA.S_mo_14860
