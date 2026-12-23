import Mathlib

/-!
Source: https://mathoverflow.net/questions/311911

Suppose two graded-commutative differential graded algebras are connected
by a zigzag of associative differential graded algebra quasi-isomorphisms.
Can they also be connected by a zigzag of graded-commutative differential
graded algebra quasi-isomorphisms?

The question imposes no restriction on the ground ring. We use a common
commutative base ring, unital algebras, and integer cohomological grading.
-/

namespace OMA.S_mo_311911

open scoped BigOperators

def sign {V : Type} [Neg V] (i : ℤ) (x : V) : V := if i % 2 = 0 then x else -x

/-- A total algebra with mutually orthogonal projections onto its homogeneous parts. -/
structure DGA (R : Type) [CommRing R] where
  V : Type
  [addGroup : AddCommGroup V]
  [module : Module R V]
  one : V
  mul : V →ₗ[R] V →ₗ[R] V
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  proj : ℤ → V →ₗ[R] V
  proj_proj : ∀ i j x, proj i (proj j x) = if i = j then proj j x else 0
  decompose : ∀ x, ∃ s : Finset ℤ, (∑ i ∈ s, proj i x) = x
  one_deg : proj 0 one = one
  mul_deg : ∀ i j x y, proj i x = x → proj j y = y →
    proj (i + j) (mul x y) = mul x y
  d : V →ₗ[R] V
  d_deg : ∀ i x, proj i x = x → proj (i + 1) (d x) = d x
  d_sq : ∀ x, d (d x) = 0
  leibniz : ∀ i x y, proj i x = x →
    d (mul x y) = mul (d x) y + sign i (mul x (d y))

variable {R : Type} [CommRing R]

instance (A : DGA R) : AddCommGroup A.V := A.addGroup
instance (A : DGA R) : Module R A.V := A.module

def Homogeneous (A : DGA R) (i : ℤ) (x : A.V) : Prop := A.proj i x = x

def Cycle (A : DGA R) (i : ℤ) (x : A.V) : Prop := Homogeneous A i x ∧ A.d x = 0

def Boundary (A : DGA R) (i : ℤ) (x : A.V) : Prop :=
  ∃ y, Homogeneous A (i - 1) y ∧ A.d y = x

def GradedComm (A : DGA R) : Prop :=
  ∀ i j x y, Homogeneous A i x → Homogeneous A j y →
    A.mul x y = sign (i * j) (A.mul y x)

structure Mor (A B : DGA R) where
  map : A.V →ₗ[R] B.V
  map_one : map A.one = B.one
  map_mul : ∀ x y, map (A.mul x y) = B.mul (map x) (map y)
  map_deg : ∀ i x, Homogeneous A i x → Homogeneous B i (map x)
  map_d : ∀ x, map (A.d x) = B.d (map x)

/-- Surjectivity on cocycles modulo coboundaries, and injectivity modulo coboundaries. -/
def Quasi {A B : DGA R} (f : Mor A B) : Prop :=
  (∀ i y, Cycle B i y → ∃ x, Cycle A i x ∧ Boundary B i (y - f.map x)) ∧
  (∀ i x, Cycle A i x → Boundary B i (f.map x) → Boundary A i x)

/-- A finite zigzag whose vertices satisfy P. -/
inductive Zigzag (P : DGA R → Prop) : DGA R → DGA R → Prop
  | refl {A} : P A → Zigzag P A A
  | forward {A B C} : Zigzag P A B → P C → (∃ f : Mor B C, Quasi f) → Zigzag P A C
  | backward {A B C} : Zigzag P A B → P C → (∃ f : Mor C B, Quasi f) → Zigzag P A C

theorem main : ∀ (R : Type) [CommRing R] (A B : DGA R),
    GradedComm A → GradedComm B → Zigzag (fun _ => True) A B → Zigzag GradedComm A B := by
  sorry

end OMA.S_mo_311911
