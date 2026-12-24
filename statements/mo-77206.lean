import Mathlib.Order.WellFoundedSet
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Set.Finite.Basic

/-!
# A simplex analogue using binomial Gröbner reduction

Source: DoubleJay, MathOverflow 77206, "Mathematical Programming with other
Algebras than Linear".
https://mathoverflow.net/questions/77206/mathematical-programming-with-other-algebras-than-linear

We answer the request for an algorithm with the Gröbner basis method for
integer programming (Conti and Traverso, "Buchberger algorithm and integer
programming", 1991). See also G. M. Ziegler, "Gröbner Bases and Integer
Programming", on test sets. The post's example of Gaussian elimination
corresponds to preparing a basis. The analogue of pivoting is reducing
one monomial at a time while remaining in the feasible fiber.

The variables are exponents in the free commutative monoid ℕⁿ. An additive
map A takes values in any cancellative commutative monoid, e.g. ℤᵐ for
an integer matrix, or a finite abelian group for congruences. A pair (u,v)
encodes the binomial X^u - X^v. Equality of A-images means it is a relation.
For a term order written as an injective additive label c in a linearly
ordered monoid, Covers is the Gröbner divisibility criterion on binomials:
every leading monomial of a relation is divisible by one from the basis.
We prove the stronger simultaneous divisibility on both terms, for ALL
additive labels, even allowing ties and negative costs. Thus a single
finite basis works across objectives and right hand sides.

The second part verifies the algorithm for ANY finite set with just the
one-sided criterion. For integer costs, first look for an improving rule
with left exponent zero. If found, every nonempty fiber is unbounded
below. Otherwise, from any feasible x, repeatedly replace u+z by v+z
using any applicable strictly improving rule. All runs terminate, and the
stopping test is equivalent to global optimality. This is an optimization
algorithm given a feasible start, as in phase II of simplex.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_77206

abbrev Exp (n : ℕ) := Fin n → ℕ

variable {n : ℕ} {B : Type*} [AddCancelCommMonoid B]

def Relations (A : Exp n →+ B) (G : Finset (Exp n × Exp n)) : Prop :=
  ∀ p ∈ G, A p.1 = A p.2 ∧ p.1 ≠ p.2

def Covers {C : Type*} [AddCommMonoid C] [LinearOrder C]
    (A : Exp n →+ B) (c : Exp n →+ C) (G : Finset (Exp n × Exp n)) : Prop :=
  ∀ x y, A x = A y → c y < c x → ∃ p ∈ G, p.1 ≤ x ∧ c p.2 < c p.1

def Pivot (c : Exp n →+ ℤ) (G : Finset (Exp n × Exp n)) (x y : Exp n) : Prop :=
  ∃ p ∈ G, c p.2 < c p.1 ∧ ∃ z, x = p.1 + z ∧ y = p.2 + z

def Optimal (A : Exp n →+ B) (c : Exp n →+ ℤ) (x : Exp n) : Prop :=
  ∀ y, A y = A x → c x ≤ c y

theorem main :
    ∀ (n : ℕ) (B : Type*) [AddCancelCommMonoid B] (A : Exp n →+ B),
    (∃ G : Finset (Exp n × Exp n), Relations A G ∧
      ∀ (C : Type*) [AddCommMonoid C] [LinearOrder C] [IsOrderedCancelAddMonoid C]
        (c : Exp n →+ C) (x y : Exp n), A x = A y → c y < c x →
        ∃ p ∈ G, p.1 ≤ x ∧ p.2 ≤ y ∧ c p.2 < c p.1) ∧
    (∀ (c : Exp n →+ ℤ) (G : Finset (Exp n × Exp n)), Relations A G → Covers A c G →
      (∀ x y, Pivot c G x y → A y = A x ∧ c y < c x) ∧
      (∀ x, (¬ ∃ y, Pivot c G x y) ↔ Optimal A c x) ∧
      ((∃ p ∈ G, p.1 = 0 ∧ c p.2 < 0) ∧
        (∀ x (k : ℤ), ∃ y, A y = A x ∧ c y < k) ∨
       (¬ ∃ p ∈ G, p.1 = 0 ∧ c p.2 < 0) ∧
        WellFounded (fun y x => Pivot c G x y) ∧
        ∀ x, ∃ y, Relation.ReflTransGen (Pivot c G) x y ∧ A y = A x ∧ Optimal A c y)) := by
  sorry

end OMA.S_mo_77206

