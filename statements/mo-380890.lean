import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Restrictions on a real plane splitting of a projective surface
Source: https://mathoverflow.net/questions/380890/regarding-projective-manifolds-with-decomposable-real-tangent-bundle
Credit: @Cameron-Lyons

The source asks for useful consequences, particularly for the Euler
characteristic. Here is a sharp test in complex dimension two. Both
summands have positive even rank, so both have real rank two.
Orientability of the summands is NOT assumed.

Use the characteristic-class description on an oriented closed
four-manifold. The common first Stiefel-Whitney class of the two
planes is w. Take A to be degree-two integral cohomology with the
sign coefficients of w, modulo torsion, B the intersection pairing,
e the Euler characteristic and s the signature. The twisted Euler
classes a,b of the planes must satisfy
  a.b = e,  a²+b² = 3s,  a+b mod 2 = w₂(T) + w².
If the last right hand side has no integral twisted lift there is
no such splitting. Otherwise choose a lift d and pass to A.
The existence test is exact: a congruence in the free quotient
lifts to an equality a+b = d + 2u upstairs by adjusting torsion.
Real planes with given w are classified by their twisted Euler
class up to the choice of signs. Dold-Whitney then identifies the
oriented sum by w₂, Euler class and first Pontryagin class.

In the oriented case take d = c₁(T), a characteristic element with
d² = 3s + 2e. The form contains the indicated plane whenever e is
even for a projective surface. In the odd case we also solve the
test with a general lift on an indefinite odd unimodular lattice,
in its usual diagonal basis. The example is the restriction to
one positive and one negative direction and the sum of exceptional
classes on an Enriques surface blown up at r points.
-/

namespace OMA.S_mo_380890

open Set Function
open scoped Classical

noncomputable section

variable {A : Type*} [AddCommGroup A]

def congruent (d x : A) : Prop := ∃ z : A, x = d + z + z

def characteristic (B : A →+ A →+ ℤ) (d : A) : Prop :=
  ∀ x, 2 ∣ B d x - B x x

def splitTest (B : A →+ A →+ ℤ) (e s : ℤ) (d : A) : Prop :=
  ∃ a b : A, congruent d (a + b) ∧ B a b = e ∧ B a a + B b b = 3*s

def hasPlane (B : A →+ A →+ ℤ) : Prop :=
  ∃ x y : A, B x x = 0 ∧ B x y = 1

def mixed (B : A →+ A →+ ℤ) : Prop :=
  ∃ S : Set A, AddSubgroup.closure S = ⊤ ∧
    (∃ x ∈ S, B x x = 1) ∧ (∃ y ∈ S, B y y = -1) ∧
    (∀ x ∈ S, B x x = 1 ∨ B x x = -1) ∧
    ∀ x ∈ S, ∀ y ∈ S, B x x ≠ B y y → B x y = 0

abbrev Triple := ℤ × ℤ × ℤ

def block (r : ℤ) : Triple →+ Triple →+ ℤ :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
    (fun b => a.1*b.1 - a.2.1*b.2.1 - r*a.2.2*b.2.2)
    (by intro u v; simp; ring))
    (by intro u v; ext b; simp; ring)

theorem main :
    (∀ (A : Type*) [AddCommGroup A] (B : A →+ A →+ ℤ),
      (∀ x y, B x y = B y x) → ∀ (e s : ℤ) (d : A),
      (splitTest B e s d ↔ ∃ p q, congruent d p ∧ congruent d q ∧
        B p p = 3*s + 2*e ∧ B q q = 3*s - 2*e) ∧
      (characteristic B d → splitTest B e s d → 2 ∣ e) ∧
      (characteristic B d → B d d = 3*s + 2*e → hasPlane B →
        (splitTest B e s d ↔ 2 ∣ e) ∧
        (2 ∣ e → ∃ a b, a + b = d ∧ B a b = e ∧ B a a + B b b = 3*s)) ∧
      (mixed B → ¬ 2 ∣ s → ¬ 2 ∣ e →
        (splitTest B e s d ↔ 4 ∣ 3*s + 2*e - B d d ∧ ¬ characteristic B d))) ∧
    ∀ r : ℤ, 0 < r → ¬ 2 ∣ r →
      splitTest (block r) (12+r) (-8-r) (0,0,1) := by
  sorry

end

end OMA.S_mo_380890
