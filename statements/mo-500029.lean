import Mathlib

/-!
# Detecting shears among equiaffine collineations of Moufang or Desarguesian planes

Source: https://mathoverflow.net/questions/500029 (Taras Banakh, 6 September 2025)
Credit: @sobrien032

> Question 1. Is an equiaffine collineation of an alternative plane a shear if and only if it has a line of fixed points?

> Question 2. Is an equiaffine collineation of a Desarguesian plane a shear if and only if it has a line of fixed points?

`main` states the conjunction of the two affirmative answers.

The first range is unital nontrivial alternative division rings. The two alternative laws
are imposed on Mathlib's `NonAssocRing`, and both multiplications by each nonzero element
are bijective. The second range uses Mathlib's `DivisionRing`, which allows skew-fields.

Both types of planes use the standard right-slope coordinates on `R × R`. The complete
line family consists of `x = c` and `y = x * m + b` for arbitrary parameters in `R`.
A collineation is a point bijection taking lines to lines in both directions.
A line of fixed points is a line all of whose points are fixed. A shear is a collineation
with such a line that also fixes each line disjoint from it setwise. The identity qualifies
under the given definition. An equiaffine map is a finite list of shears composed in list
order, starting with the identity for the empty list.

The field and octonion examples and the discussion of area are background to the two
questions.
-/

namespace OMA.S_mo_500029

universe u

def IsAlternativeDivisionRing (R : Type*) [NonAssocRing R] : Prop :=
  Nontrivial R ∧
    (∀ a b : R, (a * a) * b = a * (a * b) ∧ (a * b) * b = a * (b * b)) ∧
    ∀ a : R, a ≠ 0 →
      Function.Bijective (fun b : R => a * b) ∧ Function.Bijective (fun b : R => b * a)

def vertical {R : Type*} (c : R) : Set (R × R) :=
  {p | p.1 = c}

def graph {R : Type*} [NonAssocRing R] (m b : R) : Set (R × R) :=
  {p | p.2 = p.1 * m + b}

def IsLine {R : Type*} [NonAssocRing R] (L : Set (R × R)) : Prop :=
  (∃ c, L = vertical c) ∨ ∃ m b, L = graph m b

def IsCollineation {R : Type*} [NonAssocRing R] (A : Equiv.Perm (R × R)) : Prop :=
  ∀ L, IsLine L → IsLine (A '' L) ∧ IsLine (A.symm '' L)

def HasFixedLine {R : Type*} [NonAssocRing R] (A : Equiv.Perm (R × R)) : Prop :=
  ∃ L, IsLine L ∧ ∀ p ∈ L, A p = p

def IsShear {R : Type*} [NonAssocRing R] (A : Equiv.Perm (R × R)) : Prop :=
  IsCollineation A ∧
    ∃ L, IsLine L ∧ (∀ p ∈ L, A p = p) ∧
      ∀ L', IsLine L' → Disjoint L L' → A '' L' = L'

def compose {P : Type*} : List (Equiv.Perm P) → Equiv.Perm P
  | [] => Equiv.refl P
  | A :: rest => A.trans (compose rest)

def IsEquiaffine {R : Type*} [NonAssocRing R] (A : Equiv.Perm (R × R)) : Prop :=
  ∃ factors : List (Equiv.Perm (R × R)), (∀ B ∈ factors, IsShear B) ∧ compose factors = A

theorem main :
    (∀ (R : Type u) [NonAssocRing R], IsAlternativeDivisionRing R →
      ∀ A : Equiv.Perm (R × R), IsCollineation A → IsEquiaffine A →
        (IsShear A ↔ HasFixedLine A)) ∧
    (∀ (R : Type u) [DivisionRing R],
      ∀ A : Equiv.Perm (R × R), IsCollineation A → IsEquiaffine A →
        (IsShear A ↔ HasFixedLine A)) := by
  sorry

end OMA.S_mo_500029
