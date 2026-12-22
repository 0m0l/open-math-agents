import Mathlib

/-!
https://mathoverflow.net/questions/437015 asks for the subdivision
obtained by blowing up an invariant divisor, or a higher codimension
orbit closure, in a possibly singular affine toric variety.

The character lattice is an integral coordinate lattice. A finite list
generates its affine semigroup P. The cone of real covectors
nonnegative on P is the original cone. A covector w in the relative
interior of the chosen face singles out its invariant prime ideal:
the monomials with strictly positive w-weight. In the divisor case w
can be the primitive ray generator. A unit multiple of a character
does not affect these exponents.

The Rees monoid records character exponent and homogeneous degree.
Its degree-zero localization at the degree-one monomial with exponent
a is the affine blowup chart. We compute the cones of all these charts.
They cover the original cone and meet along the indicated exposed
faces. Taking their faces gives the subdivision. This describes the
fan of the normalized blowup without assuming the ordinary blowup is
normal; the localization formula still uses the ordinary Rees algebra.

Evgeny Goncharov answered on MathOverflow with the minimum of the
weights of the semigroup generators outside the chosen face.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_437015
open Set

abbrev Character (d : ℕ) := Fin d → ℤ
abbrev Weight (d : ℕ) := Character d →+ ℝ

def cone {d} (P : AddSubmonoid (Character d)) : Set (Weight d) :=
  {v | ∀ a ∈ P, 0 ≤ v a}

def centre {d} (P : AddSubmonoid (Character d)) (w : Weight d) : Set (Character d) :=
  {a | a ∈ P ∧ 0 < w a}

def rees {d} (P : AddSubmonoid (Character d)) (w : Weight d) :
    AddSubmonoid (Character d × ℤ) :=
  AddSubmonoid.closure ((fun a => (a,(0 : ℤ))) '' (P : Set (Character d)) ∪
    (fun a => (a,(1 : ℤ))) '' centre P w)

def chart {d} (P : AddSubmonoid (Character d)) (w : Weight d) (a : Character d) :
    Set (Character d) :=
  {m | ∃ n : ℕ, (m+n • a,(n : ℤ)) ∈ rees P w}

def chartCone {d} (P : AddSubmonoid (Character d)) (w : Weight d) (a : Character d) :
    Set (Weight d) := {v | ∀ m ∈ chart P w a, 0 ≤ v m}

theorem main : ∀ (d s : ℕ) (e : Fin s → Character d) (P : AddSubmonoid (Character d)),
    P = AddSubmonoid.closure (range e) →
    (∀ a, a ∈ P ↔ ∀ v ∈ cone P, 0 ≤ v a) →
    ∀ w ∈ cone P, (∃ j, 0 < w (e j)) →
    (∀ a, a ∈ centre P w ↔ ∃ i, 0 < w (e i) ∧ ∃ p ∈ P, a = e i+p) ∧
    (∀ i, 0 < w (e i) → chartCone P w (e i) =
      {v ∈ cone P | ∀ j, 0 < w (e j) → v (e i) ≤ v (e j)}) ∧
    (cone P = ⋃ (i : Fin s) (_ : 0 < w (e i)), chartCone P w (e i)) ∧
    ∀ i j, 0 < w (e i) → 0 < w (e j) →
      chartCone P w (e i) ∩ chartCone P w (e j) =
        chartCone P w (e i) ∩ {v | v (e j - e i) = 0} := by
  sorry

end OMA.S_mo_437015
