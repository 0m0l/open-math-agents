import Mathlib.RepresentationTheory.Character
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Not all exceptional covers are subsporadic
Source: https://mathoverflow.net/questions/336605/are-all-exceptional-schur-covers-sub-sporadic
Credit: @Cameron-Lyons

The answer to BOTH questions is no. Use the universal central extension of
Sz(8). Its multiplier is a Klein four group in defining characteristic two.
Thus this entire cover is also the purely exceptional cover.

We give the obstruction in ordinary character table coordinates. The theorem
is uniform over all finite groups with the indicated data. The external
group identifications and table entries are from the ATLAS of Finite Groups
(Conway et al., 1985), the online ATLAS and the GAP Character Table Library.
https://brauer.maths.qmul.ac.uk/Atlas/
https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/
The theorem does not assume any subgroup or non-involvement result for Sz(8).

* Source table 2^2.Sz(8), order 116480. The row used is the sum of the
  two 14-dimensional conjugate characters inflated from the simple group.
  It is 28 on the centre, -4 on the noncentral involutions, -2 on the
  lifts of order-five elements, 2 on the lifts of order-thirteen elements
  and 0 elsewhere. Each odd-order element downstairs has a unique lift of
  the same order. The two sets of lifts have sizes 5824 and 6720 before
  multiplying by the centre. The noncentral involutions form one class and
  are squares of elements of order four.
* Of the 26 simple sporadics and their universal covers, the only underlying
  names with orders divisible by 116480 are Ru, Suz, Co1, Fi22, Fi23,
  Fi24', Th, B and M. The thirteen-centralizer orders below cover Suz,
  Fi22, Fi23, Fi24', Th and their covers. In 2.Ru and 2.Co1 the thirteenth
  powers of all order-26 elements are the same central involution.
* Use characters of degrees 378, 276 and 4371 for Ru, Co1 and B, inflating
  the last for 2.B. The data below are just the possible values at squares
  of order-four elements and at commuting products of orders 2 with 5 and
  13 (from power maps for classes of orders 10 and 26).
* For the Monster a 13A element commutes only with involutions in 2A,
  with centralizer 2.B. For a 13B element use the order of its centralizer
  and the single class 26B with centralizer order 312.

All restrictions, character multiplicity obstructions and the Sylow
argument for the last case are part of the proof.
-/

namespace OMA.S_mo_336605

open Function Finset Subgroup Representation
open scoped Classical BigOperators

noncomputable section

variable {H G : Type} [Group H] [Group G]

def Ordinary (χ : G → ℤ) : Prop :=
  ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ∀ g, ρ.character g = (χ g : ℂ)

def mark (s : Finset H) (g : H) : ℤ := if g ∈ s then 1 else 0

def lifts (Z s : Finset H) (g : H) : ℤ :=
  mark s g + ∑ z ∈ Z, mark s (z⁻¹ * g)

def row28 (Z J V W : Finset H) (g : H) : ℤ :=
  28 * (mark {1} g + mark Z g) - 4 * mark J g -
    2 * lifts Z V g + 2 * lifts Z W g

def SuzukiCoverData (H : Type) [Group H] : Prop :=
  Nat.card H = 116480 ∧ Nat.card (center H) = 4 ∧
  ∃ Z J V W : Finset H, Z.card = 3 ∧ J.card = 1820 ∧ V.card = 5824 ∧ W.card = 6720 ∧
    (∀ z ∈ Z, z ∈ center H ∧ orderOf z = 2) ∧
    (∀ j ∈ J, j ∉ center H ∧ ∃ y : H, orderOf y = 4 ∧ y ^ 2 = j) ∧
    (∀ u ∈ J, ∀ v ∈ J, IsConj u v) ∧
    (∀ v ∈ V, orderOf v = 5) ∧ (∀ w ∈ W, orderOf w = 13) ∧
    Ordinary (row28 Z J V W)

inductive Family where
  | ru | co | baby

def Column (χ : G → ℤ) (z : G) (a b c : ℤ) : Prop :=
  χ z = a ∧
  (∀ v : G, orderOf v = 5 → Commute z v → χ v + 3 * χ (z*v) = b) ∧
  (∀ w : G, orderOf w = 13 → Commute z w → χ w + 3 * χ (z*w) = c)

def SquareEntry (F : Family) (s : ℤ) : Prop :=
  match F with
  | .ru => s = -6
  | .co => s = 20 ∨ s = 12 ∨ s = -12
  | .baby => s = 275 ∨ s = 19 ∨ s = -53

def degree : Family → ℤ
  | .ru => 378
  | .co => 276
  | .baby => 4371

/-- In 2.B the central involution acts trivially on the inflated character. -/
def Entries (F : Family) (χ : G → ℤ) (z : G) : Prop :=
  match F with
  | .ru => Column χ z 14 0 4
  | .co => Column χ z 12 12 0
  | .baby =>
    (z ∈ center G ∧ χ z = 4371 ∧ ∀ x, χ (z*x) = χ x) ∨
    ((∀ v, orderOf v = 5 → Commute z v → χ v = 21) ∧
      (Column χ z (-493) 42 6 ∨ Column χ z (-53) 12 0))

def TraceData (F : Family) (G : Type) [Group G] : Prop :=
  (∀ u v : G, u ∈ center G → v ∈ center G → orderOf u = 2 → orderOf v = 2 → u = v) ∧
  ∃ χ : G → ℤ, Ordinary χ ∧ χ 1 = degree F ∧
    (∀ y : G, orderOf y = 4 → y ^ 2 ∉ center G → SquareEntry F (χ (y ^ 2))) ∧
    (∀ z w : G, orderOf z = 2 → orderOf w = 13 → Commute z w → Entries F χ z) ∧
    (F = .baby → ∀ w : G, orderOf w = 13 → χ w = 3)

abbrev Cent (z : G) := ↥(centralizer ({z} : Set G))

def Local13 (K : Type) [Group K] : Prop :=
  Nat.card K = 52728 ∧
  ∀ u v : K, orderOf u = 2 → orderOf v = 2 →
    IsConj u v ∧ Nat.card (Cent u) = 312

/-- The alternatives cover both the 26 sporadic simple groups and
their Schur covers. Only the listed local table data are required. -/
def SporadicData (G : Type) [Group G] : Prop :=
  (¬ 116480 ∣ Nat.card G) ∨
  (∀ w : G, orderOf w = 13 → Nat.card (Cent w) ∈ ([13,39,78,234,702] : List ℕ)) ∨
  (∀ w u v : G, orderOf w = 13 → orderOf u = 2 → orderOf v = 2 →
    Commute u w → Commute v w → u = v) ∨
  (∃ F, TraceData F G) ∨
  (∀ w : G, orderOf w = 13 →
    (∀ z : G, orderOf z = 2 → Commute z w → TraceData .baby (Cent z)) ∨
    Local13 (Cent w))

theorem main : ∀ (S T : Type) [Group S] [Group T] [Finite S] [Finite T],
    SuzukiCoverData S → SporadicData T → ∀ f : S →* T, ¬ Injective f := by
  sorry

end

end OMA.S_mo_336605
