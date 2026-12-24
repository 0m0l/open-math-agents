import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card

/-!
# An inversion enumerator for doubly alternating permutations

Source: https://mathoverflow.net/questions/157615
Credit: @PianothShaveck

This is the inversion-number refinement for permutations whose inverse
also alternates, one of the classes singled out in Stanley's question.
The two initial directions are independent and include Stanley's
down-up convention. Labels are zero-based.

The recurrence adapts the subset dynamic program for linear extensions.
The state consists of the unused values, the last output and the next
direction. A new value adds one inversion for each smaller unused value.
Starting with fuel equal to the number of unused values preserves that
equality at every step. The table therefore has at most
(n + 1) * 2^(n + 1) states.
References: https://math.mit.edu/~rstan/papers/altenum.pdf (Section 3)
and https://www.ijcai.org/Proceedings/16/Papers/092.pdf (Section 2).
-/

namespace OMA.S_mo_157615

open Finset
open scoped BigOperators

/-- All orderings of the given values, interpreted as permutations in one-line notation. -/
noncomputable def orderings {n : ℕ} (s : Finset (Fin n)) : Finset (List (Fin n)) :=
  s.toList.permutations.toFinset

/-- The required inequality to the preceding value, if one has already been placed. -/
def headOK {n : ℕ} (down : Bool) (prev : Option (Fin n)) (a : Fin n) : Prop :=
  match prev with
  | none => True
  | some b => if down then a < b else b < a

def nextDirection {n : ℕ} (down : Bool) (prev : Option (Fin n)) : Bool :=
  if prev.isNone then down else !down

/-- Alternation of the values in one-line notation. -/
def forward {n : ℕ} (down : Bool) (prev : Option (Fin n)) : List (Fin n) → Prop
  | [] => True
  | a :: w => headOK down prev a ∧ forward (nextDirection down prev) (some a) w

def directionAt (down : Bool) (i : ℕ) : Bool := if i % 2 = 0 then down else !down

/-- Alternation of the inverse, read in the positions of consecutive values. -/
def inverseAlternates {n : ℕ} (down : Bool) (w : List (Fin n)) : Prop :=
  ∀ a b : Fin n, a.val + 1 = b.val →
    if directionAt down a.val then w.idxOf b < w.idxOf a else w.idxOf a < w.idxOf b

/-- The precedence relations between consecutive values forced by inverse alternation. -/
def before {n : ℕ} (down : Bool) (a b : Fin n) : Prop :=
  (a.val + 1 = b.val ∧ directionAt down a.val = false) ∨
    (b.val + 1 = a.val ∧ directionAt down b.val = true)

def smaller {n : ℕ} (a : Fin n) (s : Finset (Fin n)) : ℕ :=
  (s.filter fun b => b < a).card

/-- Count inversions by the first value of each inverted pair. -/
def inversions {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | a :: w => smaller a w.toFinset + inversions w

/-- Subset recurrence with fuel equal to the initial number of unused values. -/
noncomputable def table {n : ℕ} (inverseDown : Bool) :
    ℕ → Finset (Fin n) → Bool → Option (Fin n) → Polynomial ℕ
  | 0, s, _, _ => if s = ∅ then 1 else 0
  | k + 1, s, down, prev => by
    classical
    exact if s = ∅ then 1 else
      ∑ a ∈ s, if headOK down prev a ∧ (∀ b ∈ s.erase a, ¬ before inverseDown b a) then
        Polynomial.X ^ smaller a (s.erase a) *
          table inverseDown k (s.erase a) (nextDirection down prev) (some a)
      else 0

noncomputable def inversionEnumerator (n : ℕ) (down inverseDown : Bool) : Polynomial ℕ := by
  classical
  exact ∑ w ∈ orderings (univ : Finset (Fin n)),
    if forward down none w ∧ inverseAlternates inverseDown w then Polynomial.X ^ inversions w else 0

theorem main : ∀ (n : ℕ) (down inverseDown : Bool),
    inversionEnumerator n down inverseDown =
      table inverseDown n (univ : Finset (Fin n)) down none := by
  sorry

end OMA.S_mo_157615
