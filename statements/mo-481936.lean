import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.List.Defs
import Mathlib.Tactic.Abel

/-!
# Short words in abelian permutation groups

Source: https://mathoverflow.net/questions/481936

An abelian permutation group given by k named generators is the image of
the exponent lattice ℤ^k. On each orbit, a representative word from the
basepoint to every vertex gives an integer edge relation. Those relations
generate the stabilizer lattice. Thus hitting each target basepoint gives
a system of affine lattice conditions, and minimizing the sum of absolute
exponents gives the exact signed word length. Requiring nonnegative
exponents gives the positive word variant.

For fixed k, the associated optimization reduces to fixed-dimensional
integer linear programming after finding an integer basis for the common
lattice. The statement formalizes the orbit presentation and exact word
length equivalences. It concerns commuting generators.
-/

namespace OMA.S_mo_481936

open Finset
open scoped BigOperators

def unitCoeff {ι : Type} [DecidableEq ι] (i : ι) : ι → ℤ :=
  fun j => if j = i then 1 else 0

def letter {ι : Type} [DecidableEq ι] (l : ι × Bool) : ι → ℤ :=
  if l.2 then unitCoeff l.1 else -unitCoeff l.1

def exponent {ι : Type} [DecidableEq ι] : List (ι × Bool) → ι → ℤ
  | [] => 0
  | l :: w => letter l + exponent w

def lengthCost {ι : Type} [Fintype ι] (z : ι → ℤ) : ℕ :=
  ∑ i, (z i).natAbs

def signCost {ι : Type} [Fintype ι] (sigma : ι → Bool) (z : ι → ℤ) : ℤ :=
  ∑ i, if sigma i then z i else -z i

def edgeLattice {ι X : Type} [DecidableEq ι] [AddAction (ι → ℤ) X]
    (rep : X → ι → ℤ) : AddSubgroup (ι → ℤ) :=
  AddSubgroup.closure {z | ∃ i : ι, ∃ x : X,
    z = rep x + unitCoeff i - rep (unitCoeff i +ᵥ x)}

theorem main :
    ∀ {ι O : Type} [Fintype ι] [DecidableEq ι] {X : O → Type}
      [∀ o, AddAction (ι → ℤ) (X o)] (base : ∀ o, X o) (rep : ∀ o, X o → ι → ℤ),
      (∀ o, rep o (base o) = 0) → (∀ o x, rep o x +ᵥ base o = x) →
      (∀ o x z, z +ᵥ base o = x ↔ z - rep o x ∈ edgeLattice (rep o)) ∧
      (∀ (target : ∀ o, X o) (L : ℕ),
        ((∃ w : List (ι × Bool), w.length ≤ L ∧ ∀ o, exponent w +ᵥ base o = target o) ↔
          ∃ z, lengthCost z ≤ L ∧ ∀ o, z - rep o (target o) ∈ edgeLattice (rep o)) ∧
        ((∃ w : List (ι × Bool), w.length ≤ L ∧ (∀ l ∈ w, l.2 = true) ∧
            ∀ o, exponent w +ᵥ base o = target o) ↔
          ∃ z, lengthCost z ≤ L ∧ (∀ i, 0 ≤ z i) ∧
            ∀ o, z - rep o (target o) ∈ edgeLattice (rep o))) ∧
      (∀ (z : ι → ℤ) (L : ℕ), lengthCost z ≤ L ↔
        ∀ sigma : ι → Bool, signCost sigma z ≤ (L : ℤ)) := by
  sorry

end OMA.S_mo_481936
