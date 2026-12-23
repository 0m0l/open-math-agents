import Mathlib

/-!
# Is the Nichols-Richmond theorem true for integral fusion rings?

Source: https://mathoverflow.net/questions/244236
Credit: @bufoproover

Does the Nichols-Richmond disjunction, as restated for integral fusion
categories by Dong, Natale, and Vendramin, also hold for integral fusion rings?
The affirmative statement is: for every integral fusion ring and every
distinguished basis element x of Frobenius–Perron dimension 2, at least one
of the following holds.

* The left stabilizer G[x] is nontrivial: some invertible basis element other
  than the unit satisfies gx = x.
* There is a fusion subring D of type [[1,2],[2,1],[3,2]] whose basis does
  not contain x and which contains an invertible basis element g of order
  exactly 2 such that gx ≠ x.
* There is a fusion subring of type [[1,3],[3,1]] or
  [[1,1],[3,2],[4,1],[5,1]].

The distinguished basis is indexed by an arbitrary finite type B, with e
denoting the unit index, rather than by a numbered list. The coefficient of
basis element k in the product of i and j is N i j k. These coefficients
are nonnegative integers; the product is associative and is not required
to be commutative. The dimension function d gives the positive integer
Frobenius–Perron dimensions: it preserves the unit, duals, and products.
Invertible basis elements are exactly those of dimension 1. Order exactly 2
means g is not the unit and gg equals the unit. Product equalities with a
basis element are equalities of all coefficients, not just assertions that
the element occurs in the product.

A fusion subring is given by a subset of the distinguished basis containing
the unit and closed under duals and under every constituent of a product of
two of its members. A type pair [a,b] specifies exactly b basis elements of
dimension a, and dimensions not listed have count zero.
-/

namespace OMA.S_mo_244236

open scoped BigOperators

def IsIntegralFusionRing {B : Type*} [Fintype B] [DecidableEq B]
    (e : B) (dual : B → B) (N : B → B → B → ℕ) (d : B → ℕ) : Prop :=
  Function.Involutive dual ∧
  (∀ i j : B, N e i j = (if i = j then 1 else 0)) ∧
  (∀ i j : B, N i e j = (if i = j then 1 else 0)) ∧
  (∀ i j : B, N (dual i) j e = (if i = j then 1 else 0)) ∧
  (∀ i j k : B, N i j k = N (dual i) k j ∧ N i j k = N k (dual j) i) ∧
  (∀ i j k t : B,
    (∑ s : B, N i j s * N s k t) = (∑ s : B, N j k s * N i s t)) ∧
  d e = 1 ∧
  (∀ i : B, 0 < d i) ∧
  (∀ i : B, d (dual i) = d i) ∧
  (∀ i j : B, d i * d j = (∑ k : B, N i j k * d k))

def IsFusionSubring {B : Type*} (e : B) (dual : B → B)
    (N : B → B → B → ℕ) (S : Finset B) : Prop :=
  e ∈ S ∧
  (∀ i : B, i ∈ S → dual i ∈ S) ∧
  (∀ i j k : B, i ∈ S → j ∈ S → 0 < N i j k → k ∈ S)

def HasType {B : Type*} (d : B → ℕ) (S : Finset B)
    (profile : List (ℕ × ℕ)) : Prop :=
  ∀ a : ℕ, (S.filter (fun i => d i = a)).card =
    (profile.map (fun p => if p.1 = a then p.2 else 0)).sum

def BasisProductEq {B : Type*} [DecidableEq B]
    (N : B → B → B → ℕ) (i j k : B) : Prop :=
  ∀ t : B, N i j t = (if t = k then 1 else 0)

theorem main :
    ∀ (B : Type*) [Fintype B] [DecidableEq B] (e : B) (dual : B → B)
      (N : B → B → B → ℕ) (d : B → ℕ),
      IsIntegralFusionRing e dual N d →
      ∀ x : B, d x = 2 →
        (∃ g : B, d g = 1 ∧ g ≠ e ∧ BasisProductEq N g x x) ∨
        (∃ D : Finset B,
          IsFusionSubring e dual N D ∧ HasType d D [(1, 2), (2, 1), (3, 2)] ∧
          x ∉ D ∧
          ∃ g : B, g ∈ D ∧ d g = 1 ∧ g ≠ e ∧
            BasisProductEq N g g e ∧ ¬ BasisProductEq N g x x) ∨
        (∃ D : Finset B, IsFusionSubring e dual N D ∧
          (HasType d D [(1, 3), (3, 1)] ∨
            HasType d D [(1, 1), (3, 2), (4, 1), (5, 1)])) := by
  sorry

end OMA.S_mo_244236
