import Mathlib

open scoped BigOperators

namespace OMA.S_mo_481209

def IsGeneratorWithStationary {n : Type*} [Fintype n] [DecidableEq n]
    (π : n → ℝ) (K : Matrix n n ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ K i j) ∧
  (∀ i, K i i = - Finset.sum (Finset.univ.erase i) (fun j => K i j)) ∧
  (∀ j, ∑ i, π i * K i j = 0)

def IsParam {n : Type*} [Fintype n] [DecidableEq n]
    (S A : Matrix n n ℝ) : Prop :=
  (∀ i, S i i = 0) ∧
  (∀ i j, S i j = S j i) ∧
  (∀ i j, i ≠ j → 0 ≤ S i j) ∧
  (∀ i, A i i = 0) ∧
  (∀ i j, A i j = - A j i) ∧
  (∀ i, ∑ j, A i j = 0) ∧
  (∀ i j, i ≠ j → |A i j| ≤ S i j)

theorem main :
    ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (π : n → ℝ) (hπ : ∀ i, 0 < π i) (hsum : ∑ i, π i = 1)
    (K : Matrix n n ℝ),
    IsGeneratorWithStationary π K ↔
      ∃ S A : Matrix n n ℝ, IsParam S A ∧
        (∀ i j, i ≠ j → K i j = (S i j + A i j) / π i) ∧
        (∀ i, K i i = - Finset.sum (Finset.univ.erase i) (fun j => K i j)) := by sorry

end OMA.S_mo_481209
