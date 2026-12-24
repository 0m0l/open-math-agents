import Mathlib.Data.List.Basic

/-!
# Best Fit packing in random order: below 1.49, or above 1.16?

Source: https://arxiv.org/abs/2612.34286
Problem: https://lefttosolve.com/cs/p/best-fit-random-order
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_best_fit_random_order

/-- Best Fit with bins of capacity c: put x in the fullest bin where it fits, else open a bin. Bins = loads. -/
def bfStep (c : Nat) (bins : List Nat) (x : Nat) : List Nat :=
  match (bins.filter fun b => b + x ≤ c).max? with
  | none => x :: bins
  | some b => (b + x) :: bins.erase b
def bf (c : Nat) (L : List Nat) : Nat := (L.foldl (bfStep c) []).length
/-- L fits in m bins. -/
def Fits (c m : Nat) (L : List Nat) : Prop := ∃ P : List (List Nat), P.length = m ∧ P.flatten.Perm L ∧ ∀ B ∈ P, B.sum ≤ c
/-- all orders of a list, with multiplicity -/
def ins (x : Nat) : List Nat → List (List Nat) | [] => [[x]] | y :: ys => (x :: y :: ys) :: (ins x ys).map (y :: ·)
def perms : List Nat → List (List Nat) | [] => [[]] | x :: xs => (perms xs).flatMap (ins x)
theorem main : ∃ C : Nat, ∀ (c m : Nat) (L : List Nat), (∀ x ∈ L, 0 < x ∧ x ≤ c) → Fits c m L →
    100 * ((perms L).map (bf c)).sum ≤ (149 * m + C) * (perms L).length := by
  sorry

end OMA.S_best_fit_random_order
