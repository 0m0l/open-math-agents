import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi

/-!
# How many smooth words are there?

Source: https://arxiv.org/abs/2603.10733
Problem: https://lefttosolve.com/cs/p/smooth-words-complexity
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_smooth_words_complexity

/-- Runs in reading order, represented by their lengths. -/
def lengths : List Nat → List Nat
  | [] => []
  | [_] => [1]
  | a :: b :: w =>
    let t := lengths (b :: w)
    if a = b then (t.headD 0 + 1) :: t.tail else 1 :: t

def trim (l : List Nat) : List Nat :=
  if l.head? = some 1 then l.tail else l

def deriv (w : List Nat) : List Nat :=
  (trim (trim (lengths w)).reverse).reverse

def level (w : List Nat) : Nat → List Nat
  | 0 => w
  | n+1 => deriv (level w n)

def Smooth (w : List Nat) : Prop :=
  ∀ n : Nat, (∀ x ∈ level w n, x = 1 ∨ x = 2) ∧
    ∀ k ∈ lengths (level w n), k ≤ 2

open scoped Classical

noncomputable def count (n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Bool =>
    Smooth (List.ofFn fun i => if f i then 1 else 2)).card

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (count n : ℝ) ≤ C * (n : ℝ) ^ (Real.log 3 / Real.log (3/2)) := by
  sorry

end OMA.S_smooth_words_complexity
