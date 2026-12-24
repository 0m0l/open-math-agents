import Mathlib.Data.Bool.Basic

/-!
# Can any two smooth words be joined?

Source: https://arxiv.org/abs/2611.06878
Problem: https://lefttosolve.com/cs/p/universal-gluing-smooth-words
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_universal_gluing_smooth_words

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

theorem main : ∀ u v : List Nat, Smooth u → Smooth v →
    ∃ w : List Nat, Smooth (u ++ w ++ v) := by
  sorry

end OMA.S_universal_gluing_smooth_words
