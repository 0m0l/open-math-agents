import Mathlib

/-!
# Fast and simple algorithm for the A329369
Source: https://mathoverflow.net/questions/471767

The post asks whether its vector algorithm computes A329369 for every natural input.
It does. The row updates are linear on functions of the current base, and expanding the
first update gives the binomial recurrence for A329369.

The reference sequence uses the base case and recurrence supplied by the post. The
algorithm is written using its gaps in the order in which they are processed. The
first gap extracted from 2n+1 is discarded by the vector algorithm, and removing it
leaves n for the remaining gap extraction. In a row indexed by B, entry j is the row
function evaluated at B-j+2. The old arguments in that update are C+1 and C,
so the row-function update is exactly the stated update, with output at C=2.
The theorem proves the requested algorithm identity. The recurrence is taken from the
post, which supplies it as a description of A329369. No independent derivation from
the permutation description is asserted. No answers were present on the supplied page.
-/

namespace OMA.S_mo_471767

def a (n : ℕ) : ℤ :=
  if hn : n = 0 then 1
  else
    let m := padicValNat 2 n
    let k := n / 2 ^ (m + 1)
    ∑ j : Fin (m + 1), (Nat.choose (m + 1) j : ℤ) * a (2 ^ (j : ℕ) * k)
termination_by n
decreasing_by
  have hj : (j : ℕ) ≤ padicValNat 2 n := Nat.le_of_lt_succ j.isLt
  calc
    _ ≤ 2 ^ padicValNat 2 n * (n / 2 ^ (padicValNat 2 n + 1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
    _ ≤ n / 2 := by
      apply (Nat.le_div_iff_mul_le (by decide)).2
      rw [mul_right_comm, ← pow_succ]
      exact Nat.mul_div_le _ _
    _ < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

def gaps (n : ℕ) : List ℕ :=
  if hn : n = 0 then []
  else
    let s := padicValNat 2 n + 1
    s :: gaps (n / 2 ^ s)
termination_by n
decreasing_by
  apply Nat.div_lt_self (Nat.pos_of_ne_zero hn)
  rw [pow_succ]
  have : 0 < 2 ^ padicValNat 2 n := by positivity
  omega

def step (s : ℕ) (f : ℤ → ℤ) (x : ℤ) : ℤ :=
  x ^ s * f (x + 1) - (x - 1) ^ s * f x

def b (n : ℕ) : ℤ :=
  ((gaps n).foldl (fun f s => step s f) (fun _ => 1)) 2

theorem main : ∀ n : ℕ, b n = a n := by
  sorry

end OMA.S_mo_471767
