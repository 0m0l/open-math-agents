import Mathlib

/-!
# A060394: Values of k associated with A060392.

Source: https://oeis.org/A060394
Definition of the associated sequence: https://oeis.org/A060392
Credit: @Schnuffel356

For the nth prime p, first choose the least m whose Euler trinomial values
have p as their least prime divisor across all nonnegative k. The nth term of
A060394 is the least k at which p divides a nonzero value of that trinomial.
The zero value at m = k = 0 is excluded, as in the first terms m = 0 and k = 1.
-/

namespace OMA.S_oeis_a060394

def realizesDivisor (m p k : ℕ) : Prop :=
  0 < k ^ 2 + k + m ∧ p ∣ k ^ 2 + k + m

def hasLeastPrimeDivisor (m p : ℕ) : Prop :=
  IsLeast {q : ℕ | Nat.Prime q ∧ ∃ k : ℕ, realizesDivisor m q k} p

def isTerm (n k : ℕ) : Prop :=
  let p := Nat.nth Nat.Prime (n - 1)
  ∃ m : ℕ, IsLeast {a : ℕ | hasLeastPrimeDivisor a p} m ∧
    IsLeast {j : ℕ | realizesDivisor m p j} k

theorem main : ∀ n : ℕ, 1 ≤ n → ∃! k : ℕ, isTerm n k := by
  sorry

end OMA.S_oeis_a060394
