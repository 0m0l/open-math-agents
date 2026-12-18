import Mathlib

/-!
# A300119: Meeting point of two Collatz sequences

Source: https://oeis.org/A300119
Credit: @harryxo

Assuming the Collatz conjecture, let T(n,k) be the point where the paths from
n and k to 1 first coincide. The source gives six identities for T: idempotence,
commutativity, associativity, absorption by 1, T(n * 2^k,n) = n, and the
characterization T(n,k) = 1 iff n = 1 or k = 1.

Formalization notes

* The positive naturals `ℕ+` give exactly the source ranges for m, n, and k.
* `collatz` is the full A006370 map, dividing even terms by 2 and sending odd
  terms to 3n + 1. `Converges` assumes each positive orbit reaches 1.
* `height n` is the least index at which the orbit from n hits 1 (A006577).
  At distance d from 1, the value on the path is `ancestor n d`, the
  (height n - d)-th iterate from n. `meetingLevels` is restricted to distances
  within both paths, so these subtractions have their ordinary meanings.
* `T` uses the greatest common distance, as specified in the source comments.
  Under `Converges` the set of distances is bounded and contains zero.

`main` states all six identities under the given convergence hypothesis.
A disproof would refute that conditional statement.
-/

namespace OMA.S_oeis_a300119

def collatz (n : ℕ+) : ℕ+ :=
  ⟨if (n : ℕ) % 2 = 0 then (n : ℕ) / 2 else 3 * (n : ℕ) + 1, by
    have hn := n.pos
    split <;> omega⟩

def Converges : Prop := ∀ n : ℕ+, ∃ i : ℕ, (collatz^[i]) n = 1

noncomputable def height (n : ℕ+) : ℕ := sInf {i | (collatz^[i]) n = 1}

noncomputable def ancestor (n : ℕ+) (d : ℕ) : ℕ+ :=
  (collatz^[height n - d]) n

def meetingLevels (n k : ℕ+) : Set ℕ :=
  {d | d ≤ height n ∧ d ≤ height k ∧ ancestor n d = ancestor k d}

noncomputable def T (n k : ℕ+) : ℕ+ :=
  ancestor n (sSup (meetingLevels n k))

theorem main : Converges → ∀ m n k : ℕ+,
    T n n = n ∧
    T n k = T k n ∧
    T m (T n k) = T (T m n) k ∧
    T n 1 = 1 ∧
    T (n * 2 ^ (k : ℕ)) n = n ∧
    (T n k = 1 ↔ n = 1 ∨ k = 1) := by
  sorry

end OMA.S_oeis_a300119
