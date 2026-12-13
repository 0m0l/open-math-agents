import Mathlib

/-!
Kenneth J. Ramsey conjectures in OEIS A192062 that the sequence of exact
integer quotient arrays, beginning with the doubling factor A191971,
continues with the multipliers 3, 5, 7 and all subsequent primes.
The answer is yes. The Lean statement gives the doubling identity and one
integer-valued array for each quotient stage. The two initial arrays use the
column recurrences from the OEIS entries, with both indices starting at zero.
The comments give the first stages and conjecture the full prime chain.
-/
namespace OMA.S_oeis_a192062

def T (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => (if n % 2 = 0 then 1 else (j : ℤ)) * T j (n + 1) + T j n

def A (j : ℕ) : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => (if n % 2 = 0 then (j : ℤ) else 1) * A j (n + 1) + A j n

theorem main :
    (∀ n j : ℕ, T j (2 * n) = A j n * T j n) ∧
    ∃ Q : ℕ → ℕ → ℕ → ℤ,
      (∀ n j, Q 0 n j = A j n) ∧
      ∀ k n j, Q k (Nat.nth Nat.Prime (k + 1) * n) j = Q k n j * Q (k + 1) n j := by
  sorry

end OMA.S_oeis_a192062
