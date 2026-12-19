import Mathlib

/-!
# A361931: a(n) is the smallest number k such that A361929(k) = prime(n), or -1 if no such prime exists.

Source: https://oeis.org/A361931
Credit: @moopmopper

Comment in the entry: It is conjectured that all primes appear in A361929.

Conventions:
* A361929 (offset 1): a(1) = 2; for n > 1, a(n) is the smallest positive integer > 1 not to
  share a factor with the terms a(n-c), ..., a(n-1), where c = gcd(n-1, a(n-1)).
* `revTerms n` is the list a(n), a(n-1), ..., a(1) of the first n terms, most recent first.
  For the next term a(n+1), c = gcd(n, a(n)) and the window a(n+1-c), ..., a(n) is the first c
  entries of `revTerms n`; not sharing a factor is `Nat.Coprime`. The `sInf` is a genuine
  minimum (1 + the product of the window is such a number).
* The conjecture: every prime p equals a(n) for some n >= 1 (so A361931 never takes the value
  -1).
-/

namespace OMA.S_oeis_a361931

/-- `revTerms n` lists the first `n` terms of A361929 in reverse order, `a(n)` first. -/
noncomputable def revTerms : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    match revTerms n with
    | [] => [2]
    | x :: xs =>
      sInf {k : ℕ | 2 ≤ k ∧ ∀ t ∈ (x :: xs).take (Nat.gcd (xs.length + 1) x), Nat.Coprime k t}
        :: x :: xs

/-- A361929 (offset 1): `A361929 n` is the head of `revTerms n`. -/
noncomputable def A361929 (n : ℕ) : ℕ := (revTerms n).headD 0

theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ A361929 n = p := by
  sorry

end OMA.S_oeis_a361931
