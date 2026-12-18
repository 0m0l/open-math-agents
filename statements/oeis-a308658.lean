import Mathlib

/-!
# A308658: number of primes between the n-th and (n+k)-th perfect powers

Source: https://oeis.org/A308658
Credit: @Jakeybakeypants

Square array `A(n, k)`, `n >= 1`, `k >= 1`: the number of primes between the
`n`-th and `(n+k)`-th perfect powers with exponent `> 1`, that is
`A(n, k) = pi(pp(n+k)) - pi(pp(n))`, where `pp = A001597` lists the perfect
powers `1, 4, 8, 9, 16, 25, 27, 32, 36, ...` and `pi = A000720` is the prime
counting function.  For example `A(6, 6) = pi(81) - pi(25) = 22 - 9 = 13`.

The OEIS entry states: the Redmond-Sun conjecture implies that `A(n, 1)` is `0`
for only finitely many values of `n` and `A(n, k) > 0` for all `n` and `k`
when `k > 1`.

Here `pp` is indexed from `0` (so `pp 0 = 1`, `pp 1 = 4`), and
`A n k = pi(pp(n+k)) - pi(pp(n))` is the OEIS value `A(n+1, k)`; the
statement ranges over all `n : ℕ`, i.e. all OEIS rows `n >= 1`.
-/

namespace OMA.S_oeis_a308658

/-- Perfect powers `a^b` with `a ≥ 1` and exponent `b ≥ 2` (A001597). -/
def IsPerfectPower (m : ℕ) : Prop := ∃ a b : ℕ, 1 ≤ a ∧ 2 ≤ b ∧ m = a ^ b

/-- The perfect powers in increasing order, indexed from `0`: `1, 4, 8, 9, ...`. -/
noncomputable def pp (n : ℕ) : ℕ := Nat.nth IsPerfectPower n

/-- The number of primes between `pp n` and `pp (n + k)`. -/
noncomputable def A (n k : ℕ) : ℕ :=
  Nat.primeCounting (pp (n + k)) - Nat.primeCounting (pp n)

/-- `A(n, 1) = 0` for only finitely many `n`, and `A(n, k) > 0` for all `n`
and all `k > 1`. -/
theorem main :
    Set.Finite {n : ℕ | A n 1 = 0} ∧ ∀ n k : ℕ, 1 < k → 0 < A n k := by
  sorry

end OMA.S_oeis_a308658
