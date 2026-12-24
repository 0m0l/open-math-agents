import OMAStatements.S_oeis_a086892
import Mathlib.NumberTheory.LucasLehmer

/-!
# Mersenne primes give `gcd(2^n - 1, 3^n - 1) = 1`

* `H1`: infinitely many Mersenne primes `2^n - 1` with an odd exponent `n ≥ 3`, the open part.
  (Every Mersenne prime other than `3` is of this form, so this is the usual conjecture.)
* `H2`: for such an `n`, `gcd(2^n - 1, 3^n - 1) = 1`. Writing `M = 2^n - 1`, one has
  `M ≡ 7 (mod 12)`, so `3` is not a square modulo the prime `M`; but `M ∣ 3^n - 1` with `n` odd
  would make `3 ≡ (3^((n+1)/2))^2` a square modulo `M`.
-/

namespace OMA.R_oeis_a086892_R1

/-- There are infinitely many Mersenne primes `2^n - 1` with an odd exponent `n ≥ 3`. -/
def H1 : Prop := Set.Infinite {n : ℕ | 3 ≤ n ∧ Odd n ∧ (2 ^ n - 1).Prime}

/-- If `n ≥ 3` is odd and `2^n - 1` is prime, then `2^n - 1` and `3^n - 1` are coprime. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → (2 ^ n - 1).Prime → Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086892.main :=
  fun h1 h2 ↦ h1.mono fun n h ↦ ⟨h.2.1.pos, h2 n h.1 h.2.1 h.2.2⟩

end OMA.R_oeis_a086892_R1
