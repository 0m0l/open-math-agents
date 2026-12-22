import OMAStatements.S_oeis_a265166
import Mathlib.Data.Nat.Prime.Defs

/-!
# Mersenne primes with exponent `≡ 3 (mod 4)`

If `M = 2 ^ n - 1` is prime, then `gcd (M, 5 ^ n - 1) = 1` unless `M ∣ 5 ^ n - 1`.

* `H1` (the open part): there are infinitely many Mersenne primes `2 ^ n - 1` with `n ≡ 3 (mod 4)`.
* `H2`: each of them gives a coprime pair. For odd `n`, `5 ^ n ≡ 1 (mod M)` would make `5` a square
  modulo `M`; but `n ≡ 3 (mod 4)` gives `M ≡ 2 (mod 5)`, so by quadratic reciprocity `5` is not a
  square modulo `M`.
-/

namespace OMA.R_oeis_a265166_R1

/-- There are infinitely many Mersenne primes whose exponent is `3` modulo `4`. -/
def H1 : Prop := Set.Infinite {n : ℕ | n % 4 = 3 ∧ (2 ^ n - 1).Prime}

/-- A Mersenne prime `2 ^ n - 1` with `n ≡ 3 (mod 4)` is coprime to `5 ^ n - 1`. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 3 → (2 ^ n - 1).Prime → Nat.Coprime (2 ^ n - 1) (5 ^ n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265166.main :=
  fun h1 h2 => h1.mono fun n hn => ⟨by have := hn.1; omega, h2 n hn.1 hn.2⟩

end OMA.R_oeis_a265166_R1
