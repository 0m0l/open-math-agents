import OMAStatements.S_oeis_a341659
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# OEIS A341659: primes `p = 2 * q + 1` with `q` and `p ^ 2 + p + 1` prime

For a prime `p > 3` the number `p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1)` has exactly eight positive
divisors only if `p - 1 = 2 * q` with `q ≥ 5` prime and `p ^ 2 + p + 1` prime, so nothing is lost
by working with `q` instead of `p`.

* `H1` (open): infinitely many `q ≥ 5` make `q`, `2 * q + 1` and
  `(2 * q + 1) ^ 2 + (2 * q + 1) + 1` simultaneously prime (a case of Schinzel's hypothesis H).
* `H2`: for such `q` the number `(2 * q + 1) ^ 3 - 1` is the product of three distinct primes, so
  it has `2 * 2 * 2 = 8` divisors. `Mathlib.NumberTheory.ArithmeticFunction.Misc` is imported for
  the multiplicativity of the divisor count, `Nat.Coprime.card_divisors_mul`.

`main` pushes the infinite set of `H1` forward along the injective map `q ↦ 2 * q + 1`.
-/

namespace OMA.R_oeis_a341659_R1

/-- Infinitely many `q ≥ 5` with `q`, `p = 2 * q + 1` and `p ^ 2 + p + 1` all prime. -/
def H1 : Prop := Set.Infinite {q : ℕ | 5 ≤ q ∧ q.Prime ∧ (2 * q + 1).Prime ∧ ((2 * q + 1) ^ 2 + (2 * q + 1) + 1).Prime}

/-- For such `q`, the number `p ^ 3 - 1` with `p = 2 * q + 1` has exactly eight divisors. -/
def H2 : Prop := ∀ q : ℕ, 5 ≤ q → q.Prime → (2 * q + 1).Prime → ((2 * q + 1) ^ 2 + (2 * q + 1) + 1).Prime → ((2 * q + 1) ^ 3 - 1).divisors.card = 8

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341659.main := by
  intro h1 h2
  refine (h1.image (f := fun q ↦ 2 * q + 1) fun _ _ _ _ h ↦ by simpa using h).mono ?_
  rintro _ ⟨q, ⟨h, hq, hp, hr⟩, rfl⟩
  exact ⟨hp, h2 q h hq hp hr⟩

end OMA.R_oeis_a341659_R1
