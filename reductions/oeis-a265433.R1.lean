import OMAStatements.S_oeis_a265433
import Mathlib

/-!
# Reduction oeis-a265433.R1 of A265433

The conjecture splits into two independent claims for every `n > 4` with
`n % 3 ≠ 0` and `a n = 0`:

* `H1`: the primes with maximal digit product among primes with digit sum `n`
  exist, i.e. `S n` is nonempty (this is the `A137269(n) > 0` part).
* `H2`: every such prime has all its digits in `{2, 3, 4}`.

Neither half is proved here; `main` merely assembles them into the target.
-/

open OMA.S_oeis_a265433

namespace OMA.R_oeis_a265433_R1

/-- Existence half: for `n > 4` with `n % 3 ≠ 0`, if no prime attains the
maximal digit product `M n` among all numbers of digit sum `n`, then there is
still a prime attaining the maximal digit product `Mp n` among primes of
digit sum `n`. -/
def H1 : Prop := ∀ n : ℕ, 4 < n → n % 3 ≠ 0 → a n = 0 → (S n).Nonempty

/-- Digits half: for `n > 4` with `n % 3 ≠ 0`, if no prime attains the
maximal digit product `M n`, then every prime of digit sum `n` attaining the
maximal prime digit product `Mp n` has only the digits `2`, `3` and `4`. -/
def H2 : Prop := ∀ n : ℕ, 4 < n → n % 3 ≠ 0 → a n = 0 →
    ∀ p ∈ S n, ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265433.main := by
  intro h1 h2 n hn hn3 ha
  exact ⟨h1 n hn hn3 ha, h2 n hn hn3 ha⟩

end OMA.R_oeis_a265433_R1
