import OMAStatements.S_oeis_a160023
import Mathlib

/-!
# Reduction oeis-a160023.R1: unbounded primes `p` with `p ^ 4 + 7 ^ 4 + 3 ^ 4` prime

Since `7 ^ 4 + 3 ^ 4 = 2401 + 81 = 2482`, the problem asks whether there are infinitely many
primes `p` for which `p ^ 4 + 2482` is prime. This is a Schinzel hypothesis-H type statement
about the irreducible polynomial `X ^ 4 + 2482` evaluated at primes; no unconditional proof is
known.

* `H1` (finite, checkable): `p = 11` is a qualifying prime, because
  `11 ^ 4 + 7 ^ 4 + 3 ^ 4 = 17123` is prime.
* `H2` (open core): the qualifying primes are unbounded, i.e. for every `n` there is a prime
  `p > n` with `p ^ 4 + 7 ^ 4 + 3 ^ 4` prime.

`main` derives infinitude from unboundedness, using `H1` for the case `n = 0`.

Source: https://oeis.org/A160023
-/

namespace OMA.R_oeis_a160023_R1

open OMA.S_oeis_a160023

/-- Finite check: the set is nonempty, with witness `p = 11` (since `17123` is prime). -/
def H1 : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p ^ 4 + 7 ^ 4 + 3 ^ 4).Prime

/-- Open core (Schinzel type): there are arbitrarily large qualifying primes. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, n < p ∧ p.Prime ∧ (p ^ 4 + 7 ^ 4 + 3 ^ 4).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160023.main := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro n
  match n with
  | 0 =>
    obtain ⟨p, hprime, hp4⟩ := h1
    exact ⟨p, ⟨hprime, hp4⟩, lt_of_lt_of_le (by norm_num) hprime.two_le⟩
  | (k + 1) =>
    obtain ⟨p, hlt, hprime, hp4⟩ := h2 (k + 1)
    exact ⟨p, ⟨hprime, hp4⟩, hlt⟩

end OMA.R_oeis_a160023_R1
