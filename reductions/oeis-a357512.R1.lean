import OMAStatements.S_oeis_a357512

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a357512.R1: the general prime set and the mod-6 claim of Bala's congruence

Peter Bala conjectured that `a(n-1)` is divisible by `n^4` for every `n = 1, 5 mod 6`, and more
generally that for each `m >= 2` the sums `u_m(n-1)` are divisible by `n^4` for all odd `n` not
divisible by any prime of a finite set `P(m)`.  The entry states:

* `H1`: for every `m >= 2` such a finite set of primes exists.
* `H2`: for `m = 2` (A357512 itself) `n^4` divides `a(n-1)` for every `n = 1, 5 mod 6`.

`H1` is the general existence, `H2` the concrete congruence with `P(2) = {3}`.
-/

namespace OMA.R_oeis_a357512_R1

open OMA.S_oeis_a357512

/-- Step H1: the finite exceptional prime set exists for every m -/
def H1 : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ ∀ n : ℕ, Odd n → (∀ p ∈ P, ¬ p ∣ n) → n ^ 4 ∣ u m (n - 1))

/-- Step H2: the n^4 divisibility for n = 1, 5 mod 6 -/
def H2 : Prop :=
  (∀ n : ℕ, (n % 6 = 1 ∨ n % 6 = 5) → n ^ 4 ∣ a (n - 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357512.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a357512_R1
