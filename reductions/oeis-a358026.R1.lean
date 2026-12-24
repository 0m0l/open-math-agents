import OMAStatements.S_oeis_a358026

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a358026.R1: the three-case EKG-like sequence: bijection triple and prime order

A358026 starts `1, 2, 3` and then, with `G = gcd(a(n-2), a(n-1))`, takes the least novel `m`
sharing a divisor with both earlier terms when `G = 1`, the least novel `m` prime to both when every
prime of `a(n-1)` already divides `a(n-2)`, and otherwise the least novel multiple of a prime that
divides `a(n-1)` but not `a(n-2)`. The entry conjectures a permutation of the positive integers
with the primes in natural order.

* `H1`-`H3`: the three components of `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}` (codomain, distinctness,
  range).
* `H4`: the primes occur in increasing order, a separate claim of the entry.

`H1` and `H2` are the easy halves of the greedy construction; `H3` is the conjecture proper; the
order of the primes is independent of all three.
-/

namespace OMA.R_oeis_a358026_R1

open OMA.S_oeis_a358026

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- The primes appear in increasing order. -/
def H4 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → m < n → (a m).Prime → (a n).Prime → a m < a n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a358026.main := by
  intro h1 h2 h3 h4
  exact ⟨⟨h1, h2, h3⟩, h4⟩

end OMA.R_oeis_a358026_R1
