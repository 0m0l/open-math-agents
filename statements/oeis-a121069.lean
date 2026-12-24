import Mathlib

/-!
# A121069: Conjectured sequence for jumping champions greater than 1 (most common prime gaps up to x, for some x).

Source: https://oeis.org/A121069
Credit: @dmtschulz

The entry lists the conjectured jumping champions greater than 1, that is, the integers d > 1
that are a most common gap between consecutive primes up to x for some x:
2, 4, 6, 30, 210, 2310, 30030, ... Its formula line states that the sequence
consists of 4 and the primorials (A002110). This is the conjecture of Odlyzko, Rubinstein and
Wolf (Jumping champions, Experiment. Math. 8 (1999)): the jumping champions greater than 1 are
exactly 4 and the primorials 2, 6, 30, 210, 2310, ...

Conventions.
- `Nat.nth Nat.Prime n` is the n-th prime, 0-indexed (`Nat.nth Nat.Prime 0 = 2`).
- `gapCount x d` is the number of pairs of consecutive primes p(n) < p(n+1) with p(n+1) ≤ x and
  p(n+1) - p(n) = d. Since p(n+1) ≥ n + 2, every such index n is below x, so it suffices to
  look at `n ∈ Finset.range x`.
- `d` is a jumping champion for `x` when `d` occurs as such a gap and no gap occurs more often:
  `0 < gapCount x d` and `gapCount x e ≤ gapCount x d` for every `e`. Ties are allowed, as in
  the source, where a jumping champion is a most common gap. The positivity condition only
  excludes the degenerate range x < 3, where there are no gaps at all.
- The primorials of A002110 greater than 1 are `primorial p` (the product of the primes ≤ p)
  for primes p: 2, 6, 30, 210, ... (Mathlib's `primorial n` is the product of the primes ≤ n.)

For x ≤ 2 * 10^6 the jumping champions are 1 (first at x = 3), 2 (first at x = 5),
4 (first at x = 101) and 6 (first at x = 179), consistent with the conjecture.
-/

namespace OMA.S_oeis_a121069

/-- The number of pairs of consecutive primes `p(n) < p(n+1) ≤ x` with `p(n+1) - p(n) = d`,
where `p = Nat.nth Nat.Prime`. -/
noncomputable def gapCount (x d : ℕ) : ℕ :=
  ((Finset.range x).filter fun n =>
    Nat.nth Nat.Prime (n + 1) ≤ x ∧ Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n = d).card

/-- `d` is a jumping champion for `x`: a most common gap between consecutive primes up to `x`. -/
def IsJumpingChampion (x d : ℕ) : Prop :=
  0 < gapCount x d ∧ ∀ e : ℕ, gapCount x e ≤ gapCount x d

/-- The Odlyzko–Rubinstein–Wolf conjecture recorded in A121069: the jumping champions greater
than 1 are exactly 4 and the primorials `primorial p` of primes `p`. -/
theorem main :
    ∀ d : ℕ, (1 < d ∧ ∃ x : ℕ, IsJumpingChampion x d) ↔
      (d = 4 ∨ ∃ p : ℕ, p.Prime ∧ d = primorial p) := by
  sorry

end OMA.S_oeis_a121069
