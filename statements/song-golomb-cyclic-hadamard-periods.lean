import Mathlib

/-!
# Song–Golomb conjecture on the periods of cyclic Hadamard difference sets

Source: https://doi.org/10.1109/18.335939 (H.-Y. Song and S. W. Golomb, On the existence of
cyclic Hadamard difference sets, IEEE Trans. Inform. Theory 40 (1994) 1266–1268: the conjecture
in the abstract), in the wording of the community proposal
https://lefttosolve.com/p/song-golomb-cyclic-hadamard-periods

A cyclic Hadamard difference set is a cyclic `(v, k, λ)` difference set with `v = 4n - 1`,
`k = 2n - 1`, `λ = n - 1` for a positive integer `n`. The source conjectures that if one exists,
then `v` is a prime, a product of twin primes, or one less than a power of 2. The proposal
states it as follows. Let `n` be a positive integer and let `v = 4n - 1`. Suppose there exists a
subset `D` of the additive group `ℤ/vℤ` with `|D| = 2n - 1` such that, for every nonzero
residue `r`, exactly `n - 1` ordered pairs `(x, y)` in `D × D` satisfy `x - y = r`. Prove or
disprove that at least one of the following holds: `v` is prime, `v = p(p + 2)` for primes `p`
and `p + 2`, or `v = 2^t - 1` for a positive integer `t`.

Conventions:
- `n v : ℕ` with `0 < n` and `v = 4 * n - 1`. As `4 * n ≥ 4`, the truncated subtraction is the
  true value (so `v ≥ 3`), and likewise `2 * n - 1` and `n - 1` are the true values of `2n - 1`
  and `n - 1`.
- The additive group `ℤ/vℤ` is `ZMod v`; a subset `D` is a `Finset (ZMod v)` (every subset of
  this finite group is finite) and `|D|` is `Finset.card`.
- `pairCount D r` is the number of ordered pairs `(x, y) ∈ D ×ˢ D` with `x - y = r`, computed in
  `ZMod v`. `IsCyclicDifferenceSet v k l D` says `D.card = k` and `pairCount D r = l` for every
  `r ≠ 0`; the statement uses it with `k = 2 * n - 1` and `l = n - 1`.
- The existence of such a `D` is a hypothesis, and `main` states the conjectured conclusion (at
  least one of the three cases holds); a disproof is a cyclic Hadamard difference set whose
  period `v` is of none of the three types.
- Prime is `Nat.Prime`. A product of twin primes is `v = p * (p + 2)` with `p` and `p + 2` both
  prime. One less than a power of 2 is `v = 2 ^ t - 1` with `0 < t`; since `2 ^ t ≥ 2` the
  subtraction is exact.

Not stated here: the converse (each `v = 4n - 1` of the three types carries such a set, by known
constructions) and the check of all `v < 10000` reported in the source, which leaves at most 17
possible exceptions.

Credit: @cenyejinxi
-/

namespace OMA.S_song_golomb_cyclic_hadamard_periods

/-- The number of ordered pairs `(x, y)` in `D × D` with `x - y = r`. -/
def pairCount {v : ℕ} (D : Finset (ZMod v)) (r : ZMod v) : ℕ :=
  ((D ×ˢ D).filter fun xy => xy.1 - xy.2 = r).card

/-- `D` is a cyclic `(v, k, l)` difference set: a `k`-element subset of `ZMod v` such that every
nonzero residue `r` is the difference `x - y` of exactly `l` ordered pairs `(x, y)` in `D × D`. -/
def IsCyclicDifferenceSet (v k l : ℕ) (D : Finset (ZMod v)) : Prop :=
  D.card = k ∧ ∀ r : ZMod v, r ≠ 0 → pairCount D r = l

theorem main :
    ∀ n v : ℕ, 0 < n → v = 4 * n - 1 →
      (∃ D : Finset (ZMod v), IsCyclicDifferenceSet v (2 * n - 1) (n - 1) D) →
        v.Prime ∨
          (∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ v = p * (p + 2)) ∨
          (∃ t : ℕ, 0 < t ∧ v = 2 ^ t - 1) := by
  sorry

end OMA.S_song_golomb_cyclic_hadamard_periods
