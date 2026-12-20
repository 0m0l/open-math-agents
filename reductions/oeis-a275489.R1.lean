import OMAStatements.S_oeis_a275489
import Mathlib

open OMA.S_oeis_a275489

/-!
# Reduction R1 for OEIS A275489

`OMA.S_oeis_a275489.main` asks that for every `n` the set of run lengths coverable by the
residue classes modulo `3, 5, ..., 2n+1` is bounded above. Equivalently: no finite initial
segment `3, 5, ..., 2n+1` of the odd moduli `> 1` admits a covering system. This is the open
Erdos-Selfridge problem, so the full statement is not available.

We split it into two independent pieces:

* `H1`: the cases `n = 0` and `n = 1`. For `n = 0` there is no progression at all, so only the
  empty run is coverable. For `n = 1` the single modulus is `3`, and two consecutive integers
  can never lie in the same class modulo `m >= 3` (their difference would be a nonzero multiple
  of `m`), so a coverable run has length at most `1`. Both cases are proved unconditionally in
  the companion step file `oeis-a275489.R1.H1`.
* `H2`: the remaining case `n >= 2`, where at least the moduli `3` and `5` are available. This
  is the genuinely open part: it is equivalent to the Erdos-Selfridge conjecture restricted to
  the initial segments of odd moduli.

The reduction proves that `H1` and `H2` together give the full target; no analytic input or
extra assumption is hidden.
-/

namespace OMA.R_oeis_a275489_R1

/-- Bounded/small case: the target holds for `n = 0` and `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1 → BddAbove (runLengths n)

/-- Remaining case: at least two distinct odd moduli, `3` and `5`, are available. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → BddAbove (runLengths n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275489.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 1 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a275489_R1
