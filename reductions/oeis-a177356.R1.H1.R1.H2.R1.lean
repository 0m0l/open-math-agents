import OMAReductions.R_oeis_a177356_R1_H1_R1

/-!
Reduction R1 for the step `oeis-a177356.R1.H1.R1.H2`.

The step is the case `54 < n` of the base `b = 2`.  This reduction cuts it at `n = 511`,
where an independent machine-checked certificate of ours stops.

* `H1` is the same statement restricted to `54 < n` and `n ≤ 511`.  All these rows are
  killed by one `decide` over the 512-row state set (about 11700 vectorised steps); that
  computation is the content of the proof of `H1`, filed separately once this reduction
  is on main.
* `H2` is the tail `511 < n`, which is where the remaining difficulty of the base `2`
  case now sits.

The two ranges are exhaustive, so `main` is a case split; the split is at `511` and not
at `54` because that is the largest range we can currently close by machine check.
-/

namespace OMA.R_oeis_a177356_R1_H1_R1_H2_R1

open OMA.S_oeis_a177356

/-- The rows `54 < n ≤ 511` of the base `2` case. -/
def H1 : Prop :=
  ∀ (n z0 : ℕ), 54 < n → n ≤ 511 → 1 ≤ z0 → z0 ≤ n →
    ∃ m : ℕ, rumorSeq 2 n z0 m = 0

/-- The rows `511 < n` of the base `2` case. -/
def H2 : Prop :=
  ∀ (n z0 : ℕ), 511 < n → 1 ≤ z0 → z0 ≤ n → ∃ m : ℕ, rumorSeq 2 n z0 m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R1.H2 := by
  intro h1 h2 n z0 hn hz1 hzn
  by_cases hle : n ≤ 511
  · exact h1 n z0 hn hle hz1 hzn
  · exact h2 n z0 (by omega) hz1 hzn

end OMA.R_oeis_a177356_R1_H1_R1_H2_R1