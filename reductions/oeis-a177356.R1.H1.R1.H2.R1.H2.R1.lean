import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R1

/-!
Reduction R1 for the step `oeis-a177356.R1.H1.R1.H2.R1.H2`.

Cuts the unbounded base `b = 2` tail `511 < n` at `n = 2047`.

* `H1` covers `511 < n ≤ 2047`, where all trajectories die by `M = 12230` (same death modulus
  as `54 < n ≤ 511` under the vectorized Morton bitset evolution).
* `H2` is the remaining tail `2047 < n`.
-/

namespace OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a177356

/-- The rows `511 < n ≤ 2047` of the base `2` case. -/
def H1 : Prop :=
  ∀ (n z0 : ℕ), 511 < n → n ≤ 2047 → 1 ≤ z0 → z0 ≤ n →
    ∃ m : ℕ, rumorSeq 2 n z0 m = 0

/-- The rows `2047 < n` of the base `2` case. -/
def H2 : Prop :=
  ∀ (n z0 : ℕ), 2047 < n → 1 ≤ z0 → z0 ≤ n → ∃ m : ℕ, rumorSeq 2 n z0 m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n z0 hn hz1 hzn
  by_cases hle : n ≤ 2047
  · exact h1 n z0 hn hle hz1 hzn
  · exact h2 n z0 (by omega) hz1 hzn

end OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1
