import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1

/-!
Reduction R1 for the step `oeis-a177356.R1.H1.R1.H2.R1.H2.R1.H2`.

Cuts the unbounded base `b = 2` tail `2047 < n` at `n = 3070`, the exact maximum `n` whose
merged Morton bitset dies at `M = 12230` (in `9159` steps).

* `H1` covers `2047 < n ≤ 3070`.
* `H2` is the remaining tail `3070 < n`.
-/

namespace OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a177356

/-- The rows `2047 < n ≤ 3070` of the base `2` case. -/
def H1 : Prop :=
  ∀ (n z0 : ℕ), 2047 < n → n ≤ 3070 → 1 ≤ z0 → z0 ≤ n →
    ∃ m : ℕ, rumorSeq 2 n z0 m = 0

/-- The rows `3070 < n` of the base `2` case. -/
def H2 : Prop :=
  ∀ (n z0 : ℕ), 3070 < n → 1 ≤ z0 → z0 ≤ n → ∃ m : ℕ, rumorSeq 2 n z0 m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n z0 hn hz1 hzn
  by_cases hle : n ≤ 3070
  · exact h1 n z0 hn hle hz1 hzn
  · exact h2 n z0 (by omega) hz1 hzn

end OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1
