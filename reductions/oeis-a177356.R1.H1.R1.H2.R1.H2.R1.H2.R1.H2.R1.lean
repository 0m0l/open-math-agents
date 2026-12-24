import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Reduction R1 for the step `oeis-a177356.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2`.

Cuts the unbounded base `b = 2` tail `3070 < n` at `n = 3692`, the exact maximum `n` whose
merged Morton bitset dies at `M = 29752` (in `26059` steps, fits in 15-round Morton bitset).

* `H1` covers `3070 < n ≤ 3692`.
* `H2` is the remaining tail `3692 < n`.
-/

namespace OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a177356

/-- The rows `3070 < n ≤ 3692` of the base `2` case. -/
def H1 : Prop :=
  ∀ (n z0 : ℕ), 3070 < n → n ≤ 3692 → 1 ≤ z0 → z0 ≤ n →
    ∃ m : ℕ, rumorSeq 2 n z0 m = 0

/-- The rows `3692 < n` of the base `2` case. -/
def H2 : Prop :=
  ∀ (n z0 : ℕ), 3692 < n → 1 ≤ z0 → z0 ≤ n → ∃ m : ℕ, rumorSeq 2 n z0 m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n z0 hn hz1 hzn
  by_cases hle : n ≤ 3692
  · exact h1 n z0 hn hle hz1 hzn
  · exact h2 n z0 (by omega) hz1 hzn

end OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
