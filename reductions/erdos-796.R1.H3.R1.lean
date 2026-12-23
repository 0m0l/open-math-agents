import OMAReductions.R_erdos_796_R1
import Mathlib

/-!
# Reduction `erdos-796.R1.H3.R1`: Semiprime Baseline Conditional on Quantitative PNT

Decomposes `OMA.R_erdos_796_R1.H3` into:
- `H1`: Conditional on the quantitative Prime Number Theorem
  `π(n) = n / log n + O(n / (log n)^2)`, the prime-and-semiprime baseline
  `B(n) = ∑_{j=1}^n N_j(n) (1 + π(j))` satisfies
  `(B(n) - (log log n / log n) * n) / (n / log n) → 1 + M`
  for the Meissel–Mertens constant `M` (Landau 1909; Crișan–Erban 2021, Theorem 1).
- `H2`: Quantitative Prime Number Theorem `π(n) = n / log n + O(n / (log n)^2)`.
-/

namespace OMA.R_erdos_796_R1_H3_R1

open Filter
open scoped Topology

/-- Conditional semiprime baseline: quantitative PNT implies
`(B(n) - (log log n / log n) * n) / (n / log n) → 1 + M`. -/
def H1 : Prop :=
  let N_j : ℕ → ℕ → ℕ := fun n j =>
    ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card
  let B : ℕ → ℕ := fun n =>
    ∑ j ∈ Finset.Icc 1 n, N_j n j * (1 + Nat.primeCounting j)
  (∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      |(Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log (n : ℝ)| ≤
        C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) →
    ∃ M : ℝ, Tendsto (fun n : ℕ =>
        ((B n : ℝ) - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) /
          ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (1 + M))

/-- Quantitative Prime Number Theorem: `π(n) = n / log n + O(n / (log n)^2)`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    |(Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log (n : ℝ)| ≤
      C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)

theorem main : H1 → H2 → OMA.R_erdos_796_R1.H3 :=
  fun h1 h2 _ => h1 h2

end OMA.R_erdos_796_R1_H3_R1
