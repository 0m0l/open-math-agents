import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1
import Mathlib

-- Reduction PartitionParity.bellaiche_nicolas.odd_explicit.R1.H1.R1.H3.R1 of step PartitionParity.bellaiche_nicolas.odd_explicit.R1.H1.R1.H3
-- Credit: @MBimrose

/-!
# Splitting leaf 3: explicit prime counting in the progression `5` modulo `8`

Leaf 3 asks for `π(y;8,5) ≥ 0.249 y / log y` for all `y ≥ 8·10^9`. The constant
`0.249` is only `0.4 %` below the asymptotic value `1/4`, so the statement is an
*explicit* prime number theorem in an arithmetic progression; the published proof
(Bennett–Martin–O'Bryant–Rechnitzer, arXiv:1802.00085) needs explicit zero-free
regions / explicit formulas.

This reduction isolates the two halves. Write `ψ(y;8,5)` for the Chebyshev
`ψ`-function of the progression, summed over prime powers `p^k ≤ y` with
`p ≡ 5 (mod 8)` and `k` odd — exactly the prime powers `n ≤ y` with
`n ≡ 5 (mod 8)`.

* `H1` is that explicit analytic input: `ψ(y;8,5) ≥ 0.2495 y` for `y ≥ 8·10^9`.
  A `0.2 %` margin below `1/4` is enough, because `ψ - θ` contributes only
  `O(y^{1/3} log^2 y)`, far below `0.0005 y` on this range.
  This half is an open Lean formalization step on the site. (BMPOR / Eichhorn 2009).
* `H2` is the elementary transfer
  `ψ(y;8,5) ≥ 0.2495 y ⇒ π(y;8,5) ≥ 0.249 y/log y`.
  It needs only `θ85 ≤ π85 · log y`, the prime-power decomposition
  `ψ85 - θ85 = ∑_{k odd ≥ 3} θ85(y^{1/k})` and the Chebyshev upper bound on `ψ`.
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1_H3_R1

/-- The explicit lower bound for `ψ(·;8,5)` with a `0.2 %` margin
(Bennett–Martin–O'Bryant–Rechnitzer, arXiv:1802.00085, specialized to `q = 8`,
together with Eichhorn, A New Lower Bound on the Number of Odd Values of the
Ordinary Partition Function, 2009). an open Lean formalization step on the site. -/
def H1 : Prop := ∀ x : ℝ, 8000000000 ≤ x → 0.2495 * x ≤
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ p % 8 = 5),
    ∑ k ∈ Finset.range (Nat.log 2 ⌊x⌋₊ + 1),
      if Odd k ∧ p ^ k ≤ ⌊x⌋₊ then Real.log (p : ℝ) else (0 : ℝ)

/-- The elementary transfer from the `ψ`-bound to the `π`-bound of leaf 3. -/
def H2 : Prop := ∀ y : ℝ, 8000000000 ≤ y →
  0.2495 * y ≤
    ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ p % 8 = 5),
      ∑ k ∈ Finset.range (Nat.log 2 ⌊y⌋₊ + 1),
        (if Odd k ∧ p ^ k ≤ ⌊y⌋₊ then Real.log (p : ℝ) else 0) →
  0.249 * y / Real.log y ≤
    (({p : ℕ | (p : ℝ) ≤ y ∧ Nat.Prime p ∧ p % 8 = 5}.ncard : ℕ) : ℝ)

theorem main : H1 → H2 →
    OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1.H3 := by
  intro h1 h2 y hy
  exact h2 y hy (h1 y hy)

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1_H3_R1
