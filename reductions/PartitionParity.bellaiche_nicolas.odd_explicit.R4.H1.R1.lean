import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4
import Mathlib

/-!
# Reduction of the middle-range support step `PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1`

The step asks for the support lower bound `y / (5 log y) ≤ B_5(y)` for every real `y ≥ 32`,
where `B_5(y)` counts the `n ≤ ⌊y⌋` with `coeff n (Δ^5) ≠ 0` for `Δ = X * pentagonalSeries
(ZMod 2)^24`.

Nicolas, *Valeurs impaires de la fonction de partition p(n)*, IJNT 2 (2006) 469-487, proves
this bound in two regimes, exactly as the parent reduction's docstring records: an asymptotic
regime for `y ≥ 10^10`, from `Δ^5` mod 2, the two-square divisor formula and explicit
estimates for the theta count, plus a finite computation below that (the measured quotient
`B_5(y) log y / y` is `0.40` at `y = 10^4` against the `0.2` required here). The split below
mirrors those two published regimes; `main` is the case split at `10^10`.

* `H1` is the large-range regime: the bound for every `y ≥ 10^10`.
* `H2` is the finite-computation regime: the bound for every `32 ≤ y < 10^10`.

Neither hypothesis mentions the other, the target, or `main`.
-/

open PowerSeries Finset

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1

/-- Large-range regime (the asymptotic part of Nicolas IJNT 2 (2006)): the support lower
bound for every `y ≥ 10^10`. -/
def H1 : Prop := ∀ y : ℝ, 10000000000 ≤ y →
    y / (5 * Real.log y) ≤
      (((Finset.range (⌊y⌋₊ + 1)).filter fun n =>
        PowerSeries.coeff n ((X * pentagonalSeries (ZMod 2) ^ 24) ^ 5) ≠ 0).card : ℝ)

/-- Finite-computation regime (the paper's finite verification below `10^10`): the support
lower bound for every `32 ≤ y < 10^10`. -/
def H2 : Prop := ∀ y : ℝ, 32 ≤ y → y < 10000000000 →
    y / (5 * Real.log y) ≤
      (((Finset.range (⌊y⌋₊ + 1)).filter fun n =>
        PowerSeries.coeff n ((X * pentagonalSeries (ZMod 2) ^ 24) ^ 5) ≠ 0).card : ℝ)

theorem main : H1 → H2 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4.H1 := by
  intro hbig hfin y hy
  by_cases h : y < 10000000000
  · exact hfin y hy h
  · exact hbig y (by linarith)

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1
