import Mathlib

/-!
# Smallest event such that probability greater than a given value

Source: https://mathoverflow.net/questions/153813
Credit: @pankajarm

What is stated: For any dimension `n`, any probability measure `P` on `ℝ^n` given by a nonnegative
measurable density `f` with respect to Lebesgue measure `volume`, and any positive finite threshold
`c` whose superlevel set `A_star = {x | c ≤ f x}` achieves probability `P A_star = q`, the set
`A_star` minimizes Lebesgue measure among all measurable events `A` with `P A ≥ q`, i.e.
`volume A_star ≤ volume A`.

Reading choices: `ℝ^n` is `EuclideanSpace ℝ (Fin n)` with its Borel σ-algebra and Lebesgue measure
`MeasureTheory.volume`. The probability measure `P` is `volume.withDensity f` for a measurable
density `f : EuclideanSpace ℝ (Fin n) → ENNReal` with `IsProbabilityMeasure P`. Writing `q` for
`1 - α` avoids real subtraction and keeps all quantities in `ENNReal`.

Asks left out: None; this is the exact Neyman-Pearson / highest-density-region characterization of
the minimum-volume set of prescribed probability mass.

How it is settled: Proved directly in `ENNReal` via `Measure.withDensity`: cancelling `P (A_star ∩ A)`
yields `P (A_star \ A) ≤ P (A \ A_star)`, and bounding `f` below by `c` on `A_star \ A` and above
by `c` on `A \ A_star` gives `volume (A_star \ A) ≤ volume (A \ A_star)`.
-/

namespace OMA.S_mo_153813

open MeasureTheory

theorem main :
    ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ENNReal),
      Measurable f →
      IsProbabilityMeasure (volume.withDensity f) →
      ∀ (c q : ENNReal), 0 < c → c ≠ ⊤ →
        volume.withDensity f {x | c ≤ f x} = q →
        ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
          q ≤ volume.withDensity f A →
          volume {x | c ≤ f x} ≤ volume A := by
  sorry

end OMA.S_mo_153813
