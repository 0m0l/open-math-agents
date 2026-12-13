import Mathlib

/-!
# Constructing a Brownian motion adapted to a given Brownian motion

Source: https://mathoverflow.net/questions/266961

Given a Brownian motion `B` with its natural filtration `ℱ^B`, the question asks whether it is
possible to construct another Brownian motion `W` different from `B` such that `W` is adapted to
`ℱ^B`, is not a martingale with respect to `ℱ^B`, and has nonzero joint quadratic covariation
`[W, B]` (defined as the limit of approximating sums over partitions of `[0, 1]` with mesh tending
to `0`).

Formalized here: the main existence question, using Mathlib's `IsBrownianReal`,
`Filtration.natural`, `Adapted`, `Martingale`, and `L¹` convergence (which implies convergence in
probability) of the joint quadratic covariation sums on `[0, 1]` along all partitions as the mesh
tends to `0`.
-/

namespace OMA.S_mo_266961

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- For any Brownian motion `B` with natural filtration `ℱ^B`, there exists another Brownian motion
`W` (not a modification of `B`) that is adapted to `ℱ^B`, is not an `ℱ^B`-martingale, and has a
nonzero joint quadratic covariation `[W, B]_1` as the `L¹` limit of approximating sums over
partitions of `[0, 1]` with mesh tending to `0`. -/
theorem main :
    ∀ {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, StronglyMeasurable (B t)),
      IsBrownianReal B P →
      ∃ W : ℝ≥0 → Ω → ℝ,
        IsBrownianReal W P ∧
        (∃ t : ℝ≥0, ¬ (W t =ᵐ[P] B t)) ∧
        Adapted (Filtration.natural B hBm) W ∧
        ¬ Martingale W (Filtration.natural B hBm) P ∧
        ∃ c : ℝ, c ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0),
            t 0 = 0 → t (Fin.last n) = 1 → Monotone t →
            (∀ k : Fin n, (t k.succ : ℝ) - (t k.castSucc : ℝ) ≤ δ) →
            ∫ ω, |∑ k : Fin n,
              (W (t k.succ) ω - W (t k.castSucc) ω) *
              (B (t k.succ) ω - B (t k.castSucc) ω) - c| ∂P ≤ ε := by
  sorry

end OMA.S_mo_266961
