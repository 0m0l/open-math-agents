import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# MathOverflow 444125: Details in Perelman's proof of the soul conjecture

This formalizes both mathematical questions in MO 444125 concerning G. Perelman's proof of the
Cheeger-Gromoll soul conjecture:

1. Given a distance-nonincreasing retraction `P` (`LipschitzWith 1 P`) on a metric space `M`,
   a nonempty compact parameter space `K` (modeling the unit normal bundle `SN(S)` of the soul `S`)
   with continuous basepoint map `π : K → M`, and a family of 1-Lipschitz curves
   `γ : K → ℝ → M` (modeling unit-speed normal geodesics `t ↦ exp_x(t ν)`) that vary continuously
   in `k`, the maximum displacement function
   `f(r) = sup_{k ∈ K} dist (π k) (P (γ k (ℓ + r)))` is 1-Lipschitz continuous.
2. Any property `Q : ℝ → Prop` that holds at `0`, defines a closed subset of `[0, ∞)`, and
   satisfies the local extension step (if `Q` holds on `[0, l]`, then `Q` holds on `[0, l + ε]`
   for some `ε > 0`) holds for all `t ≥ 0`.
-/

namespace OMA.S_mo_444125

theorem main :
    (∀ {M K : Type} [MetricSpace M] [TopologicalSpace K] [CompactSpace K] [Nonempty K]
      (P : M → M) (π : K → M) (γ : K → ℝ → M) (ℓ : ℝ),
      LipschitzWith 1 P →
      Continuous π →
      (∀ t : ℝ, Continuous (fun k : K => γ k t)) →
      (∀ k : K, LipschitzWith 1 (γ k)) →
      LipschitzWith 1
        (fun r : ℝ => sSup (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + r))))))) ∧
    (∀ (Q : ℝ → Prop),
      Q 0 →
      IsClosed {t : ℝ | 0 ≤ t ∧ Q t} →
      (∀ l : ℝ, 0 ≤ l → (∀ t : ℝ, 0 ≤ t → t ≤ l → Q t) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ l + ε → Q t) →
      ∀ t : ℝ, 0 ≤ t → Q t) := by
  sorry

end OMA.S_mo_444125
