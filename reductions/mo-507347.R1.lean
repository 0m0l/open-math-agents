import OMAStatements.S_mo_507347
import Mathlib

/-!
# Reduction of MathOverflow 507347 (Positivity of the continuation of a Hermite-moment series)

This reduction splits `OMA.S_mo_507347.main` into two independent hypotheses at the explicit
small-argument threshold `t = (1 / 5)^k * √((2k)!)`:

* `H1` (Analytic continuation + small-`t` positivity): for every `k ≥ 3`, there exists a
  real-analytic function `F : ℝ → ℝ` on `[0, ∞)` agreeing with the Hermite-moment power series
  `1 + 2k ∑' n, OMA.S_mo_507347.term k n t` at every `t ≥ 0` where the series converges, and
  satisfying `0 ≤ F t` on `[0, (1 / 5)^k * √((2k)!)]`.
* `H2` (Large-`t` positivity of the unique continuation): for every `k ≥ 3` and every `F : ℝ → ℝ`
  that is real-analytic on `[0, ∞)` and agrees with `1 + 2k ∑' n, OMA.S_mo_507347.term k n t`
  whenever the series is summable, `0 ≤ F t` holds for all `t ≥ (1 / 5)^k * √((2k)!)`.

Since the real-analytic continuation of the series to `[0, ∞)` is unique by the identity theorem,
`H2` asserts precisely that this unique continuation remains nonnegative on the large-`t` regime
`t ≥ (1 / 5)^k * √((2k)!)`.
-/

namespace OMA.R_mo_507347_R1

open OMA.S_mo_507347

/-- Existence of a real-analytic continuation `F` on `[0, ∞)` agreeing with the Hermite-moment
series wherever summable, together with nonnegativity on `[0, (1 / 5)^k * √((2k)!)]`. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → Summable (fun n => OMA.S_mo_507347.term k n t) →
        F t = 1 + 2 * (k : ℝ) * ∑' n, OMA.S_mo_507347.term k n t) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ (1 / 5 : ℝ) ^ k * Real.sqrt ((2 * k).factorial : ℝ) → 0 ≤ F t

/-- Nonnegativity of any real-analytic continuation `F` on `[0, ∞)` agreeing with the
Hermite-moment series wherever summable, in the large-`t` regime
`t ≥ (1 / 5)^k * √((2k)!)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ F : ℝ → ℝ,
    AnalyticOnNhd ℝ F (Set.Ici 0) →
    (∀ t : ℝ, 0 ≤ t → Summable (fun n => OMA.S_mo_507347.term k n t) →
      F t = 1 + 2 * (k : ℝ) * ∑' n, OMA.S_mo_507347.term k n t) →
    ∀ t : ℝ, (1 / 5 : ℝ) ^ k * Real.sqrt ((2 * k).factorial : ℝ) ≤ t → 0 ≤ F t

theorem main : H1 → H2 → type_of% @OMA.S_mo_507347.main := by
  intro h1 h2 k hk
  rcases h1 k hk with ⟨F, hFan, hFeq, hFsmall⟩
  refine ⟨F, hFan, hFeq, fun t ht => ?_⟩
  rcases le_total t ((1 / 5 : ℝ) ^ k * Real.sqrt ((2 * k).factorial : ℝ)) with hle | hge
  · exact hFsmall t ht hle
  · exact h2 k hk F hFan hFeq t hge

end OMA.R_mo_507347_R1
