import Mathlib

/-!
# Negative plurisubharmonic functions with finite value at the origin

Source: https://mathoverflow.net/questions/291283

The openness theorem (Berndtsson, Guan–Zhou) states that if `φ` is a negative plurisubharmonic
function on the unit ball `B(0, 1) ⊂ ℂⁿ` with `∫_{B(0, 1)} e^{-φ} < ∞`, then there exist `p > 1`
and `r > 0` such that `∫_{B(0, r)} e^{-p φ} < ∞`.

The MathOverflow question asks whether this theorem is trivial when `φ(0) ≠ -∞` (e.g., `φ(0) = -1`),
under the intuition that `φ` would then be bounded below near `0`. The answer is **no**: even in
dimension `n = 1` (the open unit disc `B(0, 1) ⊂ ℂ`), there exists a negative subharmonic function
`φ` on `B(0, 1)` with `φ(0) = -1` and `∫_{B(0, 1)} e^{-φ} < ∞` that is unbounded below on every
neighborhood `B(0, r)` of `0` (in fact, `φ` takes the value `-∞` on a sequence converging to `0`).

Formally, writing `u = -φ : ℂ → ℝ≥0∞` (so `φ` is negative, upper semicontinuous, and satisfies the
sub-mean-value inequality iff `u` is positive, lower semicontinuous, and satisfies the
super-mean-value inequality), we assert the existence of such a function `u` with `u 0 = 1`,
finite integral of `e^u` on `B(0, 1)`, and `u z = ∞` at points arbitrarily close to `0`.
-/

namespace OMA.S_mo_291283

open MeasureTheory Metric ENNReal

/-- Extended exponential `x ↦ e^x` on `ℝ≥0∞`, sending `⊤` to `⊤`. -/
noncomputable def ennExp (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (Real.exp x.toReal)

theorem main :
    ∃ u : ℂ → ℝ≥0∞,
      (∀ z ∈ ball (0 : ℂ) 1, 0 < u z) ∧
      LowerSemicontinuousOn u (ball (0 : ℂ) 1) ∧
      (∀ c : ℂ, ∀ R : ℝ, 0 < R → closedBall c R ⊆ ball (0 : ℂ) 1 →
        (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), u (circleMap c R θ)) /
          ENNReal.ofReal (2 * Real.pi) ≤ u c) ∧
      u 0 = 1 ∧
      (∫⁻ z in ball (0 : ℂ) 1, ennExp (u z)) < ⊤ ∧
      (∀ r : ℝ, 0 < r → ∃ z ∈ ball (0 : ℂ) r, u z = ⊤) := by
  sorry

end OMA.S_mo_291283
