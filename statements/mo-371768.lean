import Mathlib

/-!
Source: https://mathoverflow.net/questions/371768

This formalizes the Hardy-space implication the question explicitly
gives as the dual version: the Riesz potential of order one half maps
the real Hardy space H¹ on the line into Lorentz L²,¹.

The Hardy space uses its atomic definition by absolutely summable
coefficients of mean-zero atoms, each supported on an interval and
bounded by the reciprocal of that interval's length. The Riesz
potential is the integral with kernel the inverse square root of
distance, omitting an irrelevant constant. The kernel is assigned
zero at the diagonal, a Lebesgue null set. The statement also asserts
that the defining integral is absolutely convergent almost everywhere.
The Lorentz condition uses the standard maximal-average rearrangement
norm, integrating the supremum of the absolute integral over sets of
measure at most t against t to the power minus three halves.

The MathOverflow reply considers the unrenormalized inverse applied to
a weak L² function, and does not settle the Hardy-space implication.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_371768

open MeasureTheory Set Filter
open scoped ENNReal

structure Atom where
  f : ℝ → ℝ
  center : ℝ
  radius : ℝ
  radius_pos : 0 < radius
  measurable : Measurable f
  zero_outside : ∀ x, x ∉ Icc (center - radius) (center + radius) → f x = 0
  bound : ∀ x, ‖f x‖ ≤ (2 * radius)⁻¹
  mean_zero : ∫ x, f x = 0

def HardyOne (u : ℝ → ℝ) : Prop :=
  Measurable u ∧ ∃ (a : ℕ → Atom) (c : ℕ → ℝ),
    Summable (fun n => ‖c n‖) ∧
      ∀ᵐ x ∂volume, Summable (fun n => c n * (a n).f x) ∧ u x = ∑' n, c n * (a n).f x

noncomputable def kernel (x : ℝ) : ℝ := (Real.sqrt |x|)⁻¹

noncomputable def riesz (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, kernel (x - y) * u y

noncomputable def profile (u : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (E : Set ℝ) (_ : MeasurableSet E) (_ : volume E ≤ ENNReal.ofReal t),
    ∫⁻ x in E, ‖u x‖ₑ

def LorentzTwoOne (u : ℝ → ℝ) : Prop :=
  AEMeasurable u volume ∧
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(3 / 2) : ℝ)) * profile u t) < ∞

theorem main :
    ∀ u : ℝ → ℝ, HardyOne u →
      (∀ᵐ x ∂volume, Integrable (fun y => kernel (x - y) * u y)) ∧ LorentzTwoOne (riesz u) := by
  sorry

end OMA.S_mo_371768
