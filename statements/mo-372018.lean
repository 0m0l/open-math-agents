import Mathlib

/-!
# Brownian translation in the wave Strichartz counterexample

Source: https://mathoverflow.net/questions/372018 (J. Mayol)
Credit: @samuelkahessay

The question asks why translate by t e₃ + βₜ e₁. Following the cancellation
explanation in Terence Tao's comments, we quantify both effects in angular
frequency coordinates. Translation by t e₃ leaves the phase |ξ| - ξ₃.
At a positive time lag t the transverse Brownian increment has law N(0,t).
Averaging the remaining phase over that law gives a positive real part
after lag integration, with logarithmic growth across transverse scales.
Without the random shift, the same integral stays bounded uniformly
in both the lower frequency cutoff and an exponential lag regulator ε.
The coordinates (r, ar, z) have Jacobian r for r > 0.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_372018

abbrev Space := ℝ × ℝ × ℝ

noncomputable def radius (ξ : Space) : ℝ :=
  Real.sqrt (ξ.1 ^ 2 + ξ.2.1 ^ 2 + ξ.2.2 ^ 2)

noncomputable def transform (ψ : Space → ℂ) (ξ : Space) : ℂ :=
  ∫ x : Space, Complex.exp (-(x.1 * ξ.1 + x.2.1 * ξ.2.1 + x.2.2 * ξ.2.2 : ℝ) *
    Complex.I) * ψ x

noncomputable def phase (ξ : Space) (t b : ℝ) : ℂ :=
  Complex.exp (((t * (radius ξ - ξ.2.2) - b * ξ.1 : ℝ) : ℂ) * Complex.I)

noncomputable def kernel (ξ : Space) : ℝ :=
  (∫ t : ℝ in Set.Ioi 0, ∫ b : ℝ, phase ξ t b ∂gaussianReal 0 t.toNNReal).re

noncomputable def deterministic (ε : ℝ) (ξ : Space) : ℝ :=
  (∫ t : ℝ in Set.Ioi 0, Complex.exp (-(ε : ℂ) * t) * phase ξ t 0).re

theorem main :
    (∀ (ψ : Space → ℂ) (ξ : Space) (t b : ℝ),
      Complex.exp ((t * radius ξ : ℝ) * Complex.I) *
        transform (fun x => ψ (x - (b, 0, t))) ξ = phase ξ t b * transform ψ ξ) ∧
    (∀ ξ : Space, ξ.1 ≠ 0 →
      kernel ξ = (ξ.1 ^ 2 / 2) / ((ξ.1 ^ 2 / 2) ^ 2 + (radius ξ - ξ.2.2) ^ 2)) ∧
    (∀ a z δ : ℝ, |a| ≤ 1 → 1 ≤ z → 0 < δ → δ ≤ 1 →
      (2 / 5) * Real.log (1 / δ) ≤ ∫ r in δ..1, r * kernel (r, a * r, z)) ∧
    (∀ a z δ ε : ℝ, |a| ≤ 1 → 1 ≤ z → 0 < δ → δ ≤ 1 → 0 < ε →
      (∫ r in δ..1, r * deterministic ε (r, a * r, z)) ≤ 2 * z + 1) := by
  sorry

end OMA.S_mo_372018
