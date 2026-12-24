import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# What's the essential definition of resonance of Schrodinger operator?

Source: https://mathoverflow.net/questions/352929
Credit: @yhay81

The question asks about the essential definition of a zero-energy resonance of a
Schrödinger operator `H = -Δ + V` on `ℝ^3`, quoting Rodnianski & Schlag's definition:
a solution `ψ` of `H ψ = 0` such that `ψ ∉ L^2(ℝ^3)` while
`(1 + |x|^2)^{-σ/2} ψ(x) ∈ L^2(ℝ^3)` for every `σ > 1/2`.

We formalize and verify the canonical 3D zero-resonance example:
`ψ(r) = (1 + r^2)^{-1/2}` with potential `V(r) = -3 (1 + r^2)^{-2}`:
1. **Pointwise PDE solution:** For every `r > 0`, `ψ` satisfies the 3D radial
   zero-energy Schrödinger equation `-(ψ''(r) + (2 / r) * ψ'(r)) + V(r) * ψ(r) = 0`.
2. **Exact Rodnianski-Schlag weighted-`L^2` threshold:** In 3D spherical coordinates
   (with radial weight `r^2`), the weighted function `(1 + r^2)^{-σ/2} ψ(r)` is
   square-integrable on `(0, ∞)` if and only if `σ > 1/2`. In particular, `ψ ∉ L^2(ℝ^3)`
   (taking `σ = 0`), while `(1 + r^2)^{-σ/2} ψ ∈ L^2(ℝ^3)` for every `σ > 1/2`.
-/

namespace OMA.S_mo_352929

open MeasureTheory

/-- Canonical 3D radial zero-resonance profile `ψ(r) = (1 + r^2)^{-1/2}`. -/
noncomputable def resonanceProfile (r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-(1 / 2 : ℝ))

/-- Canonical 3D radial potential `V(r) = -3 * (1 + r^2)^{-2}` supporting a zero resonance. -/
noncomputable def resonancePotential (r : ℝ) : ℝ :=
  -3 * (1 + r ^ 2) ^ (-(2 : ℝ))

theorem main :
    (∀ r : ℝ, 0 < r →
      -(deriv (deriv resonanceProfile) r + (2 / r) * deriv resonanceProfile r) +
        resonancePotential r * resonanceProfile r = 0) ∧
    (∀ σ : ℝ,
      IntegrableOn
        (fun r : ℝ => r ^ 2 * ((1 + r ^ 2) ^ (-σ / 2) * resonanceProfile r) ^ 2)
        (Set.Ioi (0 : ℝ)) ↔ 1 / 2 < σ) ∧
    ¬ IntegrableOn (fun r : ℝ => r ^ 2 * (resonanceProfile r) ^ 2) (Set.Ioi (0 : ℝ)) := by
  sorry

end OMA.S_mo_352929
