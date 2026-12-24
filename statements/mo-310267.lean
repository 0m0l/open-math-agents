import Mathlib

/-!
# Critical Hole Radii, Strange-Term Capacities, and `W^{1,p}` Blow-Up in Perforated Domains

Source: https://mathoverflow.net/q/310267 (the Cioranescu–Murat critical hole radii
`a_ε = exp(-C₀ / ε²)` for `d = 2` and `a_ε = C₀ ε^{d/(d-2)}` for `d > 2` in the question
body, and comment `[0]` stating that the `W^{1,p}` norm blows up for all `p > 2`).

We formalize the exact radial cell-capacity analysis on an annulus `B_R \ B_a`
(`0 < a < R`, with `R = ε` and critical hole radius `a = a_ε`):
1. **Dimension `d = 2`:**
   - The radial profile `w(r) = log(r / a) / log(R / a)` satisfies `w(a) = 0`, `w(R) = 1`,
     the radial harmonic ODE `w''(r) + w'(r) / r = 0` on `(0, ∞)`, and exact Dirichlet
     energy `2π ∫_a^R (w'(r))² r dr = 2π / log(R / a)`.
   - At the critical radius `a_ε = exp(-C₀ / ε²)` (`C₀ > 0`) and `R = ε`, the rescaled
     capacity per cell converges to the Cioranescu–Murat strange-term coefficient:
     `ε^{-2} (2π / log(ε / a_ε)) → 2π / C₀` as `ε → 0⁺`.
   - For every `p > 2`, the rescaled radial `p`-energy satisfies the exact formula
     `ε^{-2} ∫_{a_ε}^ε (w_ε'(r))^p r dr = ε^{-2} (log(ε / a_ε))^{-p} (a_ε^{2-p} - ε^{2-p}) / (p - 2)`
     and tends to `+∞` as `ε → 0⁺`.
2. **Dimensions `d ≥ 3`:**
   - The radial profile `w(r) = (a^{2-d} - r^{2-d}) / (a^{2-d} - R^{2-d})` satisfies
     `w(a) = 0`, `w(R) = 1`, the radial harmonic ODE `w''(r) + ((d - 1) / r) w'(r) = 0`
     on `(0, ∞)`, and exact Dirichlet energy
     `∫_a^R (w'(r))² r^{d-1} dr = (d - 2) / (a^{2-d} - R^{2-d})`.
   - At the critical radius `a_ε = C₀ ε^{d/(d-2)}` (`C₀ > 0`) and `R = ε`, the rescaled
     capacity per cell converges to `(d - 2) C₀^{d-2}` as `ε → 0⁺` (the strange-term
     coefficient up to the unit-sphere area `ω_d`).
   - For every `p > 2`, the rescaled radial `p`-energy satisfies the exact closed form
     and tends to `+∞` as `ε → 0⁺` (rate `ε^{-d(p-2)/(d-2)}`).

Not stated here: weak convergence `u_ε ⇀ u` in `H¹₀(Ω)` to `-Δ u + μ u = f`, the
random/Anderson-localization case, or lower bounds over arbitrary non-radial `W^{1,p}`
competitors on the full perforated domain `Ω_ε`.

Credit: @yhay81
-/

namespace OMA.S_mo_310267

theorem main :
    (∀ (a R : ℝ), 0 < a → a < R →
      let w : ℝ → ℝ := fun r => Real.log (r / a) / Real.log (R / a)
      w a = 0 ∧ w R = 1 ∧
      (∀ r : ℝ, 0 < r → deriv (deriv w) r + deriv w r / r = 0) ∧
      2 * Real.pi * (∫ r in a..R, (deriv w r) ^ 2 * r) = 2 * Real.pi / Real.log (R / a)) ∧
    (∀ (C0 : ℝ), 0 < C0 →
      Filter.Tendsto
        (fun eps : ℝ => eps ^ (-2 : ℤ) * (2 * Real.pi / Real.log (eps / Real.exp (-C0 / eps ^ 2))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi / C0))) ∧
    (∀ (C0 p : ℝ), 0 < C0 → 2 < p →
      (∀ (a R : ℝ), 0 < a → a < R →
        let w : ℝ → ℝ := fun r => Real.log (r / a) / Real.log (R / a)
        (∫ r in a..R, (deriv w r) ^ p * r) =
          (Real.log (R / a)) ^ (-p) * ((a ^ (2 - p) - R ^ (2 - p)) / (p - 2))) ∧
      Filter.Tendsto
        (fun eps : ℝ =>
          let a := Real.exp (-C0 / eps ^ 2)
          let w : ℝ → ℝ := fun r => Real.log (r / a) / Real.log (eps / a)
          eps ^ (-2 : ℤ) * ∫ r in a..eps, (deriv w r) ^ p * r)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧
    (∀ (d : ℕ) (a R : ℝ), 3 ≤ d → 0 < a → a < R →
      let w : ℝ → ℝ := fun r => (a ^ (2 - (d : ℤ)) - r ^ (2 - (d : ℤ))) /
        (a ^ (2 - (d : ℤ)) - R ^ (2 - (d : ℤ)))
      w a = 0 ∧ w R = 1 ∧
      (∀ r : ℝ, 0 < r → deriv (deriv w) r + ((d : ℝ) - 1) / r * deriv w r = 0) ∧
      (∫ r in a..R, (deriv w r) ^ 2 * r ^ (d - 1)) =
        ((d : ℝ) - 2) / (a ^ (2 - (d : ℤ)) - R ^ (2 - (d : ℤ)))) ∧
    (∀ (d : ℕ) (C0 : ℝ), 3 ≤ d → 0 < C0 →
      Filter.Tendsto
        (fun eps : ℝ =>
          let a := C0 * eps ^ ((d : ℝ) / ((d : ℝ) - 2))
          eps ^ (-(d : ℤ)) * (((d : ℝ) - 2) / (a ^ (2 - (d : ℤ)) - eps ^ (2 - (d : ℤ)))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (((d : ℝ) - 2) * C0 ^ (d - 2)))) ∧
    (∀ (d : ℕ) (C0 p : ℝ), 3 ≤ d → 0 < C0 → 2 < p →
      (∀ (a R : ℝ), 0 < a → a < R →
        let w : ℝ → ℝ := fun r => (a ^ (2 - (d : ℤ)) - r ^ (2 - (d : ℤ))) /
          (a ^ (2 - (d : ℤ)) - R ^ (2 - (d : ℤ)))
        (∫ r in a..R, (deriv w r) ^ p * r ^ (d - 1)) =
          (((d : ℝ) - 2) / (a ^ (2 - (d : ℤ)) - R ^ (2 - (d : ℤ)))) ^ p *
            ((a ^ ((d : ℝ) - p * ((d : ℝ) - 1)) - R ^ ((d : ℝ) - p * ((d : ℝ) - 1))) /
              (p * ((d : ℝ) - 1) - (d : ℝ)))) ∧
      Filter.Tendsto
        (fun eps : ℝ =>
          let a := C0 * eps ^ ((d : ℝ) / ((d : ℝ) - 2))
          let w : ℝ → ℝ := fun r => (a ^ (2 - (d : ℤ)) - r ^ (2 - (d : ℤ))) /
            (a ^ (2 - (d : ℤ)) - eps ^ (2 - (d : ℤ)))
          eps ^ (-(d : ℤ)) * ∫ r in a..eps, (deriv w r) ^ p * r ^ (d - 1))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) := by
  sorry

end OMA.S_mo_310267
