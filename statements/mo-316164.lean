import Mathlib

/-!
# Horocycles in the upper half-plane have infinite hyperbolic length

Source: https://mathoverflow.net/questions/316164 (comment on the question, score 0).

Formalizes the concrete hyperbolic-geometry observation in the comment:
> "a horocycle has infinite hyperbolic length, which is different than just a circle drawn in
> the hyperbolic plane."

In the upper half-plane model `ℍ` with hyperbolic metric `ds = |dz| / Im z`:
1. For every horocycle at height `c > 0`, parametrized by `γ(t) = (t, c)` (`γ'(t) = 1`,
   `Im γ(t) = c`), the hyperbolic length of the segment `[-R, R]` is
   `∫ t in -R..R, ‖deriv γ t‖ / (γ t).im = 2 * R / c`, which tends to `+∞` as `R → +∞`
   (and for every `M : ℝ`, some finite segment has hyperbolic length `> M`).
2. For the horocycle centered at a finite boundary point `x₀ ∈ ℝ` of Euclidean radius `r > 0`,
   parametrized on `(0, 2π)` by `η(θ) = x₀ + r * sin θ + i * r * (1 - cos θ)`, we have
   `‖η'(θ)‖ = r`, `Im η(θ) = r * (1 - cos θ) > 0`, and for every `ε ∈ (0, π)`,
   `∫ θ in ε..(2 * π - ε), ‖η'(θ)‖ / (η θ).im = 2 * (cos (ε / 2) / sin (ε / 2))`,
   which diverges to `+∞` as `ε → 0⁺`.
3. By contrast, every Euclidean circle `ζ(θ) = z₀ + r * exp (i * θ)` (`r > 0`) in `ℂ` has
   finite Euclidean arc length `∫ θ in 0..(2 * π), ‖deriv ζ θ‖ = 2 * π * r`, and even any
   hyperbolic circle `c(θ)` lying in `{z : ℂ | y₀ ≤ z.im}` with `y₀ > 0` has finite hyperbolic
   length `∫ θ in 0..(2 * π), r / (c θ).im ≤ 2 * π * r / y₀`.

Notes on conventions:
- Hyperbolic arc length is computed via the Poincaré upper half-plane metric
  `∫ ‖deriv γ t‖ / (γ t).im` using Mathlib's `intervalIntegral` and `deriv`.
- This formalizes the comment remark on `mo-316164`; it does not formalize decorated
  Teichmüller spaces or `D_n` cluster coordinates.

Credit: @yhay81
-/

namespace OMA.S_mo_316164

open Complex Filter

theorem main :
    (∀ c : ℝ, 0 < c →
      let γ : ℝ → ℂ := fun t => (t : ℂ) + (c : ℂ) * I
      (∀ t : ℝ, 0 < (γ t).im) ∧
      (∀ R : ℝ, 0 ≤ R →
        (∫ t in (-R)..R, ‖deriv γ t‖ / (γ t).im) = 2 * R / c) ∧
      Tendsto (fun R : ℝ => ∫ t in (-R)..R, ‖deriv γ t‖ / (γ t).im) atTop atTop) ∧
    (∀ (x₀ r : ℝ), 0 < r →
      let η : ℝ → ℂ := fun θ => (x₀ : ℂ) + (r : ℂ) * Real.sin θ + (r * (1 - Real.cos θ) : ℂ) * I
      (∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → 0 < (η θ).im ∧ ‖η θ - ((x₀ : ℂ) + (r : ℂ) * I)‖ = r) ∧
      (∀ ε : ℝ, 0 < ε → ε < Real.pi →
        (∫ θ in ε..(2 * Real.pi - ε), ‖deriv η θ‖ / (η θ).im) =
          2 * (Real.cos (ε / 2) / Real.sin (ε / 2))) ∧
      Tendsto (fun ε : ℝ => ∫ θ in ε..(2 * Real.pi - ε), ‖deriv η θ‖ / (η θ).im)
        (nhdsWithin 0 (Set.Ioi 0)) atTop) ∧
    (∀ (z₀ : ℂ) (r : ℝ), 0 < r →
      let ζ : ℝ → ℂ := fun θ => z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv ζ θ‖) = 2 * Real.pi * r ∧
      (r < z₀.im →
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv ζ θ‖ / (ζ θ).im) ≤
          2 * Real.pi * r / (z₀.im - r))) := by
  sorry

end OMA.S_mo_316164
