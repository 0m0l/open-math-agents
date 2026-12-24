import Mathlib

/-!
# Equal-area catenoid and two-disc Plateau solutions (Goldschmidt ratio)

Source: https://mathoverflow.net/q/403106 (comment [0] noting non-uniqueness of least-area
surfaces spanned by two coaxial circles, where the catenoid and two-disc solutions have the
same area).

For two coaxial circles `{x² + y² = R², z = ±h}` in `ℝ³` with `R > 0`, `h > 0`:
- Two flat discs of radius `R` have total surface area `2π R²`.
- A catenoid `r(z) = c cosh(z / c)` (`c > 0`, `z ∈ [-h, h]`) spans the two circles iff
  `c cosh(h / c) = R`, satisfies the minimal-surface (Euler–Lagrange) ODE
  `r(z) * r''(z) = 1 + (r'(z))²` everywhere, and has surface area
  `∫ z in (-h)..h, 2π * r(z) * √(1 + (r'(z))²) = 2π * R² * (t / cosh² t + tanh t)`
  where `t = h / c`.

We state the complete exact classification via `g(t) = t / cosh t` and
`f(t) = t / cosh² t + tanh t` for `t > 0`:
1. There is a unique `t_max > 0` with `t_max * tanh t_max = 1` (the maximum of `g`, satisfying
   `t_max > 1` and `∀ t > 0, t ≠ t_max → g t < g t_max`).
2. There is a unique `t₀ > 0` with `f t₀ = 1` (the Goldschmidt parameter, satisfying
   `0 < t₀ < t_max`).
3. For every `R > 0`, setting `h₀ = R * g t₀` and `c₀ = R / cosh t₀`, the catenoid
   `r(z) = c₀ cosh(z / c₀)` spans the circles of radius `R` at `z = ±h₀`, satisfies the
   minimal-surface ODE `r * r'' = 1 + r'²`, and has exact surface area integral
   `∫ z in (-h₀)..h₀, 2π * r(z) * √(1 + (r'(z))²) = 2π * R²` (equal to the two discs).
4. Complete area comparison for all `R > 0`, `h > 0`:
   - If `0 < h < R * g t₀`, there exists a spanning catenoid with strictly smaller area
     than `2π * R²`.
   - If `h = R * g t₀`, there is a spanning catenoid of exact area `2π * R²`, and every
     other spanning catenoid has strictly larger area.
   - If `R * g t₀ < h ≤ R * g t_max`, every spanning catenoid has strictly larger area
     than `2π * R²`.
   - If `R * g t_max < h`, no catenoid `r(z) = c cosh(z / c)` (`c > 0`) spans the circles.

What is not stated: the global area-minimizing property among all integral currents or
general surfaces (only comparing catenoids against the two flat discs), generic uniqueness
of Plateau solutions, or the higher-dimensional / disconnected-boundary perturbation
construction in the rest of comment [0].

Credit: @yhay81
-/

namespace OMA.S_mo_403106

theorem main :
    let g : ℝ → ℝ := fun t => t / Real.cosh t
    let f : ℝ → ℝ := fun t => t / (Real.cosh t) ^ 2 + Real.tanh t
    let catArea : ℝ → ℝ → ℝ :=
      fun c h => ∫ z in (-h)..h,
        2 * Real.pi * (c * Real.cosh (z / c)) *
          Real.sqrt (1 + (deriv (fun w => c * Real.cosh (w / c)) z) ^ 2)
    -- 1. Minimal-surface ODE for every catenoid r(z) = c cosh(z / c).
    (∀ c : ℝ, c ≠ 0 → ∀ z : ℝ,
      let r : ℝ → ℝ := fun w => c * Real.cosh (w / c)
      r z * deriv (deriv r) z = 1 + (deriv r z) ^ 2) ∧
    -- 2. Exact surface area formula for every catenoid.
    (∀ c h : ℝ, 0 < c → 0 < h →
      catArea c h = 2 * Real.pi * (c * Real.cosh (h / c)) ^ 2 * f (h / c)) ∧
    -- 3. Unique critical point t_max > 1 maximizing g(t) = t / cosh t on (0, ∞),
    --    and unique Goldschmidt parameter t₀ ∈ (0, t_max) with f(t₀) = 1.
    ∃ (t_max t₀ : ℝ),
      1 < t_max ∧
      t_max * Real.tanh t_max = 1 ∧
      (∀ t : ℝ, 0 < t → t ≠ t_max → g t < g t_max) ∧
      0 < t₀ ∧ t₀ < t_max ∧
      f t₀ = 1 ∧
      (∀ t : ℝ, 0 < t → f t = 1 → t = t₀) ∧
      -- 4. Complete classification for all R > 0, h > 0.
      (∀ R : ℝ, 0 < R →
        let h₀ := R * g t₀
        let c₀ := R / Real.cosh t₀
        0 < h₀ ∧ 0 < c₀ ∧
        c₀ * Real.cosh (h₀ / c₀) = R ∧
        catArea c₀ h₀ = 2 * Real.pi * R ^ 2 ∧
        (∀ c : ℝ, 0 < c → c ≠ c₀ → c * Real.cosh (h₀ / c) = R →
          2 * Real.pi * R ^ 2 < catArea c h₀) ∧
        (∀ h : ℝ, 0 < h → h < h₀ →
          ∃ c : ℝ, 0 < c ∧ c * Real.cosh (h / c) = R ∧
            catArea c h < 2 * Real.pi * R ^ 2) ∧
        (∀ h : ℝ, h₀ < h → h ≤ R * g t_max →
          ∀ c : ℝ, 0 < c → c * Real.cosh (h / c) = R →
            2 * Real.pi * R ^ 2 < catArea c h) ∧
        (∀ h : ℝ, R * g t_max < h →
          ¬ ∃ c : ℝ, 0 < c ∧ c * Real.cosh (h / c) = R)) := by
  sorry

end OMA.S_mo_403106
