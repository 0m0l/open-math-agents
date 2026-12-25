import Mathlib

/-!
# Convexity of hyperbolic geodesic length along elementary earthquake paths

Source: https://mathoverflow.net/questions/245487 (question body: Kerckhoff's
convexity of geodesic length functions along earthquake paths and Wolpert's
convexity along Weil–Petersson geodesics, asking about surfaces with boundary
and punctures).

Formalized results (exact calculus of the hyperbolic cosine-length function
`ℓ(t) = 2 arcosh(f(t))` along elementary Fenchel–Nielsen twist / earthquake
paths):
1. General convexity criterion for `ℓ(t) = 2 arcosh(f(t))`:
   if `f` is `C²` with `f(t) > 1`, then:
   - `ℓ'(t) = 2 f'(t) / √(f(t)² - 1)`,
   - `ℓ''(t) = 2 (f''(t) (f(t)² - 1) - f(t) (f'(t))²) / (f(t)² - 1)^{3/2}`,
   - hence `ℓ''(t) ≥ 0` iff `f''(t) (f(t)² - 1) ≥ f(t) (f'(t))²`, and strictly
     `ℓ''(t) > 0` whenever that inequality is strict!
2. Elementary earthquake / Fenchel–Nielsen twist path
   `f(t) = A cosh(t - t₀)` with `A > 1`:
   - satisfies `f(t) ≥ A > 1`, `f''(t) = f(t)`, and `(f'(t))² = f(t)² - A²`,
   - gives the exact closed-form second derivative
     `ℓ''(t) = 2 (A² - 1) f(t) / (f(t)² - 1)^{3/2} > 0` for ALL `t : ℝ`!
   - hence `ℓ(t) = 2 arcosh(A cosh(t - t₀))` is strictly convex on all of `ℝ`
     (with unique global minimum `2 arcosh(A)` at `t = t₀`!).
3. Sum of finitely many crossing arcs (elementary Kerckhoff convexity):
   if `L(t) = ∑_{i=1}^m 2 arcosh(A_i cosh(t - t_i))` with `A_i > 1` and `m ≥ 1`,
   then `L''(t) > 0` for all `t : ℝ`!

Not formalized: global Kerckhoff earthquake convexity and Wolpert Weil–Petersson
convexity on Teichmüller spaces of general surfaces with boundary and punctures.

Credit: @yhay81
-/

namespace OMA.S_mo_245487

/-- Hyperbolic geodesic length `ℓ(t) = 2 arcosh(f(t))` from a half-trace function `f(t) > 1`. -/
noncomputable def hypLen (f : ℝ → ℝ) (t : ℝ) : ℝ := 2 * Real.arcosh (f t)

/-- Elementary earthquake half-trace `f(t) = A cosh(t - t₀)` with `A > 1`. -/
noncomputable def eqTrace (A t₀ t : ℝ) : ℝ := A * Real.cosh (t - t₀)

/-- First and second derivative formulas for `2 arcosh(f(t))`, exact strict convexity formula `ℓ''(t) = 2 (A² - 1) f(t) / (f(t)² - 1)^{3/2} > 0` for elementary earthquake paths, unique minimum at `t₀`, and strict convexity of finite sums of crossing arcs. -/
theorem main : (∀ (f : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 f t → 1 < f t → deriv (hypLen f) t = 2 * deriv f t / Real.sqrt ((f t) ^ 2 - 1) ∧ deriv (deriv (hypLen f)) t = 2 * (deriv (deriv f) t * ((f t) ^ 2 - 1) - f t * (deriv f t) ^ 2) / ((f t) ^ 2 - 1) ^ ((3 : ℝ) / 2) ∧ (0 < deriv (deriv f) t * ((f t) ^ 2 - 1) - f t * (deriv f t) ^ 2 → 0 < deriv (deriv (hypLen f)) t)) ∧ (∀ (A t₀ t : ℝ), 1 < A → 1 < eqTrace A t₀ t ∧ deriv (deriv (hypLen (eqTrace A t₀))) t = 2 * (A ^ 2 - 1) * eqTrace A t₀ t / ((eqTrace A t₀ t) ^ 2 - 1) ^ ((3 : ℝ) / 2) ∧ 0 < deriv (deriv (hypLen (eqTrace A t₀))) t ∧ hypLen (eqTrace A t₀) t₀ ≤ hypLen (eqTrace A t₀) t ∧ (hypLen (eqTrace A t₀) t = hypLen (eqTrace A t₀) t₀ ↔ t = t₀)) ∧ (∀ (m : ℕ) (A t₀ : Fin m → ℝ) (t : ℝ), 0 < m → (∀ i, 1 < A i) → 0 < deriv (deriv (fun s => ∑ i : Fin m, hypLen (eqTrace (A i) (t₀ i)) s)) t) := by sorry

end OMA.S_mo_245487
