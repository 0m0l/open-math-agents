import Mathlib

/-!
# Pseudo-Anosov dilatation, hyperbolic `SL(2, ℤ)` entropy, and punctured Euler characteristic

Source: https://mathoverflow.net/q/287909 (question body: surface `S_{g,n}` with
`2 - 2g - n < 0`, pseudo-Anosov mapping class `f` with dilatation `λ_f > 1`, and
`log λ_f` as Teichmüller length and minimum topological entropy).

Formalized results:
1. Exact dilatation `λ` and spectral radius of any hyperbolic matrix
   `A ∈ SL(2, ℤ)` with `tr(A) > 2` (linear Anosov torus models, e.g. Arnold's
   cat map `[![2, 1], ![1, 1]]`):
   - `λ = (t + √(t² - 4)) / 2 > 1` and `λ⁻¹ = (t - √(t² - 4)) / 2 ∈ (0, 1)`
     are the two exact real roots of the characteristic polynomial
     `X² - t X + 1 = 0` (`λ + λ⁻¹ = t`, `λ · λ⁻¹ = 1`).
   - Exact **topological entropy** `log λ > 0`, and asymptotic power growth
     `lim_{k → ∞} (1 / k) * log(λ^k) = log λ` and for any `c₁ > 0, c₂ ∈ ℝ`,
     `lim_{k → ∞} (1 / k) * log(c₁ λ^k + c₂ λ^{-k}) = log λ`!
   - **Concrete Arnold cat map** `A = ![![2, 1], ![1, 1]] ∈ SL(2, ℤ)`:
     `det A = 1`, `tr A = 3 > 2`, exact dilatation `λ = φ² = (3 + √5) / 2`,
     and exact relation `log λ = 2 log φ`!
2. Punctured-surface hyperbolic condition `χ(S_{g,n}) = 2 - 2g - n < 0`:
   exact classification into `g ≥ 2`, OR `(g = 1 ∧ n ≥ 1)`, OR `(g = 0 ∧ n ≥ 3)`,
   and exact positivity of the hyperbolic Gauss–Bonnet area `-2 π χ(S_{g,n}) > 0`!
3. Lower-bound monotonicity of dilatation under powers:
   for any `λ > 1` and `k ≥ 1`, `log(λ^k) = k * log λ ≥ log λ > 0`
   (matching the Teichmüller geodesic length scaling `L(f^k) = k L(f)`).

Not formalized: Thurston's classification theorem and FLP/Abikoff proofs that
`log λ_f` equals the Teichmüller length and minimal topological entropy on
general punctured surfaces `S_{g,n}`.

Credit: @yhay81
-/

namespace OMA.S_mo_287909

/-- Larger eigenvalue `(t + √(t² - 4)) / 2` of a hyperbolic `A ∈ SL(2, ℤ)` with trace `t > 2`. -/
noncomputable def hypDil (t : ℝ) : ℝ :=
  (t + Real.sqrt (t ^ 2 - 4)) / 2

/-- Arnold's cat map `[[2, 1], [1, 1]] ∈ SL(2, ℤ)`. -/
def catMap : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 1], ![1, 1]]

/-- Hyperbolic `SL(2, ℤ)` dilatation roots, asymptotic entropy limit `log λ`, Arnold's cat map `λ = φ²`, exact punctured-surface hyperbolic classification `2 - 2g - n < 0`, and power-scaling of `log λ`. -/
theorem main : (∀ t : ℝ, 2 < t → let lam := hypDil t; let mu := (t - Real.sqrt (t ^ 2 - 4)) / 2; 1 < lam ∧ 0 < mu ∧ mu < 1 ∧ lam * mu = 1 ∧ lam + mu = t ∧ lam ^ 2 - t * lam + 1 = 0 ∧ mu ^ 2 - t * mu + 1 = 0 ∧ 0 < Real.log lam) ∧ (∀ (t c₁ c₂ : ℝ), 2 < t → 0 < c₁ → Filter.Tendsto (fun k : ℕ => Real.log (c₁ * (hypDil t) ^ k + c₂ * (hypDil t)⁻¹ ^ k) / (k : ℝ)) Filter.atTop (nhds (Real.log (hypDil t)))) ∧ (catMap.det = 1 ∧ catMap.trace = 3 ∧ hypDil (catMap.trace : ℝ) = ((1 + Real.sqrt 5) / 2) ^ 2 ∧ Real.log (hypDil (catMap.trace : ℝ)) = 2 * Real.log ((1 + Real.sqrt 5) / 2)) ∧ (∀ g n : ℕ, (2 - 2 * (g : ℤ) - n < 0 ↔ 2 ≤ g ∨ (g = 1 ∧ 1 ≤ n) ∨ (g = 0 ∧ 3 ≤ n)) ∧ (2 - 2 * (g : ℤ) - n < 0 → 0 < -2 * Real.pi * (2 - 2 * (g : ℝ) - n))) ∧ (∀ (t : ℝ) (k : ℕ), 2 < t → 1 ≤ k → Real.log ((hypDil t) ^ k) = (k : ℝ) * Real.log (hypDil t) ∧ Real.log (hypDil t) ≤ Real.log ((hypDil t) ^ k)) := by sorry

end OMA.S_mo_287909
