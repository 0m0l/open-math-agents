import Mathlib

/-!
# Weil–Petersson noncompleteness path, collar integrals, and duality inequality

Source: https://mathoverflow.net/q/260689 (question body and comment:
Wolpert's Beltrami path `((t - 1)/(t + 1)) (φ̄ / |φ|)` for `t ≥ 1`, tangent
vector scale `1 / (2 t)`, Weil–Petersson norm duality
`‖μ‖_t = sup_φ |[μ, φ]| / ‖φ‖_t`, and Poincaré-type collar metrics on annuli).

Formalized results:
1. Beltrami path coefficient `β(t) = (t - 1) / (t + 1)` on `[1, ∞)`:
   `β(1) = 0`, `0 ≤ β(t) < 1` (stays strictly inside the Beltrami unit ball),
   strict monotonicity on `[1, ∞)`, exact derivative `β'(t) = 2 / (t + 1)²`,
   and `lim_{t → +∞} β(t) = 1` (approaching the boundary of Teichmüller space).
2. Finite-length vs divergent improper integrals underlying Wolpert's
   noncompleteness proof:
   - `∫_1^R 1 / (2 t) dt = log R / 2` (diverges as `R → +∞` — naive `1/(2t)`
     bound alone does NOT give finite length!).
   - `∫_1^R t^{-3/2} dt = 2 (1 - R^{-1/2}) < 2` for all `R ≥ 1` (uniformly
     bounded, tending to `2` as `R → +∞`!).
   - Collar-metric integral `∫_a^b y^{-1} (log y)^{-2} dy = (log a)^{-1} - (log b)^{-1} < (log a)^{-1}`
     for all `1 < a ≤ b`!
3. Discrete Weil–Petersson duality / Cauchy–Schwarz bound:
   for any positive weights `w : Fin m → ℝ` (`w_i > 0`) and complex vectors
   `μ, φ : Fin m → ℂ`,
   `‖∑ w_i μ_i star(φ_i)‖² ≤ (∑ w_i ‖μ_i‖²) * (∑ w_i ‖φ_i‖²)`, and
   `‖∑ w_i μ_i star(φ_i)‖ / √(∑ w_i ‖φ_i‖²) ≤ √(∑ w_i ‖μ_i‖²)` when `φ ≠ 0`!

Not formalized: Wolpert's full proof of noncompleteness of the Weil–Petersson
metric on Teichmüller space `𝒯_g` via Jenkins–Strebel differentials.

Credit: @yhay81
-/

namespace OMA.S_mo_260689

/-- Wolpert's Beltrami path coefficient `(t - 1) / (t + 1)` for `t ≥ 1`. -/
noncomputable def wolpertPath (t : ℝ) : ℝ := (t - 1) / (t + 1)

/-- Properties of Wolpert's Beltrami coefficient `(t-1)/(t+1)`, exact integrals comparing `1/(2t)`, `t^{-3/2}`, and the collar density `y⁻¹ (log y)^{-2}`, and weighted Weil–Petersson Cauchy–Schwarz duality. -/
theorem main : (wolpertPath 1 = 0 ∧ (∀ t : ℝ, 1 ≤ t → 0 ≤ wolpertPath t ∧ wolpertPath t < 1) ∧ StrictMonoOn wolpertPath (Set.Ici 1) ∧ (∀ t : ℝ, 1 ≤ t → HasDerivAt wolpertPath (2 / (t + 1) ^ 2) t) ∧ Filter.Tendsto wolpertPath Filter.atTop (nhds 1)) ∧ (∀ R : ℝ, 1 ≤ R → (∫ t in (1 : ℝ)..R, 1 / (2 * t)) = Real.log R / 2 ∧ (∫ t in (1 : ℝ)..R, t ^ (-(3 / 2 : ℝ))) = 2 * (1 - R ^ (-(1 / 2 : ℝ))) ∧ (∫ t in (1 : ℝ)..R, t ^ (-(3 / 2 : ℝ))) < 2) ∧ (∀ a b : ℝ, 1 < a → a ≤ b → (∫ y in a..b, (y * (Real.log y) ^ 2)⁻¹) = (Real.log a)⁻¹ - (Real.log b)⁻¹ ∧ (∫ y in a..b, (y * (Real.log y) ^ 2)⁻¹) < (Real.log a)⁻¹) ∧ (∀ (m : ℕ) (w : Fin m → ℝ) (μ φ : Fin m → ℂ), (∀ i, 0 < w i) → ‖∑ i : Fin m, (w i : ℂ) * μ i * star (φ i)‖ ^ 2 ≤ (∑ i : Fin m, w i * ‖μ i‖ ^ 2) * (∑ i : Fin m, w i * ‖φ i‖ ^ 2) ∧ (φ ≠ 0 → ‖∑ i : Fin m, (w i : ℂ) * μ i * star (φ i)‖ / Real.sqrt (∑ i : Fin m, w i * ‖φ i‖ ^ 2) ≤ Real.sqrt (∑ i : Fin m, w i * ‖μ i‖ ^ 2))) := by sorry

end OMA.S_mo_260689
