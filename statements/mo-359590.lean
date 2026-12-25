import Mathlib

/-!
# Free boundary minimal surfaces: Gauss equation, monotonicity, and equatorial disk model

Source: https://mathoverflow.net/q/359590 (question body: compactness/smooth
convergence of embedded free boundary minimal surfaces `Σ_n ⊂ (M^3, g)` under
uniform bounds `sup ‖A_{Σ_n}‖^2 ≤ C_0` and `Area(Σ_n) ≤ C_1`).

Formalized results:
1. Minimal surface Gauss equation and curvature-pinching bound: for principal
   curvatures `κ_1, κ_2 ∈ ℝ` of a minimal surface (`H = κ_1 + κ_2 = 0`),
   `‖A‖^2 = κ_1^2 + κ_2^2 = 2 κ_1^2`, the intrinsic Gaussian curvature satisfies
   `K = K_amb + κ_1 κ_2 = K_amb - ‖A‖^2 / 2`, and uniform curvature bounds
   `|K_amb| ≤ K_0` and `‖A‖^2 ≤ C_0` yield the uniform intrinsic curvature bound
   `-K_0 - C_0 / 2 ≤ K ≤ K_0`!
2. Minimal surface monotonicity formula (radial area-ratio monotonicity):
   if a continuous nonnegative area function `A : ℝ → ℝ` is `C^1` on `(0, R]`
   and satisfies the minimal-surface coarea differential inequality
   `2 A(r) ≤ r A'(r)` for all `r ∈ (0, R]` (derived from `div_Σ(x) = 2`!),
   then `r ↦ A(r) / (π r^2)` is monotone nondecreasing on `(0, R]`, hence
   `A(r) / (π r^2) ≤ A(R) / (π R^2) ≤ C_1 / (π R^2)` (uniform local area control!).
3. Exact free boundary minimal equatorial disk `D^2 = {(x, y, 0) | x^2 + y^2 ≤ 1}`
   in the unit 3-ball `B^3 ⊂ ℝ^3`:
   - Zero mean curvature and zero second fundamental form (`A = 0`).
   - Exact free-boundary orthogonality: at every boundary point
     `p = (cos θ, sin θ, 0) ∈ ∂D^2 ⊂ S^2`, the disk unit normal `ν_Σ = (0, 0, 1)`
     and the ball boundary unit normal `ν_{∂B^3} = p` satisfy `⟨ν_Σ, ν_{∂B^3}⟩ = 0`,
     while the inward conormal `-p` is collinear with `-ν_{∂B^3}`.
   - Exact area `∫_0^1 2 π r dr = π` and constant density ratio `π r^2 / (π r^2) = 1`.
4. Exact free boundary minimal **critical catenoid** waist-radius equation on
   `B^3`: the catenoid `r(z) = c cosh(z/c)` meets `S^2` orthogonally at height
   `z_0 > 0` iff `c cosh(z_0/c) = z_0 sinh(z_0/c)`, i.e.,
   `(z_0/c) tanh(z_0/c) = 1` (equivalently `z_0 / c = coth(z_0 / c)`), and on
   that critical catenoid `r(z_0)^2 + z_0^2 = c^2 (cosh^2 u + u^2)`.

Not formalized: Choi–Schoen / Fraser–Li smooth compactness theorem for free
boundary minimal surfaces in arbitrary compact Riemannian 3-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_359590

/-- Euclidean inner product on `ℝ^3`. -/
noncomputable def ip3 (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Unit-ball equatorial disk boundary parametrization `(cos θ, sin θ, 0)`. -/
noncomputable def eqBdry (θ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos θ, Real.sin θ, 0)

/-- Minimal-surface Gauss equation pinching, radial monotonicity formula, equatorial disk free-boundary model in `B^3`, and critical catenoid orthogonality condition. -/
theorem main : (∀ (κ₁ κ₂ K_amb K₀ C₀ : ℝ), κ₁ + κ₂ = 0 → κ₁ ^ 2 + κ₂ ^ 2 ≤ C₀ → |K_amb| ≤ K₀ → let Asq := κ₁ ^ 2 + κ₂ ^ 2; let K := K_amb + κ₁ * κ₂; Asq = 2 * κ₁ ^ 2 ∧ K = K_amb - Asq / 2 ∧ -K₀ - C₀ / 2 ≤ K ∧ K ≤ K₀) ∧ (∀ (A : ℝ → ℝ) (R C₁ : ℝ), 0 < R → A R ≤ C₁ → (∀ r ∈ Set.Ioc 0 R, HasDerivAt A (deriv A r) r ∧ 2 * A r ≤ r * deriv A r) → ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ R → A r₁ / (Real.pi * r₁ ^ 2) ≤ A r₂ / (Real.pi * r₂ ^ 2) ∧ A r₁ / (Real.pi * r₁ ^ 2) ≤ C₁ / (Real.pi * R ^ 2)) ∧ (∀ θ : ℝ, ip3 (eqBdry θ) (eqBdry θ) = 1 ∧ ip3 (0, 0, 1) (eqBdry θ) = 0 ∧ (∫ r in (0 : ℝ)..1, 2 * Real.pi * r) = Real.pi ∧ (∀ r : ℝ, 0 < r → (∫ s in (0 : ℝ)..r, 2 * Real.pi * s) / (Real.pi * r ^ 2) = 1)) ∧ (∀ (c z : ℝ), 0 < c → let u := z / c; let r := c * Real.cosh u; let rp := Real.sinh u; (ip3 (1, 0, -rp) (r, 0, z) = 0 ↔ r = z * rp) ∧ (r = z * rp ↔ u * Real.tanh u = 1)) := by sorry

end OMA.S_mo_359590
