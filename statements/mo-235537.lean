import Mathlib

/-!
# Willmore integrand in Riemannian 3-manifolds, Gauss equation, and conformal invariance

Source: https://mathoverflow.net/questions/235537 (question body and comment
`[3]`: Willmore functional for immersions of a surface `M²` into a general
Riemannian manifold `(M̄, ḡ)`, noting that in 3-manifolds it is the integral
of squared mean curvature minus Gauss curvature).

Formalized results (exact curvature and conformal geometry for surfaces in
arbitrary Riemannian 3-manifolds):
1. Umbilical-gap identity from the Gauss equation `K = K̄ + κ₁ κ₂` and mean
   curvature `H = (κ₁ + κ₂) / 2` (for ANY ambient sectional curvature `K̄ : ℝ`
   and principal curvatures `κ₁, κ₂ : ℝ`):
   - `H² - K + K̄ = ((κ₁ - κ₂) / 2)² ≥ 0`,
   - equality `H² - K + K̄ = 0 ↔ κ₁ = κ₂` (totally umbilical points).
   (Thus on a surface `M² → M̄³`, `∫ (H² - K + K̄) dA = ∫ ((κ₁ - κ₂)/2)² dA`
   is well-defined for ANY Riemannian 3-manifold without assuming constant
   ambient sectional curvature!)
2. Exact conformal invariance of the trace-free second fundamental form
   energy density under `ḡ ↦ λ² ḡ` (`λ > 0`):
   under conformal rescaling, principal curvatures shift as
   `κ_i' = λ⁻¹ κ_i + s` (for any normal-derivative shift `s : ℝ`) and the
   area element scales as `dA' = λ² dA`, giving:
   - exact pointwise invariance `((κ₁' - κ₂') / 2)² * (λ² * dA) = ((κ₁ - κ₂) / 2)² * dA`,
   - exact integrand invariance `(H'² - K' + K̄') * (λ² * dA) = (H² - K + K̄) * dA`.
3. Explicit minimal Clifford torus in `S³` (`K̄ = 1`, `κ₁ = 1, κ₂ = -1`,
   area `2π²`): `H = 0`, `K = 0`, `H² - K + K̄ = 1`, and Willmore energy `2π²`
   (matching the Willmore conjecture minimum `2π²`).
4. Explicit totally geodesic 2-sphere in `S³` (`K̄ = 1`, `κ₁ = κ₂ = 0`,
   area `4π`): `H = 0`, `K = 1`, `H² - K + K̄ = 0`, and Willmore energy `4π`
   for `∫ (H² + 1) dA` versus `0` for the trace-free energy.

Not formalized: global Willmore Euler–Lagrange PDE, existence of minimizers,
and higher-codimension Willmore functionals.

Credit: @yhay81
-/

namespace OMA.S_mo_235537

/-- Mean curvature `H = (κ₁ + κ₂) / 2` of a surface in a 3-manifold. -/
noncomputable def meanCurv (κ₁ κ₂ : ℝ) : ℝ := (κ₁ + κ₂) / 2

/-- Gauss curvature `K = K̄ + κ₁ κ₂` from the Gauss equation in a 3-manifold. -/
def gaussCurv (Kbar κ₁ κ₂ : ℝ) : ℝ := Kbar + κ₁ * κ₂

/-- Trace-free second fundamental form squared density `(κ₁ - κ₂)² / 4`. -/
noncomputable def traceFreeSq (κ₁ κ₂ : ℝ) : ℝ := ((κ₁ - κ₂) / 2) ^ 2

/-- Umbilical-gap identity `H² - K + K̄ = ((κ₁ - κ₂)/2)²`, exact conformal invariance under `ḡ ↦ λ² ḡ`, and Clifford torus / round sphere computations in `S³`. -/
theorem main : (∀ (Kbar κ₁ κ₂ : ℝ), (meanCurv κ₁ κ₂) ^ 2 - gaussCurv Kbar κ₁ κ₂ + Kbar = traceFreeSq κ₁ κ₂ ∧ 0 ≤ (meanCurv κ₁ κ₂) ^ 2 - gaussCurv Kbar κ₁ κ₂ + Kbar ∧ ((meanCurv κ₁ κ₂) ^ 2 - gaussCurv Kbar κ₁ κ₂ + Kbar = 0 ↔ κ₁ = κ₂)) ∧ (∀ (Kbar Kbar' κ₁ κ₂ lam s dA : ℝ), 0 < lam → let κ₁' := lam⁻¹ * κ₁ + s; let κ₂' := lam⁻¹ * κ₂ + s; traceFreeSq κ₁' κ₂' * (lam ^ 2 * dA) = traceFreeSq κ₁ κ₂ * dA ∧ ((meanCurv κ₁' κ₂') ^ 2 - gaussCurv Kbar' κ₁' κ₂' + Kbar') * (lam ^ 2 * dA) = ((meanCurv κ₁ κ₂) ^ 2 - gaussCurv Kbar κ₁ κ₂ + Kbar) * dA) ∧ (meanCurv 1 (-1) = 0 ∧ gaussCurv 1 1 (-1) = 0 ∧ ((meanCurv 1 (-1)) ^ 2 - gaussCurv 1 1 (-1) + 1) * (2 * Real.pi ^ 2) = 2 * Real.pi ^ 2) ∧ (meanCurv 0 0 = 0 ∧ gaussCurv 1 0 0 = 1 ∧ ((meanCurv 0 0) ^ 2 - gaussCurv 1 0 0 + 1) = 0 ∧ ((meanCurv 0 0) ^ 2 + 1) * (4 * Real.pi) = 4 * Real.pi) := by sorry

end OMA.S_mo_235537
