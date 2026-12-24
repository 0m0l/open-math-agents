import Mathlib

/-!
# Quasi-Fuchsian Loxodromic Translation Length, Fuchsian Trace Formula, and Selberg Duality

Source: https://mathoverflow.net/questions/221867
(Question body: whether there is a link between the length spectrum of closed geodesics in a
quasi-Fuchsian 3-manifold `H^3 / Gamma` (`Gamma subset SL_2(C)`) and the Laplacian spectrum
restricted to its compact convex hull, recalling the finite-area hyperbolic surface case.)

What is formalized here (exact `SL_2(C)` loxodromic geometry, trace-length relation, and duality):
1. Diagonal loxodromic element `loxMat lam = diag(lam, lam^{-1}) in SL_2(C)` (`lam != 0`, `|lam| > 1`):
   - `det (loxMat lam) = 1`, `tr (loxMat lam) = lam + lam^{-1}`, and discriminant identity
     `(tr (loxMat lam))^2 - 4 = (lam - lam^{-1})^2`.
   - Hyperbolic translation length along the vertical geodesic axis in `H^3` (where `z |-> lam^2 z`
     scales height from `1` to `|lam|^2`):
     `int_1^{|lam|^2} y^{-1} dy = 2 * log |lam| > 0`.
   - Exact power additivity for iterated closed geodesics: `(loxMat lam)^m = loxMat (lam^m)` and
     `2 * log |lam^m| = m * (2 * log |lam|)` for all `m : N`.
   - Complex translation length invariance under conjugation: `tr (g * loxMat lam * g^{-1}) = tr (loxMat lam)`.
2. Real Fuchsian hyperbolic specialization (`ell > 0`, `lam = exp (ell / 2)`):
   - `tr (loxMat lam) = 2 * cosh (ell / 2) > 2`, `lam - lam^{-1} = 2 * sinh (ell / 2) > 0`,
     and `2 * log |lam| = ell` (exact recovery of geodesic length from matrix trace!).
   - Selberg hyperbolic orbital factor: `(2 * sinh (ell / 2))^{-1} = exp (-ell / 2) / (1 - exp (-ell))`.
3. Exact Selberg eigenvalue-parameter duality on `H^2` and `H^3`:
   - In dimension `2` (`H^2`): for `s = 1/2 + i * r` (`r in R`), `s * (1 - s) = 1/4 + r^2 >= 1/4`
     (with strict equality `= 1/4` iff `r = 0`).
   - In dimension `3` (`H^3`): for `s = 1 + i * r` (`r in R`), `s * (2 - s) = 1 + r^2 >= 1`
     (matching the bottom of the `L^2(H^3)` continuous spectrum at `1`!).

What is NOT formalized:
- A Selberg-type trace formula linking the closed geodesic length spectrum of a quasi-Fuchsian
  3-manifold to the Dirichlet/Neumann Laplacian spectrum on its convex core (the open question
  asked in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_221867

open MeasureTheory

noncomputable def loxMat (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![lam, 0], ![0, lam⁻¹]]

theorem main : (∀ (lam : ℂ) (m : ℕ), lam ≠ 0 → Matrix.det (loxMat lam) = 1 ∧ Matrix.trace (loxMat lam) = lam + lam⁻¹ ∧ (Matrix.trace (loxMat lam)) ^ 2 - 4 = (lam - lam⁻¹) ^ 2 ∧ (loxMat lam) ^ m = loxMat (lam ^ m) ∧ (1 < ‖lam‖ → (∫ y in (1 : ℝ)..(‖lam‖ ^ 2), y⁻¹ = 2 * Real.log ‖lam‖) ∧ 0 < 2 * Real.log ‖lam‖ ∧ 2 * Real.log ‖lam ^ m‖ = (m : ℝ) * (2 * Real.log ‖lam‖))) ∧ (∀ (ell : ℝ), 0 < ell → let lam : ℂ := ((Real.exp (ell / 2) : ℝ) : ℂ); Matrix.trace (loxMat lam) = ((2 * Real.cosh (ell / 2) : ℝ) : ℂ) ∧ lam - lam⁻¹ = ((2 * Real.sinh (ell / 2) : ℝ) : ℂ) ∧ 2 < 2 * Real.cosh (ell / 2) ∧ 2 * Real.log ‖lam‖ = ell ∧ (2 * Real.sinh (ell / 2))⁻¹ = Real.exp (-ell / 2) / (1 - Real.exp (-ell))) ∧ (∀ (r : ℝ), let s2 : ℂ := (1 / 2 : ℂ) + (r : ℂ) * Complex.I; let s3 : ℂ := (1 : ℂ) + (r : ℂ) * Complex.I; s2 * (1 - s2) = ((1 / 4 + r ^ 2 : ℝ) : ℂ) ∧ s3 * (2 - s3) = ((1 + r ^ 2 : ℝ) : ℂ) ∧ (1 / 4 : ℝ) ≤ 1 / 4 + r ^ 2 ∧ (1 : ℝ) ≤ 1 + r ^ 2) := by sorry

end OMA.S_mo_221867
