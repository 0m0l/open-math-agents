import Mathlib

/-!
# Catenoid Blowdown Barrier Geometry for Minimal Surfaces

Source: https://mathoverflow.net/q/435648 (the concrete catenoid neck example in the
question body and `@RBega2`'s blowdown-barrier comment).

We formalize the exact analytic and geometric barrier argument behind `@RBega2`'s
catenoid blowdown sweep for the family `C_λ = { (x, y, z) ∈ ℝ³ | √(x² + y²) = λ cosh(z/λ) }`
(`λ > 0`):
1. **Minimal-surface profile ODE and neck radius:** for every `λ > 0`,
   `r_λ(z) = λ cosh(z / λ)` satisfies `r_λ(z) r_λ''(z) = 1 + (r_λ'(z))²` (zero mean
   curvature for a surface of revolution) and `r_λ(z) ≥ λ` with equality iff `z = 0`.
2. **Stability / envelope threshold:** there exists a unique `u₀ ∈ (1, 3/2)` solving
   `u₀ tanh u₀ = 1`, and for every `z ≥ u₀` the function `λ ↦ λ cosh(z / λ)` is
   strictly decreasing on `(0, 1]`, so `cosh z < λ cosh(z / λ)` for all `λ ∈ (0, 1)`.
3. **Strict blowdown boundary ordering and equatorial collapse:** for every `R ≥ 4`,
   there is a unique `z₁ ∈ (u₀, R)` with `cosh(z₁)² + z₁² = R²`, and for every
   `λ ∈ (0, 1)`:
   - there is a unique `z_λ ∈ (0, R)` with `(λ cosh(z_λ / λ))² + z_λ² = R²`,
   - `z_λ < z₁` (boundary strictly below `C₁ ∩ ∂B_R`),
   - every `(r, z)` on `∂B_R` with `r ≥ 0` and `|z| ≥ z₁` satisfies `r < λ cosh(z / λ)`
     (strictly inside `C_λ`),
   - `z_λ → 0` as `λ → 0⁺` (collapse to the equatorial plane).
4. **Compact interior one-sided first-contact theorem:** if `R ≥ 4` (with `z₁ ∈ (u₀, R)`
   satisfying `cosh(z₁)² + z₁² = R²`) and `M ⊂ { p ∈ ℝ³ | p₀² + p₁² + p₂² ≤ R² }` is
   compact, lies strictly inside `C₁` (`∀ p ∈ M, √(p₀² + p₁²) < cosh(p₂)`), and meets
   the punctured equatorial plane (`∃ q ∈ M, q₂ = 0 ∧ 0 < √(q₀² + q₁²)`), then there
   exist `λ₀ ∈ (0, 1)` and `p₀ ∈ M` such that `M` lies on one side of `C_{λ₀}`
   (`∀ p ∈ M, √(p₀² + p₁²) ≤ λ₀ cosh(p₂ / λ₀)`), `C_{λ₀}` touches `M` at `p₀`
   (`√(p₀₀² + p₀₁²) = λ₀ cosh(p₀₂ / λ₀)`), and `p₀` cannot lie on the upper boundary cap
   `∂B_R ∩ {|z| ≥ z₁}`.

Not stated here: the general strong maximum principle for minimal surfaces (which
forbids an interior one-sided contact with `C_{λ₀}` unless `M ⊂ C_{λ₀}`), or general
barrier methods beyond the catenoid family.

Credit: @yhay81
-/

namespace OMA.S_mo_435648

theorem main :
    (∀ (lam z : ℝ), 0 < lam →
      let r : ℝ → ℝ := fun w => lam * Real.cosh (w / lam)
      r z * deriv (deriv r) z = 1 + (deriv r z) ^ 2 ∧
      lam ≤ r z ∧ (r z = lam ↔ z = 0)) ∧
    (∃! u0 : ℝ, u0 ∈ Set.Ioo (1 : ℝ) (3 / 2) ∧ u0 * Real.tanh u0 = 1) ∧
    (∀ (u0 : ℝ), 0 < u0 → u0 * Real.tanh u0 = 1 →
      ∀ (z : ℝ), u0 ≤ z →
        StrictAntiOn (fun lam : ℝ => lam * Real.cosh (z / lam)) (Set.Ioc 0 1) ∧
        ∀ lam : ℝ, 0 < lam → lam < 1 → Real.cosh z < lam * Real.cosh (z / lam)) ∧
    (∀ (u0 R : ℝ), u0 ∈ Set.Ioo (1 : ℝ) (3 / 2) → u0 * Real.tanh u0 = 1 → 4 ≤ R →
      ∃! z1 : ℝ, z1 ∈ Set.Ioo u0 R ∧ Real.cosh z1 ^ 2 + z1 ^ 2 = R ^ 2 ∧
        (∀ lam : ℝ, 0 < lam → lam < 1 →
          (∃! zlam : ℝ, zlam ∈ Set.Ioo 0 R ∧
            (lam * Real.cosh (zlam / lam)) ^ 2 + zlam ^ 2 = R ^ 2 ∧ zlam < z1) ∧
          (∀ (r z : ℝ), 0 ≤ r → r ^ 2 + z ^ 2 = R ^ 2 → z1 ≤ |z| →
            r < lam * Real.cosh (z / lam))) ∧
        (∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
          ∀ lam : ℝ, 0 < lam → lam < delta →
            ∀ zlam : ℝ, 0 ≤ zlam →
              (lam * Real.cosh (zlam / lam)) ^ 2 + zlam ^ 2 = R ^ 2 → zlam < eps)) ∧
    (∀ (u0 R z1 : ℝ) (M : Set (Fin 3 → ℝ)),
      u0 ∈ Set.Ioo (1 : ℝ) (3 / 2) → u0 * Real.tanh u0 = 1 → 4 ≤ R →
      z1 ∈ Set.Ioo u0 R → Real.cosh z1 ^ 2 + z1 ^ 2 = R ^ 2 →
      IsCompact M →
      (∀ p ∈ M, p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ R ^ 2) →
      (∀ p ∈ M, Real.sqrt (p 0 ^ 2 + p 1 ^ 2) < Real.cosh (p 2)) →
      (∃ q ∈ M, q 2 = 0 ∧ 0 < Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) →
      ∃ (lam0 : ℝ) (p0 : Fin 3 → ℝ),
        0 < lam0 ∧ lam0 < 1 ∧ p0 ∈ M ∧
        (∀ p ∈ M, Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≤ lam0 * Real.cosh (p 2 / lam0)) ∧
        Real.sqrt (p0 0 ^ 2 + p0 1 ^ 2) = lam0 * Real.cosh (p0 2 / lam0) ∧
        (p0 0 ^ 2 + p0 1 ^ 2 + p0 2 ^ 2 = R ^ 2 → |p0 2| < z1)) := by
  sorry

end OMA.S_mo_435648
