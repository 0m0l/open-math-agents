import Mathlib

/-!
# Minkowski Unit-Ball Obstruction and Round `S²` Great-Circle Geometry

Source: https://mathoverflow.net/q/337656 (question body on Bryant's non-Riemannian
Finsler 2-spheres — great-circle geodesics, prime length `2π`, antipodal map `Φ(x) = -x` —
and the comments comparing Finsler tangent Minkowski unit balls with Riemannian norms
via bi-Lipschitz upper/lower bounds).

We formalize three exact, self-contained geometric facts illustrating the distinction
between non-Riemannian reversible Minkowski norms and the round metric on `S²`:
1. **Parallelogram-law obstruction:** any norm `F : (Fin 2 → ℝ) → ℝ` induced by a
   symmetric bilinear form (`F(v)² = B(v, v)`) satisfies
   `F(u + v)² + F(u - v)² = 2 (F(u)² + F(v)²)`.
2. **Smooth, strictly convex, reversible non-Riemannian Minkowski norm (`ℓ^4`):**
   for `F(v) = (v₀⁴ + v₁⁴)^{1/4}` on `ℝ²`:
   - positive homogeneity `F(t • v) = |t| F(v)` (hence reversibility `F(-v) = F(v)`),
   - strict positivity `0 < F(v) ↔ v ≠ 0`,
   - triangle inequality `F(u + v) ≤ F(u) + F(v)`,
   - strict convexity of the unit ball (`F(u) = 1 → F(v) = 1 → u ≠ v → F((u + v)/2) < 1`),
   - failure of the parallelogram law (hence not induced by any symmetric bilinear form),
   - sharp Riemannian (Euclidean) bi-Lipschitz bounds
     `2^{-1/4} √(v₀² + v₁²) ≤ F(v) ≤ √(v₀² + v₁²)`, with equality on the right iff
     `v₀ = 0 ∨ v₁ = 0`.
3. **Round `S²` great-circle geodesics and antipodal symmetry:** for any orthonormal
   pair `p, v : Fin 3 → ℝ` (`∑ p_i² = 1`, `∑ v_i² = 1`, `∑ p_i v_i = 0`), the great
   circle `γ(t) = cos t • p + sin t • v` stays on `S²`, has unit speed, solves
   `γ''(t) + γ(t) = 0`, has exact prime period `2π`, has arc length `2π` over `[0, 2π]`,
   and the antipodal map `Φ(x) = -x` preserves `S²`, Euclidean inner products and
   distances, and shifts `γ(t)` to `γ(t + π)`.

Not stated here: construction of Bryant's constant-flag-curvature (`K = 1`) Finsler
2-spheres, Gauss–Finsler curvature formulas, or rigidity/classification of projective
Finsler metrics on `S²`.

Credit: @yhay81
-/

namespace OMA.S_mo_337656

theorem main :
    (∀ (F : (Fin 2 → ℝ) → ℝ) (B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      (∀ u v, B u v = B v u) →
      (∀ v, F v ^ 2 = B v v) →
      ∀ u v, F (u + v) ^ 2 + F (u - v) ^ 2 = 2 * (F u ^ 2 + F v ^ 2)) ∧
    (let F : (Fin 2 → ℝ) → ℝ := fun v => (v 0 ^ 4 + v 1 ^ 4) ^ (1 / 4 : ℝ);
      (∀ (t : ℝ) (v : Fin 2 → ℝ), F (t • v) = |t| * F v) ∧
      (∀ v : Fin 2 → ℝ, F (-v) = F v) ∧
      (∀ v : Fin 2 → ℝ, 0 < F v ↔ v ≠ 0) ∧
      (∀ u v : Fin 2 → ℝ, F (u + v) ≤ F u + F v) ∧
      (∀ u v : Fin 2 → ℝ, F u = 1 → F v = 1 → u ≠ v → F ((1 / 2 : ℝ) • (u + v)) < 1) ∧
      (¬ ∃ B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ,
        (∀ u v, B u v = B v u) ∧ (∀ v, F v ^ 2 = B v v)) ∧
      (∀ v : Fin 2 → ℝ,
        (2 : ℝ) ^ (-1 / 4 : ℝ) * Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ≤ F v ∧
        F v ≤ Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ∧
        (F v = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ↔ v 0 = 0 ∨ v 1 = 0))) ∧
    (∀ (p v : Fin 3 → ℝ),
      (∑ i : Fin 3, p i ^ 2 = 1) →
      (∑ i : Fin 3, v i ^ 2 = 1) →
      (∑ i : Fin 3, p i * v i = 0) →
      let γ : ℝ → Fin 3 → ℝ := fun t => Real.cos t • p + Real.sin t • v;
      (∀ t : ℝ, ∑ i : Fin 3, γ t i ^ 2 = 1) ∧
      (∀ t : ℝ, ∑ i : Fin 3, (deriv (fun s => γ s i) t) ^ 2 = 1) ∧
      (∀ (t : ℝ) (i : Fin 3), deriv (deriv (fun s => γ s i)) t + γ t i = 0) ∧
      (∀ t : ℝ, γ (t + 2 * Real.pi) = γ t) ∧
      (∀ t : ℝ, 0 < t → t < 2 * Real.pi → γ t ≠ γ 0) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sqrt (∑ i : Fin 3, (deriv (fun s => γ s i) t) ^ 2)) =
        2 * Real.pi ∧
      (∀ t : ℝ, -(γ t) = γ (t + Real.pi))) ∧
    (∀ x y : Fin 3 → ℝ,
      (∑ i : Fin 3, (-x) i ^ 2) = ∑ i : Fin 3, x i ^ 2 ∧
      (∑ i : Fin 3, (-x) i * (-y) i) = ∑ i : Fin 3, x i * y i ∧
      dist (-x) (-y) = dist x y) := by
  sorry

end OMA.S_mo_337656
