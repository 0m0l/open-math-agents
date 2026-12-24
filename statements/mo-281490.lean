import Mathlib

/-!
# Strong uniqueness of the Ricci flow on `ℝⁿ` (`n ≥ 4`)

Source: https://mathoverflow.net/questions/281490
Author: mathoverflow user (citing Bing-Long Chen, "Strong uniqueness of the Ricci flow",
*J. Differential Geom.* 82 (2009), 363–382)

Bing-Long Chen proved that if `g(t)` is a smooth complete solution to the Ricci flow on `ℝ³`
with the canonical Euclidean metric `g_E` as initial data, then `g(t) ≡ g_E`. He asked in the
concluding remarks whether strong uniqueness of the Ricci flow holds on Euclidean space `ℝⁿ`
for `n ≥ 4`.

Formalization notes:
* We represent a time-dependent Riemannian metric on `E n := EuclideanSpace ℝ (Fin n)` over
  `[0, T]` (`T > 0`) in global Euclidean coordinates as a map
  `g : ℝ → E n → Matrix (Fin n) (Fin n) ℝ` that is smooth on `[0, T] × ℝⁿ` and symmetric
  positive-definite (`Matrix.PosDef`) at every `(t, x) ∈ [0, T] × ℝⁿ`.
* Completeness of `(ℝⁿ, g(t))` is expressed by the Hopf–Rinow-equivalent properness of
  Riemannian length: for every `R : ℝ` there exists `K : ℝ` such that every `C¹` curve
  `γ : ℝ → E n` with `γ 0 = 0` and `K ≤ ‖γ 1‖` has Riemannian length at least `R`.
* The Christoffel symbols and Ricci tensor are defined explicitly in global coordinates using
  `fderiv`:
  `Γᵏᵢⱼ = (1/2) ∑ₘ gᵏᵐ (∂ᵢ gⱼₘ + ∂ⱼ gᵢₘ - ∂ₘ gᵢⱼ)`,
  `Ricᵢⱼ = ∑ₖ ∂ₖ Γᵏᵢⱼ - ∑ₖ ∂ⱼ Γᵏᵢₖ + ∑ₖ,ₗ Γᵏₖₗ Γˡᵢⱼ - ∑ₖ,ₗ Γᵏⱼₗ Γˡᵢₖ`.
  (Checked on the unit 2-sphere in stereographic coordinates: `Ric = +g`, so `∂ₜ g = -2 Ric`
  is the shrinking Ricci flow.)
* The initial condition is `g 0 x = 1` (the identity matrix, i.e., the canonical Euclidean
  metric) for all `x`, and the conclusion is `g t x = 1` for all `t ∈ [0, T]` and `x`.
-/

namespace OMA.S_mo_281490

open scoped BigOperators ContDiff

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Partial derivative with respect to the `k`-th standard coordinate on `E n`. -/
noncomputable def partialDir {n : ℕ} (k : Fin n) (f : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single k 1)

/-- Christoffel symbols of the second kind `Γᵏᵢⱼ(x)` of a metric `g` on `E n`. -/
noncomputable def christoffel {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (x : E n) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin n, (g x)⁻¹ k m *
    (partialDir i (fun y => g y j m) x +
     partialDir j (fun y => g y i m) x -
     partialDir m (fun y => g y i j) x)

/-- Ricci curvature tensor `Ricᵢⱼ(x)` of a metric `g` on `E n` (sign convention: positive
on the round sphere). -/
noncomputable def ricci {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (x : E n) (i j : Fin n) : ℝ :=
  (∑ k : Fin n, partialDir k (fun y => christoffel g y k i j) x) -
  (∑ k : Fin n, partialDir j (fun y => christoffel g y k i k) x) +
  (∑ k : Fin n, ∑ l : Fin n, christoffel g x k k l * christoffel g x l i j) -
  (∑ k : Fin n, ∑ l : Fin n, christoffel g x k j l * christoffel g x l i k)

/-- Riemannian length of a `C¹` curve `γ` on `[0, 1]` with respect to `g`. -/
noncomputable def curveLength {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ → E n) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    let v : Fin n → ℝ := fun i => deriv γ s i
    Real.sqrt (dotProduct v ((g (γ s)).mulVec v))

/-- Completeness of `(E n, g)` via divergence of Riemannian length along escaping `C¹` curves. -/
def IsCompleteMetric {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ R : ℝ, ∃ K : ℝ, ∀ γ : ℝ → E n,
    ContDiff ℝ 1 γ → γ 0 = 0 → K ≤ ‖γ 1‖ → R ≤ curveLength g γ

/-- Strong uniqueness of the Ricci flow on `ℝⁿ` for `n ≥ 4`. -/
theorem main :
    ∀ (n : ℕ), 4 ≤ n →
      ∀ (T : ℝ), 0 < T →
        ∀ (g : ℝ → E n → Matrix (Fin n) (Fin n) ℝ),
          (∀ i j : Fin n,
            ContDiffOn ℝ ∞ (fun q : ℝ × E n => g q.1 q.2 i j) (Set.Icc 0 T ×ˢ Set.univ)) →
          (∀ t ∈ Set.Icc 0 T, ∀ x : E n, (g t x).PosDef) →
          (∀ t ∈ Set.Icc 0 T, IsCompleteMetric (g t)) →
          (∀ t ∈ Set.Icc 0 T, ∀ x : E n, ∀ i j : Fin n,
            HasDerivWithinAt (fun s => g s x i j) (-2 * ricci (g t) x i j) (Set.Icc 0 T) t) →
          (∀ x : E n, g 0 x = 1) →
          ∀ t ∈ Set.Icc 0 T, ∀ x : E n, g t x = 1 := by
  sorry

end OMA.S_mo_281490
